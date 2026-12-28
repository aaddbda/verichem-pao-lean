"""VeriChem-PAO V3 Stage 3 exact reachability enumerators, T2/T4 filters, and B0/B1/B2 solver.

Implements:
  - `enumerate_forward_d1(feedstocks, regime)`: BFS over frozen `init_v3` / `step_v3_checked`.
  - `enumerate_splicing_d1(feedstocks, regime)`: independent adjacency-list block-splicing
    enumerator (does NOT call `init_v3` or `step_v3_checked`).
  - `check_t2_equal_len_w(n, edges, r, L)`: exact Python mirror of Lean `checkT2EqualLenW`.
  - `solve_v3_query(...)`: shared B0 / B1 / B2 / ablation reverse-decomposition solver with
    exact memoization, expansion/time limits, and mandatory `verify_trace_v3` certification.
  - `solve_forward_bfs(...)`: independent forward BFS baseline (for `B1_fwd` and `W_adj`).
"""

from __future__ import annotations

import json
import time
from collections import Counter, deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

from generate_virtual_library import mixed_dimer, trimer_quat_macromonomer
from v3_rules import (
    RULES_VERSION,
    V3State,
    V3Step,
    V3TraceProposal,
    _is_strict_int,
    canonical_feedstock,
    canonical_tree_code,
    check_t4_quaternary_invariants,
    decode_pure12_sequences,
    edges_to_adj,
    enumerate_r2_cut_edge_t2,
    find_tree_isomorphism,
    init_v3,
    parse_strict_edges,
    parse_strict_feedstock,
    simulate_pure12_sequence,
    step_v3_checked,
    verify_trace_v3,
)
from v3_verify import _check_short_neg_criterion, verify_v3_certificate
from verichem_mirror import CarbonTree, deg_counts, edge_deg_vec

Feedstock = Tuple[int, ...]


# ---------------------------------------------------------------------------
# Fast adjacency-list helpers (independent of CarbonTree / step_v3_checked)
# ---------------------------------------------------------------------------


def _adj_from_edges(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def _rooted_ahu(adj: Sequence[Sequence[int]], root: int) -> str:
    n = len(adj)
    parent = [-1] * n
    order = [root]
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
                q.append(v)
    codes = [""] * n
    for u in reversed(order):
        ch = sorted(codes[v] for v in adj[u] if v != parent[u])
        codes[u] = "(" + "".join(ch) + ")"
    return codes[root]


def _canonical_adj(adj: Sequence[Sequence[int]]) -> str:
    n = len(adj)
    if n <= 2:
        centers = list(range(n))
    else:
        deg = [len(nb) for nb in adj]
        leaves = deque(i for i in range(n) if deg[i] <= 1)
        rem = n
        while rem > 2:
            ls = len(leaves)
            rem -= ls
            for _ in range(ls):
                u = leaves.popleft()
                for v in adj[u]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        leaves.append(v)
        centers = sorted(leaves)
    return min(_rooted_ahu(adj, c) for c in centers)


def _canon_state_key(t: CarbonTree, site: int, rem_f: Feedstock, used: int, closed: bool) -> Tuple[str, Feedstock, int, bool]:
    adj = _adj_from_edges(t.num_carbons, t.edges)
    # Mark active metal site by attaching a dummy sentinel leaf "(M)" in the rooted code.
    n = len(adj)
    parent = [-1] * n
    order = [site]
    q = deque([site])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
                q.append(v)
    codes = [""] * n
    for u in reversed(order):
        ch = sorted(codes[v] for v in adj[u] if v != parent[u])
        codes[u] = "(" + "".join(ch) + ")"
    return codes[site], rem_f, used, closed


def _deduct_one(rem: Feedstock, val: int) -> Optional[Feedstock]:
    lst = list(rem)
    try:
        lst.remove(val)
    except ValueError:
        return None
    return tuple(lst)


def _deduct_multi(rem: Feedstock, vals: Sequence[int]) -> Optional[Feedstock]:
    c = Counter(rem)
    for x in vals:
        if c[x] <= 0:
            return None
        c[x] -= 1
        if c[x] == 0:
            del c[x]
    out: List[int] = []
    for k in sorted(c):
        out.extend([k] * c[k])
    return tuple(out)


def _component_without(adj: Sequence[Sequence[int]], start: int, blocked: int) -> List[int]:
    comp = [start]
    seen = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != blocked and v not in seen:
                seen.add(v)
                comp.append(v)
                q.append(v)
    return comp


def _induced_subgraph_edges(adj: Sequence[Sequence[int]], verts: Sequence[int]) -> Tuple[int, List[Tuple[int, int]], Dict[int, int]]:
    remap = {old: idx for idx, old in enumerate(verts)}
    vset = set(verts)
    es: List[Tuple[int, int]] = []
    for u in verts:
        ru = remap[u]
        for v in adj[u]:
            if v in vset and remap[v] < ru:
                es.append((ru, remap[v]))
    return len(verts), es, remap


def _measure_arm(adj: Sequence[Sequence[int]], start: int, prev: int, allowed: Set[int]) -> Optional[Tuple[int, int]]:
    """Walk an unbranched path inside `allowed` starting at `start` away from `prev`.
    Returns (length_in_vertices, terminal_vertex) or None if branching occurs.
    """
    length = 1
    cur = start
    p = prev
    while True:
        nbrs = [v for v in adj[cur] if v != p and v in allowed]
        if not nbrs:
            return length, cur
        if len(nbrs) == 1:
            p, cur = cur, nbrs[0]
            length += 1
        else:
            return None


def _is_simple_path_block(adj: Sequence[Sequence[int]], comp: Sequence[int], comp_set: Set[int], root: int) -> Optional[Tuple[int, str]]:
    """Check if `comp` induces a simple path with `root` at an endpoint ('insert21')
    or penultimate vertex ('insert12'). Returns (length, 'insert12'|'insert21') or None.
    """
    if len(comp) < 4:
        return None
    ind_degs = {x: sum(1 for v in adj[x] if v in comp_set) for x in comp}
    if any(d > 2 for d in ind_degs.values()):
        return None
    d_root = ind_degs[root]
    if d_root == 1:
        return len(comp), "insert21"
    if d_root == 2 and any(ind_degs[v] == 1 for v in adj[root] if v in comp_set):
        return len(comp), "insert12"
    return None


def _match_mixed_dimer_root(
    adj: Sequence[Sequence[int]],
    comp: Sequence[int],
    comp_set: Set[int],
    root: int,
) -> List[Tuple[int, int]]:
    """Return all ordered `(L1, L2)` (`L1 >= 4, L2 >= 4`) such that `(comp, root)` is
    rooted-isomorphic to `mixedDimer(L1, L2)`.
    In `mixedDimer(L1, L2)`, root has 3 branches inside `comp`: linear arms of lengths
    `(1, L1 - 2, L2)` with `L1 - 2 >= 2` and `L2 >= 4`.
    """
    nbrs = [v for v in adj[root] if v in comp_set]
    if len(nbrs) != 3:
        return []
    arms: List[int] = []
    for nb in nbrs:
        m = _measure_arm(adj, nb, root, comp_set)
        if m is None:
            return []
        arms.append(m[0])
    arms.sort()
    if arms[0] != 1:
        return []
    a, b = arms[1], arms[2]
    out: List[Tuple[int, int]] = []
    if a >= 2 and b >= 4:
        out.append((a + 2, b))
    if b >= 2 and a >= 4 and (b + 2, a) != (a + 2, b):
        out.append((b + 2, a))
    return out


def _match_trimer_root(
    adj: Sequence[Sequence[int]],
    comp: Sequence[int],
    comp_set: Set[int],
    root: int,
) -> List[Tuple[int, int, int]]:
    """Return all `(L1, L2, L3)` (`>= 4`) such that `(comp, root)` is rooted-isomorphic
    to `trimerQuatMacromonomer(L1, L2, L3)`.
    Root has degree 3 inside `comp`: one leaf (1), one linear arm (L1 - 2 >= 2),
    and one edge to a degree-4 vertex `q` whose remaining sub-block matches `mixedDimer(L2, L3)`.
    """
    nbrs = [v for v in adj[root] if v in comp_set]
    if len(nbrs) != 3:
        return []
    q_cands = [nb for nb in nbrs if sum(1 for x in adj[nb] if x in comp_set) == 4]
    if len(q_cands) != 1:
        return []
    q = q_cands[0]
    other_nbs = [nb for nb in nbrs if nb != q]
    arms: List[int] = []
    for nb in other_nbs:
        m = _measure_arm(adj, nb, root, comp_set)
        if m is None:
            return []
        arms.append(m[0])
    arms.sort()
    if arms[0] != 1 or arms[1] < 2:
        return []
    L1 = arms[1] + 2
    sub_comp = _component_without(adj, q, root)
    sub_set = set(sub_comp)
    # Ensure sub_comp lies strictly inside comp_set
    if not sub_set.issubset(comp_set):
        return []
    # Check total carbon conservation
    if len(sub_comp) + 1 + arms[0] + arms[1] != len(comp):
        return []
    dim_pairs = _match_mixed_dimer_root(adj, sub_comp, sub_set, q)
    return [(L1, L2, L3) for (L2, L3) in dim_pairs]


# ---------------------------------------------------------------------------
# Exact equal-length T2 check (Python mirror of Lean `checkT2EqualLenW`)
# ---------------------------------------------------------------------------


def check_t2_equal_len_w(n: int, edges: Sequence[Tuple[int, int]], r: int, L: int) -> bool:
    """Exact mirror of Lean `VeriChemV3T2.checkT2EqualLenW`."""
    if r < 1 or L < 4 or n != r * L:
        return False
    adj = edges_to_adj(n, edges)
    if adj is None:
        return False
    if any(len(nb) > 3 for nb in adj):
        return False

    cut_edges: Set[Tuple[int, int]] = set()
    for u, v in edges:
        c_len = len(_component_without(adj, u, v))
        if c_len % L == 0:
            cut_edges.add((min(u, v), max(u, v)))
    if len(cut_edges) != r - 1:
        return False

    # Build residual graph with cut_edges deleted
    rem_adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        if (min(u, v), max(u, v)) not in cut_edges:
            rem_adj[u].append(v)
            rem_adj[v].append(u)
    if any(len(nb) > 2 for nb in rem_adj):
        return False

    seen = [False] * n
    for v in range(n):
        if seen[v]:
            continue
        comp_sz = 0
        q = deque([v])
        seen[v] = True
        while q:
            u = q.popleft()
            comp_sz += 1
            for w in rem_adj[u]:
                if not seen[w]:
                    seen[w] = True
                    q.append(w)
        if comp_sz != L:
            return False
    return True


# ---------------------------------------------------------------------------
# Enumerator 1: Frozen Forward BFS (supports M, W, W_adj, Q)
# ---------------------------------------------------------------------------


def enumerate_forward_d1(feedstocks: Sequence[int], regime: str) -> Dict[str, CarbonTree]:
    """Forward BFS over frozen `init_v3` / `step_v3_checked` returning {canon_code: CarbonTree}."""
    f_canon = canonical_feedstock(feedstocks)
    visited: Set[Tuple[str, Feedstock, int, bool]] = set()
    q: deque[V3State] = deque()
    terminals: Dict[str, CarbonTree] = {}

    for L0 in sorted(set(f_canon)):
        for mode in ("init12", "init21"):
            s0 = init_v3(regime, mode, L0, f_canon)
            if s0 is None:
                continue
            key = _canon_state_key(s0.tree, s0.metal_site, s0.remaining_f, s0.used_monomers, s0.closed)
            if key not in visited:
                visited.add(key)
                q.append(s0)

    while q:
        s = q.popleft()
        if s.closed:
            if not s.remaining_f:
                code = canonical_tree_code(s.tree.num_carbons, s.tree.edges)
                terminals.setdefault(code, s.tree)
            continue

        ops: List[V3Step] = []
        if not s.remaining_f:
            ops.append(V3Step("hydrogenate"))
        else:
            lens = sorted(set(s.remaining_f))
            for L in lens:
                ops.append(V3Step("insert12", (L,)))
                if regime != "M":
                    ops.append(V3Step("insert21", (L,)))
            if regime != "M":
                for u in range(s.tree.num_carbons):
                    ops.append(V3Step("chainWalk", (u,)))
            if regime == "Q":
                c_rem = Counter(s.remaining_f)
                for L1 in lens:
                    for L2 in lens:
                        if L1 == L2 and c_rem[L1] < 2:
                            continue
                        ops.append(V3Step("coupleDimer", (L1, L2)))
                if len(s.remaining_f) >= 3:
                    for L1 in lens:
                        for L2 in lens:
                            for L3 in lens:
                                need = Counter((L1, L2, L3))
                                if all(c_rem[k] >= v for k, v in need.items()):
                                    ops.append(V3Step("coupleTrimer", (L1, L2, L3)))

        for op in ops:
            s2, err = step_v3_checked(s, op)
            if s2 is None or err is not None:
                continue
            key = _canon_state_key(s2.tree, s2.metal_site, s2.remaining_f, s2.used_monomers, s2.closed)
            if key not in visited:
                visited.add(key)
                q.append(s2)

    return terminals


# ---------------------------------------------------------------------------
# Enumerator 2: Independent Adjacency-List Block-Splicing (no init_v3/step_v3)
# ---------------------------------------------------------------------------


def _splice_adj(
    base_adj: Sequence[Sequence[int]],
    site: int,
    frag_adj: Sequence[Sequence[int]],
    frag_root: int,
) -> List[List[int]]:
    n0 = len(base_adj)
    n1 = len(frag_adj)
    out = [list(nb) for nb in base_adj] + [[x + n0 for x in nb] for nb in frag_adj]
    r_new = n0 + frag_root
    out[site].append(r_new)
    out[r_new].append(site)
    return out


def _linear_adj(L: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(L)]
    for i in range(L - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    return adj


def _dimer_adj(L1: int, L2: int) -> List[List[int]]:
    """Independent adjacency list for `mixedDimer(L1, L2)` rooted at 0."""
    # Arms: 1, L1-2, L2 attached to root 0
    adj: List[List[int]] = [[]]
    for arm_len in (1, L1 - 2, L2):
        prev = 0
        for _ in range(arm_len):
            nid = len(adj)
            adj.append([prev])
            adj[prev].append(nid)
            prev = nid
    return adj


def _trimer_adj(L1: int, L2: int, L3: int) -> List[List[int]]:
    """Independent adjacency list for `trimerQuatMacromonomer(L1, L2, L3)` rooted at 0."""
    adj: List[List[int]] = [[]]
    for arm_len in (1, L1 - 2):
        prev = 0
        for _ in range(arm_len):
            nid = len(adj)
            adj.append([prev])
            adj[prev].append(nid)
            prev = nid
    return _splice_adj(adj, 0, _dimer_adj(L2, L3), 0)


def enumerate_splicing_d1(feedstocks: Sequence[int], regime: str) -> Set[str]:
    """Independent block-splicing enumerator (does NOT import or call init_v3/step_v3_checked)."""
    f_canon = canonical_feedstock(feedstocks)
    if regime == "M":
        out: Set[str] = set()
        seen_perms = set(permutations(f_canon))
        for seq in seen_perms:
            adj = _linear_adj(seq[0])
            site = 0
            for L in seq[1:]:
                n0 = len(adj)
                adj = _splice_adj(adj, site, _linear_adj(L), 1)
                site = n0
            # Wait: check attach_monomer_at(site, L, True) -> site moves to n0 + 1
            # Re-check: in _linear_adj(L), vertex 1 is penultimate, vertex 0 is terminal!
            # So in _splice_adj(adj, site, _linear_adj(L), 1), vertex n0 + 0 is the leaf!
            # Fix site to n0 (leaf adjacent to penultimate n0+1).
            out.add(_canonical_adj(adj))
        return out

    if regime not in ("W", "Q"):
        raise ValueError(f"Unsupported splicing regime: {regime}")

    # BFS over canonical (tree_code, rem_f) pairs (in W and Q, metal can walk to any deg<=2 vertex!)
    # Check: can a deg-4 vertex ever be walked from? Yes, to any deg<=2 vertex!
    # Therefore in W and Q, the reachable state equivalence class depends ONLY on (unlabeled tree, rem_f)!
    # Exception: used_monomers == 1 allows deg<=2 only, which already holds on a linear chain.
    seen_states: Set[Tuple[str, Feedstock]] = set()
    q: deque[Tuple[List[List[int]], Feedstock]] = deque()
    terminals: Set[str] = set()

    for L0 in sorted(set(f_canon)):
        rem = _deduct_one(f_canon, L0)
        assert rem is not None
        adj0 = _linear_adj(L0)
        st_key = (_canonical_adj(adj0), rem)
        if st_key not in seen_states:
            seen_states.add(st_key)
            q.append((adj0, rem))

    while q:
        adj, rem = q.popleft()
        if not rem:
            terminals.add(_canonical_adj(adj))
            continue
        valid_sites = [u for u in range(len(adj)) if len(adj[u]) <= 2]
        lens = sorted(set(rem))
        c_rem = Counter(rem)

        # Deduplicate equivalent sites in adj by rooted AHU code
        site_by_code: Dict[str, int] = {}
        for u in valid_sites:
            rc = _rooted_ahu(adj, u)
            site_by_code.setdefault(rc, u)

        for u in site_by_code.values():
            for L in lens:
                rem1 = _deduct_one(rem, L)
                assert rem1 is not None
                for root in (0, 1):
                    nxt = _splice_adj(adj, u, _linear_adj(L), root)
                    st_key = (_canonical_adj(nxt), rem1)
                    if st_key not in seen_states:
                        seen_states.add(st_key)
                        q.append((nxt, rem1))
            if regime == "Q":
                for L1 in lens:
                    for L2 in lens:
                        if L1 == L2 and c_rem[L1] < 2:
                            continue
                        rem2 = _deduct_multi(rem, (L1, L2))
                        assert rem2 is not None
                        nxt = _splice_adj(adj, u, _dimer_adj(L1, L2), 0)
                        st_key = (_canonical_adj(nxt), rem2)
                        if st_key not in seen_states:
                            seen_states.add(st_key)
                            q.append((nxt, rem2))
                if len(rem) >= 3:
                    for L1 in lens:
                        for L2 in lens:
                            for L3 in lens:
                                rem3 = _deduct_multi(rem, (L1, L2, L3))
                                if rem3 is None:
                                    continue
                                nxt = _splice_adj(adj, u, _trimer_adj(L1, L2, L3), 0)
                                st_key = (_canonical_adj(nxt), rem3)
                                if st_key not in seen_states:
                                    seen_states.add(st_key)
                                    q.append((nxt, rem3))
    return terminals


# ---------------------------------------------------------------------------
# Forward trace reconstruction helper (for certified YES verdicts)
# ---------------------------------------------------------------------------


def _build_verified_yes_cert(
    target_n: int,
    target_edges: Sequence[Tuple[int, int]],
    feedstocks: Feedstock,
    regime: str,
    init_mode: str,
    L0: int,
    steps: Sequence[V3Step],
) -> Tuple[Optional[V3TraceProposal], Optional[str], Optional[str]]:
    try:
        s_cur = init_v3(regime, init_mode, L0, feedstocks)
        if s_cur is None:
            return None, None, "init_v3_failed"
        for op in steps:
            s_next, err = step_v3_checked(s_cur, op)
            if s_next is None or err is not None:
                return None, None, f"step_failed:{op.kind}:{err}"
            s_cur = s_next
        bij = find_tree_isomorphism(target_n, s_cur.tree.edges, target_edges)
        if bij is None:
            return None, None, "reconstructed_tree_not_isomorphic"
        prop = V3TraceProposal(
            rules_version=RULES_VERSION,
            target_n=target_n,
            target_edges=tuple(tuple(e) for e in target_edges),
            feedstocks=feedstocks,
            claimed_monomers=len(feedstocks),
            regime=regime,
            init_mode=init_mode,
            L0=L0,
            steps=tuple(steps),
            bijection=bij,
        )
        ok, reason, _ = verify_trace_v3(prop)
        if not ok or reason is not None:
            return None, None, f"verify_trace_v3_failed:{reason}"
        cert_dict = {
            "type": "positive_trace_bijection",
            "rules_version": RULES_VERSION,
            "regime": regime,
            "feedstock": list(feedstocks),
            "init_mode": init_mode,
            "L0": L0,
            "steps": [{"kind": op.kind, "args": list(op.args)} for op in steps],
            "bijection": list(bij),
        }
        return prop, json.dumps(cert_dict, separators=(",", ":")), None
    except Exception as exc:
        return None, None, f"builder_exception:{type(exc).__name__}:{exc}"


def _build_trace_from_peel_chain(
    target_n: int,
    target_edges: Sequence[Tuple[int, int]],
    feedstocks: Feedstock,
    regime: str,
    L0: int,
    peels_rev: Sequence[Tuple[int, str, Tuple[int, ...]]],
    parent_chain_adjs: Sequence[Tuple[List[List[int]], int]],
) -> Tuple[Optional[V3TraceProposal], Optional[str], Optional[str]]:
    """Reconstruct exact forward `V3TraceProposal` by replaying peeled blocks parent-first."""
    try:
        init_mode = "init12"
        s = init_v3(regime, init_mode, L0, feedstocks)
        if s is None:
            return None, None, "init_v3_failed"
        steps: List[V3Step] = []

        base_adj, base_old_ids = parent_chain_adjs[0]
        base_n = len(base_adj)
        base_edges = [(u, v) for u in range(base_n) for v in base_adj[u] if v < u]
        bij_base = find_tree_isomorphism(base_n, s.tree.edges, base_edges)
        if bij_base is None:
            return None, None, "base_tree_isomorphism_failed"
        sim_to_old = {sim_u: base_old_ids[base_v] for sim_u, base_v in enumerate(bij_base)}
        old_to_sim = {old: sim_u for sim_u, old in sim_to_old.items()}

        for k, (parent_old, op_kind, op_args) in enumerate(peels_rev):
            if parent_old not in old_to_sim:
                return None, None, f"parent_old_missing_at_step:{k}"
            sim_u = old_to_sim[parent_old]
            if regime != "M":
                if s.metal_site != sim_u:
                    op_w = V3Step("chainWalk", (sim_u,))
                    s_w, err = step_v3_checked(s, op_w)
                    if s_w is None or err is not None:
                        return None, None, f"chainWalk_failed:{err}"
                    s = s_w
                    steps.append(op_w)
            else:
                if s.metal_site != sim_u:
                    if k != 0:
                        return None, None, "regime_M_site_mismatch_after_first_step"
                    old_to_sim = {old: (base_n - 1 - sim_x) for old, sim_x in old_to_sim.items()}
                    sim_u = old_to_sim[parent_old]
                    if s.metal_site != sim_u:
                        return None, None, "regime_M_initial_site_mismatch"

            op = V3Step(op_kind, op_args)
            s_next, err = step_v3_checked(s, op)
            if s_next is None or err is not None:
                return None, None, f"forward_step_failed:{op.kind}:{err}"
            s = s_next
            steps.append(op)

            next_adj, next_old_ids = parent_chain_adjs[k + 1]
            next_old_to_idx = {oid: idx for idx, oid in enumerate(next_old_ids)}
            if parent_old not in next_old_to_idx:
                return None, None, f"parent_old_missing_in_next_chain:{k}"
            new_map = _match_rooted_trees_extending(
                _adj_from_edges(s.tree.num_carbons, s.tree.edges),
                sim_u,
                next_adj,
                next_old_to_idx[parent_old],
            )
            if new_map is None:
                return None, None, f"rooted_tree_match_failed:{k}"
            old_to_sim = {next_old_ids[next_v]: sim_v for sim_v, next_v in new_map.items()}

        steps.append(V3Step("hydrogenate"))
        return _build_verified_yes_cert(target_n, target_edges, feedstocks, regime, init_mode, L0, steps)
    except Exception as exc:
        return None, None, f"builder_exception:{type(exc).__name__}:{exc}"


def _match_rooted_trees_extending(
    adj1: Sequence[Sequence[int]],
    r1: int,
    adj2: Sequence[Sequence[int]],
    r2: int,
) -> Optional[Dict[int, int]]:
    """Return bijection `{u1: u2}` from `adj1` rooted at `r1` to `adj2` rooted at `r2`, or None."""
    n1, n2 = len(adj1), len(adj2)
    if n1 != n2:
        return None

    def _compute(adj: Sequence[Sequence[int]], root: int) -> Tuple[List[str], List[List[int]]]:
        n = len(adj)
        parent = [-1] * n
        order = [root]
        q = deque([root])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v != parent[u]:
                    parent[v] = u
                    order.append(v)
                    q.append(v)
        codes = [""] * n
        sub_ord: List[List[int]] = [[] for _ in range(n)]
        for u in reversed(order):
            ch = sorted((v for v in adj[u] if v != parent[u]), key=lambda v: codes[v])
            codes[u] = "(" + "".join(codes[v] for v in ch) + ")"
            verts = [u]
            for v in ch:
                verts.extend(sub_ord[v])
            sub_ord[u] = verts
        return codes, sub_ord

    c1, o1 = _compute(adj1, r1)
    c2, o2 = _compute(adj2, r2)
    if c1[r1] != c2[r2]:
        return None
    return {u1: u2 for u1, u2 in zip(o1[r1], o2[r2])}


# ---------------------------------------------------------------------------
# Shared B0 / B1 / B2 Solver Result & Implementation
# ---------------------------------------------------------------------------


@dataclass
class SolverResult:
    verdict: str  # "YES" | "NO" | "UNKNOWN" | "INVALID"
    cert_type: str
    cert_json: str
    cert_bytes: int
    expansions: int
    elapsed_s: float
    verify_time_s: float
    triggered_rules: Tuple[str, ...]
    unknown_reason: Optional[str] = None
    search_time_s: float = 0.0
    trace_build_time_s: float = 0.0
    verify_ok: Optional[bool] = None
    verify_error: Optional[str] = None


VALID_REGIMES = ("M", "W", "W_adj", "Q")


def _canon_key_str(adj: Sequence[Sequence[int]], rem_f: Feedstock) -> str:
    return f"{_canonical_adj(adj)}|{','.join(str(x) for x in rem_f)}"


def _distinct_perms(
    feedstocks: Feedstock,
    *,
    deadline: Optional[float] = None,
    max_perms: Optional[int] = None,
) -> Optional[List[Tuple[int, ...]]]:
    """Generate distinct multiset permutations lexicographically without enumerating `r!`.

    Returns `None` if `deadline` (compared against `time.perf_counter()`) or `max_perms` is hit.
    """
    counts = Counter(feedstocks)
    keys = sorted(counts)
    total = len(feedstocks)
    out: List[Tuple[int, ...]] = []
    cur: List[int] = []

    def _bt() -> bool:
        if deadline is not None and time.perf_counter() > deadline:
            return False
        if len(cur) == total:
            if max_perms is not None and len(out) >= max_perms:
                return False
            out.append(tuple(cur))
            return True
        for k in keys:
            c = counts[k]
            if c > 0:
                counts[k] = c - 1
                cur.append(k)
                if not _bt():
                    return False
                cur.pop()
                counts[k] = c
        return True

    if not _bt():
        return None
    return out


def _finalize_definitive(
    verdict: str,
    ctype: str,
    cert_json: str,
    expansions: int,
    triggers: Set[str],
    t0: float,
    search_dt: float,
    tb: float,
    timeout_s: float,
    n: int,
    edges: Sequence[Tuple[int, int]],
    f_canon: Feedstock,
    regime: str,
) -> SolverResult:
    """Verify every definitive YES/NO certificate and enforce remaining time budget before returning."""
    tv0 = time.perf_counter()
    try:
        v_ok, v_err = verify_v3_certificate(n, edges, f_canon, regime, verdict, cert_json)
    except Exception as exc:
        v_ok, v_err = False, f"verifier_exception:{type(exc).__name__}:{exc}"
    vt = time.perf_counter() - tv0
    tot = search_dt + tb + vt
    wall = time.perf_counter() - t0
    if not v_ok:
        return SolverResult(
            "UNKNOWN", "verify_failed", "{}", 2, expansions, tot, vt,
            tuple(sorted(triggers)), f"verify_failed:{v_err}", search_dt, tb, False, v_err,
        )
    if wall > timeout_s or tot > timeout_s:
        return SolverResult(
            "UNKNOWN", "timeout_during_verify", "{}", 2, expansions, tot, vt,
            tuple(sorted(triggers)), "timeout", search_dt, tb, True, None,
        )
    return SolverResult(
        verdict, ctype, cert_json, len(cert_json.encode()), expansions, tot, vt,
        tuple(sorted(triggers)), None, search_dt, tb, True, None,
    )


def _peel_candidates(
    adj: Sequence[Sequence[int]],
    rem_f: Feedstock,
    regime: str,
    *,
    use_t2: bool,
    use_t4: bool,
) -> Tuple[List[Tuple[int, int, str, Tuple[int, ...], List[List[int]], List[int]]], Optional[str], List[str]]:
    """Generate reverse-peeling candidate steps from `(adj, rem_f, regime)`.
    Each returned item is:
      `(parent_vid_in_cur, child_root_vid_in_cur, op_kind, op_args, parent_adj, parent_old_ids)`
    Returns `(candidates, immediate_no_reason, triggered_rule_tags)`.
    """
    n = len(adj)
    r = len(rem_f)
    triggers: List[str] = []

    if r == 1:
        # Base case: linear path of length rem_f[0]
        if n == rem_f[0] and all(len(nb) <= 2 for nb in adj):
            return [], None, triggers
        return [], "baseCaseNotLinear", triggers

    # Regime-specific theorem checks
    eff_regime = regime
    allow_insert = True
    allow_dimer = regime == "Q"
    allow_trimer = regime == "Q" and r >= 4

    if use_t4 and regime == "Q":
        edges = [(u, v) for u in range(n) for v in adj[u] if v < u]
        t4 = check_t4_quaternary_invariants(n, edges, r)
        triggers.append("T4")
        if not t4["valid"]:
            return [], str(t4["reason"]), triggers
        allow_insert = int(t4["i_insert"]) > 0
        allow_dimer = int(t4["d_dimer"]) > 0
        allow_trimer = int(t4["t_trimer"]) > 0
        if int(t4["q_n4"]) == 0:
            eff_regime = "W"

    allowed_cut_edges: Optional[Set[Tuple[int, int]]] = None
    if use_t2 and eff_regime == "W":
        triggers.append("T2")
        if any(len(nb) > 3 for nb in adj):
            return [], "t2MaxDegGt3", triggers
        if len(set(rem_f)) == 1:
            L = rem_f[0]
            edges = [(u, v) for u in range(n) for v in adj[u] if v < u]
            if not check_t2_equal_len_w(n, edges, r, L):
                return [], "t2EqualLenCutEdgeFail", triggers
            allowed_cut_edges = set()
            for u, v in edges:
                if len(_component_without(adj, u, v)) % L == 0:
                    allowed_cut_edges.add((min(u, v), max(u, v)))
        elif r == 2:
            edges = [(u, v) for u in range(n) for v in adj[u] if v < u]
            if not enumerate_r2_cut_edge_t2(n, edges, rem_f, "W"):
                return [], "t2R2CutEdgeFail", triggers

    lens_set = set(rem_f)
    c_rem = Counter(rem_f)
    cands: List[Tuple[int, int, str, Tuple[int, ...], List[List[int]], List[int]]] = []
    seen_dedup: Set[Tuple[str, Feedstock]] = set()

    # Enumerate every directed edge (u -> v) where u stays in parent and v is root of peeled block.
    for u in range(n):
        deg_parent_u = len(adj[u]) - 1
        if deg_parent_u > 2 or deg_parent_u < 0:
            continue
        if eff_regime == "M" and deg_parent_u != 1:
            continue
        for v in adj[u]:
            if allowed_cut_edges is not None and (min(u, v), max(u, v)) not in allowed_cut_edges:
                continue
            comp = _component_without(adj, v, u)
            comp_sz = len(comp)
            if comp_sz < 4 or comp_sz >= n:
                continue
            # Quick check on minimum possible monomer sum
            comp_set = set(comp)
            step_options: List[Tuple[str, Tuple[int, ...], Feedstock]] = []

            if allow_insert and comp_sz in lens_set:
                pb = _is_simple_path_block(adj, comp, comp_set, v)
                if pb is not None:
                    _, kind = pb
                    if eff_regime == "M":
                        if kind == "insert12":
                            rem1 = _deduct_one(rem_f, comp_sz)
                            if rem1 is not None:
                                # Ensure parent vertex `u` is a valid M active site:
                                # either parent is a linear chain (len(rem1) == 1), or
                                # u's unique neighbor in parent has degree 3 (the prior branch point).
                                u_par_nbs = [x for x in adj[u] if x not in comp_set]
                                valid_m_site = (len(rem1) == 1) or (
                                    len(u_par_nbs) == 1 and len(adj[u_par_nbs[0]]) == 3
                                )
                                if valid_m_site:
                                    step_options.append(("insert12", (comp_sz,), rem1))
                    else:
                        rem1 = _deduct_one(rem_f, comp_sz)
                        if rem1 is not None:
                            step_options.append((kind, (comp_sz,), rem1))

            if allow_dimer and len(adj[v]) == 4 and r >= 3:
                for L1, L2 in _match_mixed_dimer_root(adj, comp, comp_set, v):
                    if c_rem[L1] >= 1 and c_rem[L2] >= 1 and (L1 != L2 or c_rem[L1] >= 2):
                        rem2 = _deduct_multi(rem_f, (L1, L2))
                        if rem2 is not None:
                            step_options.append(("coupleDimer", (L1, L2), rem2))

            if allow_trimer and len(adj[v]) == 4 and r >= 4:
                for L1, L2, L3 in _match_trimer_root(adj, comp, comp_set, v):
                    rem3 = _deduct_multi(rem_f, (L1, L2, L3))
                    if rem3 is not None:
                        step_options.append(("coupleTrimer", (L1, L2, L3), rem3))

            if not step_options:
                continue

            # Build parent subgraph only when at least one valid peel exists
            parent_verts = [x for x in range(n) if x not in comp_set]
            p_n, p_es, _ = _induced_subgraph_edges(adj, parent_verts)
            p_adj = _adj_from_edges(p_n, p_es)
            for kind, args, rem_next in step_options:
                cands.append((u, v, kind, args, p_adj, parent_verts))

    return cands, None, triggers


def solve_v3_query(
    n: int,
    edges: Sequence[Tuple[int, int]],
    feedstocks: Sequence[int],
    regime: str,
    *,
    mode: str = "B2",
    use_t1: Optional[bool] = None,
    use_t2: Optional[bool] = None,
    use_t4: Optional[bool] = None,
    max_expansions: int = 100_000,
    timeout_s: float = 5.0,
) -> SolverResult:
    """Shared B0 / B1 / B2 / ablation solver for `(n, edges, feedstocks, regime)`."""
    t0 = time.perf_counter()
    triggers: Set[str] = set()

    if not isinstance(mode, str) or mode not in ("B0", "B1", "B2"):
        dt = time.perf_counter() - t0
        cert = json.dumps({"type": "invalid_mode", "mode": str(mode)}, separators=(",", ":"))
        return SolverResult("INVALID", "invalid_mode", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)

    for _flag_name, _flag_val in (("use_t1", use_t1), ("use_t2", use_t2), ("use_t4", use_t4)):
        if _flag_val is not None and not isinstance(_flag_val, bool):
            dt = time.perf_counter() - t0
            cert = json.dumps({"type": "invalid_flag_type", "flag": _flag_name}, separators=(",", ":"))
            return SolverResult("INVALID", "invalid_flag_type", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)

    if mode in ("B0", "B1"):
        if any(flag is True for flag in (use_t1, use_t2, use_t4)):
            dt = time.perf_counter() - t0
            cert = json.dumps({"type": "conflicting_mode_flags", "mode": mode}, separators=(",", ":"))
            return SolverResult("INVALID", "conflicting_mode_flags", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)
        use_t1 = False if use_t1 is None else use_t1
        use_t2 = False if use_t2 is None else use_t2
        use_t4 = False if use_t4 is None else use_t4
    else:
        use_t1 = True if use_t1 is None else use_t1
        use_t2 = True if use_t2 is None else use_t2
        use_t4 = True if use_t4 is None else use_t4

    # Structural & regime validity check
    if not isinstance(regime, str) or regime not in VALID_REGIMES:
        dt = time.perf_counter() - t0
        cert = json.dumps({"type": "invalid_regime", "regime": str(regime)}, separators=(",", ":"))
        return SolverResult("INVALID", "invalid_regime", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)

    f_canon = parse_strict_feedstock(feedstocks)
    parsed_edges = parse_strict_edges(n, edges)
    adj = edges_to_adj(n, parsed_edges) if parsed_edges is not None else None
    if adj is None or parsed_edges is None or f_canon is None:
        dt = time.perf_counter() - t0
        cert = json.dumps({"type": "invalid_input"}, separators=(",", ":"))
        return SolverResult("INVALID", "invalid_input", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)
    edges = parsed_edges

    # Unified zero-budget check across ALL regimes (M, W, W_adj, Q)
    if max_expansions <= 0 or timeout_s <= 0.0:
        dt = time.perf_counter() - t0
        cert = json.dumps({"type": "unknown_budget_zero"}, separators=(",", ":"))
        return SolverResult("UNKNOWN", "budget_zero", cert, len(cert.encode()), 0, dt, 0.0, (), "budget_zero", dt, 0.0, None, None)

    # B0 baseline screen (shared by B0, B1, B2; pure screen for ALL regimes incl. W_adj)
    r = len(f_canon)
    degs = [len(nb) for nb in adj]
    n4 = sum(1 for d in degs if d == 4)
    m44 = sum(1 for u, v in edges if degs[u] == 4 and degs[v] == 4)
    b0_reason: Optional[str] = None
    if n != sum(f_canon):
        b0_reason = "carbonConservationViolation"
    elif r == 1 and n == f_canon[0] and any(d > 2 for d in degs):
        b0_reason = "monomerNotLinear"
    elif regime in ("M", "W", "W_adj") and n4 > 0:
        b0_reason = "mwNoQuaternary"
    elif regime == "Q" and (n4 > max(0, r - 2) or m44 > max(0, r - 3)):
        b0_reason = "v2QuatBoundViolation"

    if b0_reason is not None:
        search_dt = time.perf_counter() - t0
        triggers.add("B0")
        cert = json.dumps({"type": "short_neg_B0", "reason": b0_reason}, separators=(",", ":"))
        return _finalize_definitive("NO", "short_neg_B0", cert, 0, triggers, t0, search_dt, 0.0, timeout_s, n, edges, f_canon, regime)

    if mode == "B0":
        dt = time.perf_counter() - t0
        cert = json.dumps({"type": "unknown_B0_screen_passed"}, separators=(",", ":"))
        return SolverResult("UNKNOWN", "b0_passed", cert, len(cert.encode()), 0, dt, 0.0, ("B0",), "b0_only", dt, 0.0, None, None)

    # Route adjacent-only W_adj (B1/B2) directly to forward BFS (preserves adjacency constraint
    # on chainWalk and emits full replayable trace/bijection or forward closed-set certificate).
    if regime == "W_adj":
        return solve_forward_bfs(
            n, edges, f_canon, "W_adj",
            max_expansions=max_expansions, timeout_s=timeout_s, _deadline=t0 + timeout_s,
        )

    # T1 fast exact path for pure 1,2-insertion M (handles r == 1 monomers and r >= 2)
    if use_t1 and regime == "M":
        triggers.add("T1")
        seqs = decode_pure12_sequences(n, edges, alphabet=sorted(set(f_canon)))
        matching = [sq for sq in seqs if parse_strict_feedstock(sq) == f_canon]
        if matching:
            seq = matching[0]
            steps = [V3Step("insert12", (L,)) for L in seq[1:]] + [V3Step("hydrogenate")]
            search_dt = time.perf_counter() - t0
            tb0 = time.perf_counter()
            try:
                _, cert_json, cert_err = _build_verified_yes_cert(n, edges, f_canon, "M", "init12", seq[0], steps)
            except Exception as exc:
                cert_json, cert_err = None, f"builder_exception:{type(exc).__name__}:{exc}"
            tb = time.perf_counter() - tb0
            if cert_json is None:
                err_cert = json.dumps({"type": "unknown_verify_failed", "reason": cert_err}, separators=(",", ":"))
                return SolverResult(
                    "UNKNOWN", "verify_failed", err_cert, len(err_cert.encode()), 1,
                    search_dt + tb, 0.0, tuple(sorted(triggers)), f"verify_failed:{cert_err}",
                    search_dt, tb, False, cert_err,
                )
            return _finalize_definitive("YES", "positive_trace_bijection", cert_json, 1, triggers, t0, search_dt, tb, timeout_s, n, edges, f_canon, "M")
        perm_list = _distinct_perms(f_canon, deadline=t0 + timeout_s)
        if perm_list is None:
            dt = time.perf_counter() - t0
            return SolverResult("UNKNOWN", "timeout", "{}", 2, 1, dt, 0.0, tuple(sorted(triggers)), "timeout", dt, 0.0, None, None)
        checked_perms = [list(p) for p in perm_list]
        search_dt = time.perf_counter() - t0
        cert_json = json.dumps(
            {"type": "short_neg_T1", "decoded_count": len(seqs), "checked_perms": checked_perms},
            separators=(",", ":"),
        )
        return _finalize_definitive("NO", "short_neg_T1", cert_json, 1, triggers, t0, search_dt, 0.0, timeout_s, n, edges, f_canon, "M")

    # Reverse-decomposition DFS with memoized `(canon_adj, rem_f)` closed failure set
    visited_fail: Set[Tuple[str, Feedstock]] = set()
    fail_records: Dict[str, dict] = {}
    expansions = 0
    timed_out = False
    hit_limit = False
    root_no_reason: Optional[str] = None

    def _dfs(
        cur_adj: List[List[int]],
        cur_old_ids: List[int],
        rem_f: Feedstock,
        is_root: bool,
    ) -> Optional[Tuple[int, List[Tuple[int, str, Tuple[int, ...]]], List[Tuple[List[List[int]], List[int]]]]]:
        nonlocal expansions, timed_out, hit_limit, root_no_reason
        if time.perf_counter() - t0 > timeout_s:
            timed_out = True
            return None
        if len(rem_f) == 1:
            if len(cur_adj) == rem_f[0] and all(len(nb) <= 2 for nb in cur_adj):
                return rem_f[0], [], [(cur_adj, cur_old_ids)]
            return None

        canon_s = _canonical_adj(cur_adj)
        key = (canon_s, rem_f)
        if key in visited_fail:
            return None
        if expansions >= max_expansions:
            hit_limit = True
            return None
        expansions += 1

        cands, imm_no, trigs = _peel_candidates(cur_adj, rem_f, regime, use_t2=use_t2, use_t4=use_t4)
        triggers.update(trigs)
        cur_edges = [[u, v] for u in range(len(cur_adj)) for v in cur_adj[u] if v < u]
        ckey = f"{canon_s}|{','.join(str(x) for x in rem_f)}"
        if imm_no is not None:
            if is_root:
                root_no_reason = imm_no
            visited_fail.add(key)
            sneg_tag: Optional[str] = None
            if imm_no.startswith("t4"):
                sneg_tag = "short_neg_T4"
            elif imm_no.startswith("t2"):
                sneg_tag = "short_neg_T2"
            fail_records[ckey] = {
                "key": ckey,
                "n": len(cur_adj),
                "edges": cur_edges,
                "rem_f": list(rem_f),
                "short_neg": sneg_tag,
            }
            return None

        for u_local, _v_local, kind, args, p_adj, p_local_ids in cands:
            rem_next = _deduct_multi(rem_f, args)
            assert rem_next is not None
            p_old_ids = [cur_old_ids[idx] for idx in p_local_ids]
            res = _dfs(p_adj, p_old_ids, rem_next, False)
            if res is not None:
                L0, peels, chain = res
                parent_old = cur_old_ids[u_local]
                peels.append((parent_old, kind, args))
                chain.append((cur_adj, cur_old_ids))
                return L0, peels, chain
            if timed_out or hit_limit:
                return None

        visited_fail.add(key)
        fail_records[ckey] = {
            "key": ckey,
            "n": len(cur_adj),
            "edges": cur_edges,
            "rem_f": list(rem_f),
            "short_neg": None,
        }
        return None

    res = _dfs(adj, list(range(n)), f_canon, True)
    if res is not None:
        L0, peels, chain = res
        search_dt = time.perf_counter() - t0
        tb0 = time.perf_counter()
        try:
            _, cert_json, cert_err = _build_trace_from_peel_chain(n, edges, f_canon, regime, L0, peels, chain)
        except Exception as exc:
            cert_json, cert_err = None, f"builder_exception:{type(exc).__name__}:{exc}"
        tb = time.perf_counter() - tb0
        if cert_json is None:
            err_cert = json.dumps({"type": "unknown_verify_failed", "reason": cert_err}, separators=(",", ":"))
            return SolverResult(
                "UNKNOWN", "verify_failed", err_cert, len(err_cert.encode()), expansions,
                search_dt + tb, 0.0, tuple(sorted(triggers)), f"verify_failed:{cert_err}",
                search_dt, tb, False, cert_err,
            )
        return _finalize_definitive("YES", "positive_trace_bijection", cert_json, expansions, triggers, t0, search_dt, tb, timeout_s, n, edges, f_canon, regime)

    search_dt = time.perf_counter() - t0
    if timed_out:
        return SolverResult("UNKNOWN", "timeout", "{}", 2, expansions, search_dt, 0.0, tuple(sorted(triggers)), "timeout", search_dt, 0.0, None, None)
    if hit_limit:
        return SolverResult("UNKNOWN", "expansion_limit", "{}", 2, expansions, search_dt, 0.0, tuple(sorted(triggers)), "expansion_limit", search_dt, 0.0, None, None)

    if root_no_reason and root_no_reason.startswith("t4"):
        ctype = "short_neg_T4"
        cert_json = json.dumps({"type": ctype, "reason": root_no_reason}, separators=(",", ":"))
    elif root_no_reason and root_no_reason.startswith("t2"):
        ctype = "short_neg_T2"
        cert_json = json.dumps({"type": ctype, "reason": root_no_reason}, separators=(",", ":"))
    elif len(f_canon) == 1:
        ctype = "short_neg_B0"
        cert_json = json.dumps({"type": ctype, "reason": "monomerNotLinear"}, separators=(",", ":"))
    else:
        ctype = "reverse_closed_set_neg"
        root_key = _canon_key_str(adj, f_canon)
        cert_json = json.dumps(
            {
                "type": ctype,
                "rules_version": RULES_VERSION,
                "regime": regime,
                "feedstock": list(f_canon),
                "root_key": root_key,
                "reason": root_no_reason or "exhausted",
                "visited_fail_states": len(fail_records),
                "states": list(fail_records.values()),
            },
            separators=(",", ":"),
        )
    return _finalize_definitive("NO", ctype, cert_json, expansions, triggers, t0, search_dt, 0.0, timeout_s, n, edges, f_canon, regime)


# ---------------------------------------------------------------------------
# Independent Forward BFS Solver (for B1_fwd control & W_adj checks)
# ---------------------------------------------------------------------------


def solve_forward_bfs(
    n: int,
    edges: Sequence[Tuple[int, int]],
    feedstocks: Sequence[int],
    regime: str,
    *,
    max_expansions: int = 100_000,
    timeout_s: float = 5.0,
    _deadline: Optional[float] = None,
) -> SolverResult:
    """Independent forward BFS from `init_v3` with canonical state deduplication."""
    t0 = time.perf_counter()
    deadline = _deadline if _deadline is not None else (t0 + timeout_s)
    t_budget_start = deadline - timeout_s
    t_ref = t_budget_start if _deadline is not None else t0
    if not isinstance(regime, str) or regime not in VALID_REGIMES:
        dt = time.perf_counter() - t_ref
        cert = json.dumps({"type": "invalid_regime", "regime": str(regime)}, separators=(",", ":"))
        return SolverResult("INVALID", "invalid_regime", cert, len(cert.encode()), 0, dt, 0.0, (), None, dt, 0.0, None, None)
    f_canon = parse_strict_feedstock(feedstocks)
    parsed_edges = parse_strict_edges(n, edges)
    target_adj = edges_to_adj(n, parsed_edges) if parsed_edges is not None else None
    if target_adj is None or parsed_edges is None or f_canon is None:
        dt = time.perf_counter() - t_ref
        return SolverResult("INVALID", "invalid_input", "{}", 2, 0, dt, 0.0, (), None, dt, 0.0, None, None)
    edges = parsed_edges
    if max_expansions <= 0 or timeout_s <= 0.0:
        dt = time.perf_counter() - t_ref
        cert = json.dumps({"type": "unknown_budget_zero"}, separators=(",", ":"))
        return SolverResult("UNKNOWN", "budget_zero", cert, len(cert.encode()), 0, dt, 0.0, (), "budget_zero", dt, 0.0, None, None)
    if time.perf_counter() > deadline:
        dt = time.perf_counter() - t_ref
        return SolverResult("UNKNOWN", "timeout", "{}", 2, 0, dt, 0.0, (), "timeout", dt, 0.0, None, None)
    fwd_b0_reason: Optional[str] = None
    if n != sum(f_canon):
        fwd_b0_reason = "carbonConservationViolation"
    elif len(f_canon) == 1 and n == f_canon[0] and any(len(nb) > 2 for nb in target_adj):
        fwd_b0_reason = "monomerNotLinear"
    elif regime in ("M", "W", "W_adj") and any(len(nb) == 4 for nb in target_adj):
        fwd_b0_reason = "mwNoQuaternary"
    if fwd_b0_reason is not None:
        search_dt = time.perf_counter() - t_ref
        cert = json.dumps({"type": "short_neg_B0", "reason": fwd_b0_reason}, separators=(",", ":"))
        return _finalize_definitive("NO", "short_neg_B0", cert, 0, {"B0"}, t_ref, search_dt, 0.0, timeout_s, n, edges, f_canon, regime)

    target_code = _canonical_adj(target_adj)
    visited: Set[Tuple[str, Feedstock, int, bool]] = set()
    state_records: List[dict] = []
    q: deque[Tuple[V3State, str, int, List[V3Step]]] = deque()
    for L0 in sorted(set(f_canon)):
        for mode in ("init12", "init21"):
            s0 = init_v3(regime, mode, L0, f_canon)
            if s0 is None:
                continue
            key = _canon_state_key(s0.tree, s0.metal_site, s0.remaining_f, s0.used_monomers, s0.closed)
            if key not in visited:
                visited.add(key)
                q.append((s0, mode, L0, []))
                state_records.append({
                    "parents": list(s0.tree.parents),
                    "metal_site": s0.metal_site,
                    "rem_f": list(s0.remaining_f),
                    "used_monomers": s0.used_monomers,
                    "closed": s0.closed,
                })

    expansions = 0
    while q:
        if time.perf_counter() > deadline:
            dt = time.perf_counter() - t_ref
            return SolverResult("UNKNOWN", "timeout", "{}", 2, expansions, dt, 0.0, (), "timeout", dt, 0.0, None, None)
        if expansions >= max_expansions:
            dt = time.perf_counter() - t_ref
            return SolverResult("UNKNOWN", "expansion_limit", "{}", 2, expansions, dt, 0.0, (), "expansion_limit", dt, 0.0, None, None)
        s, mode, L0, steps = q.popleft()
        expansions += 1

        if s.closed:
            if not s.remaining_f and canonical_tree_code(s.tree.num_carbons, s.tree.edges) == target_code:
                search_dt = time.perf_counter() - t_ref
                tb0 = time.perf_counter()
                try:
                    _, cert_json, cert_err = _build_verified_yes_cert(n, edges, f_canon, regime, mode, L0, steps)
                except Exception as exc:
                    cert_json, cert_err = None, f"builder_exception:{type(exc).__name__}:{exc}"
                tb = time.perf_counter() - tb0
                if cert_json is None:
                    err_cert = json.dumps({"type": "unknown_verify_failed", "reason": cert_err}, separators=(",", ":"))
                    return SolverResult(
                        "UNKNOWN", "verify_failed", err_cert, len(err_cert.encode()), expansions,
                        search_dt + tb, 0.0, (), f"verify_failed:{cert_err}",
                        search_dt, tb, False, cert_err,
                    )
                return _finalize_definitive("YES", "positive_trace_bijection", cert_json, expansions, set(), t_ref, search_dt, tb, timeout_s, n, edges, f_canon, regime)
            continue

        ops: List[V3Step] = []
        if not s.remaining_f:
            ops.append(V3Step("hydrogenate"))
        else:
            lens = sorted(set(s.remaining_f))
            for L in lens:
                ops.append(V3Step("insert12", (L,)))
                if regime != "M":
                    ops.append(V3Step("insert21", (L,)))
            if regime != "M":
                for u in range(s.tree.num_carbons):
                    ops.append(V3Step("chainWalk", (u,)))
            if regime == "Q":
                c_rem = Counter(s.remaining_f)
                for L1 in lens:
                    for L2 in lens:
                        if L1 == L2 and c_rem[L1] < 2:
                            continue
                        ops.append(V3Step("coupleDimer", (L1, L2)))
                if len(s.remaining_f) >= 3:
                    for L1 in lens:
                        for L2 in lens:
                            for L3 in lens:
                                need = Counter((L1, L2, L3))
                                if all(c_rem[k] >= v for k, v in need.items()):
                                    ops.append(V3Step("coupleTrimer", (L1, L2, L3)))

        for op in ops:
            s2, err = step_v3_checked(s, op)
            if s2 is None or err is not None:
                continue
            key = _canon_state_key(s2.tree, s2.metal_site, s2.remaining_f, s2.used_monomers, s2.closed)
            if key not in visited:
                visited.add(key)
                q.append((s2, mode, L0, steps + [op]))
                state_records.append({
                    "parents": list(s2.tree.parents),
                    "metal_site": s2.metal_site,
                    "rem_f": list(s2.remaining_f),
                    "used_monomers": s2.used_monomers,
                    "closed": s2.closed,
                })

    search_dt = time.perf_counter() - t_ref
    cert_json = json.dumps(
        {
            "type": "forward_closed_set_neg",
            "rules_version": RULES_VERSION,
            "regime": regime,
            "feedstock": list(f_canon),
            "visited_states": len(visited),
            "states": state_records,
        },
        separators=(",", ":"),
    )
    return _finalize_definitive("NO", "forward_closed_set_neg", cert_json, expansions, set(), t_ref, search_dt, 0.0, timeout_s, n, edges, f_canon, regime)
