"""VeriChem-PAO V3.0 frozen rules engine, exact AHU tree isomorphism, and dual-entry API.

Rules version: "v3.0-frozen"
Regimes:
  - "M"     : pure metallocene 1,2-insertion (init12 only, insert12 only at deg==1)
  - "W"     : free chain-walking + 1,2/2,1-insertion (walk to any deg<=2 vertex)
  - "W_adj" : adjacent-only chain-walking sensitivity variant (walk along graph edges to deg<=2)
  - "Q"     : restricted template coupling over W (ONLY approved macromonomer templates
              mixedDimer(L1, L2) and trimerQuatMacromonomer(L1, L2, L3); bare CarbonTree
              fragments are strictly forbidden)

Every accepted trace must conserve exact carbon mass balance (n == sum(F)),
exact monomer count (len(F)), exhaust the entire feedstock multiset F (remaining_f == ()),
close via hydrogenate, and provide an explicit vertex bijection preserving edges in both
directions (never relying on degree/edge-degree counts alone).
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

from generate_virtual_library import mixed_dimer, trimer_quat_macromonomer
from verichem_mirror import (
    CarbonTree,
    DegCounts,
    EdgeDegVec,
    couple_at,
    deg_counts,
    edge_deg_vec,
    linear_chain,
    attach_monomer_at,
)

RULES_VERSION = "v3.0-frozen"
V3_REGIMES = ("M", "W", "W_adj", "Q")
V2_TO_V3_REGIME = {
    "metallocene12": "M",
    "chainWalking": "W",
    "quaternaryCoupling": "Q",
}
FeedstockMultiset = Tuple[int, ...]


# ---------------------------------------------------------------------------
# Unlabeled tree validation, canonical AHU encoding & explicit isomorphism
# ---------------------------------------------------------------------------


def _is_strict_int(x: object) -> bool:
    """Return True iff `x` is a non-boolean Python `int`."""
    return isinstance(x, int) and not isinstance(x, bool)


def parse_strict_feedstock(lengths: object) -> Optional[FeedstockMultiset]:
    """Strictly parse a feedstock multiset: sequence of non-bool ints >= 4 (no floats/strings/None)."""
    if not isinstance(lengths, (list, tuple)) or not lengths:
        return None
    out: List[int] = []
    for x in lengths:
        if not _is_strict_int(x) or x < 4:
            return None
        out.append(x)
    return tuple(sorted(out))


def parse_strict_edges(n: object, edges: object) -> Optional[List[Tuple[int, int]]]:
    """Strictly validate `(n, edges)` types before calling `edges_to_adj`."""
    if not _is_strict_int(n) or n < 1:
        return None
    if not isinstance(edges, (list, tuple)):
        return None
    out: List[Tuple[int, int]] = []
    for e in edges:
        if not isinstance(e, (list, tuple)) or len(e) != 2:
            return None
        a, b = e[0], e[1]
        if not (_is_strict_int(a) and _is_strict_int(b)):
            return None
        out.append((a, b))
    return out


def edges_to_adj(n: int, edges: Sequence[Tuple[int, int]]) -> Optional[List[List[int]]]:
    """Validate simple, connected, acyclic carbon skeleton with Delta <= 4; return adj list."""
    parsed_edges = parse_strict_edges(n, edges)
    if parsed_edges is None:
        return None
    if len(parsed_edges) != n - 1:
        return None
    adj: List[List[int]] = [[] for _ in range(n)]
    seen = set()
    for a, b in parsed_edges:
        if not (0 <= a < n and 0 <= b < n) or a == b:
            return None
        key = (a, b) if a < b else (b, a)
        if key in seen:
            return None
        seen.add(key)
        adj[a].append(b)
        adj[b].append(a)
    if any(len(nbrs) > 4 for nbrs in adj):
        return None
    # BFS connectivity check
    visited = [False] * n
    visited[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not visited[v]:
                visited[v] = True
                count += 1
                q.append(v)
    if count != n:
        return None
    return adj


def tree_centers(adj: Sequence[Sequence[int]]) -> List[int]:
    """Return the 1 or 2 center vertices of a finite tree."""
    n = len(adj)
    if n <= 2:
        return list(range(n))
    deg = [len(nbrs) for nbrs in adj]
    leaves = deque([i for i in range(n) if deg[i] <= 1])
    remaining = n
    while remaining > 2:
        layer_sz = len(leaves)
        remaining -= layer_sz
        for _ in range(layer_sz):
            u = leaves.popleft()
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    leaves.append(v)
    return sorted(leaves)


def _ahu_rooted(adj: Sequence[Sequence[int]], root: int) -> Tuple[str, List[int]]:
    """Return (canonical_string, canonical_dfs_vertex_order) for rooted tree."""
    n = len(adj)
    parent = [-1] * n
    order: List[int] = [root]
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
                q.append(v)

    codes: List[str] = [""] * n
    sub_orders: List[List[int]] = [[] for _ in range(n)]
    for u in reversed(order):
        children = [v for v in adj[u] if v != parent[u]]
        children.sort(key=lambda v: codes[v])
        codes[u] = "(" + "".join(codes[v] for v in children) + ")"
        verts = [u]
        for v in children:
            verts.extend(sub_orders[v])
        sub_orders[u] = verts
    return codes[root], sub_orders[root]


def canonical_tree_code(n: int, edges: Sequence[Tuple[int, int]]) -> str:
    """Exact unlabeled tree canonical code via centered AHU encoding."""
    adj = edges_to_adj(n, edges)
    if adj is None:
        raise ValueError("Invalid saturated acyclic carbon tree (must be connected, acyclic, Delta<=4)")
    centers = tree_centers(adj)
    best_code: Optional[str] = None
    for c in centers:
        code, _ = _ahu_rooted(adj, c)
        if best_code is None or code < best_code:
            best_code = code
    assert best_code is not None
    return best_code


def find_tree_isomorphism(
    n: int,
    edges1: Sequence[Tuple[int, int]],
    edges2: Sequence[Tuple[int, int]],
) -> Optional[Tuple[int, ...]]:
    """Return explicit bijection `bij` mapping vertex u of T1 -> bij[u] of T2, or None."""
    adj1 = edges_to_adj(n, edges1)
    adj2 = edges_to_adj(n, edges2)
    if adj1 is None or adj2 is None:
        return None
    c1s = tree_centers(adj1)
    c2s = tree_centers(adj2)
    if len(c1s) != len(c2s):
        return None

    code1, ord1 = _ahu_rooted(adj1, c1s[0])
    for c2 in c2s:
        code2, ord2 = _ahu_rooted(adj2, c2)
        if code1 == code2:
            bij = [-1] * n
            for u, v in zip(ord1, ord2):
                bij[u] = v
            res = tuple(bij)
            if verify_tree_isomorphism(n, edges1, edges2, res):
                return res
    return None


def verify_tree_isomorphism(
    n: int,
    edges1: Sequence[Tuple[int, int]],
    edges2: Sequence[Tuple[int, int]],
    bij: Sequence[int],
) -> bool:
    """Independent verifier: check strict-int bijection and exact two-way edge preservation."""
    if not _is_strict_int(n) or n < 1:
        return False
    if not isinstance(bij, (list, tuple)) or len(bij) != n:
        return False
    if any(not _is_strict_int(x) or not (0 <= x < n) for x in bij):
        return False
    pe1 = parse_strict_edges(n, edges1)
    pe2 = parse_strict_edges(n, edges2)
    if pe1 is None or pe2 is None or len(pe1) != n - 1 or len(pe2) != n - 1:
        return False
    if set(bij) != set(range(n)):
        return False
    norm1 = {(min(a, b), max(a, b)) for a, b in pe1}
    norm2 = {(min(a, b), max(a, b)) for a, b in pe2}
    if len(norm1) != n - 1 or len(norm2) != n - 1:
        return False
    mapped1 = {(min(bij[a], bij[b]), max(bij[a], bij[b])) for a, b in norm1}
    return mapped1 == norm2


def canonical_feedstock(lengths: Sequence[int]) -> FeedstockMultiset:
    """Sort integer lengths ascending into a canonical tuple (external entry points use `parse_strict_feedstock`)."""
    return tuple(sorted(int(x) for x in lengths))


def _deduct_multiset(
    remaining: FeedstockMultiset,
    to_use: Sequence[int],
) -> Optional[FeedstockMultiset]:
    rem = Counter(remaining)
    for x in to_use:
        if rem[x] <= 0:
            return None
        rem[x] -= 1
        if rem[x] == 0:
            del rem[x]
    out: List[int] = []
    for k in sorted(rem):
        out.extend([k] * rem[k])
    return tuple(out)


# ---------------------------------------------------------------------------
# Frozen V3 rewrite rules (M, W, W_adj, Q)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class V3Step:
    """Restricted V3 rewrite step (no arbitrary raw CarbonTree fragments allowed)."""

    kind: str  # insert12 | insert21 | chainWalk | coupleDimer | coupleTrimer | hydrogenate
    args: Tuple[int, ...] = ()
    raw_fragment: Optional[object] = None  # strictly rejected if populated (fault-injection hook)


@dataclass(frozen=True)
class V3State:
    tree: CarbonTree
    metal_site: int
    remaining_f: FeedstockMultiset
    used_monomers: int
    regime: str
    closed: bool


def init_v3(
    regime: str,
    init_mode: str,
    L0: int,
    feedstocks: Sequence[int],
) -> Optional[V3State]:
    if regime not in V3_REGIMES or init_mode not in ("init12", "init21"):
        return None
    if not _is_strict_int(L0) or L0 < 4:
        return None
    f_canon = parse_strict_feedstock(feedstocks)
    if f_canon is None:
        return None
    if regime == "M" and init_mode == "init21":
        return None
    rem = _deduct_multiset(f_canon, (L0,))
    if rem is None:
        return None
    m_site = 0 if init_mode == "init12" else 1
    return V3State(
        tree=linear_chain(L0),
        metal_site=m_site,
        remaining_f=rem,
        used_monomers=1,
        regime=regime,
        closed=False,
    )


def _are_adjacent(t: CarbonTree, u: int, v: int) -> bool:
    return any((a == u and b == v) or (a == v and b == u) for a, b in t.edges)


def step_v3_checked(s: V3State, op: V3Step) -> Tuple[Optional[V3State], Optional[str]]:
    if s.closed:
        return None, "stateAlreadyClosed"
    if op.raw_fragment is not None:
        return None, "unapprovedFragmentTemplate"

    k = op.kind
    if k == "hydrogenate":
        if op.args:
            return None, "badStepArity"
        if s.remaining_f:
            return None, "unconsumedFeedstock"
        return V3State(s.tree, s.metal_site, s.remaining_f, s.used_monomers, s.regime, True), None

    if k == "insert12":
        if len(op.args) != 1 or op.args[0] < 4:
            return None, "invalidMonomerLength"
        L = op.args[0]
        rem = _deduct_multiset(s.remaining_f, (L,))
        if rem is None:
            return None, "feedstockUnavailable"
        d_site = s.tree.deg(s.metal_site)
        if s.regime == "M" and d_site != 1:
            return None, "invalidMetalSiteDegree"
        if s.regime != "M" and d_site > 2:
            return None, "invalidMetalSiteDegree"
        n0 = s.tree.num_carbons
        return (
            V3State(
                tree=attach_monomer_at(s.tree, s.metal_site, L, True),
                metal_site=n0 + 1,
                remaining_f=rem,
                used_monomers=s.used_monomers + 1,
                regime=s.regime,
                closed=False,
            ),
            None,
        )

    if k == "insert21":
        if s.regime == "M":
            return None, "forbiddenInRegimeM"
        if len(op.args) != 1 or op.args[0] < 4:
            return None, "invalidMonomerLength"
        L = op.args[0]
        rem = _deduct_multiset(s.remaining_f, (L,))
        if rem is None:
            return None, "feedstockUnavailable"
        if s.tree.deg(s.metal_site) > 2:
            return None, "invalidMetalSiteDegree"
        n0 = s.tree.num_carbons
        return (
            V3State(
                tree=attach_monomer_at(s.tree, s.metal_site, L, False),
                metal_site=n0 + 1,
                remaining_f=rem,
                used_monomers=s.used_monomers + 1,
                regime=s.regime,
                closed=False,
            ),
            None,
        )

    if k == "chainWalk":
        if s.regime == "M":
            return None, "forbiddenInRegimeM"
        if len(op.args) != 1:
            return None, "badStepArity"
        u = op.args[0]
        if u < 0 or u >= s.tree.num_carbons:
            return None, "invalidWalkVertex"
        if s.tree.deg(u) > 2:
            return None, "invalidMetalSiteDegree"
        if s.regime == "W_adj" and u != s.metal_site and not _are_adjacent(s.tree, s.metal_site, u):
            return None, "nonAdjacentChainWalk"
        return V3State(s.tree, u, s.remaining_f, s.used_monomers, s.regime, False), None

    if k == "coupleDimer":
        if s.regime != "Q":
            return None, "forbiddenOutsideRegimeQ"
        if len(op.args) != 2 or any(x < 4 for x in op.args):
            return None, "invalidTemplateArgs"
        L1, L2 = op.args
        rem = _deduct_multiset(s.remaining_f, (L1, L2))
        if rem is None:
            return None, "feedstockUnavailable"
        d_site = s.tree.deg(s.metal_site)
        if (s.used_monomers == 1 and d_site > 2) or d_site > 3:
            return None, "invalidMetalSiteDegree"
        frag = mixed_dimer(L1, L2)
        n0 = s.tree.num_carbons
        return (
            V3State(
                tree=couple_at(s.tree, s.metal_site, frag),
                metal_site=n0,
                remaining_f=rem,
                used_monomers=s.used_monomers + 2,
                regime=s.regime,
                closed=False,
            ),
            None,
        )

    if k == "coupleTrimer":
        if s.regime != "Q":
            return None, "forbiddenOutsideRegimeQ"
        if len(op.args) != 3 or any(x < 4 for x in op.args):
            return None, "invalidTemplateArgs"
        L1, L2, L3 = op.args
        rem = _deduct_multiset(s.remaining_f, (L1, L2, L3))
        if rem is None:
            return None, "feedstockUnavailable"
        d_site = s.tree.deg(s.metal_site)
        if (s.used_monomers == 1 and d_site > 2) or d_site > 3:
            return None, "invalidMetalSiteDegree"
        frag = trimer_quat_macromonomer(L1, L2, L3)
        n0 = s.tree.num_carbons
        return (
            V3State(
                tree=couple_at(s.tree, s.metal_site, frag),
                metal_site=n0,
                remaining_f=rem,
                used_monomers=s.used_monomers + 3,
                regime=s.regime,
                closed=False,
            ),
            None,
        )

    return None, "unknownStepKind"


def run_v3_checked(
    regime: str,
    init_mode: str,
    L0: int,
    feedstocks: Sequence[int],
    steps: Sequence[V3Step],
) -> Tuple[Optional[V3State], Optional[str]]:
    s = init_v3(regime, init_mode, L0, feedstocks)
    if s is None:
        return None, "invalidInitState"
    for op in steps:
        s_next, err = step_v3_checked(s, op)
        if s_next is None:
            return None, err
        s = s_next
    return s, None


# ---------------------------------------------------------------------------
# Entry 1: Trace Audit Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class V3TraceProposal:
    rules_version: str
    target_n: int
    target_edges: Tuple[Tuple[int, int], ...]
    feedstocks: FeedstockMultiset
    claimed_monomers: int
    regime: str
    init_mode: str
    L0: int
    steps: Tuple[V3Step, ...]
    bijection: Tuple[int, ...]  # maps produced vertex u -> target vertex bij[u]


def verify_trace_v3(prop: V3TraceProposal) -> Tuple[bool, Optional[str], Optional[V3State]]:
    """Strict Entry-1 trace auditor enforcing strict types, conservation, templates & bijection."""
    if not isinstance(prop, V3TraceProposal):
        return False, "invalidProposal", None
    if prop.rules_version != RULES_VERSION:
        return False, "rulesVersionMismatch", None
    if prop.regime not in V3_REGIMES:
        return False, "invalidRegime", None
    parsed_edges = parse_strict_edges(prop.target_n, prop.target_edges)
    adj = edges_to_adj(prop.target_n, parsed_edges) if parsed_edges is not None else None
    if adj is None or parsed_edges is None:
        return False, "invalidTargetGraph", None
    f_canon = parse_strict_feedstock(prop.feedstocks)
    if f_canon is None:
        return False, "invalidFeedstockMultiset", None
    if not _is_strict_int(prop.claimed_monomers) or prop.claimed_monomers != len(f_canon):
        return False, "monomerCountMismatch", None
    if not isinstance(prop.init_mode, str) or not _is_strict_int(prop.L0) or prop.L0 < 4:
        return False, "invalidInitState", None
    if not isinstance(prop.steps, (list, tuple)):
        return False, "invalidSteps", None
    for op in prop.steps:
        if not isinstance(op, V3Step):
            return False, "invalidStepEntry", None
        if op.raw_fragment is not None:
            return False, "unapprovedFragmentTemplate", None
        if not isinstance(op.kind, str) or not isinstance(op.args, (list, tuple)):
            return False, "invalidStepEntry", None
        if any(not _is_strict_int(a) for a in op.args):
            return False, "invalidStepArgs", None
    if prop.target_n != sum(f_canon):
        return False, "carbonConservationViolation", None

    s, err = run_v3_checked(prop.regime, prop.init_mode, prop.L0, f_canon, prop.steps)
    if s is None:
        return False, err, None
    if not s.closed:
        return False, "unclosedTrajectory", None
    if s.remaining_f:
        return False, "unconsumedFeedstock", None
    if s.tree.num_carbons != prop.target_n or s.used_monomers != len(f_canon):
        return False, "carbonConservationViolation", None
    if not verify_tree_isomorphism(prop.target_n, s.tree.edges, parsed_edges, prop.bijection):
        return False, "isomorphismCheckFailed", None
    return True, None, s


# ---------------------------------------------------------------------------
# Entry 2 Helpers: T1 Analytical Pure-1,2 Decoder & T4 Quaternary Filter
# ---------------------------------------------------------------------------


def simulate_pure12_sequence(seq: Sequence[int]) -> CarbonTree:
    """Build exact hydrogenated carbon tree for pure 1,2-insertion sequence (L0, L1, ...)."""
    if len(seq) < 1 or any(x < 4 for x in seq):
        raise ValueError("Pure 1,2 sequence requires >= 1 monomer with length >= 4")
    t = linear_chain(seq[0])
    site = 0
    for L in seq[1:]:
        n0 = t.num_carbons
        t = attach_monomer_at(t, site, L, True)
        site = n0 + 1
    return t


def _arm_length(adj: Sequence[Sequence[int]], start: int, prev: int) -> Optional[int]:
    """Measure vertex count along an unbranched path starting at `start` away from `prev`."""
    length = 1
    cur = start
    p = prev
    while True:
        nbrs = [v for v in adj[cur] if v != p]
        if len(nbrs) == 0:
            return length
        if len(nbrs) == 1:
            p, cur = cur, nbrs[0]
            length += 1
        else:
            return None  # branch encountered


def decode_pure12_sequences(
    n: int,
    edges: Sequence[Tuple[int, int]],
    alphabet: Optional[Sequence[int]] = None,
) -> Tuple[Tuple[int, ...], ...]:
    """Exact T1 analytical decoder for pure 1,2-insertion rule M (r >= 2, L >= 4).

    Returns all distinct ordered length sequences `(L0, L1, ..., L_{r-1})` generating a
    tree isomorphic to `(n, edges)`. Returns `()` if unreachable under M (or alphabet).
    """
    adj = edges_to_adj(n, edges)
    if adj is None:
        return ()
    degs = [len(nbrs) for nbrs in adj]
    if any(d == 4 for d in degs):
        return ()
    tert = [v for v, d in enumerate(degs) if d == 3]
    r = len(tert) + 1
    allowed = set(alphabet) if alphabet is not None else None
    if r == 1:
        # Single linear alpha-olefin monomer (n >= 4, all degrees <= 2): init12(n) + hydrogenate
        if n >= 4 and all(d <= 2 for d in degs):
            if allowed is None or n in allowed:
                return ((n,),)
        return ()

    raw_candidates: List[Tuple[int, ...]] = []

    if r == 2:
        t = tert[0]
        arms = [_arm_length(adj, nb, t) for nb in adj[t]]
        if any(a is None for a in arms):
            return ()
        arms_i = sorted(int(a) for a in arms if a is not None)
        if arms_i[0] != 1:
            return ()
        u, v = arms_i[1], arms_i[2]
        raw_candidates.append((u, v + 2))
        raw_candidates.append((v, u + 2))
    else:
        # Find unique tertiary carbon adjacent to a degree-1 leaf (m13 == 1)
        leaf_terts = [t for t in tert if any(degs[nb] == 1 for nb in adj[t])]
        if len(leaf_terts) != 1:
            return ()
        # Clean explicit walk from t_r back to t_2 tracking prev_bridge
        t_cur = leaf_terts[0]
        visited_t = {t_cur}
        prev_bridge = -1
        tail_rev: List[int] = []
        for step_idx in range(r - 2):
            leaf_nbs = [nb for nb in adj[t_cur] if degs[nb] == 1] if step_idx == 0 else []
            if step_idx == 0 and len(leaf_nbs) != 1:
                return ()
            exclude = set(leaf_nbs)
            if prev_bridge != -1:
                exclude.add(prev_bridge)
            rem_nbs = [nb for nb in adj[t_cur] if nb not in exclude]
            if len(rem_nbs) != 2:
                return ()
            bridges: List[Tuple[int, int]] = []
            side_arms: List[int] = []
            for nb in rem_nbs:
                if degs[nb] == 2:
                    other = [x for x in adj[nb] if x != t_cur][0]
                    if degs[other] == 3 and other not in visited_t:
                        bridges.append((nb, other))
                        continue
                side_arms.append(nb)
            if len(bridges) != 1 or len(side_arms) != 1:
                return ()
            alen = _arm_length(adj, side_arms[0], t_cur)
            if alen is None:
                return ()
            tail_rev.append(alen + 2)
            prev_bridge, t_cur = bridges[0]
            visited_t.add(t_cur)

        # At t_2: exclude prev_bridge; remaining 2 branches must be pure linear arms {a, b - 2}
        rem2 = [nb for nb in adj[t_cur] if nb != prev_bridge]
        if len(rem2) != 2:
            return ()
        a0 = _arm_length(adj, rem2[0], t_cur)
        a1 = _arm_length(adj, rem2[1], t_cur)
        if a0 is None or a1 is None:
            return ()
        suffix = tuple(reversed(tail_rev))
        raw_candidates.append((a0, a1 + 2) + suffix)
        raw_candidates.append((a1, a0 + 2) + suffix)

    # Filter & independently verify every candidate via forward simulation + exact tree isomorphism
    verified: List[Tuple[int, ...]] = []
    seen = set()
    for cand in raw_candidates:
        if cand in seen:
            continue
        seen.add(cand)
        if any(x < 4 for x in cand):
            continue
        if allowed is not None and any(x not in allowed for x in cand):
            continue
        if sum(cand) != n:
            continue
        t_sim = simulate_pure12_sequence(cand)
        if find_tree_isomorphism(n, t_sim.edges, edges) is not None:
            verified.append(cand)
    return tuple(sorted(verified))


def check_t4_quaternary_invariants(
    n: int,
    edges: Sequence[Tuple[int, int]],
    r: int,
) -> Dict[str, object]:
    """Check T4 necessary invariants for restricted template-coupling regime Q.

    Returns exact inferred operation counts:
      t = m44              (number of trimerQuatMacromonomer couplings)
      d = n4 - 2*m44       (number of mixedDimer couplings)
      i = r - 1 - 2*n4 + m44  (number of ordinary insert12/insert21 steps)
    plus the induced degree-4 subgraph max-degree bound (<= 1).
    """
    adj = edges_to_adj(n, edges)
    if adj is None:
        return {"valid": False, "reason": "invalidTargetGraph"}
    degs = [len(nbrs) for nbrs in adj]
    q = sum(1 for x in degs if x == 4)
    q_verts = {v for v, d in enumerate(degs) if d == 4}
    m = 0
    max_q_ind_deg = 0
    for u in q_verts:
        ind_deg = sum(1 for v in adj[u] if v in q_verts)
        if ind_deg > max_q_ind_deg:
            max_q_ind_deg = ind_deg
        m += ind_deg
    m //= 2

    t_cnt = m
    d_cnt = q - 2 * m
    i_cnt = r - 1 - 2 * q + m
    ok = (
        max_q_ind_deg <= 1
        and t_cnt >= 0
        and d_cnt >= 0
        and i_cnt >= 0
        and (1 + i_cnt + 2 * d_cnt + 3 * t_cnt == r)
    )
    reason = None
    if not ok:
        if max_q_ind_deg > 1:
            reason = "t4QuatInducedDegreeGt1"
        elif d_cnt < 0:
            reason = "t4NegativeDimerCount"
        elif i_cnt < 0:
            reason = "t4NegativeInsertCount"
        else:
            reason = "t4CountMismatch"
    return {
        "valid": ok,
        "reason": reason,
        "q_n4": q,
        "m_m44": m,
        "i_insert": i_cnt,
        "d_dimer": d_cnt,
        "t_trimer": t_cnt,
        "max_quat_induced_deg": max_q_ind_deg,
    }


def make_y_tree(a: int, b: int, c: int) -> CarbonTree:
    """Build exact Y(a, b, c) tree: one degree-3 center with 3 linear arms of lengths a, b, c."""
    t = CarbonTree.base()
    for arm_len in (a, b, c):
        if arm_len < 1:
            raise ValueError("Arm lengths must be >= 1")
        prev = 0
        for _ in range(arm_len):
            nxt = t.num_carbons
            t = t.attach(prev)
            prev = nxt
    return t


def enumerate_r2_cut_edge_t2(
    n: int,
    edges: Sequence[Tuple[int, int]],
    feedstocks: FeedstockMultiset,
    regime: str,
) -> bool:
    """Independent r=2 T2 cut-edge block-decomposition decision procedure (no forward search!).

    For r=2 homooligomers or mixed dimers (L1, L2):
      - Q cannot apply any coupling step (used_monomers=1, dimer needs 2 additional units),
        so Q == W at r = 2.
      - An edge e = (u, v) is a valid cut edge iff removing e yields two linear paths of
        lengths {L1, L2} (matching feedstocks), and the attachment degrees in the two blocks
        satisfy:
          * M: one endpoint is terminal (deg 1 in block) and the other is penultimate (deg 2,
               adjacent to a degree-1 leaf in its block).
          * W / W_adj: parent block attaches at any site of degree <= 2; newly inserted block
               attaches at its terminal (insert21) or penultimate (insert12) carbon.
    """
    if len(feedstocks) != 2 or sum(feedstocks) != n:
        return False
    adj = edges_to_adj(n, edges)
    if adj is None:
        return False
    target_f = canonical_feedstock(feedstocks)

    def _check_path_block(start: int, forbidden: int) -> Optional[Tuple[int, bool, bool]]:
        # Collect component reachable from start without crossing forbidden
        comp = []
        comp_set = {start}
        q = deque([start])
        while q:
            x = q.popleft()
            comp.append(x)
            for nb in adj[x]:
                if nb != forbidden and nb not in comp_set:
                    comp_set.add(nb)
                    q.append(nb)
        # Must be a simple path (all induced degrees <= 2)
        ind_degs = {x: sum(1 for nb in adj[x] if nb in comp_set) for x in comp}
        if any(d > 2 for d in ind_degs.values()):
            return None
        d_start = ind_degs[start]
        is_term = d_start == 1
        is_penult = (
            d_start == 2
            and any(ind_degs[nb] == 1 for nb in adj[start] if nb in comp_set)
        )
        return len(comp), is_term, is_penult

    for u, v in edges:
        b1 = _check_path_block(u, v)
        b2 = _check_path_block(v, u)
        if b1 is None or b2 is None:
            continue
        l1, t1, p1 = b1
        l2, t2, p2 = b2
        if canonical_feedstock((l1, l2)) != target_f:
            continue
        if regime == "M":
            if (t1 and p2) or (p1 and t2):
                return True
        elif regime in ("W", "W_adj", "Q"):
            # One block attaches at any site (deg<=2, always true in a path);
            # the newly inserted block attaches at its terminal (insert21) or penultimate (insert12) carbon.
            if (t2 or p2) or (t1 or p1):
                return True
    return False
