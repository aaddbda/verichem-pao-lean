"""Standalone independent certificate verifier for VeriChem-PAO V3.

ZERO imports from `v3_search.py`: re-verifies EVERY definitive V3 answer (`YES` and `NO`)
directly from the frozen rules (`v3_rules`), forward templates (`generate_virtual_library`),
and Lean-proved soundness/completeness theorems (`T1`, `T2`, `T3`, `T4`, and `V3ReversePeel`).

Verification paths:
  1. `positive_trace_bijection`: strict JSON schema check (rejects `raw_fragment`, extra step
     keys, conflicting `claimed_monomers`, non-bool int violations), replays the full trace via
     `verify_trace_v3`, and checks the explicit two-way vertex bijection.
  2. `short_neg_{B0,T4,T2,T1}`: rejects conflicting optional headers (`rules_version`, `regime`,
     `feedstock`, `claimed_monomers`) and `raw_fragment`, then recomputes the exact refutation.
  3. `reverse_closed_set_neg`: independently checks predecessor closure by matching every peeled
     component `(B, v)` via rooted graph isomorphism directly against the actual forward
     templates (`linear_chain(L)` at C1/C0, `mixed_dimer(L1, L2)` at root 0, and
     `trimer_quat_macromonomer(L1, L2, L3)` at root 0), matching Lean `VeriChemV3Reverse`.
  4. `forward_closed_set_neg`: checks initial-state coverage, target exclusion, and closure up to
     site-preserving tree isomorphism while omitting post-exhaustion walks, which preserve the
     terminal carbon skeleton by T3f.
"""

from __future__ import annotations

import json
from collections import Counter, deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

from generate_virtual_library import mixed_dimer, trimer_quat_macromonomer
from v3_rules import (
    RULES_VERSION,
    V3_REGIMES,
    V3State,
    V3Step,
    V3TraceProposal,
    _is_strict_int,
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
from verichem_mirror import CarbonTree, linear_chain

Feedstock = Tuple[int, ...]

_ALLOWED_YES_KEYS = frozenset({
    "type", "rules_version", "regime", "feedstock", "init_mode",
    "L0", "steps", "bijection", "claimed_monomers",
})
_ALLOWED_STEP_KEYS = frozenset({"kind", "args"})
_ALLOWED_SHORT_NEG_BASE_KEYS = frozenset({
    "type", "rules_version", "regime", "feedstock", "claimed_monomers", "reason",
})
_ALLOWED_SHORT_NEG_T1_KEYS = _ALLOWED_SHORT_NEG_BASE_KEYS | frozenset({
    "decoded_count", "checked_perms",
})
_ALLOWED_REV_CLOSED_KEYS = frozenset({
    "type", "rules_version", "regime", "feedstock", "claimed_monomers",
    "root_key", "reason", "visited_fail_states", "states",
})
_ALLOWED_FWD_CLOSED_KEYS = frozenset({
    "type", "rules_version", "regime", "feedstock", "claimed_monomers",
    "visited_states", "states",
})
_ALLOWED_REV_STATE_KEYS = frozenset({
    "key", "n", "edges", "rem_f", "short_neg",
})
_ALLOWED_FWD_STATE_KEYS = frozenset({
    "parents", "metal_site", "rem_f", "used_monomers", "closed",
})


def _no_duplicate_keys(pairs: List[Tuple[str, object]]) -> dict:
    obj: dict = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate_json_key:{k}")
        obj[k] = v
    return obj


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


def _canon_key_str(adj: Sequence[Sequence[int]], rem_f: Feedstock) -> str:
    return f"{_canonical_adj(adj)}|{','.join(str(x) for x in rem_f)}"


def _canon_state_key(
    t: CarbonTree, site: int, rem_f: Feedstock, used: int, closed: bool
) -> Tuple[str, Feedstock, int, bool]:
    adj = _adj_from_edges(t.num_carbons, t.edges)
    return _rooted_ahu(adj, site), rem_f, used, closed


def _deduct_multi(rem: Feedstock, vals: Sequence[int]) -> Optional[Feedstock]:
    c = Counter(rem)
    for v in vals:
        if c[v] <= 0:
            return None
        c[v] -= 1
        if c[v] == 0:
            del c[v]
    out: List[int] = []
    for k in sorted(c):
        out.extend([k] * c[k])
    return tuple(out)


def _distinct_perms_sorted(feedstocks: Feedstock) -> List[Tuple[int, ...]]:
    counts = Counter(feedstocks)
    keys = sorted(counts)
    total = len(feedstocks)
    out: List[Tuple[int, ...]] = []
    cur: List[int] = []

    def _bt() -> None:
        if len(cur) == total:
            out.append(tuple(cur))
            return
        for k in keys:
            c = counts[k]
            if c > 0:
                counts[k] = c - 1
                cur.append(k)
                _bt()
                cur.pop()
                counts[k] = c

    _bt()
    return out


def _component_without(adj: Sequence[Sequence[int]], start: int, blocked: int) -> List[int]:
    seen = {start}
    q = deque([start])
    out = [start]
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != blocked and v not in seen:
                seen.add(v)
                out.append(v)
                q.append(v)
    return out


def _induced_adj(adj: Sequence[Sequence[int]], verts: Sequence[int]) -> Tuple[List[List[int]], Dict[int, int]]:
    mapping = {old: idx for idx, old in enumerate(verts)}
    sub: List[List[int]] = [[] for _ in verts]
    for old in verts:
        u = mapping[old]
        for nb in adj[old]:
            if nb in mapping:
                sub[u].append(mapping[nb])
    return sub, mapping


def _has_raw_fragment_key(obj: object) -> bool:
    if isinstance(obj, dict):
        if "raw_fragment" in obj:
            return True
        return any(_has_raw_fragment_key(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_has_raw_fragment_key(v) for v in obj)
    return False


def _check_optional_headers(
    cert_obj: dict, f_canon: Feedstock, regime: str
) -> Tuple[bool, Optional[str]]:
    if "rules_version" in cert_obj and cert_obj["rules_version"] != RULES_VERSION:
        return False, "rules_version_mismatch"
    if "regime" in cert_obj and cert_obj["regime"] != regime:
        return False, "regime_mismatch"
    if "feedstock" in cert_obj:
        cf = parse_strict_feedstock(cert_obj["feedstock"])
        if cf is None or cf != f_canon:
            return False, "feedstock_mismatch"
    if "claimed_monomers" in cert_obj:
        cm = cert_obj["claimed_monomers"]
        if not _is_strict_int(cm) or cm != len(f_canon):
            return False, "claimed_monomers_mismatch"
    return True, None


def _check_t2_equal_len_w_indep(n: int, edges: Sequence[Tuple[int, int]], r: int, L: int) -> bool:
    """Independent mirror of Lean `checkT2EqualLenW` (one-way necessary criterion)."""
    if r < 1 or L < 4 or n != r * L:
        return False
    adj = edges_to_adj(n, edges)
    if adj is None or any(len(nb) > 3 for nb in adj):
        return False
    cut_edges: List[Tuple[int, int]] = []
    for u, v in edges:
        if len(_component_without(adj, u, v)) % L == 0:
            cut_edges.append((u, v))
    if len(cut_edges) != r - 1:
        return False
    cut_set = {(min(a, b), max(a, b)) for a, b in cut_edges}
    seen: Set[int] = set()
    for start in range(n):
        if start in seen:
            continue
        comp = [start]
        seen.add(start)
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                e = (min(u, v), max(u, v))
                if e not in cut_set and v not in seen:
                    seen.add(v)
                    comp.append(v)
                    q.append(v)
        if len(comp) != L:
            return False
        cset = set(comp)
        if any(sum(1 for nb in adj[u] if nb in cset) > 2 for u in comp):
            return False
    return True


def _check_short_neg_criterion(
    n: int,
    edges: Sequence[Tuple[int, int]],
    f_canon: Feedstock,
    regime: str,
    ctype: str,
    cert_obj: Optional[dict] = None,
) -> Tuple[bool, Optional[str]]:
    if cert_obj is not None:
        ok_h, err_h = _check_optional_headers(cert_obj, f_canon, regime)
        if not ok_h:
            return False, err_h
        allowed_keys = (
            _ALLOWED_SHORT_NEG_T1_KEYS if ctype == "short_neg_T1" else _ALLOWED_SHORT_NEG_BASE_KEYS
        )
        extra = set(cert_obj.keys()) - allowed_keys
        if extra:
            return False, f"unexpected_short_neg_keys:{sorted(extra)}"
        if "reason" in cert_obj:
            rr = cert_obj["reason"]
            if not isinstance(rr, str) or not rr:
                return False, "malformed_reason_field"

    adj = edges_to_adj(n, edges)
    if adj is None:
        return False, "invalid_target_tree"
    r = len(f_canon)
    degs = [len(nb) for nb in adj]
    n4 = sum(1 for d in degs if d == 4)
    m44 = sum(1 for u, v in edges if degs[u] == 4 and degs[v] == 4)

    if ctype == "short_neg_B0":
        violated: Set[str] = set()
        if n != sum(f_canon):
            violated.add("carbonConservationViolation")
        if r == 1 and n == f_canon[0] and any(d > 2 for d in degs):
            violated.add("monomerNotLinear")
        if regime in ("M", "W", "W_adj") and n4 > 0:
            violated.add("mwNoQuaternary")
        if regime == "Q" and (n4 > max(0, r - 2) or m44 > max(0, r - 3)):
            violated.add("v2QuatBoundViolation")
        if not violated:
            return False, "b0_criterion_not_violated"
        if cert_obj is not None and "reason" in cert_obj and cert_obj["reason"] not in violated:
            return False, f"b0_reason_mismatch:{cert_obj['reason']}"
        return True, None

    if ctype == "short_neg_T4":
        if regime != "Q":
            return False, "t4_requires_Q_regime"
        t4 = check_t4_quaternary_invariants(n, edges, r)
        if not t4["valid"]:
            if cert_obj is not None and "reason" in cert_obj and cert_obj["reason"] != str(t4["reason"]):
                return False, f"t4_reason_mismatch:{cert_obj['reason']}"
            return True, None
        return False, "t4_criterion_not_violated"

    if ctype == "short_neg_T2":
        if regime == "Q" and n4 != 0:
            return False, "t2_on_Q_requires_n4_zero"
        if regime not in ("W", "Q"):
            return False, "t2_requires_W_or_Q_n4_zero"
        violated_t2: Set[str] = set()
        if any(d > 3 for d in degs):
            violated_t2.add("t2MaxDegGt3")
        if len(set(f_canon)) == 1 and not _check_t2_equal_len_w_indep(n, edges, r, f_canon[0]):
            violated_t2.add("t2EqualLenCutEdgeFail")
        if r == 2 and not enumerate_r2_cut_edge_t2(n, edges, f_canon, "W"):
            violated_t2.add("t2R2CutEdgeFail")
        if not violated_t2:
            if len(set(f_canon)) == 1:
                return False, "t2_equal_len_passed"
            if r == 2:
                return False, "t2_r2_cut_edge_passed"
            return False, "t2_not_applicable"
        if cert_obj is not None and "reason" in cert_obj and cert_obj["reason"] not in violated_t2:
            return False, f"t2_reason_mismatch:{cert_obj['reason']}"
        return True, None

    if ctype == "short_neg_T1":
        if regime != "M":
            return False, "t1_requires_M_regime"
        if cert_obj is not None and "reason" in cert_obj and cert_obj["reason"] not in {
            "t1NoMatchingSequence", "t1PermutationsExhausted"
        }:
            return False, f"t1_reason_mismatch:{cert_obj['reason']}"
        if cert_obj is not None and "decoded_count" in cert_obj:
            dc = cert_obj["decoded_count"]
            if not _is_strict_int(dc) or dc < 0:
                return False, "malformed_decoded_count"
            actual_decoded = len(decode_pure12_sequences(n, edges, alphabet=sorted(set(f_canon))))
            if dc != actual_decoded:
                return False, f"decoded_count_mismatch:{dc}!={actual_decoded}"
        expected_perms = _distinct_perms_sorted(f_canon)
        if cert_obj is not None and "checked_perms" in cert_obj:
            raw_cp = cert_obj["checked_perms"]
            if not isinstance(raw_cp, list):
                return False, "malformed_checked_perms"
            claimed_list: List[Tuple[int, ...]] = []
            for p in raw_cp:
                if not isinstance(p, (list, tuple)) or any(not _is_strict_int(x) for x in p):
                    return False, "malformed_checked_perms"
                claimed_list.append(tuple(p))
            if sorted(claimed_list) != expected_perms:
                return False, "t1_checked_perms_mismatch"
        for seq in expected_perms:
            if len(seq) == 1:
                if seq[0] == n and all(d <= 2 for d in degs):
                    return False, f"t1_perm_matches_target:{seq}"
            else:
                t_seq = simulate_pure12_sequence(seq)
                if t_seq is not None and find_tree_isomorphism(n, t_seq.edges, edges) is not None:
                    return False, f"t1_perm_matches_target:{seq}"
        return True, None

    return False, f"unknown_short_neg_type:{ctype}"


def _independent_reverse_peels(
    adj: Sequence[Sequence[int]],
    edges: Sequence[Tuple[int, int]],
    rem_f: Feedstock,
    regime: str,
) -> Tuple[List[Tuple[List[List[int]], Feedstock]], Optional[str]]:
    """Independent reverse-peel enumerator matching actual forward templates by rooted AHU.

    Does NOT call any function from `v3_search.py`. Matches Lean `VeriChemV3Reverse.RevPeelStep`
    plus sound `T4` step-count / `T2` cut-edge necessary filters.
    """
    n = len(adj)
    r = len(rem_f)
    eff_regime = regime
    allow_insert = True
    allow_dimer = regime == "Q"
    allow_trimer = regime == "Q" and r >= 4

    if regime == "Q":
        t4 = check_t4_quaternary_invariants(n, edges, r)
        if not t4["valid"]:
            return [], str(t4["reason"])
        allow_insert = int(t4["i_insert"]) > 0
        allow_dimer = int(t4["d_dimer"]) > 0
        allow_trimer = int(t4["t_trimer"]) > 0
        if int(t4["q_n4"]) == 0:
            eff_regime = "W"

    allowed_cut_edges: Optional[Set[Tuple[int, int]]] = None
    if eff_regime == "W":
        if any(len(nb) > 3 for nb in adj):
            return [], "t2MaxDegGt3"
        if len(set(rem_f)) == 1:
            L = rem_f[0]
            if not _check_t2_equal_len_w_indep(n, edges, r, L):
                return [], "t2EqualLenCutEdgeFail"
            allowed_cut_edges = {
                (min(u, v), max(u, v))
                for u, v in edges
                if len(_component_without(adj, u, v)) % L == 0
            }
        elif r == 2:
            if not enumerate_r2_cut_edge_t2(n, edges, rem_f, "W"):
                return [], "t2R2CutEdgeFail"

    # Precompute rooted AHU codes of actual forward templates keyed by (op_class, size)
    lens_sorted = sorted(set(rem_f))
    c_rem = Counter(rem_f)
    tmpl_cache: Dict[Tuple[str, Tuple[int, ...]], str] = {}

    def _tmpl_code(kind: str, args: Tuple[int, ...]) -> str:
        key = (kind, args)
        if key not in tmpl_cache:
            if kind == "insert12":
                t = linear_chain(args[0])
                tmpl_cache[key] = _rooted_ahu(_adj_from_edges(t.num_carbons, t.edges), 1)
            elif kind == "insert21":
                t = linear_chain(args[0])
                tmpl_cache[key] = _rooted_ahu(_adj_from_edges(t.num_carbons, t.edges), 0)
            elif kind == "coupleDimer":
                t = mixed_dimer(args[0], args[1])
                tmpl_cache[key] = _rooted_ahu(_adj_from_edges(t.num_carbons, t.edges), 0)
            else:
                t = trimer_quat_macromonomer(args[0], args[1], args[2])
                tmpl_cache[key] = _rooted_ahu(_adj_from_edges(t.num_carbons, t.edges), 0)
        return tmpl_cache[key]

    # Index available template args by total carbon size
    dimer_by_sz: Dict[int, List[Tuple[int, int]]] = {}
    if allow_dimer and r >= 3:
        for L1 in lens_sorted:
            for L2 in lens_sorted:
                if L1 == L2 and c_rem[L1] < 2:
                    continue
                dimer_by_sz.setdefault(L1 + L2, []).append((L1, L2))
    trimer_by_sz: Dict[int, List[Tuple[int, int, int]]] = {}
    if allow_trimer and r >= 4:
        for L1 in lens_sorted:
            for L2 in lens_sorted:
                for L3 in lens_sorted:
                    need = Counter((L1, L2, L3))
                    if all(c_rem[k] >= v for k, v in need.items()):
                        trimer_by_sz.setdefault(L1 + L2 + L3, []).append((L1, L2, L3))

    successors: List[Tuple[List[List[int]], Feedstock]] = []
    seen_succ: Set[Tuple[str, Feedstock]] = set()

    for u in range(n):
        deg_parent_u = len(adj[u]) - 1
        if deg_parent_u < 0 or deg_parent_u > 2:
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
            comp_set = set(comp)
            block_adj, bmap = _induced_adj(adj, comp)
            block_code = _rooted_ahu(block_adj, bmap[v])

            matched_args: List[Tuple[int, ...]] = []
            if allow_insert and comp_sz in c_rem:
                if block_code == _tmpl_code("insert12", (comp_sz,)):
                    if eff_regime != "M":
                        matched_args.append((comp_sz,))
                    else:
                        u_par_nbs = [x for x in adj[u] if x not in comp_set]
                        if (r - 1 == 1) or (len(u_par_nbs) == 1 and len(adj[u_par_nbs[0]]) == 3):
                            matched_args.append((comp_sz,))
                if eff_regime != "M" and block_code == _tmpl_code("insert21", (comp_sz,)):
                    matched_args.append((comp_sz,))
            for L1, L2 in dimer_by_sz.get(comp_sz, ()):
                if block_code == _tmpl_code("coupleDimer", (L1, L2)):
                    matched_args.append((L1, L2))
            for L1, L2, L3 in trimer_by_sz.get(comp_sz, ()):
                if block_code == _tmpl_code("coupleTrimer", (L1, L2, L3)):
                    matched_args.append((L1, L2, L3))

            if not matched_args:
                continue
            parent_verts = [x for x in range(n) if x not in comp_set]
            p_adj, _ = _induced_adj(adj, parent_verts)
            p_code = _canonical_adj(p_adj)
            for args in matched_args:
                rem_next = _deduct_multi(rem_f, args)
                if rem_next is None:
                    continue
                sk = (p_code, rem_next)
                if sk not in seen_succ:
                    seen_succ.add(sk)
                    successors.append((p_adj, rem_next))

    return successors, None


def verify_v3_certificate(
    n: int,
    edges: Sequence[Tuple[int, int]],
    feedstocks: Sequence[int],
    regime: str,
    verdict: str,
    cert_json: str,
) -> Tuple[bool, Optional[str]]:
    """Standalone verifier for ALL definitive V3 answers (`YES` and `NO`).

    Strictly validates JSON types/keys (no bool/float truncation, rejects `raw_fragment` and
    conflicting headers/reserved fields, zero uncaught exceptions).
    """
    if not isinstance(regime, str) or regime not in V3_REGIMES:
        return False, "invalid_regime"
    f_canon = parse_strict_feedstock(feedstocks)
    parsed_edges = parse_strict_edges(n, edges)
    adj = edges_to_adj(n, parsed_edges) if parsed_edges is not None else None
    if adj is None or parsed_edges is None or f_canon is None:
        return False, "invalid_input"
    if not isinstance(cert_json, str):
        return False, "invalid_json_type"
    try:
        cert = json.loads(cert_json, object_pairs_hook=_no_duplicate_keys)
    except Exception as exc:
        return False, f"invalid_json:{exc}"
    if not isinstance(cert, dict):
        return False, "cert_not_object"
    if _has_raw_fragment_key(cert):
        return False, "forbidden_raw_fragment_field"
    ctype = cert.get("type")
    if not isinstance(ctype, str):
        return False, "missing_or_invalid_cert_type"

    if verdict == "YES":
        if ctype != "positive_trace_bijection":
            return False, f"bad_yes_cert_type:{ctype}"
        extra_top = set(cert.keys()) - _ALLOWED_YES_KEYS
        if extra_top:
            return False, f"unexpected_yes_cert_keys:{sorted(extra_top)}"
        if cert.get("rules_version") != RULES_VERSION:
            return False, "rules_version_mismatch"
        if cert.get("regime") != regime:
            return False, "regime_mismatch"
        cert_f = parse_strict_feedstock(cert.get("feedstock"))
        if cert_f is None or cert_f != f_canon:
            return False, "feedstock_mismatch"
        cm = cert.get("claimed_monomers", len(f_canon))
        if not _is_strict_int(cm) or cm != len(f_canon):
            return False, "claimed_monomers_mismatch"
        init_mode = cert.get("init_mode")
        if not isinstance(init_mode, str):
            return False, "invalid_init_mode"
        L0 = cert.get("L0")
        if not _is_strict_int(L0) or L0 < 4:
            return False, "invalid_L0"
        raw_steps = cert.get("steps")
        if not isinstance(raw_steps, list):
            return False, "invalid_steps"
        steps_list: List[V3Step] = []
        for s in raw_steps:
            if not isinstance(s, dict):
                return False, "malformed_step_entry"
            extra_sk = set(s.keys()) - _ALLOWED_STEP_KEYS
            if extra_sk:
                return False, f"unexpected_step_keys:{sorted(extra_sk)}"
            if not isinstance(s.get("kind"), str):
                return False, "malformed_step_entry"
            raw_args = s.get("args", [])
            if not isinstance(raw_args, list) or any(not _is_strict_int(a) for a in raw_args):
                return False, "malformed_step_args"
            steps_list.append(V3Step(s["kind"], tuple(raw_args)))
        raw_bij = cert.get("bijection")
        if not isinstance(raw_bij, list) or len(raw_bij) != n:
            return False, "invalid_bijection"
        if any(not _is_strict_int(x) or not (0 <= x < n) for x in raw_bij):
            return False, "invalid_bijection_entry"
        prop = V3TraceProposal(
            rules_version=cert["rules_version"],
            target_n=n,
            target_edges=tuple(parsed_edges),
            feedstocks=f_canon,
            claimed_monomers=cm,
            regime=regime,
            init_mode=init_mode,
            L0=L0,
            steps=tuple(steps_list),
            bijection=tuple(raw_bij),
        )
        ok, reason, _ = verify_trace_v3(prop)
        return (True, None) if ok else (False, reason or "verify_trace_v3_failed")

    if verdict == "NO":
        if ctype in ("short_neg_B0", "short_neg_T4", "short_neg_T2", "short_neg_T1"):
            return _check_short_neg_criterion(n, parsed_edges, f_canon, regime, ctype, cert)

        if ctype == "reverse_closed_set_neg":
            extra_rc = set(cert.keys()) - _ALLOWED_REV_CLOSED_KEYS
            if extra_rc:
                return False, f"unexpected_rev_closed_keys:{sorted(extra_rc)}"
            if cert.get("rules_version") != RULES_VERSION or cert.get("regime") != regime:
                return False, "header_mismatch"
            ok_h, err_h = _check_optional_headers(cert, f_canon, regime)
            if not ok_h:
                return False, err_h
            states = cert.get("states")
            root_key = cert.get("root_key")
            if not isinstance(states, list) or not states or not isinstance(root_key, str):
                return False, "malformed_closed_set"
            if "visited_fail_states" in cert:
                vfs = cert["visited_fail_states"]
                if not _is_strict_int(vfs) or vfs != len(states):
                    return False, "visited_fail_states_mismatch"
            if "reason" in cert:
                rc_r = cert["reason"]
                if not isinstance(rc_r, str) or not rc_r:
                    return False, "malformed_reason_field"
                if rc_r != "exhausted":
                    return False, f"rev_closed_reason_mismatch:{rc_r}"
            by_key: Dict[str, dict] = {}
            for st in states:
                if not isinstance(st, dict) or not isinstance(st.get("key"), str):
                    return False, "malformed_state_entry"
                extra_st = set(st.keys()) - _ALLOWED_REV_STATE_KEYS
                if extra_st:
                    return False, f"unexpected_rev_state_keys:{sorted(extra_st)}"
                k = st["key"]
                if k in by_key:
                    return False, f"duplicate_state_key:{k}"
                by_key[k] = st
            if root_key not in by_key:
                return False, "missing_root_state"
            st0 = by_key[root_key]
            r_n = st0.get("n")
            r_edges = parse_strict_edges(r_n, st0.get("edges"))
            r_rem = parse_strict_feedstock(st0.get("rem_f"))
            if r_n != n or r_edges is None or find_tree_isomorphism(n, r_edges, parsed_edges) is None:
                return False, "root_graph_mismatch"
            if r_rem is None or r_rem != f_canon:
                return False, "root_feedstock_mismatch"

            for k, st in by_key.items():
                sn = st.get("n")
                ses = parse_strict_edges(sn, st.get("edges"))
                s_adj = edges_to_adj(sn, ses) if ses is not None else None
                s_rem = parse_strict_feedstock(st.get("rem_f"))
                if s_adj is None or ses is None or s_rem is None or sn != sum(s_rem):
                    return False, f"invalid_state_graph:{k}"
                if _canon_key_str(s_adj, s_rem) != k:
                    return False, f"state_key_tampered:{k}"
                if len(s_rem) == 1:
                    if sn == s_rem[0] and all(len(nb) <= 2 for nb in s_adj):
                        return False, f"base_case_reachable_in_neg_cert:{k}"
                    continue
                sneg = st.get("short_neg")
                if sneg is not None:
                    if not isinstance(sneg, str):
                        return False, f"invalid_state_short_neg:{k}:non_string"
                    ok_sn, err_sn = _check_short_neg_criterion(sn, ses, s_rem, regime, sneg)
                    if not ok_sn:
                        return False, f"invalid_state_short_neg:{k}:{err_sn}"
                    continue
                succs, imm_no = _independent_reverse_peels(s_adj, ses, s_rem, regime)
                if imm_no is not None:
                    if imm_no.startswith("t4"):
                        ok_t4, _ = _check_short_neg_criterion(sn, ses, s_rem, regime, "short_neg_T4")
                        if not ok_t4:
                            return False, f"bogus_t4_leaf:{k}"
                    elif imm_no.startswith("t2"):
                        ok_t2, _ = _check_short_neg_criterion(sn, ses, s_rem, regime, "short_neg_T2")
                        if not ok_t2:
                            return False, f"bogus_t2_leaf:{k}"
                    else:
                        return False, f"unverified_imm_no:{k}:{imm_no}"
                    continue
                for p_adj, rem_next in succs:
                    if len(rem_next) == 1:
                        if len(p_adj) == rem_next[0] and all(len(nb) <= 2 for nb in p_adj):
                            return False, f"reachable_base_successor:{k}"
                        continue
                    sk = _canon_key_str(p_adj, rem_next)
                    if sk not in by_key:
                        return False, f"missing_successor_in_closed_set:{k}->{sk}"
            return True, None

        if ctype == "forward_closed_set_neg":
            extra_fc = set(cert.keys()) - _ALLOWED_FWD_CLOSED_KEYS
            if extra_fc:
                return False, f"unexpected_fwd_closed_keys:{sorted(extra_fc)}"
            if cert.get("rules_version") != RULES_VERSION or cert.get("regime") != regime:
                return False, "header_mismatch"
            ok_h, err_h = _check_optional_headers(cert, f_canon, regime)
            if not ok_h:
                return False, err_h
            raw_states = cert.get("states")
            if not isinstance(raw_states, list) or not raw_states:
                return False, "malformed_forward_closed_set"
            if "visited_states" in cert:
                vs_cnt = cert["visited_states"]
                if not _is_strict_int(vs_cnt) or vs_cnt != len(raw_states):
                    return False, "visited_states_mismatch"
            f_counts = Counter(f_canon)
            target_code = _canonical_adj(adj)
            state_objs: Dict[Tuple[str, Feedstock, int, bool], Tuple[V3State, str]] = {}
            for st in raw_states:
                if not isinstance(st, dict):
                    return False, "malformed_fwd_state:not_object"
                extra_fs = set(st.keys()) - _ALLOWED_FWD_STATE_KEYS
                if extra_fs:
                    return False, f"unexpected_fwd_state_keys:{sorted(extra_fs)}"
                raw_parents = st.get("parents")
                raw_rem = st.get("rem_f")
                s_site = st.get("metal_site")
                s_used = st.get("used_monomers")
                s_cl = st.get("closed")
                if not isinstance(raw_parents, list) or any(not _is_strict_int(p) for p in raw_parents):
                    return False, "malformed_fwd_state:parents"
                if not isinstance(raw_rem, list) or any(not _is_strict_int(x) or x < 4 for x in raw_rem):
                    return False, "malformed_fwd_state:rem_f"
                if not _is_strict_int(s_site) or not _is_strict_int(s_used) or not isinstance(s_cl, bool):
                    return False, "malformed_fwd_state:scalars"
                try:
                    ct = CarbonTree(tuple(raw_parents))
                    if not ct.well_formed():
                        return False, "invalid_fwd_state_tree"
                    sn = ct.num_carbons
                    s_adj = edges_to_adj(sn, ct.edges)
                    if s_adj is None:
                        return False, "invalid_fwd_state_tree"
                    if any(len(nb) > 4 for nb in s_adj):
                        return False, "invalid_fwd_state_valence"
                    if not (0 <= s_site < sn):
                        return False, "invalid_fwd_state_site"
                    if s_used < 1:
                        return False, "invalid_fwd_state_used_monomers"
                    s_rem = tuple(sorted(raw_rem))
                    if s_used + len(s_rem) != len(f_canon):
                        return False, "invalid_fwd_state_monomer_count"
                    if sn + sum(s_rem) != sum(f_canon):
                        return False, "invalid_fwd_state_carbon_conservation"
                    rem_counts = Counter(s_rem)
                    if any(rem_counts[mk] > f_counts[mk] for mk in rem_counts):
                        return False, "invalid_fwd_state_feedstock_subset"
                    if s_cl and len(s_rem) > 0:
                        return False, "illegal_closed_state_with_remaining_feedstock"
                    if regime in ("M", "W", "W_adj") and any(len(nb) >= 4 for nb in s_adj):
                        return False, "invalid_fwd_state_regime_quat"
                    vs = V3State(ct, s_site, s_rem, s_used, regime, s_cl)
                    key = _canon_state_key(ct, s_site, s_rem, s_used, s_cl)
                    state_objs[key] = (vs, _canonical_adj(s_adj))
                except Exception as exc:
                    return False, f"malformed_fwd_state:{exc}"
            for L0 in sorted(set(f_canon)):
                for mode in ("init12", "init21"):
                    s0 = init_v3(regime, mode, L0, f_canon)
                    if s0 is None:
                        continue
                    k0 = _canon_state_key(s0.tree, s0.metal_site, s0.remaining_f, s0.used_monomers, s0.closed)
                    if k0 not in state_objs:
                        return False, f"missing_fwd_init:{L0}:{mode}"
            for key, (vs, c_code) in state_objs.items():
                if vs.closed:
                    if not vs.remaining_f and c_code == target_code:
                        return False, "target_hit_in_forward_closed_set"
                    continue
                ops: List[V3Step] = []
                if not vs.remaining_f:
                    ops.append(V3Step("hydrogenate"))
                else:
                    lens = sorted(set(vs.remaining_f))
                    for L in lens:
                        ops.append(V3Step("insert12", (L,)))
                        if regime != "M":
                            ops.append(V3Step("insert21", (L,)))
                    if regime != "M":
                        for u in range(vs.tree.num_carbons):
                            ops.append(V3Step("chainWalk", (u,)))
                    if regime == "Q":
                        c_rem = Counter(vs.remaining_f)
                        for L1 in lens:
                            for L2 in lens:
                                if L1 == L2 and c_rem[L1] < 2:
                                    continue
                                ops.append(V3Step("coupleDimer", (L1, L2)))
                        if len(vs.remaining_f) >= 3:
                            for L1 in lens:
                                for L2 in lens:
                                    for L3 in lens:
                                        need = Counter((L1, L2, L3))
                                        if all(c_rem[kk] >= vv for kk, vv in need.items()):
                                            ops.append(V3Step("coupleTrimer", (L1, L2, L3)))
                for op in ops:
                    s2, err = step_v3_checked(vs, op)
                    if s2 is None or err is not None:
                        continue
                    k2 = _canon_state_key(s2.tree, s2.metal_site, s2.remaining_f, s2.used_monomers, s2.closed)
                    if k2 not in state_objs:
                        return False, f"missing_fwd_successor:{op.kind}"
            return True, None

        return False, f"unknown_no_cert_type:{ctype}"

    return False, f"non_verifiable_verdict:{verdict}"
