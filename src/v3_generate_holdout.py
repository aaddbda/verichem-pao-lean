#!/usr/bin/env python3
"""Generate a genuinely isolated 60-query blind holdout benchmark (`D2_holdout`).

Completely separate from `src/v3_eval_holdout.py`, `src/v3_stage3_d2.py`, and all `B2`
pruning heuristics:
  - Seed: 20261228 (distinct from D2's 20261227)
  - Zero canonical tree overlap with D0, D1, D2 (120 frozen), and D3
  - 10 YES + 10 NO per regime (M, W, Q) = 60 queries from {8, 10, 12, 14}, r in {4, 5}
  - NO T4-targeted negative bias: negatives are generated strictly via random single-edge
    regrafting / branch-shift perturbations passing B0 and verified unreachable ONLY via
    unpruned/forward exact checks (never calling B2 or preflight!).
  - Outputs:
      * data/v3/d2_holdout_60.jsonl
      * data/v3/d2_holdout_manifest.json (SHA-256 sealed)
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import random
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    RULES_VERSION,
    V3TraceProposal,
    canonical_feedstock,
    canonical_tree_code,
    decode_pure12_sequences,
    edges_to_adj,
    find_tree_isomorphism,
    simulate_pure12_sequence,
    verify_trace_v3,
)
from v3_search import _adj_from_edges, _component_without, solve_v3_query  # noqa: E402
from v3_stage3_d2 import (  # noqa: E402
    _run_random_q_tree,
    _run_random_w_tree,
    collect_forbidden_codes,
)
from verichem_mirror import CarbonTree, linear_chain  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
SEED = 20261228
ALPHABET = (8, 10, 12, 14)


def _feedstocks_r4_r5() -> List[Tuple[int, ...]]:
    out: Set[Tuple[int, ...]] = set()
    for r in (4, 5):
        def _gen(idx: int, start: int, cur: List[int]) -> None:
            if idx == r:
                out.add(tuple(cur))
                return
            for i in range(start, len(ALPHABET)):
                cur.append(ALPHABET[i])
                _gen(idx + 1, i, cur)
                cur.pop()
        _gen(0, 0, [])
    return sorted(out)


def _random_regraft_tree(t: CarbonTree, rng: random.Random) -> Optional[CarbonTree]:
    """Random single-edge regraft (cut one random edge, reattach one endpoint to a random vertex
    in the opposite component while keeping max degree <= 4)."""
    n = t.num_carbons
    adj = _adj_from_edges(n, t.edges)
    if not t.edges:
        return None
    u, v = rng.choice(t.edges)
    comp_u = _component_without(adj, u, v)
    comp_v = _component_without(adj, v, u)
    cands_u = [x for x in comp_u if x != u and len(adj[x]) < 4]
    cands_v = [x for x in comp_v if x != v and len(adj[x]) < 4]
    if not cands_u or not cands_v:
        return None
    new_u = rng.choice(cands_u)
    new_v = rng.choice(cands_v)
    new_edges = [e for e in t.edges if e != (u, v)] + [(new_u, new_v)]
    new_adj = edges_to_adj(n, new_edges)
    if new_adj is None:
        return None
    # Rebuild rooted CarbonTree from vertex 0 via BFS
    parent = [-1] * n
    order = [0]
    from collections import deque
    q = deque([0])
    while q:
        cur = q.popleft()
        for nb in new_adj[cur]:
            if nb != parent[cur] and nb != 0:
                if parent[nb] == -1:
                    parent[nb] = cur
                    order.append(nb)
                    q.append(nb)
    if len(order) != n:
        return None
    # Re-index BFS order to satisfy CarbonTree wellFormed (parent < child)
    idx_map = {old: new for new, old in enumerate(order)}
    ps = tuple(idx_map[parent[old]] for old in order[1:])
    ct = CarbonTree(ps)
    return ct if ct.well_formed() else None


def _passes_b0(n: int, edges: Sequence[Tuple[int, int]], F: Tuple[int, ...], regime: str) -> bool:
    if n != sum(F):
        return False
    degs = [0] * n
    for u, v in edges:
        degs[u] += 1
        degs[v] += 1
    n4 = sum(1 for d in degs if d == 4)
    m44 = sum(1 for u, v in edges if degs[u] == 4 and degs[v] == 4)
    if regime in ("M", "W", "W_adj"):
        return n4 == 0
    return n4 <= max(0, len(F) - 2) and m44 <= max(0, len(F) - 3)


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # Forbid D0, D1, D3 AND all 120 frozen D2 trees
    forbidden, forb_counts = collect_forbidden_codes()
    d2_path = DATA_V3 / "d2_blind_120.jsonl"
    d2_codes = set()
    for line in d2_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            d2_codes.add(json.loads(line)["canonical_code"])
    forbidden |= d2_codes
    forb_counts["D2_frozen_120"] = len(d2_codes)

    all_fs = _feedstocks_r4_r5()
    r4_fs = [f for f in all_fs if len(f) == 4]
    r5_fs = [f for f in all_fs if len(f) == 5]

    used_codes: Set[str] = set()
    records: List[Dict[str, object]] = []
    q_idx = 1

    def _try_add(regime: str, truth: str, F: Tuple[int, ...], t: CarbonTree, origin: str, b0_pass: bool) -> bool:
        nonlocal q_idx
        code = canonical_tree_code(t.num_carbons, t.edges)
        if code in forbidden or code in used_codes:
            return False
        used_codes.add(code)
        records.append({
            "query_id": f"H{q_idx:03d}",
            "group_id": f"HOLD_{regime}_{truth}_{q_idx:03d}",
            "regime": regime,
            "truth": truth,
            "feedstock": list(F),
            "r": len(F),
            "nC": t.num_carbons,
            "edges": [list(e) for e in t.edges],
            "canonical_code": code,
            "origin": origin,
            "b0_passes_screen": b0_pass,
        })
        q_idx += 1
        return True

    # ---- M: 10 YES + 10 NO (random single-edge regrafts, NO T4/B2 calls) ----
    m_pos_trees: List[Tuple[Tuple[int, ...], CarbonTree]] = []
    m_pos = 0
    for _ in range(4000):
        if m_pos >= 10:
            break
        F = rng.choice(all_fs)
        seq = list(F)
        rng.shuffle(seq)
        t = simulate_pure12_sequence(tuple(seq))
        if _try_add("M", "YES", F, t, "random_pure12_perm", True):
            m_pos_trees.append((F, t))
            m_pos += 1
    assert m_pos == 10, f"m_pos={m_pos}"

    m_neg = 0
    for _ in range(4000):
        if m_neg >= 10:
            break
        F, base_t = rng.choice(m_pos_trees)
        t = _random_regraft_tree(base_t, rng)
        if t is None or not _passes_b0(t.num_carbons, t.edges, F, "M"):
            continue
        seqs = decode_pure12_sequences(t.num_carbons, t.edges, alphabet=sorted(set(F)))
        if any(canonical_feedstock(sq) == F for sq in seqs):
            continue
        if _try_add("M", "NO", F, t, "random_regraft_t1_unreach", True):
            m_neg += 1
    assert m_neg == 10, f"m_neg={m_neg}"

    # ---- W: 10 YES + 10 NO (random regrafts verified by UNPRUNED B1, never B2) ----
    w_pos_trees: List[Tuple[Tuple[int, ...], CarbonTree]] = []
    w_pos = 0
    for _ in range(4000):
        if w_pos >= 10:
            break
        F = rng.choice(all_fs)
        got = _run_random_w_tree(F, rng, require_non_m=True)
        if got is None:
            continue
        t, mode, L0, steps = got
        bij = find_tree_isomorphism(t.num_carbons, t.edges, t.edges)
        assert bij is not None
        ok, _, _ = verify_trace_v3(V3TraceProposal(RULES_VERSION, t.num_carbons, tuple(t.edges), F, len(F), "W", mode, L0, tuple(steps), bij))
        assert ok
        if _try_add("W", "YES", F, t, "random_w_trace", True):
            w_pos_trees.append((F, t))
            w_pos += 1
    assert w_pos == 10, f"w_pos={w_pos}"

    w_neg = 0
    for _ in range(8000):
        if w_neg >= 10:
            break
        F = rng.choice(r4_fs)
        got = _run_random_w_tree(F, rng, require_non_m=False)
        if got is None:
            continue
        base_t = got[0]
        t = _random_regraft_tree(base_t, rng)
        if t is None or not _passes_b0(t.num_carbons, t.edges, F, "W"):
            continue
        # Double-check via UNPRUNED B1 only (zero B2 involvement)
        ores = solve_v3_query(
            t.num_carbons, t.edges, F, "W",
            mode="B1", use_t1=False, use_t2=False, use_t4=False,
            max_expansions=200_000, timeout_s=5.0,
        )
        if ores.verdict != "NO":
            continue
        if _try_add("W", "NO", F, t, "random_regraft_b1_verified_no", True):
            w_neg += 1
    assert w_neg == 10, f"w_neg={w_neg}"

    # ---- Q: 10 YES + 10 NO (unbiased random regrafts verified by UNPRUNED B1, never T4-targeted) ----
    q_plan = ["dimer_once"] * 4 + ["dimer_twice"] * 3 + ["trimer_once"] * 3
    q_pos_trees: List[Tuple[Tuple[int, ...], CarbonTree]] = []
    for tkind in q_plan:
        added = False
        for _ in range(3000):
            F = rng.choice(r5_fs if tkind == "dimer_twice" else all_fs)
            got = _run_random_q_tree(F, rng, tkind)
            if got is None:
                continue
            t, mode, L0, steps = got
            bij = find_tree_isomorphism(t.num_carbons, t.edges, t.edges)
            assert bij is not None
            ok, _, _ = verify_trace_v3(V3TraceProposal(RULES_VERSION, t.num_carbons, tuple(t.edges), F, len(F), "Q", mode, L0, tuple(steps), bij))
            assert ok
            if _try_add("Q", "YES", F, t, f"random_q_{tkind}", True):
                q_pos_trees.append((F, t))
                added = True
                break
        assert added, f"Failed Q holdout pos {tkind}"

    q_neg = 0
    for _ in range(8000):
        if q_neg >= 10:
            break
        F, base_t = rng.choice(q_pos_trees)
        t = _random_regraft_tree(base_t, rng)
        if t is None or not _passes_b0(t.num_carbons, t.edges, F, "Q"):
            continue
        # Double-check via UNPRUNED B1 only (NO T4-targeted negative construction!)
        ores = solve_v3_query(
            t.num_carbons, t.edges, F, "Q",
            mode="B1", use_t1=False, use_t2=False, use_t4=False,
            max_expansions=200_000, timeout_s=5.0,
        )
        if ores.verdict != "NO":
            continue
        if _try_add("Q", "NO", F, t, "random_regraft_b1_verified_no", True):
            q_neg += 1
    assert q_neg == 10, f"q_neg={q_neg}"

    assert len(records) == 60
    overlap = sum(1 for r in records if r["canonical_code"] in forbidden)
    assert overlap == 0

    out_jsonl = DATA_V3 / "d2_holdout_60.jsonl"
    jsonl_text = "\n".join(json.dumps(r, separators=(",", ":")) for r in records) + "\n"
    out_jsonl.write_text(jsonl_text, encoding="utf-8")
    sha256 = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()

    manifest = {
        "seed": SEED,
        "rules_version": RULES_VERSION,
        "role": "isolated_unbiased_holdout_benchmark",
        "file": "data/v3/d2_holdout_60.jsonl",
        "sha256": sha256,
        "total_queries": len(records),
        "unique_canonical_trees": len({r["canonical_code"] for r in records}),
        "overlap_with_d0_d1_d2_d3": overlap,
        "forbidden_counts": forb_counts,
        "counts_by_regime_truth": {
            f"{reg}_{tr}": sum(1 for r in records if r["regime"] == reg and r["truth"] == tr)
            for reg in ("M", "W", "Q")
            for tr in ("YES", "NO")
        },
        "hard_neg_b0_pass_by_regime": {
            reg: sum(1 for r in records if r["regime"] == reg and r["truth"] == "NO" and r["b0_passes_screen"])
            for reg in ("M", "W", "Q")
        },
        "negative_construction": "random_single_edge_regraft_no_t4_targeting",
        "generation_time_s": round(time.perf_counter() - t0, 3),
    }
    (DATA_V3 / "d2_holdout_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_jsonl.name} (60 queries, SHA256={sha256[:16]}..., overlap=0) in {manifest['generation_time_s']}s")


if __name__ == "__main__":
    main()
