"""V3 Stage 3 Step 1: D1 48-set exact reachability verification & W_adj sensitivity check.

Enumerates all 16 multisets from {8, 10, 12} with r in {2, 3} across M, W, Q (48 sets):
  1. Compares independent forward BFS (`enumerate_forward_d1`) vs independent block-splicing
     (`enumerate_splicing_d1`), asserting ZERO bidirectional symmetric difference on all 48 sets.
  2. Tests `B1` and `B2` solvers on sample positives and same-carbon perturbed negatives
     (>= 1 negative per set, >= 48 total), asserting 100% agreement & 0 wrong answers.
  3. Compares `W_adj` vs `W` across all 16 multisets, asserting `Reach(W_adj) <= Reach(W)`
     and recording concrete strict-separation witnesses (`W \\ W_adj` at r = 3).

Outputs:
  - results/v3/d1_48set_audit.json
  - results/v3/d1_wadj_sensitivity.json
"""

from __future__ import annotations

import itertools
import json
import pathlib
import sys
import time
from typing import Dict, List, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import canonical_tree_code, edges_to_adj  # noqa: E402
from v3_search import enumerate_forward_d1, enumerate_splicing_d1, solve_v3_query  # noqa: E402
from verichem_mirror import CarbonTree, linear_chain  # noqa: E402

ALPHABET = (8, 10, 12)
RESULTS_V3 = ROOT / "results" / "v3"


def _make_perturbed_negative(n: int, forbidden: Set[str]) -> Tuple[CarbonTree, str]:
    """Deterministically build a valid saturated carbon tree of size `n` NOT in `forbidden`."""
    # Try linear chain first (usually unreachable under M and sometimes W)
    cand = linear_chain(n)
    code = canonical_tree_code(cand.num_carbons, cand.edges)
    if code not in forbidden:
        return cand, code

    # Try star/branch trees with 1, 2, ... methyls near center (guaranteed valid alkane trees)
    for k_meth in range(1, max(2, n // 2)):
        spine = n - k_meth
        if spine < 4:
            break
        t = linear_chain(spine)
        for j in range(k_meth):
            site = 1 + (j % max(1, spine - 2))
            if t.deg(site) < 4:
                t = t.attach(site)
        if t.num_carbons == n and edges_to_adj(n, t.edges) is not None:
            code = canonical_tree_code(n, t.edges)
            if code not in forbidden:
                return t, code

    # Fallback: add a quaternary cluster on a shorter spine
    for spine in range(n - 2, 4, -1):
        rem = n - spine
        t = linear_chain(spine)
        placed = 0
        for site in range(1, spine - 1):
            while placed < rem and t.deg(site) < 4:
                t = t.attach(site)
                placed += 1
        if placed == rem and edges_to_adj(n, t.edges) is not None:
            code = canonical_tree_code(n, t.edges)
            if code not in forbidden:
                return t, code
    raise RuntimeError(f"Could not build negative tree for n={n}")


def main() -> None:
    t0 = time.perf_counter()
    RESULTS_V3.mkdir(parents=True, exist_ok=True)

    multisets: List[Tuple[int, ...]] = []
    for r in (2, 3):
        for ms in itertools.combinations_with_replacement(ALPHABET, r):
            multisets.append(ms)
    assert len(multisets) == 16, f"Expected 16 multisets, got {len(multisets)}"

    set_records: List[Dict[str, object]] = []
    total_sym_diff = 0
    solver_pos_checked = 0
    solver_neg_checked = 0
    solver_wrong = 0

    wadj_records: List[Dict[str, object]] = []
    strict_separations: List[Dict[str, object]] = []

    for ms in multisets:
        n_total = sum(ms)
        w_fwd_map: Dict[str, CarbonTree] = {}
        for reg in ("M", "W", "Q"):
            ts = time.perf_counter()
            fwd_map = enumerate_forward_d1(ms, reg)
            fwd_set = set(fwd_map.keys())
            spl_set = enumerate_splicing_d1(ms, reg)
            diff_fwd_only = sorted(fwd_set - spl_set)
            diff_spl_only = sorted(spl_set - fwd_set)
            sym_diff = len(diff_fwd_only) + len(diff_spl_only)
            total_sym_diff += sym_diff
            if sym_diff != 0:
                print(
                    f"MISMATCH D1 ms={ms} reg={reg}: fwd={len(fwd_set)} spl={len(spl_set)} "
                    f"fwd_only={len(diff_fwd_only)} spl_only={len(diff_spl_only)}",
                    flush=True,
                )
            if reg == "W":
                w_fwd_map = fwd_map

            # Test B1 and B2 on up to 2 positives + 1 perturbed negative
            pos_trees = [fwd_map[k] for k in sorted(fwd_set)[:2]]
            for pt in pos_trees:
                for cfg, flags in (("B1", (False, False, False)), ("B2", (True, True, True))):
                    res = solve_v3_query(
                        pt.num_carbons, pt.edges, ms, reg,
                        mode=cfg, use_t1=flags[0], use_t2=flags[1], use_t4=flags[2],
                        max_expansions=100_000, timeout_s=5.0,
                    )
                    if res.verdict != "YES":
                        solver_wrong += 1
                        print(f"SOLVER WRONG POS {cfg} ms={ms} reg={reg}: {res.verdict} {res.cert_type}", flush=True)
                solver_pos_checked += 1

            neg_tree, _neg_code = _make_perturbed_negative(n_total, fwd_set)
            for cfg, flags in (("B1", (False, False, False)), ("B2", (True, True, True))):
                res = solve_v3_query(
                    neg_tree.num_carbons, neg_tree.edges, ms, reg,
                    mode=cfg, use_t1=flags[0], use_t2=flags[1], use_t4=flags[2],
                    max_expansions=100_000, timeout_s=5.0,
                )
                if res.verdict != "NO":
                    solver_wrong += 1
                    print(f"SOLVER WRONG NEG {cfg} ms={ms} reg={reg}: {res.verdict} {res.cert_type}", flush=True)
            solver_neg_checked += 1

            set_records.append({
                "feedstock": list(ms),
                "r": len(ms),
                "nC": n_total,
                "regime": reg,
                "forward_count": len(fwd_set),
                "splicing_count": len(spl_set),
                "sym_diff": sym_diff,
                "elapsed_s": round(time.perf_counter() - ts, 4),
            })
            print(
                f"  [D1] F={list(ms)} reg={reg}: fwd={len(fwd_set)} spl={len(spl_set)} sym_diff={sym_diff}",
                flush=True,
            )

        # W_adj sensitivity check against W
        wadj_map = enumerate_forward_d1(ms, "W_adj")
        w_set = set(w_fwd_map.keys())
        wadj_set = set(wadj_map.keys())
        is_subset = wadj_set.issubset(w_set)
        assert is_subset, f"W_adj NOT subset of W for {ms}"
        diff_w_minus_wadj = sorted(w_set - wadj_set)
        wadj_records.append({
            "feedstock": list(ms),
            "r": len(ms),
            "nC": n_total,
            "w_count": len(w_set),
            "wadj_count": len(wadj_set),
            "wadj_subset_of_w": is_subset,
            "w_minus_wadj_count": len(diff_w_minus_wadj),
        })
        if diff_w_minus_wadj and len(strict_separations) < 5:
            wt = w_fwd_map[diff_w_minus_wadj[0]]
            strict_separations.append({
                "feedstock": list(ms),
                "r": len(ms),
                "nC": n_total,
                "canonical_code": diff_w_minus_wadj[0],
                "edges": [list(e) for e in wt.edges],
            })
        print(
            f"  [W_adj] F={list(ms)}: W={len(w_set)} W_adj={len(wadj_set)} W\\W_adj={len(diff_w_minus_wadj)}",
            flush=True,
        )

    assert total_sym_diff == 0, f"D1 FAILED: total_sym_diff={total_sym_diff}"
    assert solver_wrong == 0, f"D1 SOLVER FAILED: solver_wrong={solver_wrong}"

    d1_audit = {
        "rules_version": "v3.0-frozen",
        "num_multisets": len(multisets),
        "num_sets": len(set_records),
        "total_sym_diff": total_sym_diff,
        "all_48_exact_match": total_sym_diff == 0,
        "solver_positives_checked": solver_pos_checked,
        "solver_negatives_checked": solver_neg_checked,
        "solver_wrong_answers": solver_wrong,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
        "sets": set_records,
    }
    wadj_audit = {
        "rules_version": "v3.0-frozen",
        "num_multisets": len(wadj_records),
        "all_wadj_subset_of_w": all(r["wadj_subset_of_w"] for r in wadj_records),
        "num_strict_separation_multisets": sum(1 for r in wadj_records if r["w_minus_wadj_count"] > 0),
        "strict_separation_witnesses": strict_separations,
        "multisets": wadj_records,
    }

    (RESULTS_V3 / "d1_48set_audit.json").write_text(json.dumps(d1_audit, indent=2) + "\n", encoding="utf-8")
    (RESULTS_V3 / "d1_wadj_sensitivity.json").write_text(json.dumps(wadj_audit, indent=2) + "\n", encoding="utf-8")
    print(f"DONE D1: 48 sets sym_diff=0, {solver_pos_checked} pos + {solver_neg_checked} neg solver checks PASS, time={d1_audit['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
