"""Read-only deterministic bootstrap & sensitivity audit on frozen `D2` / `D2_holdout` CSVs.

Closes R2 finding N2: reproduces every point estimate and 95% stratified paired bootstrap CI
in SI Tables S6 and S7 directly from frozen `results/v3/d2_blind_per_query.csv` and
`results/v3/d2_holdout_per_query.csv`, plus the 33-multiset cluster bootstrap on `D2_holdout`,
without re-running any solver or modifying any frozen timing CSV.

Deterministic ordering: rows are sorted by `query_id` before building stratum index lists.
RNG streams: `np.random.default_rng(20261227)` for `D2` (2,000 resamples) and
`np.random.default_rng(20261228)` for `D2_holdout` (2,000 resamples).

Output: `results/v3/bootstrap_sensitivity_audit.json`.
"""

from __future__ import annotations

import csv
import json
import pathlib
from typing import Dict, List, Tuple

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"

BOOTSTRAP_RESAMPLES = 2_000
SEED_D2 = 20261227
SEED_HOLDOUT = 20261228


def _strat_boot_pct(
    rows_a: List[dict],
    rows_b: List[dict],
    key: str,
    seed: int,
    n_resamples: int = BOOTSTRAP_RESAMPLES,
) -> Dict[str, float]:
    assert len(rows_a) == len(rows_b) and len(rows_a) > 0
    assert [r["query_id"] for r in rows_a] == [r["query_id"] for r in rows_b]
    rng = np.random.default_rng(seed)
    by_st: Dict[Tuple[str, str], List[int]] = {}
    for i, r in enumerate(rows_a):
        by_st.setdefault((str(r["regime"]), str(r["truth"])), []).append(i)
    a = np.array([float(r[key]) for r in rows_a], dtype=np.float64)
    b = np.array([float(r[key]) for r in rows_b], dtype=np.float64)
    sa, sb = float(np.sum(a)), float(np.sum(b))
    pt = 1.0 - sb / sa if sa > 0 else 0.0
    boots = np.empty(n_resamples, dtype=np.float64)
    for k in range(n_resamples):
        idxs: List[int] = []
        for s_idxs in by_st.values():
            idxs.extend(int(x) for x in rng.choice(s_idxs, size=len(s_idxs), replace=True))
        sa_b, sb_b = float(np.sum(a[idxs])), float(np.sum(b[idxs]))
        boots[k] = 1.0 - sb_b / sa_b if sa_b > 0 else 0.0
    return {
        "n_queries": len(rows_a),
        "sum_B1": round(sa, 6),
        "sum_B2": round(sb, 6),
        "point_pct": round(pt * 100.0, 2),
        "ci95_lo_pct": round(float(np.percentile(boots, 2.5)) * 100.0, 2),
        "ci95_hi_pct": round(float(np.percentile(boots, 97.5)) * 100.0, 2),
    }


def _cluster_boot_pct(
    rows_a: List[dict],
    rows_b: List[dict],
    key: str,
    cluster_map: Dict[str, Tuple[int, ...]],
    seed: int,
    n_resamples: int = BOOTSTRAP_RESAMPLES,
) -> Dict[str, object]:
    rng = np.random.default_rng(seed)
    clusters: Dict[Tuple[int, ...], List[int]] = {}
    for i, r in enumerate(rows_a):
        clusters.setdefault(cluster_map[str(r["query_id"])], []).append(i)
    ckeys = sorted(clusters.keys())
    a = np.array([float(r[key]) for r in rows_a], dtype=np.float64)
    b = np.array([float(r[key]) for r in rows_b], dtype=np.float64)
    sa, sb = float(np.sum(a)), float(np.sum(b))
    pt = 1.0 - sb / sa if sa > 0 else 0.0
    boots = np.empty(n_resamples, dtype=np.float64)
    for k in range(n_resamples):
        pick = rng.integers(0, len(ckeys), size=len(ckeys))
        idxs: List[int] = []
        for pi in pick:
            idxs.extend(clusters[ckeys[int(pi)]])
        sa_b, sb_b = float(np.sum(a[idxs])), float(np.sum(b[idxs]))
        boots[k] = 1.0 - sb_b / sa_b if sa_b > 0 else 0.0
    return {
        "n_clusters": len(ckeys),
        "n_queries": len(rows_a),
        "point_pct": round(pt * 100.0, 2),
        "ci95_lo_pct": round(float(np.percentile(boots, 2.5)) * 100.0, 2),
        "ci95_hi_pct": round(float(np.percentile(boots, 97.5)) * 100.0, 2),
    }


def _load_paired(csv_path: pathlib.Path) -> Tuple[List[dict], List[dict]]:
    with csv_path.open(encoding="utf-8") as fh:
        all_rows = list(csv.DictReader(fh))
    b1 = sorted((r for r in all_rows if r["config"] == "B1"), key=lambda r: r["query_id"])
    b2 = sorted((r for r in all_rows if r["config"] == "B2"), key=lambda r: r["query_id"])
    return b1, b2


def _subset(rows_a: List[dict], rows_b: List[dict], pred) -> Tuple[List[dict], List[dict]]:
    fa = [r for r in rows_a if pred(r)]
    fb = [r for r in rows_b if pred(r)]
    return fa, fb


def main() -> None:
    d2_b1, d2_b2 = _load_paired(RESULTS_V3 / "d2_blind_per_query.csv")
    ho_b1, ho_b2 = _load_paired(RESULTS_V3 / "d2_holdout_per_query.csv")

    assert len(d2_b1) == 120 and len(ho_b1) == 60

    pf_ids = set()
    for reg in ("M", "W", "Q"):
        for tr in ("YES", "NO"):
            pf_ids.update(r["query_id"] for r in [x for x in d2_b1 if x["regime"] == reg and x["truth"] == tr][:2])

    d2_subsets = {
        "all_120": _subset(d2_b1, d2_b2, lambda r: True),
        "wq_80": _subset(d2_b1, d2_b2, lambda r: r["regime"] in ("W", "Q")),
        "m_40": _subset(d2_b1, d2_b2, lambda r: r["regime"] == "M"),
        "w_40": _subset(d2_b1, d2_b2, lambda r: r["regime"] == "W"),
        "q_40": _subset(d2_b1, d2_b2, lambda r: r["regime"] == "Q"),
        "excl_12_t4_neg_108": _subset(d2_b1, d2_b2, lambda r: not r["sub_tag"].startswith("q_neg_t4_")),
        "excl_12_preflight_108": _subset(d2_b1, d2_b2, lambda r: r["query_id"] not in pf_ids),
        "positives_60": _subset(d2_b1, d2_b2, lambda r: r["truth"] == "YES"),
    }
    assert len(d2_subsets["excl_12_t4_neg_108"][0]) == 108
    assert len(d2_subsets["excl_12_preflight_108"][0]) == 108

    d2_out: Dict[str, dict] = {}
    for name, (ra, rb) in d2_subsets.items():
        d2_out[name] = {
            "expansions": _strat_boot_pct(ra, rb, "expansions", SEED_D2),
            "elapsed_s": _strat_boot_pct(ra, rb, "elapsed_s", SEED_D2),
        }

    ho_subsets = {
        "all_60": _subset(ho_b1, ho_b2, lambda r: True),
        "wq_40": _subset(ho_b1, ho_b2, lambda r: r["regime"] in ("W", "Q")),
        "m_20": _subset(ho_b1, ho_b2, lambda r: r["regime"] == "M"),
        "w_20": _subset(ho_b1, ho_b2, lambda r: r["regime"] == "W"),
        "q_20": _subset(ho_b1, ho_b2, lambda r: r["regime"] == "Q"),
    }
    ho_out: Dict[str, dict] = {}
    for name, (ra, rb) in ho_subsets.items():
        ho_out[name] = {
            "expansions": _strat_boot_pct(ra, rb, "expansions", SEED_HOLDOUT),
            "elapsed_s": _strat_boot_pct(ra, rb, "elapsed_s", SEED_HOLDOUT),
        }

    # 33-multiset cluster bootstrap on D2_holdout
    ho_fmap: Dict[str, Tuple[int, ...]] = {}
    for ln in (DATA_V3 / "d2_holdout_60.jsonl").read_text(encoding="utf-8").splitlines():
        o = json.loads(ln)
        ho_fmap[str(o["query_id"])] = tuple(sorted(int(x) for x in o["feedstock"]))
    ho_cluster = _cluster_boot_pct(ho_b1, ho_b2, "expansions", ho_fmap, SEED_HOLDOUT)

    # Verify exact agreement with SI Tables S6 & S7 and cluster bootstrap
    assert d2_out["excl_12_t4_neg_108"]["elapsed_s"]["point_pct"] == 5.75
    assert d2_out["excl_12_t4_neg_108"]["elapsed_s"]["ci95_lo_pct"] == -8.35
    assert d2_out["excl_12_t4_neg_108"]["elapsed_s"]["ci95_hi_pct"] == 17.60
    assert ho_out["wq_40"]["elapsed_s"]["point_pct"] == 15.39
    assert ho_out["wq_40"]["elapsed_s"]["ci95_lo_pct"] == 2.08
    assert ho_out["wq_40"]["elapsed_s"]["ci95_hi_pct"] == 29.04
    assert ho_cluster["n_clusters"] == 33
    assert ho_cluster["ci95_lo_pct"] == 13.92
    assert ho_cluster["ci95_hi_pct"] == 33.99

    out = {
        "audit_name": "deterministic_bootstrap_sensitivity_audit",
        "source_csvs": [
            "results/v3/d2_blind_per_query.csv",
            "results/v3/d2_holdout_per_query.csv",
        ],
        "timing_snapshot_provenance": "Frozen V3.2 benchmark snapshot (embedded verifier; tracemalloc ON for D2, OFF for D2_holdout). Expansion counts are the primary metric.",
        "n_resamples": BOOTSTRAP_RESAMPLES,
        "seed_d2": SEED_D2,
        "seed_holdout": SEED_HOLDOUT,
        "ordering_rule": "rows sorted ascending by query_id; strata inserted in first-seen sorted order",
        "revision_note": (
            "Earlier V3.2 prose quoted [-8.27%, 17.79%] for D2 excl. 12 T4-neg elapsed_s and "
            "[1.54%, 28.40%] for D2_holdout W+Q elapsed_s using a different RNG-stream draw order "
            "(unsorted / shared-RNG call sequence). This canonical standalone script fixes query_id "
            "sorting and dedicated per-dataset seeds, reproducing [-8.35%, 17.60%] and [2.08%, 29.04%] "
            "deterministically (0.08-0.64 pp RNG-sampling delta)."
        ),
        "d2_blind_120": d2_out,
        "d2_holdout_60": ho_out,
        "d2_holdout_cluster_expansions": ho_cluster,
    }
    out_path = RESULTS_V3 / "bootstrap_sensitivity_audit.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("DONE bootstrap_sensitivity_audit:",
          "D2 excl12 time=", d2_out["excl_12_t4_neg_108"]["elapsed_s"],
          "HO WQ time=", ho_out["wq_40"]["elapsed_s"],
          "HO cluster=", ho_cluster)


if __name__ == "__main__":
    main()
