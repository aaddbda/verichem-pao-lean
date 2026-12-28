"""Read-only per-query distribution & multi-seed vertex-renumbering sensitivity audit.

Reads frozen `d2_blind_per_query.csv`, `d2_holdout_per_query.csv`, `d2_blind_120.jsonl`,
and `d2_holdout_60.jsonl`:
  1. Per-query win/tie/loss counts and median expansion savings for D2 (120) and D2_holdout (60).
  2. D2_holdout `M` negative permutation-listing overhead (10 queries, 150 perms, V3.2 runtime).
  3. Paired B1/B2 vertex-renumbering sensitivity on the 20 W/Q positive D2_holdout queries
     (H021-H030, H041-H050) across 3 labelings keeping edge-list order intact
     (single sequential NumPy RNG stream `seed=20261228`).
  4. 20-seed multi-renumbering sensitivity (`seeds = [20261228 + k for k in range(20)]`)
     across ALL 60 `D2_holdout` queries (2,400 solves) and ALL 120 `D2` queries (4,800 solves),
     independently verifying every single B1/B2 certificate and zero disagreements.

Output: `results/v3/renumbering_sensitivity_audit.json`.
"""

from __future__ import annotations

import csv
import json
import pathlib
import statistics
import sys
from typing import Dict, List, Tuple

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_search import solve_v3_query  # noqa: E402
from v3_verify import verify_v3_certificate  # noqa: E402

DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"
SEED = 20261228
MULTI_SEEDS = [SEED + k for k in range(20)]


def _win_tie_loss(csv_path: pathlib.Path, pred=None) -> Dict[str, object]:
    with csv_path.open(encoding="utf-8") as fh:
        rows = list(csv.DictReader(fh))
    b1 = {r["query_id"]: r for r in rows if r["config"] == "B1" and (pred is None or pred(r))}
    b2 = {r["query_id"]: r for r in rows if r["config"] == "B2" and (pred is None or pred(r))}
    qids = sorted(b1.keys())
    diffs = [int(b1[q]["expansions"]) - int(b2[q]["expansions"]) for q in qids]
    sum_b1 = sum(int(b1[q]["expansions"]) for q in qids)
    sum_b2 = sum(int(b2[q]["expansions"]) for q in qids)
    return {
        "n_queries": len(qids),
        "sum_b1_exp": sum_b1,
        "sum_b2_exp": sum_b2,
        "saved_exp": sum_b1 - sum_b2,
        "reduction_pct": round((1.0 - sum_b2 / sum_b1) * 100.0, 2) if sum_b1 else 0.0,
        "saved_queries": sum(1 for d in diffs if d > 0),
        "tied_queries": sum(1 for d in diffs if d == 0),
        "increased_queries": sum(1 for d in diffs if d < 0),
        "median_exp_saved": float(statistics.median(diffs)),
    }


def _relabel_edges(edges: List[Tuple[int, int]], perm: List[int]) -> List[Tuple[int, int]]:
    return [(perm[u], perm[v]) for u, v in edges]


def _run_multi_seed(
    queries: List[dict],
    subsets: Dict[str, Tuple[str, ...]],
) -> Dict[str, object]:
    ordered = sorted(queries, key=lambda q: q["query_id"])
    per_seed_records: List[Dict[str, object]] = []
    agg_pct: Dict[str, List[float]] = {k: [] for k in subsets}
    agg_b1: Dict[str, List[int]] = {k: [] for k in subsets}
    agg_b2: Dict[str, List[int]] = {k: [] for k in subsets}
    total_verified = 0
    total_disagreements = 0

    for seed in MULTI_SEEDS:
        rng = np.random.default_rng(seed)
        sb1 = {k: 0 for k in subsets}
        sb2 = {k: 0 for k in subsets}
        for q in ordered:
            qid = q["query_id"]
            n = int(q["nC"])
            raw_edges = [tuple(e) for e in q["edges"]]
            F = tuple(int(x) for x in q["feedstock"])
            reg = str(q["regime"])
            truth = str(q["truth"])
            perm = [int(x) for x in rng.permutation(n)]
            es = _relabel_edges(raw_edges, perm)
            r1 = solve_v3_query(n, es, F, reg, mode="B1", max_expansions=100_000, timeout_s=5.0)
            r2 = solve_v3_query(n, es, F, reg, mode="B2", max_expansions=100_000, timeout_s=5.0)
            ok1, e1 = verify_v3_certificate(n, es, F, reg, r1.verdict, r1.cert_json)
            ok2, e2 = verify_v3_certificate(n, es, F, reg, r2.verdict, r2.cert_json)
            assert ok1, f"seed={seed} {qid} B1 cert fail: {e1}"
            assert ok2, f"seed={seed} {qid} B2 cert fail: {e2}"
            total_verified += 2
            if r1.verdict != r2.verdict or r1.verdict != truth:
                total_disagreements += 1
            for sname, allowed_regs in subsets.items():
                if reg in allowed_regs:
                    sb1[sname] += int(r1.expansions)
                    sb2[sname] += int(r2.expansions)
        seed_entry: Dict[str, object] = {"seed": seed}
        for sname in subsets:
            pct = (1.0 - sb2[sname] / sb1[sname]) * 100.0 if sb1[sname] else 0.0
            agg_pct[sname].append(pct)
            agg_b1[sname].append(sb1[sname])
            agg_b2[sname].append(sb2[sname])
            seed_entry[sname] = {"b1_exp": sb1[sname], "b2_exp": sb2[sname], "reduction_pct": round(pct, 2)}
        per_seed_records.append(seed_entry)

    assert total_disagreements == 0, f"Found {total_disagreements} disagreements!"
    summary: Dict[str, Dict[str, float]] = {}
    for sname in subsets:
        vals = agg_pct[sname]
        summary[sname] = {
            "mean_b1_exp": round(float(np.mean(agg_b1[sname])), 2),
            "mean_b2_exp": round(float(np.mean(agg_b2[sname])), 2),
            "mean_pct": round(float(np.mean(vals)), 2),
            "sd_pct": round(float(np.std(vals, ddof=1)), 2),
            "min_pct": round(float(np.min(vals)), 2),
            "max_pct": round(float(np.max(vals)), 2),
        }

    return {
        "n_queries": len(ordered),
        "n_seeds": len(MULTI_SEEDS),
        "total_verified_solves": total_verified,
        "total_disagreements": total_disagreements,
        "summary": summary,
        "per_seed": per_seed_records,
    }


def main() -> None:
    d2_csv = RESULTS_V3 / "d2_blind_per_query.csv"
    ho_csv = RESULTS_V3 / "d2_holdout_per_query.csv"

    dist = {
        "d2_all_120": _win_tie_loss(d2_csv),
        "d2_holdout_all_60": _win_tie_loss(ho_csv),
        "d2_holdout_M_20": _win_tie_loss(ho_csv, lambda r: r["regime"] == "M"),
        "d2_holdout_W_20": _win_tie_loss(ho_csv, lambda r: r["regime"] == "W"),
        "d2_holdout_Q_20": _win_tie_loss(ho_csv, lambda r: r["regime"] == "Q"),
        "d2_holdout_WQ_40": _win_tie_loss(ho_csv, lambda r: r["regime"] in ("W", "Q")),
    }
    total_saved = int(dist["d2_holdout_all_60"]["saved_exp"])
    m_saved = int(dist["d2_holdout_M_20"]["saved_exp"])
    dist["d2_holdout_M_share_of_saved_pct"] = round(m_saved / total_saved * 100.0, 1)

    # M-negative permutation overhead from frozen holdout certs & V3.2 per-query CSV
    ho_m_neg_certs = [
        json.loads(ln)
        for ln in (RESULTS_V3 / "d2_holdout_certificates.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    ho_m_neg_certs = [c for c in ho_m_neg_certs if c["regime"] == "M" and c["verdict"] == "NO"]
    m_neg_ids = {c["query_id"] for c in ho_m_neg_certs}
    total_perms = sum(len(c["cert"].get("checked_perms", [])) for c in ho_m_neg_certs)
    with ho_csv.open(encoding="utf-8") as fh:
        ho_rows = list(csv.DictReader(fh))
    b1_mn = [r for r in ho_rows if r["config"] == "B1" and r["query_id"] in m_neg_ids]
    b2_mn = [r for r in ho_rows if r["config"] == "B2" and r["query_id"] in m_neg_ids]
    m_neg_overhead = {
        "n_queries": len(m_neg_ids),
        "total_checked_perms": total_perms,
        "b1_exp": sum(int(r["expansions"]) for r in b1_mn),
        "b2_exp": sum(int(r["expansions"]) for r in b2_mn),
        "b1_v3_2_time_ms": round(sum(float(r["elapsed_s"]) for r in b1_mn) * 1000.0, 2),
        "b2_v3_2_time_ms": round(sum(float(r["elapsed_s"]) for r in b2_mn) * 1000.0, 2),
    }

    # 20 W/Q positive D2_holdout renumbering sensitivity (single NumPy stream, seed=20261228)
    ho_queries = [
        json.loads(ln)
        for ln in (DATA_V3 / "d2_holdout_60.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    wq_pos = sorted(
        (q for q in ho_queries if q["regime"] in ("W", "Q") and q["truth"] == "YES"),
        key=lambda q: q["query_id"],
    )
    assert len(wq_pos) == 20

    rng = np.random.default_rng(SEED)
    by_mode: Dict[str, List[Dict[str, object]]] = {
        "archived": [],
        "reversed": [],
        "random_perm_seed20261228": [],
    }
    for q in wq_pos:
        qid = q["query_id"]
        n = int(q["nC"])
        raw_edges = [tuple(e) for e in q["edges"]]
        F = tuple(int(x) for x in q["feedstock"])
        reg = str(q["regime"])
        perms = {
            "archived": list(range(n)),
            "reversed": [n - 1 - v for v in range(n)],
            "random_perm_seed20261228": [int(x) for x in rng.permutation(n)],
        }
        for mode_name, perm in perms.items():
            es = _relabel_edges(raw_edges, perm)
            r1 = solve_v3_query(n, es, F, reg, mode="B1", max_expansions=100_000, timeout_s=5.0)
            r2 = solve_v3_query(n, es, F, reg, mode="B2", max_expansions=100_000, timeout_s=5.0)
            ok1, e1 = verify_v3_certificate(n, es, F, reg, r1.verdict, r1.cert_json)
            ok2, e2 = verify_v3_certificate(n, es, F, reg, r2.verdict, r2.cert_json)
            assert r1.verdict == "YES" and ok1, f"{qid} {mode_name} B1 failed: {e1}"
            assert r2.verdict == "YES" and ok2, f"{qid} {mode_name} B2 failed: {e2}"
            by_mode[mode_name].append({
                "query_id": qid,
                "regime": reg,
                "b1_exp": int(r1.expansions),
                "b2_exp": int(r2.expansions),
            })

    arch_map = {r["query_id"]: (r["b1_exp"], r["b2_exp"]) for r in by_mode["archived"]}
    summary_modes: Dict[str, Dict[str, object]] = {}
    for mode_name, recs in by_mode.items():
        sb1 = sum(int(r["b1_exp"]) for r in recs)
        sb2 = sum(int(r["b2_exp"]) for r in recs)
        changed = sum(
            1 for r in recs if (int(r["b1_exp"]), int(r["b2_exp"])) != arch_map[r["query_id"]]
        )
        summary_modes[mode_name] = {
            "n_queries": len(recs),
            "sum_b1_exp": sb1,
            "sum_b2_exp": sb2,
            "reduction_pct": round((1.0 - sb2 / sb1) * 100.0, 2) if sb1 else 0.0,
            "changed_vs_archived": changed,
            "per_query": recs,
        }

    # 20-seed multi-renumbering sensitivity across ALL 60 D2_holdout & ALL 120 D2 queries
    d2_queries = [
        json.loads(ln)
        for ln in (DATA_V3 / "d2_blind_120.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    ho_multi = _run_multi_seed(
        ho_queries,
        {"all_60": ("M", "W", "Q"), "WQ_40": ("W", "Q"), "M_20": ("M",), "W_20": ("W",), "Q_20": ("Q",)},
    )
    d2_multi = _run_multi_seed(
        d2_queries,
        {"all_120": ("M", "W", "Q"), "WQ_80": ("W", "Q"), "M_40": ("M",), "W_40": ("W",), "Q_40": ("Q",)},
    )

    out = {
        "audit_name": "per_query_distribution_and_vertex_renumbering_sensitivity",
        "rng_seed": SEED,
        "wq_pos_20_rng_note": "Single sequential NumPy default_rng(20261228) stream across sorted H021..H050.",
        "distributions": dist,
        "d2_holdout_m_negative_overhead": m_neg_overhead,
        "wq_pos_20_renumbering_sensitivity": summary_modes,
        "multi_renumbering_20seeds": {
            "n_seeds": len(MULTI_SEEDS),
            "seeds": MULTI_SEEDS,
            "d2_holdout_60": ho_multi,
            "d2_120": d2_multi,
        },
    }
    (RESULTS_V3 / "renumbering_sensitivity_audit.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print("DONE renumbering_sensitivity_audit:")
    print("  wq_pos_20:", {k: (v["sum_b1_exp"], v["sum_b2_exp"], v["reduction_pct"], v["changed_vs_archived"]) for k, v in summary_modes.items()})
    print("  ho_20seeds:", ho_multi["summary"])
    print("  d2_20seeds:", d2_multi["summary"])


if __name__ == "__main__":
    main()
