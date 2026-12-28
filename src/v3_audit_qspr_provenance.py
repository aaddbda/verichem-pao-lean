"""Read-only, fully data-driven QSPR provenance & separate Ipc attribution audit.

Zero hardcoded provenance counts and zero fallback defaults:
  1. Verifies BOTH `rho_40_source` and `rho_100_source` across all `has_exact_kv40_kv100` rows,
     plus exact formula check `nu == eta / rho` at both 40 C and 100 C.
  2. Derives VI counts dynamically from `data/pao_alkanes_verified.csv` (`vi_astm_d2270_table1`
     non-empty + dual-temperature `nu` present), tallying both density source columns.
  3. Requires exact `energy_source`, `n_xtb_ok`, and `n_xtb_failed` columns in Set_C CSVs.
  4. Computes C30+ RDKit2D `|z|` outliers SEPARATELY for dynamic viscosity (eta: n=70/10,
     VP-080 C48) and kinematic viscosity (nu: n=68/8, VP-079 C38).
  5. Replicates the 4 already-selected `RDKit2D_plus_3D/Ridge` linear fits solely for post-hoc
     attribution (subtracting `beta_Ipc * z_Ipc` with all other coefficients fixed; NOT a
     retrained model), asserting RMSE matches `results/v3/wp3_strong_baselines_c30.csv`.

Output: `results/v3/qspr_provenance_audit.json`.
"""

from __future__ import annotations

import csv
import json
import pathlib
import sys
import warnings
from collections import Counter
from typing import Dict, List

import numpy as np
from rdkit import Chem
from rdkit.Chem import Descriptors
from sklearn.linear_model import RidgeCV
from sklearn.metrics import root_mean_squared_error
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from train_qspr_ablations import prepare_targets  # noqa: E402
from v3_stage3_qspr_nested_baselines import FiniteNonConstantFilter, compute_rdkit2d  # noqa: E402

RESULTS_V3 = ROOT / "results" / "v3"


def _top_z_outliers(Xtr: np.ndarray, Xte: np.ndarray, desc_names: List[str]) -> List[Dict[str, object]]:
    stds = np.nanstd(Xtr, axis=0)
    means = np.nanmean(Xtr, axis=0)
    top_z = []
    for j, nm in enumerate(desc_names):
        if np.all(np.isfinite(Xtr[:, j])) and stds[j] > 1e-12:
            abs_z = np.abs((Xte[:, j] - means[j]) / stds[j])
            imax = int(np.argmax(abs_z))
            top_z.append({
                "descriptor": nm,
                "max_abs_zscore_c30": round(float(abs_z[imax]), 2),
                "max_row_idx": imax,
                "train_max": float(np.max(np.abs(Xtr[:, j]))),
                "c30_max": float(np.max(np.abs(Xte[:, j]))),
            })
    top_z.sort(key=lambda d: d["max_abs_zscore_c30"], reverse=True)
    return top_z


def main() -> None:
    pao = list(csv.DictReader((ROOT / "data" / "pao_alkanes_verified.csv").open(encoding="utf-8")))
    mp = list(csv.DictReader((ROOT / "data" / "pure_alkanes_melting_point_verified.csv").open(encoding="utf-8")))
    f_exp_c = list(csv.DictReader((ROOT / "results" / "features_exp_setC.csv").open(encoding="utf-8")))
    f_tm_c = list(csv.DictReader((ROOT / "results" / "features_tm_setC.csv").open(encoding="utf-8")))
    wp3_c30_rows = list(csv.DictReader((RESULTS_V3 / "wp3_strong_baselines_c30.csv").open(encoding="utf-8")))
    wp3_lookup = {
        (r["target"], r["method"]): float(r["rmse"])
        for r in wp3_c30_rows
    }

    # 1. Dual-temperature kinematic viscosity & direct nu == eta / rho verification
    kv_rows = [
        r for r in pao
        if r.get("has_exact_kv40_kv100") in ("True", "1", "true")
    ]
    c30_kv = [r for r in kv_rows if int(r["nC"]) >= 30]
    eta_src_40 = dict(Counter(r["eta_40_source"] for r in pao))
    eta_src_100 = dict(Counter(r["eta_100_source"] for r in pao))
    kv_rho_src_40 = dict(Counter(r["rho_40_source"] for r in kv_rows))
    kv_rho_src_100 = dict(Counter(r["rho_100_source"] for r in kv_rows))
    c30_rho_src_40 = dict(Counter(r["rho_40_source"] for r in c30_kv))
    c30_rho_src_100 = dict(Counter(r["rho_100_source"] for r in c30_kv))
    assert kv_rho_src_40 == kv_rho_src_100, (kv_rho_src_40, kv_rho_src_100)
    assert c30_rho_src_40 == c30_rho_src_100, (c30_rho_src_40, c30_rho_src_100)

    max_err_nu40 = 0.0
    max_err_nu100 = 0.0
    nu_verified_rows = 0
    for r in kv_rows:
        e40 = abs(float(r["nu_40_mm2s"]) - float(r["eta_40_mPas"]) / float(r["rho_40_gcm3"]))
        e100 = abs(float(r["nu_100_mm2s"]) - float(r["eta_100_mPas"]) / float(r["rho_100_gcm3"]))
        max_err_nu40 = max(max_err_nu40, e40)
        max_err_nu100 = max(max_err_nu100, e100)
        if e40 < 1e-4 and e100 < 1e-4:
            nu_verified_rows += 1
    nu_all_verified = bool(len(kv_rows) > 0 and nu_verified_rows == len(kv_rows))
    assert nu_all_verified, (nu_verified_rows, len(kv_rows), max_err_nu40, max_err_nu100)

    # 2. VI provenance derived strictly from data rows (no hardcoded 38 / 8)
    for col in ("vi_astm_d2270_table1", "rho_40_source", "rho_100_source"):
        assert col in pao[0], f"Missing required column in pao_alkanes_verified.csv: {col}"
    vi_rows = [
        r for r in kv_rows
        if r["vi_astm_d2270_table1"].strip() != ""
    ]
    c30_vi = [r for r in vi_rows if int(r["nC"]) >= 30]
    vi_rho40 = dict(Counter(r["rho_40_source"] for r in vi_rows))
    vi_rho100 = dict(Counter(r["rho_100_source"] for r in vi_rows))
    vi_c30_rho40 = dict(Counter(r["rho_40_source"] for r in c30_vi))
    vi_c30_rho100 = dict(Counter(r["rho_100_source"] for r in c30_vi))
    assert vi_rho40 == vi_rho100, (vi_rho40, vi_rho100)
    assert vi_c30_rho40 == vi_c30_rho100, (vi_c30_rho40, vi_c30_rho100)

    # 3. Set_C energy_source & xTB failure counts (NO fallback defaults!)
    for label, rows in (("features_exp_setC.csv", f_exp_c), ("features_tm_setC.csv", f_tm_c)):
        for req_col in ("energy_source", "n_xtb_ok", "n_xtb_failed"):
            assert req_col in rows[0], f"Missing required column {req_col} in {label}"
    exp_energy_src = dict(Counter(r["energy_source"] for r in f_exp_c))
    tm_energy_src = dict(Counter(r["energy_source"] for r in f_tm_c))
    n_xtb_ok_exp = sum(int(r["n_xtb_ok"]) for r in f_exp_c)
    n_xtb_failed_exp = sum(int(r["n_xtb_failed"]) for r in f_exp_c)
    n_xtb_ok_tm = sum(int(r["n_xtb_ok"]) for r in f_tm_c)
    n_xtb_failed_tm = sum(int(r["n_xtb_failed"]) for r in f_tm_c)

    # 4. Separate C30+ RDKit2D |z| outliers for dynamic (eta) vs kinematic (nu)
    desc_names = [d[0] for d in Descriptors._descList]
    ipc_idx = desc_names.index("Ipc")
    X_all_rd2d = compute_rdkit2d([r["canonical_smiles"] for r in pao])
    tr_eta = [i for i, r in enumerate(pao) if int(r["nC"]) <= 28]
    te_eta = [i for i, r in enumerate(pao) if int(r["nC"]) >= 30]
    tr_nu = [i for i, r in enumerate(pao) if int(r["nC"]) <= 28 and r.get("has_exact_kv40_kv100") in ("True", "1", "true")]
    te_nu = [i for i, r in enumerate(pao) if int(r["nC"]) >= 30 and r.get("has_exact_kv40_kv100") in ("True", "1", "true")]

    top_z_eta = _top_z_outliers(X_all_rd2d[tr_eta], X_all_rd2d[te_eta], desc_names)
    top_z_nu = _top_z_outliers(X_all_rd2d[tr_nu], X_all_rd2d[te_nu], desc_names)
    for item, te_indices in ((top_z_eta[0], te_eta), (top_z_nu[0], te_nu)):
        row_obj = pao[te_indices[int(item.pop("max_row_idx"))]]
        item["max_molecule_id"] = row_obj["molecule_id"]
        item["max_nC"] = int(row_obj["nC"])
    for item in top_z_eta[1:] + top_z_nu[1:]:
        item.pop("max_row_idx", None)

    # 5. Post-hoc Ipc attribution for the 4 already-selected RDKit2D_plus_3D/Ridge linear fits
    targets, feat_sets = prepare_targets()
    ipc_attr: Dict[str, Dict[str, object]] = {}
    for tname in ("log10_eta40", "log10_eta100", "log10_nu40", "log10_nu100"):
        df, tcol = targets[tname]
        y = df[tcol].to_numpy(dtype=np.float64)
        groups = df["nC"].to_numpy(dtype=np.int64)
        smiles = df["canonical_smiles"].astype(str).tolist()
        mols_ids = df["molecule_id"].astype(str).tolist()
        X_rd2d = compute_rdkit2d(smiles)
        X_c = df[feat_sets["Set_C"]].to_numpy(dtype=np.float64)
        X_full = np.hstack([X_rd2d, X_c])
        le28 = groups <= 28
        ge30 = groups >= 30

        pipe = Pipeline([
            ("filter", FiniteNonConstantFilter()),
            ("scaler", StandardScaler()),
            ("model", RidgeCV(alphas=np.logspace(-2, 4, 25))),
        ])
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            pipe.fit(X_full[le28], y[le28])
        yp = pipe.predict(X_full[ge30])
        repro_rmse = float(root_mean_squared_error(y[ge30], yp))
        archived_rmse = wp3_lookup[(tname, "RDKit2D_plus_3D")]
        assert abs(repro_rmse - archived_rmse) < 1e-4, f"{tname}: {repro_rmse} vs {archived_rmse}"

        keep_mask = pipe.named_steps["filter"].keep_mask_
        assert keep_mask[ipc_idx], f"Ipc unexpectedly filtered in {tname}"
        ipc_pos = int(np.sum(keep_mask[:ipc_idx]))
        Z_te = pipe.named_steps["scaler"].transform(pipe.named_steps["filter"].transform(X_full[ge30]))
        beta_ipc = float(pipe.named_steps["model"].coef_[ipc_pos])
        ipc_contrib = beta_ipc * Z_te[:, ipc_pos]
        yp_no_ipc = yp - ipc_contrib
        rmse_zero_ipc = float(root_mean_squared_error(y[ge30], yp_no_ipc))
        imax_err = int(np.argmax(np.abs(yp - y[ge30])))
        te_ids = [mols_ids[i] for i in np.where(ge30)[0]]
        te_ncs = [int(groups[i]) for i in np.where(ge30)[0]]
        ipc_attr[tname] = {
            "n_train": int(np.sum(le28)),
            "n_test": int(np.sum(ge30)),
            "alpha": float(pipe.named_steps["model"].alpha_),
            "max_error_id": te_ids[imax_err],
            "max_error_nC": te_ncs[imax_err],
            "max_abs_z_ipc": round(float(np.max(np.abs(Z_te[:, ipc_pos]))), 2),
            "reproduced_rmse": round(repro_rmse, 6),
            "archived_rmse": round(archived_rmse, 6),
            "rmse_zeroing_ipc_term_posthoc": round(rmse_zero_ipc, 6),
            "note": "Post-hoc attribution only (subtracting beta_Ipc * z_Ipc with all other coefficients fixed); NOT a retrained model.",
        }

    mp_le28 = [r for r in mp if int(r["nC"]) <= 28]
    mp_29 = [r for r in mp if int(r["nC"]) == 29]
    mp_ge30 = [r for r in mp if int(r["nC"]) >= 30]

    out = {
        "audit_name": "qspr_label_provenance_and_c30_ipc_attribution_audit",
        "dynamic_viscosity_eta": {
            "total_rows": len(pao),
            "eta_40_source_counts": eta_src_40,
            "eta_100_source_counts": eta_src_100,
            "missing_density_rows": len(pao) - len(kv_rows),
        },
        "kinematic_viscosity_nu": {
            "total_rows": len(kv_rows),
            "definition": f"nu = eta / rho at both 40 C and 100 C (verified directly on {nu_verified_rows}/{len(kv_rows)} rows)",
            "rho_40_source_counts": kv_rho_src_40,
            "rho_100_source_counts": kv_rho_src_100,
            "c30_plus_rows": len(c30_kv),
            "c30_plus_rho_40_source_counts": c30_rho_src_40,
            "c30_plus_rho_100_source_counts": c30_rho_src_100,
            "max_abs_diff_nu_vs_eta_over_rho_40": round(max_err_nu40, 8),
            "max_abs_diff_nu_vs_eta_over_rho_100": round(max_err_nu100, 8),
            "nu_equals_eta_over_rho_verified_rows": nu_verified_rows,
            "nu_equals_eta_over_rho_all_rows_both_temps": nu_all_verified,
        },
        "vi_normative_si_only": {
            "total_rows": len(vi_rows),
            "rho_40_source_counts": vi_rho40,
            "rho_100_source_counts": vi_rho100,
            "derived_from_fitted_density_rows": sum(
                1 for r in vi_rows
                if r["rho_40_source"] == "Ewen2026_VDNSExpansion"
                and r["rho_100_source"] == "Ewen2026_VDNSExpansion"
            ),
            "c30_plus_rows": len(c30_vi),
            "c30_plus_rho_40_source_counts": vi_c30_rho40,
            "c30_plus_rho_100_source_counts": vi_c30_rho100,
        },
        "melting_point_C": {
            "total_rows": len(mp),
            "nC_le_28": len(mp_le28),
            "nC_eq_29": [
                {"molecule_id": r["molecule_id"], "nC": int(r["nC"]), "name": r["compound_name"]}
                for r in mp_29
            ],
            "nC_ge_30": len(mp_ge30),
            "split_note": "C29 Nonacosane (TM-020) is excluded from the <=C28 -> C30+ extrapolation split but retained in full 5-fold GroupKFold(nC).",
        },
        "set_c_3d_conformer_features": {
            "viscosity_rows": len(f_exp_c),
            "melting_point_rows": len(f_tm_c),
            "viscosity_energy_source_counts": exp_energy_src,
            "melting_point_energy_source_counts": tm_energy_src,
            "n_xtb_ok_exp": n_xtb_ok_exp,
            "n_xtb_failed_exp": n_xtb_failed_exp,
            "n_xtb_ok_tm": n_xtb_ok_tm,
            "n_xtb_failed_tm": n_xtb_failed_tm,
        },
        "rdkit2d_c30_top_zscore_outliers_eta": top_z_eta[:5],
        "rdkit2d_c30_top_zscore_outliers_nu": top_z_nu[:5],
        "rdkit2d_ipc_attribution": ipc_attr,
    }
    (RESULTS_V3 / "qspr_provenance_audit.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print("DONE qspr_provenance_audit (data-driven):")
    print("  kv=", kv_rho_src_40, "vi=", len(vi_rows), vi_rho40, "vi_c30=", len(c30_vi), vi_c30_rho40)
    print("  setC=", exp_energy_src, tm_energy_src, "xtb_fail=", n_xtb_failed_exp, n_xtb_failed_tm)
    print("  ipc_attr=", {k: (v["max_error_id"], v["max_abs_z_ipc"], v["reproduced_rmse"], v["rmse_zeroing_ipc_term_posthoc"]) for k, v in ipc_attr.items()})


if __name__ == "__main__":
    main()
