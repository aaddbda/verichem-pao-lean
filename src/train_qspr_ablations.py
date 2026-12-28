"""Phase 3 leak-free multi-fidelity QSPR, 4-way feature ablations, conformal CI & ASTM audit.

Protocols (strictly grouped by exact carbon number nC — zero isomer leakage):
  A) Primary 5-fold GroupKFold(by exact nC): 4 feature sets x 4 models x 7 targets = 112 runs.
     Inside each outer fold, fits MAPIE 1.6.0 CrossConformalRegressor(cv=GroupKFold(4), method='plus')
     at confidence_level=0.90 strictly on the outer training fold and predicts [lo90, hi90] on the
     held-out carbon-number fold.
  B) Leave-One-Carbon-Number-Out (LOCO) extrapolation across all distinct nC values.
  C) Heavy-oligomer forward extrapolation (Train: C14-C28 -> Test: C30-C48) with 90% conformal CI.
  D) Thermodynamic ASTM D2270 consistency audit on the n=38 normative VI molecules comparing
     direct VI vs independent (nu40, nu100) plug-in vs Arrhenius-coupled (nu100, dlog10_nu) plug-in.

Outputs:
  - results/qspr_ablation_groupkfold.csv (112 rows)
  - results/qspr_oof_predictions.csv
  - results/qspr_loco_extrapolation.csv
  - results/qspr_heavy_extrapolation_c30_plus.csv
  - results/astm_vi_consistency_audit.csv
  - results/qspr_phase3_summary.json
"""

from __future__ import annotations

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import json
import math
import pathlib
import sys
import time
import warnings
from typing import Dict, List, Tuple

import numpy as np
import pandas as pd
from mapie.regression import CrossConformalRegressor
from scipy.stats import spearmanr
from sklearn.base import clone
from sklearn.ensemble import ExtraTreesRegressor, GradientBoostingRegressor
from sklearn.linear_model import RidgeCV
from sklearn.metrics import mean_absolute_error, r2_score, root_mean_squared_error
from sklearn.model_selection import GroupKFold, LeaveOneGroupOut
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler
import xgboost as xgb

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from astm_d2270 import compute_vi_astm_d2270  # noqa: E402

DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
SEED = 20261227

SET_C_DROP = {
    "id", "canonical_smiles",
    "n_embedded", "n_mmff_converged", "n_xtb_ok", "n_xtb_failed", "energy_source",
    "mmff_E_span_kcal", "mmff_vs_xtb_spearman_rho",
    "Rg_40_mmff", "dRg_100_40_mmff", "kappa2_40_mmff",
}


def build_models() -> Dict[str, object]:
    return {
        "Ridge": Pipeline([
            ("scaler", StandardScaler()),
            ("model", RidgeCV(alphas=np.logspace(-2, 4, 25))),
        ]),
        "ExtraTrees": ExtraTreesRegressor(
            n_estimators=300,
            min_samples_leaf=2,
            max_features=0.7,
            random_state=SEED,
            n_jobs=4,
        ),
        "GradientBoosting": GradientBoostingRegressor(
            n_estimators=200,
            max_depth=3,
            learning_rate=0.05,
            min_samples_leaf=3,
            subsample=0.8,
            max_features="sqrt",
            random_state=SEED,
        ),
        "XGBoost": xgb.XGBRegressor(
            n_estimators=200,
            max_depth=3,
            learning_rate=0.05,
            min_child_weight=2,
            subsample=0.8,
            colsample_bytree=0.7,
            reg_alpha=0.1,
            reg_lambda=2.0,
            random_state=SEED,
            n_jobs=4,
            verbosity=0,
        ),
    }


def load_feature_tables(prefix: str) -> Tuple[pd.DataFrame, Dict[str, List[str]]]:
    df_a = pd.read_csv(RESULTS_DIR / f"features_{prefix}_setA.csv")
    df_b = pd.read_csv(RESULTS_DIR / f"features_{prefix}_setB.csv")
    df_c = pd.read_csv(RESULTS_DIR / f"features_{prefix}_setC.csv")

    cols_a = ["nC", "MW", "n1", "n2", "n3", "n4"]
    cols_b = [c for c in df_b.columns if c not in ("id", "canonical_smiles")]
    cols_c = [c for c in df_c.columns if c not in SET_C_DROP]

    # Merge without duplicating nC
    b_only = [c for c in cols_b if c != "nC"]
    merged = (
        df_a[["id", "canonical_smiles"] + cols_a]
        .merge(df_b[["id"] + b_only], on="id", how="inner")
        .merge(df_c[["id"] + cols_c], on="id", how="inner")
    )
    assert len(merged) == len(df_a), f"Merge mismatch for {prefix}"
    feature_sets = {
        "Set_A": cols_a,
        "Set_B": cols_b,
        "Set_C": cols_c,
        "Set_BC": cols_b + cols_c,
    }
    return merged, feature_sets


def safe_metrics(
    y_true: np.ndarray,
    y_pred: np.ndarray,
    lo: np.ndarray | None = None,
    hi: np.ndarray | None = None,
) -> Dict[str, float]:
    rmse = float(root_mean_squared_error(y_true, y_pred))
    mae = float(mean_absolute_error(y_true, y_pred))
    r2 = float(r2_score(y_true, y_pred)) if len(y_true) >= 2 and np.std(y_true) > 0 else float("nan")
    pr = float(np.corrcoef(y_true, y_pred)[0, 1]) if len(y_true) >= 2 and np.std(y_pred) > 0 and np.std(y_true) > 0 else 0.0
    sr = float(spearmanr(y_true, y_pred).statistic) if len(y_true) >= 2 and np.std(y_pred) > 0 and np.std(y_true) > 0 else 0.0
    if not math.isfinite(pr):
        pr = 0.0
    if not math.isfinite(sr):
        sr = 0.0
    out = {
        "rmse": round(rmse, 6),
        "mae": round(mae, 6),
        "r2": round(r2, 6),
        "pearson_r": round(pr, 6),
        "spearman_rho": round(sr, 6),
    }
    if lo is not None and hi is not None:
        cov = float(np.mean((y_true >= lo) & (y_true <= hi)))
        widths = hi - lo
        out["coverage_90"] = round(cov, 4)
        out["mean_width_90"] = round(float(np.mean(widths)), 6)
        out["median_width_90"] = round(float(np.median(widths)), 6)
    return out


def prepare_targets() -> Tuple[Dict[str, Tuple[pd.DataFrame, str]], Dict[str, List[str]]]:
    exp_meta = pd.read_csv(DATA_DIR / "pao_alkanes_verified.csv")
    exp_feat, feat_sets = load_feature_tables("exp")
    exp_all = exp_meta[["molecule_id", "eta_40_mPas", "eta_100_mPas", "nu_40_mm2s", "nu_100_mm2s", "vi_astm_d2270_table1"]].merge(
        exp_feat, left_on="molecule_id", right_on="id", how="inner"
    )
    exp_all["log10_eta40"] = np.log10(exp_all["eta_40_mPas"])
    exp_all["log10_eta100"] = np.log10(exp_all["eta_100_mPas"])

    nu_df = exp_all.dropna(subset=["nu_40_mm2s", "nu_100_mm2s"]).copy().reset_index(drop=True)
    nu_df["log10_nu40"] = np.log10(nu_df["nu_40_mm2s"])
    nu_df["log10_nu100"] = np.log10(nu_df["nu_100_mm2s"])
    nu_df["dlog10_nu"] = nu_df["log10_nu40"] - nu_df["log10_nu100"]

    vi_df = nu_df.dropna(subset=["vi_astm_d2270_table1"]).copy().reset_index(drop=True)
    vi_df["vi_normative"] = vi_df["vi_astm_d2270_table1"]

    tm_meta = pd.read_csv(DATA_DIR / "pure_alkanes_melting_point_verified.csv")
    tm_feat, _ = load_feature_tables("tm")
    tm_df = tm_meta[["molecule_id", "motif", "melting_point_C"]].merge(
        tm_feat, left_on="molecule_id", right_on="id", how="inner"
    )

    targets = {
        "log10_eta40": (exp_all.reset_index(drop=True), "log10_eta40"),
        "log10_eta100": (exp_all.reset_index(drop=True), "log10_eta100"),
        "log10_nu40": (nu_df, "log10_nu40"),
        "log10_nu100": (nu_df, "log10_nu100"),
        "dlog10_nu": (nu_df, "dlog10_nu"),
        "vi_normative": (vi_df, "vi_normative"),
        "melting_point_C": (tm_df.reset_index(drop=True), "melting_point_C"),
    }
    return targets, feat_sets


def run_groupkfold_and_conformal(
    targets: Dict[str, Tuple[pd.DataFrame, str]],
    feat_sets: Dict[str, List[str]],
) -> Tuple[pd.DataFrame, pd.DataFrame, Dict[Tuple[str, str], str], Dict[str, Tuple[str, str]]]:
    models_proto = build_models()
    ablation_rows: List[Dict[str, object]] = []
    oof_store: Dict[Tuple[str, str, str], Dict[str, np.ndarray]] = {}

    for tname, (df, tcol) in targets.items():
        y = df[tcol].to_numpy(dtype=np.float64)
        groups = df["nC"].to_numpy(dtype=np.int64)
        ids = df["id"].to_numpy(dtype=str)
        gkf = GroupKFold(n_splits=5)
        splits = list(gkf.split(df, y, groups))

        for fs_name, cols in feat_sets.items():
            X = df[cols].to_numpy(dtype=np.float64)
            for mname, proto in models_proto.items():
                yp = np.zeros(len(y), dtype=np.float64)
                lo = np.zeros(len(y), dtype=np.float64)
                hi = np.zeros(len(y), dtype=np.float64)
                fold_ids = np.zeros(len(y), dtype=np.int64)

                for fi, (tr, te) in enumerate(splits):
                    n_inner = min(4, len(np.unique(groups[tr])))
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore")
                        ccr = CrossConformalRegressor(
                            estimator=clone(proto),
                            confidence_level=0.90,
                            cv=GroupKFold(n_splits=n_inner),
                            method="plus",
                        )
                        ccr.fit_conformalize(X[tr], y[tr], groups=groups[tr])
                        p_te, int_te = ccr.predict_interval(X[te])
                    yp[te] = p_te
                    lo[te] = int_te[:, 0, 0]
                    hi[te] = int_te[:, 1, 0]
                    fold_ids[te] = fi

                m = safe_metrics(y, yp, lo, hi)
                ablation_rows.append({
                    "target": tname,
                    "n_samples": len(y),
                    "n_groups_nC": int(len(np.unique(groups))),
                    "feature_set": fs_name,
                    "n_features": len(cols),
                    "model": mname,
                    **m,
                })
                oof_store[(tname, fs_name, mname)] = {
                    "id": ids, "nC": groups, "fold": fold_ids,
                    "y_true": y, "y_pred": yp, "lo90": lo, "hi90": hi,
                }
        print(f"  [GroupKFold+MAPIE] finished target={tname} (n={len(y)})", flush=True)

    ablation_df = pd.DataFrame(ablation_rows)

    # Best model per (target, feature_set) and overall best per target (by lowest RMSE)
    best_per_t_fs: Dict[Tuple[str, str], str] = {}
    best_overall: Dict[str, Tuple[str, str]] = {}
    oof_rows: List[Dict[str, object]] = []

    for tname in targets:
        sub_t = ablation_df[ablation_df["target"] == tname]
        best_row = sub_t.sort_values("rmse").iloc[0]
        best_overall[tname] = (str(best_row["feature_set"]), str(best_row["model"]))
        for fs_name in feat_sets:
            sub = sub_t[sub_t["feature_set"] == fs_name].sort_values("rmse").iloc[0]
            bm = str(sub["model"])
            best_per_t_fs[(tname, fs_name)] = bm
            st = oof_store[(tname, fs_name, bm)]
            for i in range(len(st["id"])):
                oof_rows.append({
                    "target": tname,
                    "feature_set": fs_name,
                    "model": bm,
                    "is_best_overall": (fs_name, bm) == best_overall[tname],
                    "id": str(st["id"][i]),
                    "nC": int(st["nC"][i]),
                    "fold": int(st["fold"][i]),
                    "y_true": round(float(st["y_true"][i]), 6),
                    "y_pred": round(float(st["y_pred"][i]), 6),
                    "lo90": round(float(st["lo90"][i]), 6),
                    "hi90": round(float(st["hi90"][i]), 6),
                    "covered_90": bool(st["lo90"][i] <= st["y_true"][i] <= st["hi90"][i]),
                })

    return ablation_df, pd.DataFrame(oof_rows), best_per_t_fs, best_overall


def run_loco_and_heavy(
    targets: Dict[str, Tuple[pd.DataFrame, str]],
    feat_sets: Dict[str, List[str]],
    best_per_t_fs: Dict[Tuple[str, str], str],
) -> Tuple[pd.DataFrame, pd.DataFrame]:
    models_proto = build_models()
    loco_rows: List[Dict[str, object]] = []
    heavy_rows: List[Dict[str, object]] = []

    for tname, (df, tcol) in targets.items():
        y = df[tcol].to_numpy(dtype=np.float64)
        groups = df["nC"].to_numpy(dtype=np.int64)
        logo = LeaveOneGroupOut()
        logo_splits = list(logo.split(df, y, groups))

        # Protocol B: LOCO across all 4 feature sets (best model per (t, fs))
        # plus all 4 models on key targets (log10_nu100, dlog10_nu, vi_normative, melting_point_C)
        for fs_name, cols in feat_sets.items():
            X = df[cols].to_numpy(dtype=np.float64)
            run_models = (
                list(models_proto.keys())
                if tname in ("log10_nu100", "dlog10_nu", "vi_normative", "melting_point_C")
                else [best_per_t_fs[(tname, fs_name)]]
            )
            for mname in run_models:
                proto = models_proto[mname]
                yp = np.zeros(len(y), dtype=np.float64)
                for tr, te in logo_splits:
                    est = clone(proto)
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore")
                        est.fit(X[tr], y[tr])
                    yp[te] = est.predict(X[te])
                m = safe_metrics(y, yp)
                loco_rows.append({
                    "target": tname,
                    "n_samples": len(y),
                    "n_groups_nC": int(len(np.unique(groups))),
                    "feature_set": fs_name,
                    "model": mname,
                    "is_best_gkf_for_fs": mname == best_per_t_fs[(tname, fs_name)],
                    **m,
                })

        # Protocol C: Forward heavy-oligomer extrapolation (Train <= 28 -> Test >= 30)
        tr_mask = groups <= 28
        te_mask = groups >= 30
        if np.sum(te_mask) >= 3:
            for fs_name, cols in feat_sets.items():
                X = df[cols].to_numpy(dtype=np.float64)
                for mname, proto in models_proto.items():
                    n_inner = min(5, len(np.unique(groups[tr_mask])))
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore")
                        ccr = CrossConformalRegressor(
                            estimator=clone(proto),
                            confidence_level=0.90,
                            cv=GroupKFold(n_splits=n_inner),
                            method="plus",
                        )
                        ccr.fit_conformalize(X[tr_mask], y[tr_mask], groups=groups[tr_mask])
                        yp, yint = ccr.predict_interval(X[te_mask])
                    m = safe_metrics(y[te_mask], yp, yint[:, 0, 0], yint[:, 1, 0])
                    heavy_rows.append({
                        "target": tname,
                        "n_train_le28": int(np.sum(tr_mask)),
                        "n_test_ge30": int(np.sum(te_mask)),
                        "feature_set": fs_name,
                        "model": mname,
                        "is_best_gkf_for_fs": mname == best_per_t_fs[(tname, fs_name)],
                        **m,
                    })
        print(f"  [LOCO+C30+] finished target={tname}", flush=True)

    return pd.DataFrame(loco_rows), pd.DataFrame(heavy_rows)


def run_astm_consistency_audit(
    targets: Dict[str, Tuple[pd.DataFrame, str]],
    feat_sets: Dict[str, List[str]],
    best_overall: Dict[str, Tuple[str, str]],
) -> Tuple[pd.DataFrame, Dict[str, object]]:
    """Strict nC-held-out ASTM D2270 thermodynamic consistency audit on n=38 normative VI."""
    models_proto = build_models()
    vi_df = targets["vi_normative"][0].copy().reset_index(drop=True)
    nu_df = targets["log10_nu100"][0].copy().reset_index(drop=True)

    # Define a single shared 5-fold split on the exact nC values present in vi_df
    vi_groups = vi_df["nC"].to_numpy(dtype=np.int64)
    gkf = GroupKFold(n_splits=5)
    nC_to_fold: Dict[int, int] = {}
    for fi, (_, te) in enumerate(gkf.split(vi_df, groups=vi_groups)):
        for nc in np.unique(vi_groups[te]):
            nC_to_fold[int(nc)] = fi

    # Assign each molecule in nu_df (n=76) either to its matching vi nC fold, or -1 (always train)
    nu_folds = np.array([nC_to_fold.get(int(nc), -1) for nc in nu_df["nC"].to_numpy(dtype=np.int64)])
    vi_folds = np.array([nC_to_fold[int(nc)] for nc in vi_groups])

    def oof_predict_aligned(df: pd.DataFrame, tcol: str, fs_name: str, mname: str, df_folds: np.ndarray) -> Dict[str, float]:
        X = df[feat_sets[fs_name]].to_numpy(dtype=np.float64)
        y = df[tcol].to_numpy(dtype=np.float64)
        preds: Dict[str, float] = {}
        ids = df["id"].to_numpy(dtype=str)
        for fi in range(5):
            te_mask = df_folds == fi
            tr_mask = ~te_mask
            est = clone(models_proto[mname])
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                est.fit(X[tr_mask], y[tr_mask])
            yp = est.predict(X[te_mask])
            for mid, pv in zip(ids[te_mask], yp):
                preds[str(mid)] = float(pv)
        return preds

    fs_vi, m_vi = best_overall["vi_normative"]
    fs_40, m_40 = best_overall["log10_nu40"]
    fs_100, m_100 = best_overall["log10_nu100"]
    fs_d, m_d = best_overall["dlog10_nu"]

    p_vi_dir = oof_predict_aligned(vi_df, "vi_normative", fs_vi, m_vi, vi_folds)
    p_l40 = oof_predict_aligned(nu_df, "log10_nu40", fs_40, m_40, nu_folds)
    p_l100 = oof_predict_aligned(nu_df, "log10_nu100", fs_100, m_100, nu_folds)
    p_dlog = oof_predict_aligned(nu_df, "dlog10_nu", fs_d, m_d, nu_folds)

    rows: List[Dict[str, object]] = []
    mono_violations = 0
    for _, r in vi_df.iterrows():
        mid = str(r["id"])
        true_vi = float(r["vi_normative"])
        vi_dir = p_vi_dir[mid]

        nu40_ind = 10.0 ** p_l40[mid]
        nu100_ind = 10.0 ** p_l100[mid]
        if nu40_ind <= nu100_ind:
            mono_violations += 1
            vi_ind = float("nan")
        else:
            vi_ind = float(compute_vi_astm_d2270(nu40_ind, nu100_ind, allow_below_2_x2=True)["vi"])

        dlog_clamped = max(0.05, p_dlog[mid])
        nu100_cpl = 10.0 ** p_l100[mid]
        nu40_cpl = 10.0 ** (p_l100[mid] + dlog_clamped)
        vi_cpl = float(compute_vi_astm_d2270(nu40_cpl, nu100_cpl, allow_below_2_x2=True)["vi"])

        rows.append({
            "id": mid,
            "nC": int(r["nC"]),
            "fold": int(nC_to_fold[int(r["nC"])]),
            "nu_40_true": round(float(r["nu_40_mm2s"]), 4),
            "nu_100_true": round(float(r["nu_100_mm2s"]), 4),
            "vi_true": round(true_vi, 4),
            "vi_direct_pred": round(vi_dir, 4),
            "nu_40_ind_pred": round(nu40_ind, 4),
            "nu_100_pred": round(nu100_ind, 4),
            "vi_astm_independent": round(vi_ind, 4) if math.isfinite(vi_ind) else "",
            "dlog10_nu_pred": round(p_dlog[mid], 5),
            "nu_40_coupled_pred": round(nu40_cpl, 4),
            "vi_astm_coupled": round(vi_cpl, 4),
            "abs_diff_direct_vs_coupled": round(abs(vi_dir - vi_cpl), 4),
        })

    audit_df = pd.DataFrame(rows)
    y_true = audit_df["vi_true"].to_numpy(dtype=np.float64)
    y_dir = audit_df["vi_direct_pred"].to_numpy(dtype=np.float64)
    y_cpl = audit_df["vi_astm_coupled"].to_numpy(dtype=np.float64)
    ind_valid = audit_df["vi_astm_independent"].replace("", np.nan).astype(float).dropna()
    ind_idx = ind_valid.index.to_numpy()

    summary = {
        "n_molecules": len(audit_df),
        "best_models_used": {
            "vi_normative": {"feature_set": fs_vi, "model": m_vi},
            "log10_nu40": {"feature_set": fs_40, "model": m_40},
            "log10_nu100": {"feature_set": fs_100, "model": m_100},
            "dlog10_nu": {"feature_set": fs_d, "model": m_d},
        },
        "independent_plugin_monotonicity_violations": mono_violations,
        "metrics_vs_true_astm_vi": {
            "direct_vi": safe_metrics(y_true, y_dir),
            "astm_independent_plugin": safe_metrics(y_true[ind_idx], ind_valid.to_numpy()),
            "astm_arrhenius_coupled_plugin": safe_metrics(y_true, y_cpl),
        },
        "consistency_direct_vs_coupled": {
            "mae": round(float(mean_absolute_error(y_dir, y_cpl)), 4),
            "rmse": round(float(root_mean_squared_error(y_dir, y_cpl)), 4),
            "pearson_r": round(float(np.corrcoef(y_dir, y_cpl)[0, 1]), 4),
            "spearman_rho": round(float(spearmanr(y_dir, y_cpl).statistic), 4),
        },
    }
    return audit_df, summary


def main() -> None:
    t0 = time.perf_counter()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    targets, feat_sets = prepare_targets()
    print("Feature set sizes:", {k: len(v) for k, v in feat_sets.items()})
    print("Target sizes:", {k: len(v[0]) for k, v in targets.items()})

    print("\n=== Protocol A: 5-Fold GroupKFold (by exact nC) + MAPIE 90% Cross-Conformal ===")
    ablation_df, oof_df, best_per_t_fs, best_overall = run_groupkfold_and_conformal(targets, feat_sets)
    ablation_df.to_csv(RESULTS_DIR / "qspr_ablation_groupkfold.csv", index=False)
    oof_df.to_csv(RESULTS_DIR / "qspr_oof_predictions.csv", index=False)

    print("\n=== Protocols B & C: LOCO & Heavy-Oligomer (C30+) Extrapolation ===")
    loco_df, heavy_df = run_loco_and_heavy(targets, feat_sets, best_per_t_fs)
    loco_df.to_csv(RESULTS_DIR / "qspr_loco_extrapolation.csv", index=False)
    heavy_df.to_csv(RESULTS_DIR / "qspr_heavy_extrapolation_c30_plus.csv", index=False)

    print("\n=== Protocol D: Thermodynamic ASTM D2270 Consistency Audit ===")
    audit_df, audit_summary = run_astm_consistency_audit(targets, feat_sets, best_overall)
    audit_df.to_csv(RESULTS_DIR / "astm_vi_consistency_audit.csv", index=False)

    # Summarize best row per (target, feature_set) for easy inspection
    best_by_t_fs_table: Dict[str, Dict[str, object]] = {}
    for tname in targets:
        best_by_t_fs_table[tname] = {}
        for fs_name in feat_sets:
            row = ablation_df[
                (ablation_df["target"] == tname)
                & (ablation_df["feature_set"] == fs_name)
                & (ablation_df["model"] == best_per_t_fs[(tname, fs_name)])
            ].iloc[0]
            best_by_t_fs_table[tname][fs_name] = {
                "model": str(row["model"]),
                "rmse": float(row["rmse"]),
                "mae": float(row["mae"]),
                "r2": float(row["r2"]),
                "spearman_rho": float(row["spearman_rho"]),
                "coverage_90": float(row["coverage_90"]),
                "mean_width_90": float(row["mean_width_90"]),
            }

    phase3_summary = {
        "seed": SEED,
        "runtime_seconds": round(time.perf_counter() - t0, 2),
        "feature_set_sizes": {k: len(v) for k, v in feat_sets.items()},
        "target_sizes": {k: len(v[0]) for k, v in targets.items()},
        "ablation_runs_total": len(ablation_df),
        "best_overall_per_target": {
            t: {
                "feature_set": fs,
                "model": m,
                **best_by_t_fs_table[t][fs],  # type: ignore[dict-item]
            }
            for t, (fs, m) in best_overall.items()
        },
        "best_by_target_and_feature_set": best_by_t_fs_table,
        "astm_consistency_audit": audit_summary,
    }
    (RESULTS_DIR / "qspr_phase3_summary.json").write_text(
        json.dumps(phase3_summary, indent=2) + "\n", encoding="utf-8"
    )
    print("\n=== BEST OVERALL PER TARGET (GroupKFold) ===")
    print(json.dumps(phase3_summary["best_overall_per_target"], indent=2))
    print("\n=== ASTM CONSISTENCY SUMMARY ===")
    print(json.dumps(audit_summary, indent=2))
    print(f"\nCompleted in {phase3_summary['runtime_seconds']}s")


if __name__ == "__main__":
    main()
