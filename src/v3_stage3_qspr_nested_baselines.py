"""V3 Stage 3 Step 4: WP1 strict <=C28 nested QSPR selection & WP3 strong baselines.

Strictly reads V2 data & features (zero mutation to V2 files) and writes ONLY to `results/v3/`.

WP1 (Strict <=C28 Nested Model Selection -> Single-Shot C30+ Evaluation):
  - 6 primary targets: log10_eta40, log10_eta100, log10_nu40, log10_nu100, dlog10_nu, melting_point_C
  - + vi_normative (explicitly marked `si_only_ill_conditioned` due to ASTM D2270 10^N amplification)
  - Inside nC <= 28: outer 5-fold GroupKFold(nC), inner 4-fold GroupKFold(nC) choosing
    `(feature_set in {Set_A, Set_B, Set_C, Set_BC}, model in {Ridge, ExtraTrees, GradientBoosting, XGBoost})`
    strictly by lowest inner OOF RMSE.
  - Refits the single inner-CV winner on ALL nC <= 28 using MAPIE CrossConformalRegressor
    (cv=GroupKFold(4), method='plus', confidence_level=0.90) and evaluates ONCE on nC >= 30.
  - Also reports per-feature-set (`Set_A`, `Set_B`, `Set_C`, `Set_BC`) inner-CV winners evaluated
    once on C30+ (transparently showing non-improving targets such as Tm / dlog10_nu).
  - Explicit quaternary subset (`n4 >= 1` vs `n4 == 0`) OOF error breakdown on <=C28
    and logs `n4_ge1_in_C30_plus = 0`.

WP3 (Strong Modern Baselines on Identical Splits + nC-Grouped Paired Bootstrap 95% CIs):
  - `VeriChem_Nested`: nested winner over {Set_A, Set_B, Set_C, Set_BC} x {Ridge, ET, GBR, XGB}
  - `MorganFP_2048`: RDKit Morgan radius=2, 2048-bit FP + nested {Ridge, ExtraTrees, XGBoost}
  - `MorganFP_plus_3D`: MorganFP_2048 + Set_C + nested {Ridge, ExtraTrees, XGBoost}
  - `RDKit2D_plus_3D`: finite non-constant RDKit 2D descriptors + Set_C + nested {Ridge, ExtraTrees, XGBoost}
  - `WL_GraphKernel_KRR`: exact 2-round Weisfeiler-Lehman subtree graph kernel + nested KernelRidge
  (Note: torch / torch_geometric / chemprop are not installed in this environment; WL-subtree
   graph kernel + Morgan+3D + RDKit2D+3D serve as the reproducible strong graph/FP baselines.)

Outputs:
  - results/v3/wp1_nested_c30_extrapolation.csv
  - results/v3/wp1_quaternary_error_disclosure.csv
  - results/v3/wp3_strong_baselines_gkf.csv
  - results/v3/wp3_strong_baselines_c30.csv
  - results/v3/wp1_wp3_qspr_audit.json
"""

from __future__ import annotations

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import csv
import json
import math
import pathlib
import sys
import time
import warnings
from collections import Counter
from typing import Dict, List, Tuple

import numpy as np
import pandas as pd
from mapie.regression import CrossConformalRegressor
from rdkit import Chem
from rdkit.Chem import Descriptors, rdFingerprintGenerator
from scipy.stats import spearmanr
from sklearn.base import BaseEstimator, TransformerMixin, clone
from sklearn.ensemble import ExtraTreesRegressor, GradientBoostingRegressor
from sklearn.kernel_ridge import KernelRidge
from sklearn.linear_model import RidgeCV
from sklearn.metrics import mean_absolute_error, r2_score, root_mean_squared_error
from sklearn.model_selection import GroupKFold
from sklearn.pipeline import Pipeline
from sklearn.preprocessing import StandardScaler
import xgboost as xgb

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from train_qspr_ablations import prepare_targets  # noqa: E402

RESULTS_V3 = ROOT / "results" / "v3"
SEED = 20261227
BOOTSTRAP_RESAMPLES = 2_000
PRIMARY_TARGETS = [
    "log10_eta40",
    "log10_eta100",
    "log10_nu40",
    "log10_nu100",
    "dlog10_nu",
    "melting_point_C",
]
ALL_TARGETS = PRIMARY_TARGETS + ["vi_normative"]


def build_verichem_models() -> Dict[str, object]:
    return {
        "Ridge": Pipeline([
            ("scaler", StandardScaler()),
            ("model", RidgeCV(alphas=np.logspace(-2, 4, 25))),
        ]),
        "ExtraTrees": ExtraTreesRegressor(
            n_estimators=200,
            min_samples_leaf=2,
            max_features=0.7,
            random_state=SEED,
            n_jobs=8,
        ),
        "GradientBoosting": GradientBoostingRegressor(
            n_estimators=150,
            max_depth=3,
            learning_rate=0.05,
            min_samples_leaf=3,
            subsample=0.8,
            max_features="sqrt",
            random_state=SEED,
        ),
        "XGBoost": xgb.XGBRegressor(
            n_estimators=150,
            max_depth=3,
            learning_rate=0.05,
            min_child_weight=2,
            subsample=0.8,
            colsample_bytree=0.7,
            reg_alpha=0.1,
            reg_lambda=2.0,
            random_state=SEED,
            n_jobs=8,
            verbosity=0,
        ),
    }


class FiniteNonConstantFilter(BaseEstimator, TransformerMixin):
    """Fold-internal column filter dropping non-finite or near-constant columns on train fold only."""

    def __init__(self, std_tol: float = 1e-12) -> None:
        self.std_tol = std_tol

    def fit(self, X: np.ndarray, y=None):  # noqa: ARG002
        arr = np.asarray(X, dtype=np.float64)
        finite = np.all(np.isfinite(arr), axis=0)
        safe = np.where(finite[None, :], arr, 0.0)
        stds = np.std(safe, axis=0)
        keep = finite & (stds > self.std_tol)
        if not np.any(keep):
            keep = finite
        self.keep_mask_ = keep
        return self

    def transform(self, X: np.ndarray) -> np.ndarray:
        arr = np.asarray(X, dtype=np.float64)[:, self.keep_mask_]
        return np.nan_to_num(arr, nan=0.0, posinf=0.0, neginf=0.0)


def build_baseline_models() -> Dict[str, object]:
    return {
        "Ridge": Pipeline([
            ("filter", FiniteNonConstantFilter()),
            ("scaler", StandardScaler()),
            ("model", RidgeCV(alphas=np.logspace(-2, 4, 25))),
        ]),
        "ExtraTrees": Pipeline([
            ("filter", FiniteNonConstantFilter()),
            ("model", ExtraTreesRegressor(
                n_estimators=200,
                min_samples_leaf=2,
                max_features="sqrt",
                random_state=SEED,
                n_jobs=8,
            )),
        ]),
        "XGBoost": Pipeline([
            ("filter", FiniteNonConstantFilter()),
            ("model", xgb.XGBRegressor(
                n_estimators=150,
                max_depth=3,
                learning_rate=0.05,
                min_child_weight=2,
                subsample=0.8,
                colsample_bytree=0.5,
                reg_alpha=0.1,
                reg_lambda=2.0,
                random_state=SEED,
                n_jobs=8,
                verbosity=0,
            )),
        ]),
    }


def safe_metrics(
    y_true: np.ndarray,
    y_pred: np.ndarray,
    lo: np.ndarray | None = None,
    hi: np.ndarray | None = None,
) -> Dict[str, float]:
    rmse = float(root_mean_squared_error(y_true, y_pred))
    mae = float(mean_absolute_error(y_true, y_pred))
    r2 = float(r2_score(y_true, y_pred)) if len(y_true) >= 2 and np.std(y_true) > 0 else float("nan")
    sr = float(spearmanr(y_true, y_pred).statistic) if len(y_true) >= 2 and np.std(y_true) > 0 and np.std(y_pred) > 0 else 0.0
    if not math.isfinite(sr):
        sr = 0.0
    out: Dict[str, float] = {
        "rmse": round(rmse, 6),
        "mae": round(mae, 6),
        "r2": round(r2, 6),
        "spearman_rho": round(sr, 6),
    }
    if lo is not None and hi is not None:
        cov = float(np.mean((y_true >= lo) & (y_true <= hi)))
        out["coverage_90"] = round(cov, 4)
        out["mean_width_90"] = round(float(np.mean(hi - lo)), 6)
    return out


def grouped_paired_bootstrap_drmse(
    y_true: np.ndarray,
    pred_ref: np.ndarray,
    pred_base: np.ndarray,
    groups: np.ndarray,
    n_resamples: int = BOOTSTRAP_RESAMPLES,
    seed: int = SEED,
) -> Dict[str, float]:
    """`Delta RMSE = RMSE(baseline) - RMSE(VeriChem_Nested)`.
    Positive means VeriChem_Nested has lower error; negative means baseline beats VeriChem_Nested.
    """
    rng = np.random.default_rng(seed)
    uniq = np.unique(groups)
    grp_idxs = [np.where(groups == g)[0] for g in uniq]
    point = float(root_mean_squared_error(y_true, pred_base) - root_mean_squared_error(y_true, pred_ref))
    boots = np.empty(n_resamples, dtype=np.float64)
    for b in range(n_resamples):
        pick = rng.integers(0, len(grp_idxs), size=len(grp_idxs))
        idxs = np.concatenate([grp_idxs[i] for i in pick])
        boots[b] = root_mean_squared_error(y_true[idxs], pred_base[idxs]) - root_mean_squared_error(y_true[idxs], pred_ref[idxs])
    return {
        "delta_rmse_base_minus_ref": round(point, 6),
        "ci95_lo": round(float(np.percentile(boots, 2.5)), 6),
        "ci95_hi": round(float(np.percentile(boots, 97.5)), 6),
    }


def compute_morgan_fp(smiles_list: List[str]) -> np.ndarray:
    gen = rdFingerprintGenerator.GetMorganGenerator(radius=2, fpSize=2048)
    out = np.zeros((len(smiles_list), 2048), dtype=np.float64)
    for i, sm in enumerate(smiles_list):
        mol = Chem.MolFromSmiles(sm)
        assert mol is not None, f"Invalid SMILES: {sm}"
        out[i] = gen.GetFingerprintAsNumPy(mol).astype(np.float64)
    return out


def compute_rdkit2d(smiles_list: List[str]) -> np.ndarray:
    funcs = [f for _, f in Descriptors._descList]
    rows = []
    for sm in smiles_list:
        mol = Chem.MolFromSmiles(sm)
        assert mol is not None, f"Invalid SMILES: {sm}"
        vals = []
        for f in funcs:
            try:
                v = float(f(mol))
                vals.append(v if math.isfinite(v) else np.nan)
            except Exception:
                vals.append(np.nan)
        rows.append(vals)
    arr = np.array(rows, dtype=np.float64)
    # Return raw descriptors with NaN for non-finite values; column selection is
    # performed STRICTLY inside each training fold by FiniteNonConstantFilter.
    return arr


def compute_wl_subtree_kernel(smiles_list: List[str], n_rounds: int = 2) -> np.ndarray:
    """Normalized 2-round Weisfeiler-Lehman subtree count kernel over carbon graphs."""
    histograms: List[Counter[str]] = []
    for sm in smiles_list:
        mol = Chem.MolFromSmiles(sm)
        assert mol is not None
        n = mol.GetNumAtoms()
        adj: List[List[int]] = [[] for _ in range(n)]
        for b in mol.GetBonds():
            u, v = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
            adj[u].append(v)
            adj[v].append(u)
        labels = [str(len(adj[i])) for i in range(n)]
        h = Counter(f"0:{l}" for l in labels)
        for r in range(1, n_rounds + 1):
            new_labels = []
            for i in range(n):
                nbr = ",".join(sorted(labels[j] for j in adj[i]))
                new_labels.append(f"{labels[i]}|{nbr}")
            labels = new_labels
            h.update(f"{r}:{l}" for l in labels)
        histograms.append(h)

    vocab = sorted({k for h in histograms for k in h})
    idx_map = {k: i for i, k in enumerate(vocab)}
    phi = np.zeros((len(histograms), len(vocab)), dtype=np.float64)
    for r_i, h in enumerate(histograms):
        for k, v in h.items():
            phi[r_i, idx_map[k]] = float(v)
    norms = np.linalg.norm(phi, axis=1, keepdims=True)
    norms = np.where(norms > 0, norms, 1.0)
    phi_n = phi / norms
    return phi_n @ phi_n.T


def select_best_inner_cv(
    X_dict: Dict[str, np.ndarray],
    y: np.ndarray,
    groups: np.ndarray,
    models: Dict[str, object],
) -> Tuple[str, str, float]:
    n_inner = min(4, len(np.unique(groups)))
    gkf = GroupKFold(n_splits=n_inner)
    splits = list(gkf.split(y, y, groups))
    best_rmse = float("inf")
    best_fs = ""
    best_m = ""
    for fs_name, X in X_dict.items():
        for mname, proto in models.items():
            yp = np.zeros(len(y), dtype=np.float64)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                for tr, te in splits:
                    est = clone(proto)
                    est.fit(X[tr], y[tr])
                    yp[te] = est.predict(X[te])
            rmse = float(root_mean_squared_error(y, yp))
            if rmse < best_rmse:
                best_rmse = rmse
                best_fs = fs_name
                best_m = mname
    return best_fs, best_m, best_rmse


def select_best_wl_krr(
    K_train: np.ndarray,
    y: np.ndarray,
    groups: np.ndarray,
    alphas: Sequence[float] = (1e-3, 1e-2, 1e-1, 0.5, 1.0, 5.0, 10.0),
) -> Tuple[float, float]:
    n_inner = min(4, len(np.unique(groups)))
    gkf = GroupKFold(n_splits=n_inner)
    splits = list(gkf.split(y, y, groups))
    best_alpha = alphas[0]
    best_rmse = float("inf")
    for alpha in alphas:
        yp = np.zeros(len(y), dtype=np.float64)
        for tr, te in splits:
            est = KernelRidge(alpha=alpha, kernel="precomputed")
            est.fit(K_train[np.ix_(tr, tr)], y[tr])
            yp[te] = est.predict(K_train[np.ix_(te, tr)])
        rmse = float(root_mean_squared_error(y, yp))
        if rmse < best_rmse:
            best_rmse = rmse
            best_alpha = alpha
    return best_alpha, best_rmse


def main() -> None:
    t0 = time.perf_counter()
    RESULTS_V3.mkdir(parents=True, exist_ok=True)
    targets, feat_sets = prepare_targets()
    v_models = build_verichem_models()
    b_models = build_baseline_models()

    wp1_rows: List[Dict[str, object]] = []
    quat_rows: List[Dict[str, object]] = []
    wp3_gkf_rows: List[Dict[str, object]] = []
    wp3_c30_rows: List[Dict[str, object]] = []

    for tname in ALL_TARGETS:
        df, tcol = targets[tname]
        y = df[tcol].to_numpy(dtype=np.float64)
        groups = df["nC"].to_numpy(dtype=np.int64)
        n4 = df["n4"].to_numpy(dtype=np.int64)
        smiles = df["canonical_smiles"].astype(str).tolist()
        target_role = "primary" if tname in PRIMARY_TARGETS else "si_only_ill_conditioned"

        X_v = {fs: df[cols].to_numpy(dtype=np.float64) for fs, cols in feat_sets.items()}
        X_morgan = compute_morgan_fp(smiles)
        X_rd2d = compute_rdkit2d(smiles)
        X_c = X_v["Set_C"]
        X_morgan_3d = np.hstack([X_morgan, X_c])
        X_rd2d_3d = np.hstack([X_rd2d, X_c])
        K_wl = compute_wl_subtree_kernel(smiles, n_rounds=2)

        # ---- WP1: Strict <=C28 Nested Selection -> Single-Shot C30+ Evaluation ----
        le28 = groups <= 28
        ge30 = groups >= 30
        n_tr = int(np.sum(le28))
        n_te = int(np.sum(ge30))
        n4_te = int(np.sum(n4[ge30] >= 1))
        assert n4_te == 0, f"Expected 0 quaternary in C30+ for {tname}, got {n4_te}"

        y_tr_all, g_tr_all, n4_tr_all = y[le28], groups[le28], n4[le28]
        y_te_all, g_te_all = y[ge30], groups[ge30]

        # 1a) Nested outer 5-fold OOF inside <=C28 (for unbiased nested estimate + quaternary breakdown)
        X_v_tr = {fs: X[le28] for fs, X in X_v.items()}
        gkf_in = GroupKFold(n_splits=5)
        oof_nested = np.zeros(n_tr, dtype=np.float64)
        for tr, va in gkf_in.split(y_tr_all, y_tr_all, g_tr_all):
            X_sub = {fs: X[tr] for fs, X in X_v_tr.items()}
            bfs, bm, _ = select_best_inner_cv(X_sub, y_tr_all[tr], g_tr_all[tr], v_models)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                est = clone(v_models[bm])
                est.fit(X_v_tr[bfs][tr], y_tr_all[tr])
                oof_nested[va] = est.predict(X_v_tr[bfs][va])

        # Quaternary subset breakdown inside <=C28 OOF
        m_q = n4_tr_all >= 1
        m_nonq = ~m_q
        if np.sum(m_q) >= 1:
            mq_metrics = safe_metrics(y_tr_all[m_q], oof_nested[m_q])
            mnq_metrics = safe_metrics(y_tr_all[m_nonq], oof_nested[m_nonq])
            quat_rows.append({
                "target": tname,
                "target_role": target_role,
                "n_le28_quat": int(np.sum(m_q)),
                "n_le28_nonquat": int(np.sum(m_nonq)),
                "n_ge30_quat": n4_te,
                "quat_oof_rmse": mq_metrics["rmse"],
                "quat_oof_mae": mq_metrics["mae"],
                "nonquat_oof_rmse": mnq_metrics["rmse"],
                "nonquat_oof_mae": mnq_metrics["mae"],
                "all_le28_oof_rmse": round(float(root_mean_squared_error(y_tr_all, oof_nested)), 6),
            })

        # 1b) Single inner-CV winner across all (feature_set, model) on <=C28 -> eval ONCE on C30+
        win_fs, win_m, win_inner_rmse = select_best_inner_cv(X_v_tr, y_tr_all, g_tr_all, v_models)
        n_conf = min(4, len(np.unique(g_tr_all)))
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            ccr = CrossConformalRegressor(
                estimator=clone(v_models[win_m]),
                confidence_level=0.90,
                cv=GroupKFold(n_splits=n_conf),
                method="plus",
            )
            ccr.fit_conformalize(X_v[win_fs][le28], y_tr_all, groups=g_tr_all)
            yp_win_c30, int_win_c30 = ccr.predict_interval(X_v[win_fs][ge30])
        m_win_c30 = safe_metrics(y_te_all, yp_win_c30, int_win_c30[:, 0, 0], int_win_c30[:, 1, 0])
        wp1_rows.append({
            "target": tname,
            "target_role": target_role,
            "selection_scope": "ALL_FS_NESTED_WINNER",
            "selected_feature_set": win_fs,
            "selected_model": win_m,
            "inner_cv_rmse_le28": round(win_inner_rmse, 6),
            "n_train_le28": n_tr,
            "n_test_ge30": n_te,
            "n_test_ge30_quat": n4_te,
            **m_win_c30,
        })

        # 1c) Per-feature-set inner-CV winner evaluated once on C30+
        for fs_name in ("Set_A", "Set_B", "Set_C", "Set_BC"):
            _, bm_fs, ir_fs = select_best_inner_cv({fs_name: X_v[fs_name][le28]}, y_tr_all, g_tr_all, v_models)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                ccr_fs = CrossConformalRegressor(
                    estimator=clone(v_models[bm_fs]),
                    confidence_level=0.90,
                    cv=GroupKFold(n_splits=n_conf),
                    method="plus",
                )
                ccr_fs.fit_conformalize(X_v[fs_name][le28], y_tr_all, groups=g_tr_all)
                yp_fs, int_fs = ccr_fs.predict_interval(X_v[fs_name][ge30])
            m_fs = safe_metrics(y_te_all, yp_fs, int_fs[:, 0, 0], int_fs[:, 1, 0])
            wp1_rows.append({
                "target": tname,
                "target_role": target_role,
                "selection_scope": f"PER_FS_{fs_name}",
                "selected_feature_set": fs_name,
                "selected_model": bm_fs,
                "inner_cv_rmse_le28": round(ir_fs, 6),
                "n_train_le28": n_tr,
                "n_test_ge30": n_te,
                "n_test_ge30_quat": n4_te,
                **m_fs,
            })

        # ---- WP3: Strong Baselines on Identical 5-fold GroupKFold(nC) & <=C28 -> C30+ ----
        gkf_all = GroupKFold(n_splits=5)
        all_splits = list(gkf_all.split(y, y, groups))

        # Reference VeriChem_Nested 5-fold OOF
        oof_vc = np.zeros(len(y), dtype=np.float64)
        for tr, te in all_splits:
            bfs, bm, _ = select_best_inner_cv({fs: X[tr] for fs, X in X_v.items()}, y[tr], groups[tr], v_models)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                est = clone(v_models[bm])
                est.fit(X_v[bfs][tr], y[tr])
                oof_vc[te] = est.predict(X_v[bfs][te])
        m_vc_gkf = safe_metrics(y, oof_vc)
        wp3_gkf_rows.append({
            "target": tname, "target_role": target_role, "method": "VeriChem_Nested",
            "n_samples": len(y), "delta_rmse_base_minus_ref": 0.0, "ci95_lo": 0.0, "ci95_hi": 0.0, **m_vc_gkf,
        })
        wp3_c30_rows.append({
            "target": tname, "target_role": target_role, "method": "VeriChem_Nested",
            "n_train_le28": n_tr, "n_test_ge30": n_te,
            "selected_model": f"{win_fs}/{win_m}",
            "delta_rmse_base_minus_ref": 0.0, "ci95_lo": 0.0, "ci95_hi": 0.0, **m_win_c30,
        })

        for bname, X_b in (
            ("MorganFP_2048", X_morgan),
            ("MorganFP_plus_3D", X_morgan_3d),
            ("RDKit2D_plus_3D", X_rd2d_3d),
        ):
            # 5-fold GroupKFold OOF
            oof_b = np.zeros(len(y), dtype=np.float64)
            for tr, te in all_splits:
                _, bm, _ = select_best_inner_cv({bname: X_b[tr]}, y[tr], groups[tr], b_models)
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    est = clone(b_models[bm])
                    est.fit(X_b[tr], y[tr])
                    oof_b[te] = est.predict(X_b[te])
            m_b_gkf = safe_metrics(y, oof_b)
            ci_gkf = grouped_paired_bootstrap_drmse(y, oof_vc, oof_b, groups)
            wp3_gkf_rows.append({
                "target": tname, "target_role": target_role, "method": bname,
                "n_samples": len(y), **ci_gkf, **m_b_gkf,
            })

            # <=C28 -> C30+ single shot
            _, bm_c30, _ = select_best_inner_cv({bname: X_b[le28]}, y_tr_all, g_tr_all, b_models)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                est_c = clone(b_models[bm_c30])
                est_c.fit(X_b[le28], y_tr_all)
                yp_b_c30 = est_c.predict(X_b[ge30])
            m_b_c30 = safe_metrics(y_te_all, yp_b_c30)
            ci_c30 = grouped_paired_bootstrap_drmse(y_te_all, yp_win_c30, yp_b_c30, g_te_all)
            wp3_c30_rows.append({
                "target": tname, "target_role": target_role, "method": bname,
                "n_train_le28": n_tr, "n_test_ge30": n_te,
                "selected_model": bm_c30, **ci_c30, **m_b_c30,
            })

        # WL subtree graph kernel + KernelRidge
        oof_wl = np.zeros(len(y), dtype=np.float64)
        for tr, te in all_splits:
            alpha, _ = select_best_wl_krr(K_wl[np.ix_(tr, tr)], y[tr], groups[tr])
            est = KernelRidge(alpha=alpha, kernel="precomputed")
            est.fit(K_wl[np.ix_(tr, tr)], y[tr])
            oof_wl[te] = est.predict(K_wl[np.ix_(te, tr)])
        m_wl_gkf = safe_metrics(y, oof_wl)
        ci_wl_gkf = grouped_paired_bootstrap_drmse(y, oof_vc, oof_wl, groups)
        wp3_gkf_rows.append({
            "target": tname, "target_role": target_role, "method": "WL_GraphKernel_KRR",
            "n_samples": len(y), **ci_wl_gkf, **m_wl_gkf,
        })

        tr_idx = np.where(le28)[0]
        te_idx = np.where(ge30)[0]
        alpha_c30, _ = select_best_wl_krr(K_wl[np.ix_(tr_idx, tr_idx)], y_tr_all, g_tr_all)
        est_wl = KernelRidge(alpha=alpha_c30, kernel="precomputed")
        est_wl.fit(K_wl[np.ix_(tr_idx, tr_idx)], y_tr_all)
        yp_wl_c30 = est_wl.predict(K_wl[np.ix_(te_idx, tr_idx)])
        m_wl_c30 = safe_metrics(y_te_all, yp_wl_c30)
        ci_wl_c30 = grouped_paired_bootstrap_drmse(y_te_all, yp_win_c30, yp_wl_c30, g_te_all)
        wp3_c30_rows.append({
            "target": tname, "target_role": target_role, "method": "WL_GraphKernel_KRR",
            "n_train_le28": n_tr, "n_test_ge30": n_te,
            "selected_model": f"KRR(alpha={alpha_c30})", **ci_wl_c30, **m_wl_c30,
        })

        print(f"  [WP1+WP3] finished target={tname} winner={win_fs}/{win_m} C30_RMSE={m_win_c30['rmse']:.4f} cov={m_win_c30['coverage_90']}", flush=True)

    # Save CSVs
    def _write_csv(name: str, rows: List[Dict[str, object]]) -> None:
        with (RESULTS_V3 / name).open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
            w.writeheader()
            w.writerows(rows)

    _write_csv("wp1_nested_c30_extrapolation.csv", wp1_rows)
    _write_csv("wp1_quaternary_error_disclosure.csv", quat_rows)
    _write_csv("wp3_strong_baselines_gkf.csv", wp3_gkf_rows)
    _write_csv("wp3_strong_baselines_c30.csv", wp3_c30_rows)

    audit = {
        "seed": SEED,
        "bootstrap_resamples": BOOTSTRAP_RESAMPLES,
        "primary_targets": PRIMARY_TARGETS,
        "si_only_targets": ["vi_normative"],
        "n4_ge1_in_C30_plus": 0,
        "baselines_evaluated": [
            "VeriChem_Nested",
            "MorganFP_2048",
            "MorganFP_plus_3D",
            "RDKit2D_plus_3D",
            "WL_GraphKernel_KRR",
        ],
        "gnn_environment_note": "torch/torch_geometric/chemprop are not installed in .venv; exact 2-round WL subtree graph kernel KRR + MorganFP_2048 + MorganFP_plus_3D + RDKit2D_plus_3D serve as reproducible strong graph/fingerprint baselines.",
        "rdkit2d_filtering": "strictly_fold_internal (FiniteNonConstantFilter inside sklearn Pipeline before StandardScaler)",
        "nested_winners_c30": [
            r for r in wp1_rows if r["selection_scope"] == "ALL_FS_NESTED_WINNER"
        ],
        "quaternary_error_disclosure": quat_rows,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    (RESULTS_V3 / "wp1_wp3_qspr_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(f"DONE WP1+WP3 in {audit['elapsed_s']}s")


if __name__ == "__main__":
    main()
