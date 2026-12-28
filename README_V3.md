# VeriChem-PAO V3.7 Reproducibility Guide

Quick-start guide for reproducing and auditing the **VeriChem-PAO V3.7** package (`track12_verichem_pao_v3_7_jctc_bundle_2026-12-28.zip`).

## Verified Toolchain Versions
- **Lean:** `4.36.0` (pure `Std`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
- **Python:** `3.12.10`
- **Python packages:** `pytest 9.2.0`, `numpy 2.5.5`, `pandas 3.1.2`, `scipy 1.18.1`, `scikit-learn 1.10.0`, `xgboost 3.5.0`, `mapie 1.6.0`, `matplotlib 3.11.2`, `rdkit 2026.09.3`
- **TeX & PDF tools:** `tectonic 0.15.0` (`achemso` for `paper_v3/VeriChem_PAO_V3.tex`, standard `article` for `si_v3/VeriChem_PAO_V3_SI.tex`), `Poppler` / `pdftoppm 26.01.0`

## Fast Non-Mutating Verification Commands

Always invoke `verify_v3.sh` via `bash` (safe even if ZIP extraction strips POSIX executable bits):

```bash
# Fast hash + pytest check (replays all 236 archived certs w/ first-read duplicate-key check + audit JSONs)
bash verify_v3.sh --quick

# Full check: hashes + pytest + Lean 4.36.0 build (289 V3 theorems) & exact axiom audit
bash verify_v3.sh --check

# Complete release gate: hashes + pytest + Lean 4.36.0 + Tectonic rebuild & text-diff check
bash verify_v3.sh --paper
```

> **Warning:** Calling `bash src/v3_lean.sh <dest>` directly **deletes and recreates `<dest>`**. Always pass a disposable directory (e.g., `/tmp/v3_lean_tmp`), or let `verify_v3.sh` manage a temporary directory automatically.

## Full Regeneration (Separate From Fast Verification)

The commands above are strictly non-mutating. To regenerate derived audits, figures, or benchmark CSVs from scratch (note: regenerating `d3_certificates.jsonl` refreshes wall-clock timing floats; run only when intentionally updating archives):

```bash
python src/v3_audit_reverse_33.py          # Decoupled canonicalizer audit of 33 reverse closed-set certs
python src/v3_audit_d3_b1.py               # D3 non-W_adj B2-vs-B1 cross-check (42 cells)
python src/v3_audit_bootstrap.py           # Deterministic stratified & cluster bootstrap CIs
python src/v3_audit_renumbering.py         # Win/tie/loss + 20-seed multi-renumbering (7,200 solves)
python src/v3_audit_qspr_provenance.py     # Data-driven dual-temp density, VI, xTB & post-hoc Ipc audit
python src/v3_generate_figures.py          # Vector PDFs (fig1-fig4) + borderless TOC graphic
python src/v3_stage3_d1.py                 # D1 48-set exact enumeration
python src/v3_stage3_d2.py                 # D2 120-query biased stress test
python src/v3_eval_holdout.py              # D2_holdout 60-query synthetic holdout evaluation
python src/v3_stage3_d3.py                 # D3 12 Grade-A evaluation & 4-way sensitivity JSON
python src/v3_stage3_qspr_nested_baselines.py  # WP1/WP3 fold-internal QSPR baselines
```

## Archive Layout (Key Files)
- `lean_v3/V3*.lean` (8 files, **289** theorems) + `logs/v3_lean_ci/axioms.txt`
- `src/v3_rules.py`, `src/v3_search.py`, `src/v3_verify.py` (standalone verifier, zero imports from `v3_search.py`)
- `src/v3_audit_*.py` (5 scripts) → corresponding `results/v3/*_audit.json` & `d3_b1_crosscheck.json`
- `data/v3/` (frozen `D0/D1/D2/D2_holdout/D3` inputs & manifests)
- `results/v3/*.jsonl` (236 archived replayable certificates: `120 D2 + 60 D2_holdout + 56 D3`)
- `paper_v3/VeriChem_PAO_V3.pdf` & `si_v3/VeriChem_PAO_V3_SI.pdf` (plus `.tex`, `.bib`, vector PDF figures, borderless TOC graphic)
- `docs/V3_RULES_SPEC.md`, `docs/V3_CLAIMS_MATRIX.md`, `SHA256SUMS_V3.txt` (hashes all payload entries except itself)
