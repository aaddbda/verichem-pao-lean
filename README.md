# VeriChem-PAO V3.7 — Feedstock Identifiability & Verified Reachability of Poly-α-Olefin Carbon Skeletons

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(pure%20Std)-blue.svg)](https://github.com/leanprover/lean4)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![CI](https://github.com/aaddbda/verichem-pao-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/aaddbda/verichem-pao-lean/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25717968.svg)](https://doi.org/10.5281/zenodo.25717968)

Self-contained pure-`Std` **Lean 4.36.0** formalization, standalone certificate verifier, synthetic/literature benchmarks, and reproducibility archive for:

> Wangchaohong Ke, *"Feedstock Identifiability and Verified Reachability of Poly-α-Olefin Carbon Skeletons"* (2026, **VeriChem-PAO V3.7**).
>
> *Status: Pre-submission archival release (GitHub + Zenodo DOI staging; journal submission temporarily held pending final review).*

---

## Chinese Reading Guides / 中文导读

- **面向研究者（计算化学 / 化学信息学 / 形式化验证 / 图论）：** [`docs/guides/RESEARCHER_GUIDE_ZH.md`](docs/guides/RESEARCHER_GUIDE_ZH.md)
- **面向化学系本科生（零基础通俗导读）：** [`docs/guides/UNDERGRAD_GUIDE_ZH.md`](docs/guides/UNDERGRAD_GUIDE_ZH.md)

---

## What This Repository Proves & Audits

Given a saturated acyclic poly-α-olefin (PAO) carbon tree *G* (Δ(*G*) ≤ 4) and an exact finite multiset of linear α-olefin monomers *F* = {*L<sub>j</sub>* : *L<sub>j</sub>* ≥ 4}, **VeriChem-PAO V3.7** answers two discrete problems under the frozen rule set `v3.0-frozen` (**M** pure 1,2-insertion, **W** free chain-walking, **W<sub>adj</sub>** adjacent-walk control, **Q** restricted template coupling):

1. **Feedstock source identifiability (`T1`)**: Under pure 1,2-insertion **M**, two ordered monomer sequences (*L<sub>j</sub>* ≥ 4) produce isomorphic unlabeled trees if and only if they are identical or differ solely by swapping two carbons across the initial pair, (*a*, *b*) ↔ (*b* − 2, *a* + 2). Every preimage has size ≤ 2, and is **strictly unique** once *F* is fixed (e.g., `VL-001`: `[10, 10]` vs `[8, 12]`; fixed point `[4, 6]`).
2. **Equal-length chain-walking decomposition (`T2`)**: Exact `iff` characterization (`EqualLenWDecomp`) for **W** reachability from *F* = *L<sup>r</sup>*, paired with a fast **one-way necessary** cut-edge checker (`checkT2EqualLenW`) and a Lean-checked 10-carbon counterexample (`midJoin55`) refuting its converse. Static 4D degree counts and 9D edge-degree vectors cannot separate reachability (`Y(1,8,10)` vs `Y(1,7,11)` on `F = [10, 10]`).
3. **Certificate soundness, dichotomy & reverse peeling (`T3`, `T3d–f`)**: Independently replayable positive trace-plus-bijection certificates and negative exclusion certificates (short refutations and closed-set certificates), 480-case `:= rfl` kernel replay (**62** unique strict positive traces spanning **50** unique unlabeled trees + **322** unique count-level pre-screen rejections), necessary reverse peeling (`T3d`), conditional reverse closed-set soundness (`T3e`), and post-exhaustion walk elimination (`T3f`, `theorem_T3_post_exhaustion_walk_eliminable`).
4. **Exact quaternary step-count bridge (`T4`)**: For every legal **Q** trace with counts (*i*, *d*, *t*) of ordinary insertions, dimer couplings, and trimer couplings, *t* = *m*<sub>44</sub>, *d* + 2*t* = *n*<sub>4</sub>, and 1 + *i* + 2*d* + 3*t* = *r*, with maximum induced degree on quaternary vertices ≤ 1. Any quaternary-free (*n*<sub>4</sub> = 0) **Q** target reduces strictly to **W**.

> **Scope note:** Every `NO` ("unreachable") verdict holds strictly relative to the declared rule set *R* ∈ {**M**, **W**, **W<sub>adj</sub>**, **Q**} and feedstock multiset *F*. It never implies experimental impossibility.

---

## Pure-`Std` Lean 4.36.0 Verification Summary

All **7 V3 modules (289 theorems)** compile against **4 read-only V2 base modules (95 bundled theorems; 449 in the separate sealed V2 archive)** with Lean `4.36.0` (no Mathlib), zero warnings, zero `sorry` / `admit` / `native_decide` / `unsafe` / `implemented_by` / custom `axiom`, and strictly standard axioms `{propext, Classical.choice, Quot.sound}` audited via `V3Audit.lean` → `logs/v3_lean_ci/axioms.txt`.

| Module | Namespace | Theorems | Core Content |
| :--- | :--- | ---: | :--- |
| `lean_v3/V3Rules.lean` | `VeriChemV3Rules` | 72 | Frozen rules, conservation, *P*<sup>0</sup> cone, `checkBijection_sound` |
| `lean_v3/V3TheoremT1.lean` | `VeriChemV3T1` | 43 | **T1** `iff` classification, preimage ≤ 2, unique given *F*, `VL-001/017` |
| `lean_v3/V3TheoremT2.lean` | `VeriChemV3T2` | 60 | **T2** `EqualLenWDecomp` `iff`, `midJoin55` counterexample, *Y*-trees |
| `lean_v3/V3CertsT3.lean` | `VeriChemV3Certs` | 50 | **T3** strict/raw/closed-set certs, dichotomy, 1-WL, 9 regressions/faults |
| `lean_v3/V3TheoremT4.lean` | `VeriChemV3T4` | 25 | **T4** trace step-count bridge, Δ<sub>4</sub> ≤ 1, *n*<sub>4</sub> = 0 **Q** → **W** |
| `lean_v3/V3Replay480.lean` | `VeriChemV3Replay480` | 13 | 480-case `:= rfl` replay (62 unique strict pos + 322 unique pre-screen neg) |
| `lean_v3/V3ReversePeel.lean` | `VeriChemV3Reverse` | 26 | **T3d–f** reverse-peel, closed-set soundness, post-exhaust walk, `D22h` |
| **Total V3** | **7 modules** | **289** | Extends 4 V2 base modules (**95** bundled theorems) |

---

## Key Empirical & Audit Results

| Benchmark | Size / Scope | Key Verified Outcome |
| :--- | :--- | :--- |
| **`D0` (Dev & Migration)** | 36 dimers + 248 V2 trees + 95 **Q** | `sym_diff = 0`; 248/248 migrated; 95/95 **T4** match; 5/5 faults rejected |
| **`D1` (Exact Enumeration)** | 16 multisets, 48 sets (*r* ∈ {2, 3}) | `sym_diff = 0` on 48/48 sets; **W<sub>adj</sub>** ⊆ **W** (10/10 *r*=3 strictly separated) |
| **`D2_holdout` (Synthetic Holdout)** | 60 trees (C<sub>32</sub>–C<sub>64</sub>, no **T4** target) | `B2` vs `B1`: **−23.91%** exp. (`230 → 175`, 1.09 pp below internal 25% target); 20-seed mean **24.68% ± 1.38%** (2,400 solves, 0 disagreements) |
| **`D2` (Biased Stress Test)** | 120 trees (C<sub>38</sub>–C<sub>70</sub>, 60 hard neg.) | `B2` vs `B1`: **−49.06%** exp. (`693 → 353`); 20-seed mean **49.43% ± 1.38%** (4,800 solves, 0 disagreements); 0/520 cross-config disagreements |
| **`D3` (Literature Skeletons)** | 12 Grade-A (14 pairs, 56 certs) | `A-exp` (9) + `A-ref` (3); 0/42 non-`W_adj` `B2`-vs-`B1` disagreements; `D22h` (`US8373011B2`) admits 2 distinct verified **Q** routes (mechanism not established) |
| **`WP1/WP3` (Secondary QSPR)** | 80 η, 76 ν, 43 *T<sub>m</sub>*, 38 VI (SI) | 72/76 ν & 38/38 VI use `VDNSExpansion` densities; fold-internal `RDKit2D` filter; `Ipc` drives C<sub>30+</sub> extrapolation outliers (`VP-080` C<sub>48</sub>, `VP-079` C<sub>38</sub>) |

Standalone certificate verification (`src/v3_verify.py`) has **zero imports from `src/v3_search.py`**, rejects duplicate JSON keys, enforces per-state key whitelists and exact per-branch `reason` checks, and replays all **236 archived certificates** (`120 D2 + 60 D2_holdout + 56 D3`). A decoupled canonicalizer audit (`src/v3_audit_reverse_33.py`) independently verifies all **33** archived `reverse_closed_set_neg` certificates.

---

## Quick Non-Mutating Verification

Always invoke `verify_v3.sh` via `bash`:

```bash
# Fast archive hash + pytest suite (replays all 236 certs & audit JSONs; requires pytest + rdkit)
bash verify_v3.sh --quick

# Full check: hashes + pytest + Lean 4.36.0 build (289 V3 theorems) & exact axiom audit
bash verify_v3.sh --check

# Complete release gate: hashes + pytest + Lean 4.36.0 + Tectonic PDF rebuild & text-diff check
bash verify_v3.sh --paper
```

> **Note:** `bash src/v3_lean.sh <dest>` deletes and recreates `<dest>`. Always pass a disposable directory (e.g., `/tmp/v3_lean_tmp`), or let `verify_v3.sh` manage a temporary directory automatically. See [`README_V3.md`](README_V3.md) for exact toolchain versions and full regeneration commands.

---

## Repository Layout

- `lean_v3/` — 7 pure-`Std` Lean 4.36.0 theorem modules (`289` theorems), `V3Audit.lean`, and `lean-toolchain`
- `lean/` — 4 minimal read-only V2 base modules (`Core`, `Polytope`, `Catalysis`, `SubPolytopes`; `95` theorems)
- `logs/v3_lean_ci/axioms.txt` — Reference `#print axioms` output for all `289` V3 theorems
- `src/` — Rule engine (`v3_rules.py`), search solver (`v3_search.py`), standalone verifier (`v3_verify.py`), 5 audit scripts (`v3_audit_*.py`), and benchmark generators
- `data/v3/` & `data/raw/v3_d3/` — Frozen `D0/D1/D2/D2_holdout/D3` inputs, manifests, and archived OA XML/CC-BY figures
- `results/v3/` — 236 archived JSONL certificates and all summary/audit JSON & CSV tables
- `tests/test_v3_*.py` — Stage 1–4 verification and regression test suite
- `paper_v3/` & `si_v3/` — Main ACS *JCTC* (`achemso`) manuscript (`VeriChem_PAO_V3.pdf`, 21 pp), Supporting Information (`VeriChem_PAO_V3_SI.pdf`, 10 pp), `.tex`, `.bib`, vector PDF figures, and TOC graphic
- `docs/V3_RULES_SPEC.md`, `docs/V3_CLAIMS_MATRIX.md` — Frozen rule specification and claims-to-evidence ledger
- `docs/guides/` — Chinese reading guides for researchers and chemistry undergraduates
- `SHA256SUMS_V3.txt` — Full SHA-256 manifest covering all 112 V3.7 archive payload files

---

## Citation & License

- Code, formalizations, and data are licensed under the **Apache License 2.0** (`LICENSE`).
- See [`CITATION.cff`](CITATION.cff) for structured citation metadata.
  - **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25717968`](https://doi.org/10.5281/zenodo.25717968)
  - **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25717969`](https://doi.org/10.5281/zenodo.25717969)
- Author: Wangchaohong Ke (`kewangchaohong@gmail.com`, ORCID: [0009-0005-2875-719X](https://orcid.org/0009-0005-2875-719X)), School of Chemistry and Molecular Engineering, East China University of Science and Technology (ECUST).
