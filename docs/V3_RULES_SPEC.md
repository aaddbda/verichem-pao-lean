# VeriChem-PAO V3.0 Frozen Rules Specification (`v3.0-frozen`)

**Status:** Updated to V3.7 (all `v3.0-frozen` rewrite semantics preserved; Lean `289` theorems incl. `theorem_T3_post_exhaustion_walk_eliminable`, per-branch reason hardening in `src/v3_verify.py`, strict bool/str & `W_adj` `B0` pure-screen hardening in `solve_v3_query`, canonicalizer-decoupled `reverse33_structural_audit.json`, 20-seed `renumbering_sensitivity_audit.json`, data-driven dual-temp & separate-`Ipc` `qspr_provenance_audit.json`, and 4-way `D3` sensitivity finalized), 2026-12-28  
**Reference Implementation:** `src/v3_rules.py` (rules & Entry-1 trace checker); `src/v3_verify.py` (standalone Entry-2 certificate verifier, zero imports from `src/v3_search.py`)  
**V2 Compatibility:** All V2 files (`SHA256SUMS.txt`, `track12_verichem_pao_review_bundle_v2_2026-12-27.zip`) remain strictly untouched.

---

## 1. Problem Formulation & Two Strictly Separated Entry Points

The V3 core question is:

> Given an unlabeled, connected, acyclic simple carbon tree $G$ ($\Delta(G) \le 4$), a feedstock multiset $F$ (all $L_j \ge 4$, preserving multiplicities), and a declared rule version $R \in \{\mathrm{M}, \mathrm{W}, \mathrm{W}_{\mathrm{adj}}, \mathrm{Q}\}$, determine whether $G$ is reachable from $F$ under $R$ (emitting an independently checkable **positive bijection certificate** or **negative exclusion certificate**).

All "unreachable" verdicts apply **exclusively** within the declared rule set $R$ and feedstock multiset $F$ — never as claims of experimental impossibility.

- **Entry 1 — Trace Audit (`verify_trace_v3`):** Checks whether a submitted synthesis trace, declared monomer count, feedstock multiset $F$, rule set $R$, and explicit vertex bijection $\pi$ faithfully construct a tree isomorphic to $G$ (`YES` / `NO` + exact reason code).
- **Entry 2 — Target-Graph Reachability Search (`src/v3_search.py`):** Takes only `(n, edges, F, R)` without any supplied trace, returning `YES` (+ positive bijection cert), `NO` (+ short or inductive-closed-set exclusion cert), `UNKNOWN` (+ budget/timeout/`verify_failed` reason; unified across all regimes when `max_expansions <= 0` or `timeout_s <= 0`), or `INVALID` (unknown/non-str mode or regime, non-bool `use_t*` flag, or malformed/non-integer tree or feedstock; strict non-boolean `int` validation enforced). Single monomers (`r = 1`, `L >= 4` linear path) return replayable `YES` under `M`, `W`, `W_adj`, and `Q`; branched single-monomer targets return verified `short_neg_B0` (`monomerNotLinear`). Under `mode="B0"`, `W_adj` executes the shared pure `B0` screen (returning `UNKNOWN/b0_passed` if it passes); under `B1`/`B2`, `W_adj` routes directly to `solve_forward_bfs` preserving adjacent-only `chainWalk` transitions. Every definitive `YES`/`NO` exit runs `verify_v3_certificate` and re-checks the remaining time budget; failure or timeout converts the exit to `UNKNOWN` rather than returning an unverified definitive verdict.

---

## 2. State Space & Frozen Rule Sets (`M`, `W`, `W_adj`, `Q`)

A state is a 6-tuple $s = (T, \mathrm{site}, F_{\mathrm{rem}}, r_{\mathrm{used}}, R, \mathrm{closed})$, where:
- $T$ is a rooted well-formed tetravalent `CarbonTree`;
- $\mathrm{site} \in V(T)$ is the active metal-bound carbon;
- $F_{\mathrm{rem}}$ is the remaining unconsumed feedstock multiset (sorted ascending);
- $r_{\mathrm{used}}$ is the count of monomers consumed so far ($r_{\mathrm{used}} + |F_{\mathrm{rem}}| = |F|$);
- $\mathrm{closed} \in \{\mathrm{false}, \mathrm{true}\}$ tracks terminal hydrogenation.

**Initialization (`init_v3`):** Picks $L_0 \in F$ ($L_0 \ge 4$), deducts one copy of $L_0$, initializes `linearChain(L0)`, sets $\mathrm{site} = 0$ (`init12`) or $\mathrm{site} = 1$ (`init21`; forbidden in `M`), $r_{\mathrm{used}} = 1$, $\mathrm{closed} = \mathrm{false}$.

| Rule | Allowed Operations | Strict Preconditions & Boundaries |
| :--- | :--- | :--- |
| **`M`** (pure 1,2-insertion) | `init12`, `insert12(L)`, `hydrogenate` | `insert12(L)` deducts `L` from $F_{\mathrm{rem}}$ and requires `deg(site) == 1`; metal moves to new terminal carbon. |
| **`W`** (free chain-walking) | `M` + `init21`, `insert21(L)`, `chainWalk(u)` | Both insertions require `deg(site) <= 2`; `chainWalk(u)` jumps to any $u$ with `deg(u) <= 2`. |
| **`W_adj`** (adjacent-walk control) | Same as `W`, restricting `chainWalk(u)` | Requires `(site, u)` to be an edge of $T$ or an in-place no-op `u == site` (which leaves state and reachable tree set unchanged; sensitivity control for Stage 3). |
| **`Q`** (restricted template coupling) | `W` + `coupleDimer(L1, L2)`, `coupleTrimer(L1, L2, L3)` | Deducts `{L1, L2}` or `{L1, L2, L3}` with multiplicity from $F_{\mathrm{rem}}$; uses **only** approved rooted templates `mixedDimer` / `trimerQuatMacromonomer` (arbitrary bare `CarbonTree` fragments **strictly forbidden**). Pre-coupling guard: `deg(site) <= 2` if $r_{\mathrm{used}} = 1$, else `deg(site) <= 3`. Attaches template root `0`, moves `site` to template root. |

**Termination (`hydrogenate`):** Valid **only** when $\mathrm{closed} = \mathrm{false}$ and $F_{\mathrm{rem}} = \emptyset$.

**Exact Mass & Isomorphism Invariants:** `verify_trace_v3` independently checks `rules_version == "v3.0-frozen"`, `claimed_monomers == len(F)`, `target_n == sum(F)`, zero raw fragments, exact feedstock exhaustion, and two-way edge preservation under the submitted vertex bijection $\pi$ (`verify_tree_isomorphism`). Degree counts and 9D edge-degree vectors are **never** accepted as substitutes for graph isomorphism.

---

## 3. Target Theorems (`T1`–`T4`) & Certificate Schemas

| ID | Statement | Stage 1 Pre-Flight Status | Formal Lean 4 Target |
| :--- | :--- | :--- | :--- |
| **`T1`** | Under `M` ($L \ge 4$), two ordered sequences $(a,b,S)$ and $(a',b',S')$ yield isomorphic unlabeled trees **iff** identical, or $S'=S$ and $(a',b')=(b-2,a+2)$. Corollary: preimage size $\le 2$; unique once $F$ is fixed. | **VERIFIED** on all **360** $\{8,10,12\}$ sequences ($320$ trees = $280$ unique + $40$ dual; exact decoder match + $L=4$, fixed-point, non-closed $\{8,12\}$ edge cases) | Stage 2 |
| **`T2`** | Under equal-length `W` ($L \ge 4$, $r$ monomers), $G$ is reachable **iff** it admits an inductive `EqualLenWDecomp` cut-edge decomposition (with $\mathrm{C}_0/\mathrm{C}_1$ attachment). The fast cut-edge test `checkT2EqualLenW` is strictly **one-way necessary** (`false` $\Rightarrow$ unreachable; converse fails even for $r=2$ via 10-carbon `midJoin55`). | Formalized in `lean_v3/V3TheoremT2.lean` (60 theorems incl. `checkT2EqualLenW_converse_false_5_5`) | Verified (Lean 4.36.0) |
| **`T3`** | Split certificate soundness & closure-checked dichotomy: (a) **positive cert** (trace + bijection), (b) **short negative cert** (conservation/cut-edge/`T1`/`T2`/`T4` refutation), (c) **inductive closed-set negative cert** (closure-checked finite reachable closure `isClosedInv = true` disjoint from $G$'s isomorphism class; no general fuel-existence/termination theorem is claimed), (d) **reverse-peeling necessary structural-parent condition** (`lean_v3/V3ReversePeel.lean`: `theorem_T3_reverse_peel_complete`; abstracts away metal-site/walk history), (e) **conditional reverse closed-set soundness** (`theorem_T3_reverse_closed_set_sound`, parameterized by `hclosed`), and (f) **post-exhaustion walk elimination** (`theorem_T3_post_exhaustion_walk_eliminable`: walks after $F_{\mathrm{rem}}=\emptyset$ leave `tree` unchanged). | Standalone `src/v3_verify.py` (zero imports from `v3_search.py`; mirrors `RevPeelStep` + sound `T4`/`T2` pruning, not individually replayed in Lean; site-preserving tree-isomorphism merging & JSON-to-Lean bridging remain implementation boundaries) replays 236/236 archived certs (`33` `reverse_closed_set_neg`, audited with a decoupled canonicalizer in `results/v3/reverse33_structural_audit.json`) | Verified (Lean 4.36.0) |
| **`T4`** | Under restricted template `Q`, let $q = n_4$, $m = m_{44}$. Then $t = m \ge 0$, $d = q - 2m \ge 0$, $i = r - 1 - 2q + m \ge 0$ (any negative value excludes $G$), and the induced subgraph on degree-4 vertices has max degree $\le 1$. | **VERIFIED** on **95/95** V2 quaternary PAOs (`(0,1,0): 32`, `(1,1,0): 36`, `(0,2,0): 8`, `(0,0,1): 19`) | Stage 2 |

---

## 4. Stage 1 (`G1`) Pre-Flight Verification Summary

- `data/v3/t1_360_sequences.csv` & `results/v3/t1_sequence_audit.json`: **360 → 320** (280 unique, 40 dual; 0 decoder mismatches).
- `data/v3/dimers_d0.jsonl` & `results/v3/d0_dimer_audit.json`: **36 queries** (`17 YES / 19 NO`), **756 exhaustive checks**, **`sym_diff = 0`**.
- `results/v3/d0_migration_and_faults.json`: **248/248** V2 library routes migrated and verified under `verify_trace_v3`; **95/95** `T4` exact matches; **5/5** fault-injection counterexamples rejected (`monomerCountMismatch`, `unapprovedFragmentTemplate` × 2, `isomorphismCheckFailed`, `unconsumedFeedstock`); **1/1** valid $C_{40}$ trimer-coupling control (`VL-221`) accepted.
- `data/v3/d3_literature_structures.csv` & `results/v3/d3_curation_audit.json`: frozen retrospective literature structure benchmark (18 entries: A=12, B=5, C=1; 7 locally cached OA XML/PNG assets + external patent citation `US8373011B2`; `data/raw/v3_d3/V3_D3_RAW_MANIFEST.json`).
- **Explicit `D3` Grade-A Admission Rules (R2 N3 rev. A + V3.6 source-type clarity; 12 skeletons, 0 overlap with `D2`/`D2_holdout`):**
  1. Open-access primary research XML article reporting an unambiguous molecular skeleton (`A05` saturated projection, `A07` cross-chemistry control), or open-access review-drawn structural reference (`A01` Fig. 5b TS / Ref. 165, `A04` `[10,10]` vs model-inferred `[8,12]`, `A06` Sec. 4.2 / Ref. 163; all from `PMC7285168`, tagged `review-article` in PubMed/XML — sensitivity excluding `A01/A04/A06` leaves `9` skeletons, `10` pairs, `40` certs, `28 YES / 12 NO`, `1` `Q \ W` pair).
  2. CC-BY figure atomic-connectivity drawing with published NMR/MS characterization (`H3H`, `O3H`, `H4H`, `O4H` from PMC7570275 Fig. 1).
  3. **Rule (3) (verbatim R2 N3 rev. A):** For patent-derived entries, Grade A requires a traceable experimental example that reports isolation of the target component and provides direct characterization sufficient to assign its hydrogenated carbon skeleton. The isolation and structural evidence must refer to the same component. We report product composition and isolated-component purity separately. No mass-fraction threshold determines eligibility.
  - Under Rule (3), `D3-A12` (`D22h`, `US8373011B2`, Ex. 1(3) & Fig. 1, Sato & Kamimura 2013) enters Grade A (76 mass% of C40 products; 70 mass% of distillation residue; isolated-component purity: not reported; 3-way IUPAC-name/SMILES/model tree check). `H22h` (`D3-B03`) and `O22h` (`D3-B04`) remain in Grade B because available records do not link an isolated component to direct characterization establishing its connectivity.
  - **Rule (3) Revision Log:** *Previous earlier V3.4 draft (2026-12-28 UTC+8):* required an isolated fraction presumed to contain only one isomer. *Revised V3.5 wording (R2 N3 rev. A, 2026-12-28):* post-review clarification separating product-composition mass fractions from isolated-component purity and removing the unverified single-component purity assumption and any mass-fraction threshold. Excluding-`D22h` (`11` skeletons, `13` pairs, `52` certs, `0` `Q \ W`), excluding-`A01/A04/A06` (`9/10/40`, `1` `Q \ W`), and excluding-both (`8/9/36`, `0` `Q \ W`) sensitivities are reported alongside primary results (`results/v3/d3_literature_eval.json`).
