"""Curate frozen D3 literature structure benchmark for VeriChem-PAO V3 (R2 N3 rev. A).

Grade-A admission rules (v3.0-frozen; rev. A post-review clarification, 2026-12-28):
  - Rule (1): Open-access XML primary article reporting an unambiguous skeleton (A01-A07).
  - Rule (2): CC-BY figure atomic-connectivity drawing with published NMR/MS (A08-A11).
  - Rule (3): Patent-derived entry with a traceable experimental example reporting isolation
    of the target component and direct characterization sufficient to assign its hydrogenated
    carbon skeleton; isolation and structural evidence must refer to the same component.
    Product composition and isolated-component purity are reported separately; no mass-fraction
    threshold determines eligibility.
  - Grade B: partial branching/oligomerization/quaternary motif verified; records do not link
    an isolated component to direct characterization establishing its connectivity (or r > 4).
  - Grade C: polydisperse mixture / average composition & property distribution only.

For every Grade-A entry, verifies connectivity by independent encodings:
  (1) RDKit graph parsed from canonical SMILES
  (2) Explicit CarbonTree construction (Y-tree, linear chain, or IUPAC-name tree for D22h)
and asserts exact AHU canonical_tree_code equivalence (with 3-way check for D22h).
"""

from __future__ import annotations

import csv
import hashlib
import json
import pathlib
import sys
from typing import Callable, Dict, List, Tuple

from rdkit import Chem

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from v3_rules import (  # noqa: E402
    V3Step,
    canonical_tree_code,
    edges_to_adj,
    init_v3,
    make_y_tree,
    simulate_pure12_sequence,
    step_v3_checked,
)
from verichem_mirror import CarbonTree, deg_counts, linear_chain  # noqa: E402


def _build_d22h_from_iupac_name() -> CarbonTree:
    """Independent IUPAC-name construction of 11-methyl-11,13-dioctyltricosane (C40H82)."""
    parents = list(range(22))  # C1..C23 main chain -> indices 0..22 (parents[i] is parent of i+1)
    parents.append(10)  # 11-methyl (idx 23)
    # 11-octyl (indices 24..31)
    parents.append(10)
    for k in range(24, 31):
        parents.append(k)
    # 13-octyl (indices 32..39)
    parents.append(12)
    for k in range(32, 39):
        parents.append(k)
    t = CarbonTree(tuple(parents))
    assert t.well_formed() and t.num_carbons == 40
    dc = deg_counts(t)
    assert (dc.n1, dc.n2, dc.n3, dc.n4) == (5, 33, 1, 1)
    return t


def _build_d22h_tree() -> CarbonTree:
    """Model control: explicit 4-step Q-trace builder for D22h (11-methyl-11,13-dioctyltricosane)."""
    st = init_v3("Q", "init12", 10, (10, 10, 10, 10))
    assert st is not None
    for op in (V3Step("insert12", (10,)), V3Step("coupleDimer", (10, 10)), V3Step("hydrogenate")):
        st, err = step_v3_checked(st, op)
        assert st is not None and err is None, f"D22h trace failed at {op}: {err}"
    return st.tree

RAW_V3 = ROOT / "data" / "raw" / "v3_d3"
RAW_V2 = ROOT / "data" / "raw"
DATA_V3 = ROOT / "data" / "v3"
RESULTS_V3 = ROOT / "results" / "v3"


def _smiles_to_edges(smiles: str) -> Tuple[int, List[Tuple[int, int]], str]:
    mol = Chem.MolFromSmiles(smiles)
    if mol is None:
        raise ValueError(f"Invalid SMILES: {smiles}")
    if any(a.GetAtomicNum() != 6 for a in mol.GetAtoms()):
        raise ValueError(f"Non-carbon heavy atom in: {smiles}")
    if mol.GetRingInfo().NumRings() != 0:
        raise ValueError(f"Cyclic structure in acyclic benchmark: {smiles}")
    edges = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()]
    can = Chem.MolToSmiles(mol, isomericSmiles=False, canonical=True)
    return mol.GetNumAtoms(), edges, can


def _sha256_file(fp: pathlib.Path) -> str:
    return hashlib.sha256(fp.read_bytes()).hexdigest()


def build_raw_manifest() -> Dict[str, Dict[str, object]]:
    entries = {
        "kuznetsov2020_polym12092153": ("10.3390/polym12092153", "PMC7570275", RAW_V3 / "pmc7570275_kuznetsov2020_polym12092153.xml", "https://www.ebi.ac.uk/europepmc/webservices/rest/PMC7570275/fullTextXML"),
        "nifantev2020_polym12071590": ("10.3390/polym12071590", "PMC7407618", RAW_V3 / "pmc7407618_nifantev2020_polym12071590.xml", "https://www.ebi.ac.uk/europepmc/webservices/rest/PMC7407618/fullTextXML"),
        "nifantev2020_polym12051082": ("10.3390/polym12051082", "PMC7285168", RAW_V3 / "pmc7285168_nifantev2020_polym12051082.xml", "https://www.ebi.ac.uk/europepmc/webservices/rest/PMC7285168/fullTextXML"),
        "liu2019_sciadv_aav5487_cached": ("10.1126/sciadv.aav5487", "PMC6358318", RAW_V2 / "pmc6358318_sciadv_aav5487.xml", "cached_from_phase0"),
        "zhao2020_acsomega_9b04361_cached": ("10.1021/acsomega.9b04361", "PMC7191570", RAW_V2 / "pmc7191570_acsomega_9b04361.xml", "cached_from_phase0"),
        "kuznetsov2020_fig1_png": ("10.3390/polym12092153", "PMC7570275", RAW_V3 / "pmc7570275_fig1.png", "https://www.mdpi.com/polymers/polymers-12-02153/article_deploy/html/images/polymers-12-02153-g001.png"),
        "nifantev2020_sch11_png": ("10.3390/polym12051082", "PMC7285168", RAW_V3 / "pmc7285168_sch11.png", "https://www.mdpi.com/polymers/polymers-12-01082/article_deploy/html/images/polymers-12-01082-sch011.png"),
    }
    manifest: Dict[str, Dict[str, object]] = {}
    for slug, (doi, pmcid, fp, url) in entries.items():
        if not fp.exists():
            raise FileNotFoundError(f"Missing expected OA asset: {fp}")
        is_xml = fp.suffix.lower() == ".xml"
        manifest[slug] = {
            "doi": doi,
            "pmcid": pmcid,
            "file": str(fp.relative_to(ROOT)),
            "bytes": fp.stat().st_size,
            "sha256": _sha256_file(fp),
            "source_url": url,
            "complete_article_tag": ("</article>" in fp.read_text(encoding="utf-8", errors="replace")[-64:]) if is_xml else True,
        }
    (RAW_V3 / "V3_D3_RAW_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main() -> None:
    DATA_V3.mkdir(parents=True, exist_ok=True)
    RESULTS_V3.mkdir(parents=True, exist_ok=True)
    manifest = build_raw_manifest()

    # Grade-A entries with independent (SMILES, explicit CarbonTree builder) double verification
    grade_a_specs: List[Tuple[Dict[str, object], str, Callable[[], CarbonTree]]] = [
        (
            {
                "entry_id": "D3-A01",
                "evidence_grade": "A",
                "sample_name": "3-methylheptane (H2 of 3-methyleneheptane)",
                "feedstock_chemistry": "hypothetical_feedstock_example",
                "feedstock_multiset": "4-4",
                "monomer_len_L": "4",
                "catalyst_system": "Alder-ene transition-state model (MA + 3-methyleneheptane)",
                "source_doi": "10.3390/polym12051082",
                "pmcid": "PMC7285168",
                "locator": "Fig. 5b caption (optimized TS of MA + 3-methyleneheptane, Ref. 165)",
                "corroborating_sources": "",
                "notes": "Exact Y(1,2,4) skeleton; [4,4] is a hypothetical feedstock check, NOT experimental 1-butene dimerization proof.",
            },
            "CCCCC(C)CC",
            lambda: make_y_tree(1, 2, 4),
        ),
        (
            {
                "entry_id": "D3-A02",
                "evidence_grade": "A",
                "sample_name": "5-methylundecane (H2H; H2 of 5-methyleneundecane)",
                "feedstock_chemistry": "alpha_olefin_1_hexene",
                "feedstock_multiset": "6-6",
                "monomer_len_L": "6",
                "catalyst_system": "bis(2,5-dimethyl-4H-cyclopenta[b]thienyl)ZrCl2 / TIBA / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Table 2 (C1-C12 torsion numbering at C5 branch) & Table 1 (H2H)",
                "corroborating_sources": "PMC7285168 (Fig. 3, Scheme 11, Table 6 H2H)",
                "notes": "Unseen monomer length L=6 (1-hexene) exact 1,2-dimer Y(1,4,6); corroborated across 2 OA papers.",
            },
            "CCCCCCC(C)CCCC",
            lambda: make_y_tree(1, 4, 6),
        ),
        (
            {
                "entry_id": "D3-A03",
                "evidence_grade": "A",
                "sample_name": "7-methylpentadecane (O2H; H2 of 7-methylenepentadecane)",
                "feedstock_chemistry": "alpha_olefin_1_octene",
                "feedstock_multiset": "8-8",
                "monomer_len_L": "8",
                "catalyst_system": "Cp2ZrCl2 / TIBA / MMAO-12 (Run 1) & heterocene / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Table 3 (C1-C16 torsion numbering at C7 branch) & Table 1 (O2H)",
                "corroborating_sources": "PMC7407618 (Section 3.1, Table 1 Run 1: 7-methylenepentadecane); PMC7285168 (Table 6 O2H)",
                "notes": "Exact L=8 1-octene 1,2-dimer Y(1,6,8); corroborated across 3 independent OA papers.",
            },
            "CCCCCCCCC(C)CCCCCC",
            lambda: make_y_tree(1, 6, 8),
        ),
        (
            {
                "entry_id": "D3-A04",
                "evidence_grade": "A",
                "sample_name": "9-methylnonadecane (D2H; H2 of 9-methylenenonadecane)",
                "feedstock_chemistry": "alpha_olefin_1_decene",
                "feedstock_multiset": "10-10",
                "monomer_len_L": "10",
                "catalyst_system": "metallocene / MAO (Section 3) + H2",
                "source_doi": "10.3390/polym12051082",
                "pmcid": "PMC7285168",
                "locator": "Section 3 & 4.5 (9-methylenenonadecane); Table 6 (D2h)",
                "corroborating_sources": "Internal V2 VL-001 dual-source benchmark (8-12 == 10-10)",
                "notes": "Experimental L=10 1-decene dimer Y(1,8,10); (10,10) is literature-backed, whereas (8,12) is a model-inferred T1 dual source.",
            },
            "CCCCCCCCCCC(C)CCCCCCCC",
            lambda: make_y_tree(1, 8, 10),
        ),
        (
            {
                "entry_id": "D3-A05",
                "evidence_grade": "A",
                "sample_name": "n-hexadecane (H2 of linear hexadecenes -CH=CH-)",
                "feedstock_chemistry": "alpha_olefin_1_octene",
                "feedstock_multiset": "8-8",
                "monomer_len_L": "8",
                "catalyst_system": "Cp2ZrCl2 / TIBA / MMAO-12 (Run 1, ~3% side product)",
                "source_doi": "10.3390/polym12071590",
                "pmcid": "PMC7407618",
                "locator": "Section 3.1 (linear hexadecenes from secondary 1-octene insertion, ~3%)",
                "corroborating_sources": "",
                "notes": "Saturated carbon-skeleton projection of ~3% linear hexadecenes (-CH=CH-) from secondary 1-octene insertion; M excludes, W allows.",
            },
            "CCCCCCCCCCCCCCCC",
            lambda: linear_chain(16),
        ),
        (
            {
                "entry_id": "D3-A06",
                "evidence_grade": "A",
                "sample_name": "6-methylundecane (H2 of 6-methyleneundecane)",
                "feedstock_chemistry": "hypothetical_feedstock_control",
                "feedstock_multiset": "6-6",
                "monomer_len_L": "6",
                "catalyst_system": "TERP copolymerization literature ref. (Yamago et al., cited in Sec. 4.2)",
                "source_doi": "10.3390/polym12051082",
                "pmcid": "PMC7285168",
                "locator": "Section 4.2 (6-methyleneundecane TERP with acrylates)",
                "corroborating_sources": "",
                "notes": "Exact Y(1,5,5) C12H26 skeleton; [6,6] is a hypothetical feedstock negative control (M/W/W_adj/Q all NO).",
            },
            "CCCCCC(C)CCCCC",
            lambda: make_y_tree(1, 5, 5),
        ),
        (
            {
                "entry_id": "D3-A07",
                "evidence_grade": "A",
                "sample_name": "C30-BPAOL1 (10-nonylhenicosane)",
                "feedstock_chemistry": "non_alpha_olefin_furan_HDO",
                "feedstock_multiset": "cross_chemistry_not_alpha_olefin",
                "monomer_len_L": "N/A",
                "catalyst_system": "Aquivion PW98 / Ir-ReOx/SiO2 (86% HDO yield; minor C21/C9 cracking)",
                "source_doi": "10.1126/sciadv.aav5487",
                "pmcid": "PMC6358318",
                "locator": "Fig. 1B, Table 1 row 5, Table 2 row 3 (2 x 2-pentylfuran + lauraldehyde)",
                "corroborating_sources": "data/quaternary_pao_mixtures_external.csv (V2 corrected C30 SMILES)",
                "notes": "Cross-chemistry negative boundary reference Y(9,9,11) (C30H62); outside {8,10,12} alpha-olefin M/W/Q.",
            },
            "CCCCCCCCCCCC(CCCCCCCCC)CCCCCCCCC",
            lambda: make_y_tree(9, 9, 11),
        ),
        # --- V3.3 transparent expansion (D3-A08..A12): CC-BY Fig. 1 + Patent US8373011B2 ---
        (
            {
                "entry_id": "D3-A08",
                "evidence_grade": "A",
                "sample_name": "7-butyl-5-methyltridecane (H3H; 1-hexene trimer)",
                "feedstock_chemistry": "alpha_olefin_1_hexene",
                "feedstock_multiset": "6-6-6",
                "monomer_len_L": "6",
                "catalyst_system": "bis(2,5-dimethyl-4H-cyclopenta[b]thienyl)ZrCl2 / TIBA / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Fig. 1 (archived CC-BY PNG), Sec. 2.1 (bp 120 C / 0.5 Torr), Table 1 Raman (218 cm-1)",
                "corroborating_sources": "Nifant'ev et al. Appl. Catal., A 2018, 549, 40-50 (primary synthesis/NMR ref [1]); PMC7285168 Table 6 H3h",
                "notes": "Unseen L=6 trimer (r=3); published CC-BY skeletal figure (primary NMR assignments remain in Ref. [1]). T1 dual source (4,8,6) over L>=4 is model-inferred.",
            },
            "CCCCCCC(CCCC)CC(C)CCCC",
            lambda: simulate_pure12_sequence((6, 6, 6)),
        ),
        (
            {
                "entry_id": "D3-A09",
                "evidence_grade": "A",
                "sample_name": "9-hexyl-7-methylheptadecane (O3H; 1-octene trimer)",
                "feedstock_chemistry": "alpha_olefin_1_octene",
                "feedstock_multiset": "8-8-8",
                "monomer_len_L": "8",
                "catalyst_system": "bis(2,5-dimethyl-4H-cyclopenta[b]thienyl)ZrCl2 / TIBA / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Fig. 1 (archived CC-BY PNG), Sec. 2.1 (bp 166 C / 0.8 Torr), Table 1 & Fig. 7 Raman (187 cm-1)",
                "corroborating_sources": "Nifant'ev et al. Appl. Catal., A 2018, 549, 40-50 (primary ref [1]); PMC7285168 Table 6 O3h; internal VL-006",
                "notes": "L=8 trimer (r=3); corroborates internal VL-006 (NOT counted as unseen structural target). C24H50 isomer of H4H (D-LAM 187 vs 198 cm-1). T1 dual source (6,10,8) over L>=4 is model-inferred.",
            },
            "CCCCCCCCC(CCCCCC)CC(C)CCCCCC",
            lambda: simulate_pure12_sequence((8, 8, 8)),
        ),
        (
            {
                "entry_id": "D3-A10",
                "evidence_grade": "A",
                "sample_name": "7,9-dibutyl-5-methylpentadecane (H4H; 1-hexene tetramer)",
                "feedstock_chemistry": "alpha_olefin_1_hexene",
                "feedstock_multiset": "6-6-6-6",
                "monomer_len_L": "6",
                "catalyst_system": "bis(2,5-dimethyl-4H-cyclopenta[b]thienyl)ZrCl2 / TIBA / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Fig. 1 (archived CC-BY PNG), Sec. 2.1 (bp 145 C / 0.2 Torr), Table 1 & Fig. 7 Raman (198 cm-1)",
                "corroborating_sources": "Nifant'ev et al. Appl. Catal., A 2018, 549, 40-50 (primary ref [1]); PMC7285168 Table 6 H4h",
                "notes": "Unseen L=6 tetramer (r=4); C24H50 constitutional isomer of O3H (D-LAM 198 vs 187 cm-1). Primary NMR assignments remain in Ref. [1]. T1 dual source (4,8,6,6) over L>=4 is model-inferred.",
            },
            "CCCCCCC(CCCC)CC(CCCC)CC(C)CCCC",
            lambda: simulate_pure12_sequence((6, 6, 6, 6)),
        ),
        (
            {
                "entry_id": "D3-A11",
                "evidence_grade": "A",
                "sample_name": "9,11-dihexyl-7-methylnonadecane (O4H; 1-octene tetramer)",
                "feedstock_chemistry": "alpha_olefin_1_octene",
                "feedstock_multiset": "8-8-8-8",
                "monomer_len_L": "8",
                "catalyst_system": "bis(2,5-dimethyl-4H-cyclopenta[b]thienyl)ZrCl2 / TIBA / MMAO-12 + Pd/Al2O3 H2",
                "source_doi": "10.3390/polym12092153",
                "pmcid": "PMC7570275",
                "locator": "Fig. 1 (archived CC-BY PNG), Sec. 2.1 (bp 212 C / 0.8 Torr), Table 1 Raman (175 cm-1)",
                "corroborating_sources": "Nifant'ev et al. Appl. Catal., A 2018, 549, 40-50 (primary ref [1]); PMC7285168 Table 6 O4h; internal VL-026",
                "notes": "L=8 tetramer (r=4); corroborates internal VL-026 (NOT counted as unseen structural target). Primary NMR assignments remain in Ref. [1].",
            },
            "CCCCCCCCC(CCCCCC)CC(CCCCCC)CC(C)CCCCCC",
            lambda: simulate_pure12_sequence((8, 8, 8, 8)),
        ),
        (
            {
                "entry_id": "D3-A12",
                "evidence_grade": "A",
                "sample_name": "11-methyl-11,13-dioctyltricosane (D22h; C40 quaternary dimer-of-dimer)",
                "feedstock_chemistry": "alpha_olefin_1_decene_dimer_of_dimer",
                "feedstock_multiset": "10-10-10-10",
                "monomer_len_L": "10",
                "catalyst_system": "acid/electrophilic coupling of 9-methylidenenonadecane + H2 (GPC-isolated component)",
                "source_doi": "US8373011B2; 10.3390/polym12051082",
                "pmcid": "PMC7285168",
                "locator": "US8373011B2 Ex. 1(3) & Fig. 1 (preparative GPC, MS m/z 562 & 281, long-range 13C NMR; 76 mass% of C40 products, 70 mass% of distillation residue; isolated purity: not reported; https://patents.google.com/patent/US8373011B2/en) & Scheme 11 (archived CC-BY PNG)",
                "corroborating_sources": "PMC7285168 Sec. 4.4 & Scheme 11 (all 3 alkene isomers hydrogenate to identical saturated tree); Table 6 D22h bulk fraction (separate Ref. [91] prep)",
                "notes": "Unseen C40 quaternary (n4=1, m44=0, r=4) patent-isolated witness of Q \\ W (M/W/W_adj NO, Q YES; T4 i=1,d=1,t=0). 76 mass% denominator: C40 products; 70 mass% denominator: distillation residue; isolated-component purity: not reported. Do NOT attribute Table 6 bulk properties (separate prep) to the isolated fraction.",
            },
            "CCCCCCCCCCC(CCCCCCCC)CC(C)(CCCCCCCC)CCCCCCCCCC",
            _build_d22h_from_iupac_name,
        ),
    ]

    # Grade-B and Grade-C entries (no connectivity fabricated or overstated!)
    grade_bc_rows: List[Dict[str, object]] = [
        {
            "entry_id": "D3-B01",
            "evidence_grade": "B",
            "sample_name": "H5H (uniform 1-hexene pentamer, C30H62)",
            "feedstock_chemistry": "alpha_olefin_1_hexene",
            "feedstock_multiset": "6-6-6-6-6",
            "monomer_len_L": "6",
            "nC": "30",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "heterocene / TIBA / MMAO-12 + Pd/Al2O3 H2",
            "source_doi": "10.3390/polym12092153",
            "pmcid": "PMC7570275",
            "locator": "Fig. 1, Sec. 2.1 (bp 190 C / 0.2 Torr), Table 1 (k=5)",
            "corroborating_sources": "PMC7285168 (Table 6: H5h KV40=19.2, KV100=3.8, VI=76)",
            "notes": "Explicit Fig. 1 comb skeleton (r=5); excluded from Grade-A benchmark solely for scope (r<=4).",
        },
        {
            "entry_id": "D3-B02",
            "evidence_grade": "B",
            "sample_name": "O5H (uniform 1-octene pentamer, C40H82)",
            "feedstock_chemistry": "alpha_olefin_1_octene",
            "feedstock_multiset": "8-8-8-8-8",
            "monomer_len_L": "8",
            "nC": "40",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "heterocene / TIBA / MMAO-12 + Pd/Al2O3 H2",
            "source_doi": "10.3390/polym12092153",
            "pmcid": "PMC7570275",
            "locator": "Fig. 1, Sec. 2.1 (bp 242 C / 0.2 Torr), Table 1 (k=5)",
            "corroborating_sources": "PMC7285168 (Table 6: O5h KV100=6.4, VI=129)",
            "notes": "Explicit Fig. 1 comb skeleton (r=5); excluded from Grade-A benchmark solely for scope (r<=4).",
        },
        {
            "entry_id": "D3-B03",
            "evidence_grade": "B",
            "sample_name": "H22h (C24 dimer of 5-methyleneundecane; Scheme 11)",
            "feedstock_chemistry": "alpha_olefin_1_hexene_electrophilic_dimer_of_dimer",
            "feedstock_multiset": "6-6-6-6",
            "monomer_len_L": "6",
            "nC": "24",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "silica-supported EtAlCl2 / acid catalyst (Scheme 11) + H2",
            "source_doi": "10.3390/polym12051082",
            "pmcid": "PMC7285168",
            "locator": "Sec. 4.4, Scheme 11 (archived CC-BY PNG) & Table 6 (H22h: KV40=12.4, KV100=2.72, VI=27, PP=-71 C)",
            "corroborating_sources": "All 3 Scheme 11 alkene isomers hydrogenate to identical C24 skeleton 7,9-dibutyl-7-methylpentadecane (SHA-16 d2ec42485afb29cf)",
            "notes": "Retained in Grade B because available records do not link an isolated component to direct characterization establishing its connectivity. For H22h, the reported 87% selectivity (Kissin-Schwab) and 98% conversion (Ref. [91]) come from separate experiments. Table 6 properties are not pure-component properties of isolated fractions.",
        },
        {
            "entry_id": "D3-B04",
            "evidence_grade": "B",
            "sample_name": "O22h (C32 dimer of 7-methylenepentadecane; Scheme 11)",
            "feedstock_chemistry": "alpha_olefin_1_octene_electrophilic_dimer_of_dimer",
            "feedstock_multiset": "8-8-8-8",
            "monomer_len_L": "8",
            "nC": "32",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "acid/electrophilic coupling (Scheme 11) + H2",
            "source_doi": "10.3390/polym12051082",
            "pmcid": "PMC7285168",
            "locator": "Sec. 4.4, Scheme 11 (archived CC-BY PNG) & Table 6 (O22h: KV40=29.4, KV100=5.4, VI=119, PP=-68 C)",
            "corroborating_sources": "All 3 Scheme 11 alkene isomers hydrogenate to identical C32 skeleton 9,11-dihexyl-9-methylnonadecane (SHA-16 2673afb96f36abf3)",
            "notes": "Retained in Grade B because available records do not link an isolated component to direct characterization establishing its connectivity (distinct from US8373011B2-isolated D22h). Table 6 properties are not pure-component properties of isolated fractions.",
        },
        {
            "entry_id": "D3-B05",
            "evidence_grade": "B",
            "sample_name": "Trisubstituted >C=CH- C16 1-octene dimer isomers (~3%)",
            "feedstock_chemistry": "alpha_olefin_1_octene",
            "feedstock_multiset": "8-8",
            "monomer_len_L": "8",
            "nC": "16",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "Cp2ZrCl2 / TIBA / MMAO-12 (Run 1)",
            "source_doi": "10.3390/polym12071590",
            "pmcid": "PMC7407618",
            "locator": "Section 3.1 (~3% >C=CH- structural fragment)",
            "corroborating_sources": "",
            "notes": "Exact double-bond/rearrangement position not uniquely specified; held at Grade B.",
        },
        {
            "entry_id": "D3-C01",
            "evidence_grade": "C",
            "sample_name": "TiCl4/Et2AlCl quaternary-carbon PAO mixtures (18 runs)",
            "feedstock_chemistry": "alpha_olefin_C6_C8_C10_mixtures",
            "feedstock_multiset": "polydisperse_mixture",
            "monomer_len_L": "6/8/10",
            "nC": "mixture",
            "canonical_smiles": "",
            "canonical_tree_sha16": "",
            "double_entry_verified": "N/A",
            "catalyst_system": "TiCl4/Et2AlCl and AlCl3",
            "source_doi": "10.1021/acsomega.9b04361",
            "pmcid": "PMC7191570",
            "locator": "Tables 3 and 4 (cached in data/quaternary_pao_mixtures_external.csv)",
            "corroborating_sources": "",
            "notes": "Polydisperse oligomeric base stocks; forbidden as single-molecule connectivity truth.",
        },
    ]

    all_rows: List[Dict[str, object]] = []
    double_ok = 0
    grade_a_sources = set()
    grade_a_Ls = set()
    for meta, smi, tree_fn in grade_a_specs:
        n1, e1, can_smi = _smiles_to_edges(smi)
        t2 = tree_fn()
        assert n1 == t2.num_carbons, f"Carbon mismatch on {meta['entry_id']}: {n1} vs {t2.num_carbons}"
        assert edges_to_adj(n1, e1) is not None and edges_to_adj(t2.num_carbons, t2.edges) is not None
        code1 = canonical_tree_code(n1, e1)
        code2 = canonical_tree_code(t2.num_carbons, t2.edges)
        assert code1 == code2, f"Double-entry tree mismatch on {meta['entry_id']}"
        sha16 = hashlib.sha256(code1.encode("utf-8")).hexdigest()[:16]
        double_ok += 1
        grade_a_sources.add(str(meta["source_doi"]))
        if str(meta["monomer_len_L"]).isdigit():
            grade_a_Ls.add(int(str(meta["monomer_len_L"])))

        row = dict(meta)
        row["nC"] = str(n1)
        row["canonical_smiles"] = can_smi
        row["canonical_tree_sha16"] = sha16
        row["double_entry_verified"] = "True"
        all_rows.append(row)

    all_rows.extend(grade_bc_rows)

    fieldnames = [
        "entry_id", "evidence_grade", "sample_name", "feedstock_chemistry",
        "feedstock_multiset", "monomer_len_L", "nC", "canonical_smiles",
        "canonical_tree_sha16", "double_entry_verified", "catalyst_system",
        "source_doi", "pmcid", "locator", "corroborating_sources", "notes",
    ]
    with open(DATA_V3 / "d3_literature_structures.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(all_rows)

    # Cross-check D22h IUPAC-name tree against model Q-trace control tree
    t_iupac = _build_d22h_from_iupac_name()
    t_ctrl = _build_d22h_tree()
    assert canonical_tree_code(t_iupac.num_carbons, t_iupac.edges) == canonical_tree_code(t_ctrl.num_carbons, t_ctrl.edges)

    audit = {
        "total_entries": len(all_rows),
        "historical_xml_only_grade_a_baseline": 7,
        "grade_a_count": len(grade_a_specs),
        "grade_b_count": sum(1 for r in grade_bc_rows if r["evidence_grade"] == "B"),
        "grade_c_count": sum(1 for r in grade_bc_rows if r["evidence_grade"] == "C"),
        "grade_a_double_entry_verified": double_ok,
        "grade_a_unique_sources": sorted(grade_a_sources),
        "grade_a_alpha_olefin_monomer_lengths": sorted(grade_a_Ls),
        "raw_manifest_files": len(manifest),
        "raw_manifest_note": "7 locally cached open-access XML/PNG assets; US8373011B2 is an external patent record cited by number, example, figure, and URL.",
        "d22h_patent_evidence": {
            "patent_number": "US8373011B2",
            "inventors": "Haruhito Sato and Hideto Kamimura",
            "issued": "2013-02-12",
            "locator": "Example 1(3) and Figure 1",
            "url": "https://patents.google.com/patent/US8373011B2/en",
            "isolation": "preparative GPC fractionation of C40 distillation residue",
            "ms_peaks_mz": [562, 281],
            "nmr_basis": "long-range 13C NMR correlations (quaternary C separated from tertiary C by one methylene; quaternary C bearing methyl)",
            "mass_pct_c40_products": 76,
            "mass_pct_distillation_residue": 70,
            "isolated_component_purity": "not_reported",
            "iupac_3way_tree_match": True,
        },
        "all_xml_complete": all(bool(v["complete_article_tag"]) for v in manifest.values()),
    }
    (RESULTS_V3 / "d3_curation_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(f"D3 curated: {audit['total_entries']} entries (A={audit['grade_a_count']}, B={audit['grade_b_count']}, C={audit['grade_c_count']}); "
          f"double-entry={double_ok}/{audit['grade_a_count']}; sources={len(grade_a_sources)}; L={sorted(grade_a_Ls)}")


if __name__ == "__main__":
    main()
