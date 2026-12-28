"""Stage 4 (G6) verification tests for VeriChem-PAO V3 manuscript, SI, and bundle."""

from __future__ import annotations

import os
import pathlib
import zipfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
BUNDLE_NAME = "track12_verichem_pao_v3_7_jctc_bundle_2026-12-28.zip"
TEXT_SUFFIXES = {
    ".lean", ".py", ".sh", ".md", ".txt", ".csv", ".json", ".jsonl", ".tex", ".bib", ".xml",
}


def test_v3_stage4_deliverables_exist() -> None:
    required = [
        ROOT / "paper_v3" / "VeriChem_PAO_V3.pdf",
        ROOT / "paper_v3" / "VeriChem_PAO_V3.tex",
        ROOT / "paper_v3" / "refs_v3.bib",
        ROOT / "paper_v3" / "figures" / "fig1_t1_source_ambiguity.pdf",
        ROOT / "paper_v3" / "figures" / "fig2_t2_t4_separations.pdf",
        ROOT / "paper_v3" / "figures" / "fig3_d2_blind_ablation.pdf",
        ROOT / "paper_v3" / "figures" / "fig4_d3_and_qspr_audit.pdf",
        ROOT / "paper_v3" / "figures" / "toc_graphic.pdf",
        ROOT / "paper_v3" / "figures" / "toc_graphic.png",
        ROOT / "si_v3" / "VeriChem_PAO_V3_SI.pdf",
        ROOT / "si_v3" / "VeriChem_PAO_V3_SI.tex",
        ROOT / "si_v3" / "refs_v3.bib",
        ROOT / "verify_v3.sh",
        ROOT / "SHA256SUMS_V3.txt",
        ROOT / "src" / "v3_build_bundle.py",
    ]
    for path in required:
        assert path.is_file() and path.stat().st_size > 0, f"missing or empty: {path}"
    assert (ROOT / "README_V3.md").is_file()


def test_v3_claims_matrix_and_data_consistency() -> None:
    import json
    text = (ROOT / "docs" / "V3_CLAIMS_MATRIX.md").read_text(encoding="utf-8")
    for cid in (f"**C{i}**" for i in range(1, 9)):
        assert cid in text, f"missing claim {cid} in V3_CLAIMS_MATRIX.md"
    for gid in (f"`G{i}`" for i in range(1, 7)):
        assert gid in text, f"missing gate {gid} in V3_CLAIMS_MATRIX.md"
    # Substantive data checks rather than trusting self-reported status labels alone
    s2 = json.loads((ROOT / "results" / "v3" / "stage2_lean_audit.json").read_text(encoding="utf-8"))
    d2 = json.loads((ROOT / "results" / "v3" / "d2_ablation_summary.json").read_text(encoding="utf-8"))
    dh = json.loads((ROOT / "results" / "v3" / "d2_holdout_summary.json").read_text(encoding="utf-8"))
    d3 = json.loads((ROOT / "results" / "v3" / "d3_literature_eval.json").read_text(encoding="utf-8"))
    assert s2["total_v3_theorems"] == 289
    assert d2["b2_certificates_verified_ok"] == 120 and d2["wrong_definitive_answers_total"] == 0
    assert dh["b2_certificates_verified_ok"] == 60 and dh["wrong_definitive_answers_total"] == 0
    assert d3["grade_a_cell_certificates_verified"] == 56
    assert "289" in text and "d2_holdout" in text.lower()


def test_v3_stage4_no_hardcoded_home_paths() -> None:
    forbidden = "/home/" + "canary"
    targets = (
        list((ROOT / "paper_v3").glob("*.tex"))
        + list((ROOT / "paper_v3").glob("*.bib"))
        + list((ROOT / "si_v3").glob("*.tex"))
        + list((ROOT / "si_v3").glob("*.bib"))
        + [
            ROOT / "verify_v3.sh",
            ROOT / "SHA256SUMS_V3.txt",
            ROOT / "src" / "v3_build_bundle.py",
            ROOT / "tests" / "test_v3_stage4.py",
        ]
    )
    hits = [str(p.relative_to(ROOT)) for p in targets if forbidden in p.read_text(encoding="utf-8")]
    assert not hits, f"hardcoded home path found in: {hits}"


def test_v3_bundle_zip_clean_when_present() -> None:
    # Guarded so extracted clean-copy reproduction (where the parent .zip is absent) passes cleanly.
    bundle = ROOT / BUNDLE_NAME
    if not bundle.is_file():
        return
    assert bundle.stat().st_size > 0
    forbidden = ("/home/" + "canary").encode("utf-8")
    with zipfile.ZipFile(bundle, "r") as zf:
        names = zf.namelist()
        assert "verify_v3.sh" in names
        assert "SHA256SUMS_V3.txt" in names
        assert "paper_v3/VeriChem_PAO_V3.pdf" in names
        assert "paper_v3/figures/toc_graphic.pdf" in names
        assert "si_v3/VeriChem_PAO_V3_SI.pdf" in names
        assert "lean_v3/V3ReversePeel.lean" in names
        assert "src/v3_verify.py" in names
        assert "src/v3_audit_reverse_33.py" in names
        assert "src/v3_audit_d3_b1.py" in names
        assert "src/v3_audit_bootstrap.py" in names
        assert "results/v3/reverse33_structural_audit.json" in names
        assert "results/v3/d3_b1_crosscheck.json" in names
        assert "results/v3/bootstrap_sensitivity_audit.json" in names
        assert "README_V3.md" in names
        assert "src/v3_audit_renumbering.py" in names
        assert "src/v3_audit_qspr_provenance.py" in names
        assert "results/v3/renumbering_sensitivity_audit.json" in names
        assert "results/v3/qspr_provenance_audit.json" in names
        # Full manifest: EVERY zip entry except SHA256SUMS_V3.txt itself MUST be hashed
        listed = {
            ln.split(None, 1)[1].strip()
            for ln in zf.read("SHA256SUMS_V3.txt").decode("utf-8").splitlines()
            if ln.strip()
        }
        assert set(names) - {"SHA256SUMS_V3.txt"} == listed, "Unlisted entries in zip bundle!"
        oleans = [n for n in names if n.endswith(".olean")]
        assert not oleans, f"forbidden .olean entries in zip: {oleans}"
        bad = []
        for n in names:
            p = pathlib.PurePosixPath(n)
            if p.suffix in TEXT_SUFFIXES or p.name in {"SHA256SUMS_V3.txt", "lean-toolchain"}:
                if forbidden in zf.read(n):
                    bad.append(n)
        assert not bad, f"forbidden home path in zip entries: {bad}"
