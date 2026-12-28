#!/usr/bin/env python3
"""Build SHA256SUMS_V3.txt and the standalone V3.7 JCTC submission bundle zip.

Preserves prior sealed archives (`track12_verichem_pao_review_bundle_v2_2026-12-27.zip`,
`track12_verichem_pao_v3_jctc_bundle_2026-12-28.zip`,
`track12_verichem_pao_v3_5_jctc_bundle_2026-12-28.zip`, and
`track12_verichem_pao_v3_6_jctc_bundle_2026-12-28.zip`) strictly untouched.
"""

from __future__ import annotations

import hashlib
import pathlib
import zipfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
BUNDLE_NAME = "track12_verichem_pao_v3_7_jctc_bundle_2026-12-28.zip"
BUNDLE_PATH = ROOT / BUNDLE_NAME
SUMS_PATH = ROOT / "SHA256SUMS_V3.txt"

# Minimal read-only V2 dependencies required to reproduce V3 Lean, tests, & scripts
V2_READONLY_DEPS = [
    "lean/Core.lean",
    "lean/Polytope.lean",
    "lean/Catalysis.lean",
    "lean/SubPolytopes.lean",
    "src/verichem_mirror.py",
    "src/generate_virtual_library.py",
    "src/audit_hallucinations.py",
    "src/astm_d2270.py",
    "src/train_qspr_ablations.py",
    "data/virtual_pao_library.csv",
    "data/pao_alkanes_verified.csv",
    "data/pure_alkanes_melting_point_verified.csv",
    "data/quaternary_pao_mixtures_external.csv",
    "data/raw/pmc6358318_sciadv_aav5487.xml",
    "data/raw/pmc7191570_acsomega_9b04361.xml",
    "results/features_exp_setA.csv",
    "results/features_exp_setB.csv",
    "results/features_exp_setC.csv",
    "results/features_tm_setA.csv",
    "results/features_tm_setB.csv",
    "results/features_tm_setC.csv",
]

AUX_SUFFIXES = {".aux", ".bbl", ".blg", ".log", ".out", ".olean", ".pyc", ".pyo"}
TEXT_SUFFIXES = {
    ".lean", ".py", ".sh", ".md", ".txt", ".csv", ".json", ".jsonl", ".tex", ".bib", ".xml",
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def is_clean(path: pathlib.Path) -> bool:
    if any(part in {"__pycache__", ".pytest_cache", ".lake", ".venv"} for part in path.parts):
        return False
    if path.suffix in AUX_SUFFIXES:
        return False
    return True


def collect_v3_files() -> list[str]:
    relpaths: set[str] = set()
    for folder in ("lean_v3", "logs/v3_lean_ci", "data/v3", "data/raw/v3_d3", "results/v3", "paper_v3", "si_v3"):
        base = ROOT / folder
        if base.is_dir():
            for p in base.rglob("*"):
                if p.is_file() and is_clean(p.relative_to(ROOT)):
                    relpaths.add(p.relative_to(ROOT).as_posix())
    for pattern in ("src/v3_*", "docs/V3_*", "tests/test_v3_*"):
        for p in ROOT.glob(pattern):
            if p.is_file() and is_clean(p.relative_to(ROOT)):
                relpaths.add(p.relative_to(ROOT).as_posix())
    for extra_top in ("verify_v3.sh", "README_V3.md"):
        if (ROOT / extra_top).is_file():
            relpaths.add(extra_top)
    return sorted(relpaths)


def main() -> None:
    v3_files = collect_v3_files()
    assert v3_files, "No V3 files found!"

    missing_v2 = [rel for rel in V2_READONLY_DEPS if not (ROOT / rel).is_file()]
    assert not missing_v2, f"Missing required read-only V2 dependencies: {missing_v2}"

    # Full manifest: hash EVERY bundled entry (all V3 files + all V2 read-only deps)
    all_hashed_files = sorted(set(v3_files) | set(V2_READONLY_DEPS))
    forbidden = ("/home/" + "canary").encode("utf-8")
    for rel in all_hashed_files:
        p = ROOT / rel
        assert p.suffix != ".olean", f"Forbidden .olean file: {rel}"
        if p.suffix in TEXT_SUFFIXES or p.name in {"lean-toolchain"}:
            assert forbidden not in p.read_bytes(), f"Forbidden absolute path found in: {rel}"

    sums_lines = [f"{sha256_file(ROOT / rel)}  {rel}" for rel in all_hashed_files]
    SUMS_PATH.write_text("\n".join(sums_lines) + "\n", encoding="utf-8")

    zip_entries = sorted(set(all_hashed_files) | {"SHA256SUMS_V3.txt"})
    if BUNDLE_PATH.exists():
        BUNDLE_PATH.unlink()

    with zipfile.ZipFile(BUNDLE_PATH, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for rel in zip_entries:
            zf.write(ROOT / rel, arcname=rel)

    # Strict zip audit
    with zipfile.ZipFile(BUNDLE_PATH, "r") as zf:
        names = set(zf.namelist())
        oleans = [n for n in names if n.endswith(".olean")]
        assert not oleans, f"Found .olean entries in zip: {oleans}"
        assert names - {"SHA256SUMS_V3.txt"} == set(all_hashed_files), "Manifest mismatch vs zip!"
        bad_paths = []
        for n in sorted(names):
            p = pathlib.PurePosixPath(n)
            if p.suffix in TEXT_SUFFIXES or p.name in {"SHA256SUMS_V3.txt", "lean-toolchain"}:
                if forbidden in zf.read(n):
                    bad_paths.append(n)
        assert not bad_paths, f"Found forbidden home path inside zip entries: {bad_paths}"

    zip_sha = sha256_file(BUNDLE_PATH)
    zip_bytes = BUNDLE_PATH.stat().st_size
    print(f"SHA256SUMS_V3.txt entries: {len(all_hashed_files)} (V3={len(v3_files)}, V2_readonly_deps={len(V2_READONLY_DEPS)})")
    print(f"Zip entries: {len(zip_entries)} (100% covered by SHA256SUMS_V3.txt)")
    print(f"Bundle: {BUNDLE_NAME}")
    print(f"Size: {zip_bytes} bytes ({zip_bytes / (1024*1024):.2f} MiB)")
    print(f"SHA-256: {zip_sha}")


if __name__ == "__main__":
    main()
