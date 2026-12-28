#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
unset PYTHONOPTIMIZE

case "${1:---check}" in
  --quick|--check|--paper) mode=${1:---check} ;;
  *) echo "usage: bash verify_v3.sh [--quick|--check|--paper]" >&2; exit 2 ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

echo "Checking V3 archive hashes (pre-check)"
sha256sum -c --quiet SHA256SUMS_V3.txt

if [[ -n "${PYTEST:-}" ]]; then
  PYTEST_CMD=("$PYTEST")
elif [[ -x .venv/bin/pytest ]]; then
  PYTEST_CMD=(.venv/bin/pytest)
elif command -v pytest >/dev/null 2>&1; then
  PYTEST_CMD=(pytest)
else
  PYTEST_CMD=(python3 -m pytest)
fi

echo "Running V3 pytest suite (non-mutating)"
"${PYTEST_CMD[@]}" -q -o cache_dir="$tmp/pytest_cache" tests/test_v3_*.py

if [[ "$mode" != --quick ]]; then
  echo "Running pure-Std Lean 4.36.0 V3 build and 289-theorem axiom audit"
  bash src/v3_lean.sh "$tmp/v3_lean"
  cmp logs/v3_lean_ci/axioms.txt "$tmp/v3_lean/axioms.txt"
fi

if [[ "$mode" == --paper ]]; then
  echo "Rebuilding V3 main manuscript and SI PDFs via tectonic"
  (cd paper_v3 && tectonic --reruns 2 --keep-logs -o "$tmp" VeriChem_PAO_V3.tex > "$tmp/tectonic_v3_main.out" 2>&1)
  if grep -iE 'Overfull|Underfull|Warning:|undefined|Missing character:' "$tmp/VeriChem_PAO_V3.log"; then
    echo "FAIL: TeX warnings/boxes found in VeriChem_PAO_V3.log" >&2
    exit 1
  fi
  pdftotext -layout paper_v3/VeriChem_PAO_V3.pdf "$tmp/frozen_v3_main.txt"
  pdftotext -layout "$tmp/VeriChem_PAO_V3.pdf" "$tmp/new_v3_main.txt"
  cmp "$tmp/frozen_v3_main.txt" "$tmp/new_v3_main.txt"

  (cd si_v3 && tectonic --reruns 2 --keep-logs -o "$tmp" VeriChem_PAO_V3_SI.tex > "$tmp/tectonic_v3_si.out" 2>&1)
  if grep -iE 'Overfull|Underfull|Warning:|undefined|Missing character:' "$tmp/VeriChem_PAO_V3_SI.log"; then
    echo "FAIL: TeX warnings/boxes found in VeriChem_PAO_V3_SI.log" >&2
    exit 1
  fi
  pdftotext -layout si_v3/VeriChem_PAO_V3_SI.pdf "$tmp/frozen_v3_si.txt"
  pdftotext -layout "$tmp/VeriChem_PAO_V3_SI.pdf" "$tmp/new_v3_si.txt"
  cmp "$tmp/frozen_v3_si.txt" "$tmp/new_v3_si.txt"
fi

echo "Checking V3 archive hashes (post-check)"
sha256sum -c --quiet SHA256SUMS_V3.txt
echo "PASS $mode (V3 hashes unchanged)"
