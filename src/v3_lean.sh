#!/usr/bin/env bash
set -euo pipefail
dest="${1:-logs/v3_lean_ci}"
keep_build="${2:-}"
rm -rf "$dest"
mkdir -p "$dest"
cp lean/Core.lean lean/Polytope.lean lean/Catalysis.lean lean/SubPolytopes.lean "$dest/"
cp lean_v3/*.lean lean_v3/lean-toolchain "$dest/"
cd "$dest"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH=.
lean --version | grep -F 'version 4.36.0'

# Compile shared V2 base modules first (read-only copies in temp/dest dir)
for mod in Core Polytope Catalysis SubPolytopes; do
  echo "Lean $mod (base)"
  lean -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
  if [[ -s "$mod.log" ]]; then cat "$mod.log"; exit 1; fi
done

# Compile V3 modules in order listed in V3Audit.lean
while read -r keyword mod; do
  if [[ "$keyword" != import ]]; then break; fi
  if [[ "$mod" == Core || "$mod" == Polytope || "$mod" == Catalysis || "$mod" == SubPolytopes ]]; then
    continue
  fi
  echo "Lean $mod"
  lean -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
  if [[ -s "$mod.log" ]]; then cat "$mod.log"; exit 1; fi
done < V3Audit.lean

lean V3Audit.lean > axioms.txt 2>&1 || { cat axioms.txt; exit 1; }

python3 -B - <<'PY'
import re
from pathlib import Path

expected = set()
for f in sorted(Path('.').glob('V3*.lean')):
    s = f.read_text(encoding='utf-8')
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b', s), (
        f"forbidden token in {f}"
    )
    if f.stem == 'V3Audit':
        continue
    ns = re.findall(r'^namespace (.*)', s, re.M)
    assert len(ns) == 1, f"expected 1 namespace in {f}, got {ns}"
    decl = re.findall(r'^theorem ([\w.]+)', s, re.M)
    assert decl and len(re.findall(r'\btheorem\s+[\w.]+', s)) == len(decl), (
        f"theorem mismatch in {f}"
    )
    expected |= {ns[0] + '.' + x for x in decl}

printed = re.findall(r'^#print axioms ([\w.]+)$', Path('V3Audit.lean').read_text(encoding='utf-8'), re.M)
assert set(printed) == expected and len(printed) == len(expected), (
    f"V3Audit mismatch: missing={sorted(expected - set(printed))}, extra={sorted(set(printed) - expected)}"
)

raw_axioms = re.sub(r'\n +', ' ', Path('axioms.txt').read_text(encoding='utf-8')).strip()
verified = []
for line in raw_axioms.splitlines():
    match = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    assert match, f"unexpected axioms line: {line}"
    verified.append(match[1])
    if match[2]:
        assert set(match[2].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, (
            f"non-standard axioms on {match[1]}: {match[2]}"
        )
assert verified == printed, "axioms.txt order mismatch vs V3Audit.lean"
print('V3 Lean axiom checks:', len(verified))
PY

if [[ "$keep_build" != "--keep-build" ]]; then
  rm -f -- *.olean *.lean *.log lean-toolchain
fi
