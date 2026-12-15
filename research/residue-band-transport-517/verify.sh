#!/usr/bin/env bash
set -euo pipefail
dir=research/residue-band-transport-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/ResidueBand517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/ResidueBand517.lean" | tee /tmp/residue-band-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/residue-band-audit.txt').read()
expected={'ResidueBand517.multiplier_injective','ResidueBand517.baseline_strict','ResidueBand517.shared_column_collision'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)==expected and len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert {x.strip() for x in a.split(',') if x.strip()} <= allowed,(n,a)
print('PASS three named transitive axiom audits')
PY
