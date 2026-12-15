#!/usr/bin/env bash
set -euo pipefail
dir=research/circular-shift-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/CircularShift517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/CircularShift517.lean" | tee /tmp/circular-shift-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/circular-shift-audit.txt').read()
expected={'CircularShift517.unit_power_chord_linear','CircularShift517.unit_power_chord_cap'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-allowed),(n,a)
print('PASS named transitive axiom audit')
PY
