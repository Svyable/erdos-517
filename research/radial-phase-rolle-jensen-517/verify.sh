#!/usr/bin/env bash
set -euo pipefail
dir=research/radial-phase-rolle-jensen-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/RadialPhaseRolleJensen517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/RadialPhaseRolleJensen517.lean" | tee /tmp/radial-phase-rolle-jensen-517.txt
python3 - <<'PY'
import re
s=open('/tmp/radial-phase-rolle-jensen-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected={'RadialPhaseRolleJensen517.gap_factor_le','RadialPhaseRolleJensen517.inner_count_charge','RadialPhaseRolleJensen517.phase_count_floor','RadialPhaseRolleJensen517.weighted_inner_charge'}
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
