#!/usr/bin/env bash
set -euo pipefail
dir=research/exponential-step-phase-marginal-517
git rev-parse HEAD
cat lean-toolchain
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/ExponentialStepPhase517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/ExponentialStepPhase517.lean" | tee /tmp/exponential-step-phase-517.txt
python3 - <<'PY'
import re
s=open('/tmp/exponential-step-phase-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected={'ExponentialStepPhase517.residual_numerator','ExponentialStepPhase517.complete_square','ExponentialStepPhase517.ratio_numerator','ExponentialStepPhase517.moment_floor'}
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
