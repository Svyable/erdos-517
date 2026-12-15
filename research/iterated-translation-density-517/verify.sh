#!/usr/bin/env bash
set -euo pipefail
dir=research/iterated-translation-density-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/IteratedTranslationDensity517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/IteratedTranslationDensity517.lean" | tee /tmp/iterated-translation-density-517.txt
python3 - <<'PY'
import re
s=open('/tmp/iterated-translation-density-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected={'IteratedTranslationDensity517.cutoff_charge','IteratedTranslationDensity517.transport_iterate','IteratedTranslationDensity517.curvature_scale','IteratedTranslationDensity517.harmonic_square'}
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
