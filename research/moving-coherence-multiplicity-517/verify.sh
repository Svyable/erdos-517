#!/usr/bin/env bash
set -euo pipefail
dir=research/moving-coherence-multiplicity-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/MovingCoherence517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/MovingCoherence517.lean" | tee /tmp/moving-coherence-517.txt
python3 - <<'PY'
import re
s=open('/tmp/moving-coherence-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)=={'MovingCoherence517.normalized_error'},s
assert len(rows)+len(none)==1,s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
