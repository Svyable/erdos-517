#!/usr/bin/env bash
set -euo pipefail
dir=research/inverse-frame-transport-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/InverseFrame517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/InverseFrame517.lean" | tee /tmp/inverse-frame-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/inverse-frame-audit.txt').read()
expected={'InverseFrame517.absorb_transport','InverseFrame517.radial_power_defect'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert ({n for n,_ in rows}|set(none))==expected and len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-allowed),(n,a)
print('PASS two named transitive axiom audits')
PY
