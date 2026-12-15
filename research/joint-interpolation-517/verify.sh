#!/usr/bin/env bash
set -euo pipefail
dir=research/joint-interpolation-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/JointInterpolation517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/JointInterpolation517.lean" | tee /tmp/joint-interpolation-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/joint-interpolation-audit.txt').read()
expected={'JointInterpolation517.disk_defect','JointInterpolation517.projection_energy','JointInterpolation517.finite_mask_margin'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)==expected and len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert {x.strip() for x in a.split(',') if x.strip()} <= allowed,(n,a)
print('PASS three named transitive axiom audits')
PY
