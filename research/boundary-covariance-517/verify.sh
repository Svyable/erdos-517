#!/usr/bin/env bash
set -euo pipefail
dir=research/boundary-covariance-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/BoundaryCovariance517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/BoundaryCovariance517.lean" | tee /tmp/boundary-covariance-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/boundary-covariance-audit.txt').read()
expected={'BoundaryCovariance517.span_of_steps','BoundaryCovariance517.positive_fraction_count','BoundaryCovariance517.kernel_collision'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=expected or len(rows)+len(none)!=len(expected):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - allowed:
        raise SystemExit(n+': '+a)
print('PASS three named transitive axiom audits')
PY
