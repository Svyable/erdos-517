#!/usr/bin/env bash
set -euo pipefail
dir=research/covariance-matching-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/CovarianceMatching517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/CovarianceMatching517.lean" | tee /tmp/covariance-matching-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/covariance-matching-audit.txt').read()
expected={'CovarianceMatching517.distance_identity','CovarianceMatching517.disk_distance_le','CovarianceMatching517.matching_budget'}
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
