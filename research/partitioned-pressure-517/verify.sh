#!/usr/bin/env bash
set -euo pipefail
dir=research/partitioned-pressure-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/PartitionedPressure517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/PartitionedPressure517.lean" | tee /tmp/partitioned-pressure-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/partitioned-pressure-audit.txt').read()
expected={'PartitionedPressure517.variance_decomposition','PartitionedPressure517.trimmed_variance_bound','PartitionedPressure517.weighted_tangent'}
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
