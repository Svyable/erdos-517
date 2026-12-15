#!/usr/bin/env bash
set -euo pipefail
dir=research/harmonic-repair-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/HarmonicRepair517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/HarmonicRepair517.lean" | tee /tmp/harmonic-repair-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/harmonic-repair-audit.txt').read()
expected={'HarmonicRepair517.filter_lower','HarmonicRepair517.filter_upper'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=expected or len(rows)+len(none)!=len(expected):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - allowed:
        raise SystemExit(n+': '+a)
print('PASS two named transitive axiom audits')
PY
