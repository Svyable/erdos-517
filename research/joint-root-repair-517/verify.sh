#!/usr/bin/env bash
set -euo pipefail
node research/joint-root-repair-517/check.js
lake env lean -DwarningAsError=true research/joint-root-repair-517/JointRepair517.lean | tee /tmp/joint-repair-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/joint-repair-audit.txt').read()
expected={'JointRepair517.pair_bound','JointRepair517.row_budget'}
allowed={'propext','Classical.choice','Quot.sound'}
found={}
for name,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
    found[name]={a.strip() for a in axioms.split(',') if a.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms",s):
    found[name]=set()
assert set(found)==expected,found
assert all(a<=allowed for a in found.values()),found
print('PASS named transitive axiom audit',found)
PY
