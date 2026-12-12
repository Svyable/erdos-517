#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true research/poisson-reflection-517/PoissonReflection517.lean | tee "$log"
python3 - "$log" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
assert 'sorry' not in s and 'error:' not in s and 'warning:' not in s
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ['poissonRatioCross','scaleRatioCross']:
    lines = [x for x in s.splitlines() if 'PoissonReflection517.' + name in x]
    assert len(lines) == 1, lines
    line = lines[0]
    if 'does not depend on any axioms' not in line:
        match = re.search(r'depends on axioms: \[([^\]]*)\]', line)
        assert match, line
        assert set(x.strip() for x in match.group(1).split(',') if x.strip()) <= allowed, line
PY
python3 research/poisson-reflection-517/check.py
echo 'Poisson reflection finite core VERIFY OK'
