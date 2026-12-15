#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
dir=research/global-repair-transport-517
receipt=$(mktemp)
trap 'rm -f "$receipt"' EXIT
lake env lean -DwarningAsError=true "$dir/RepairTransport517.lean" | tee "$receipt"
python3 - "$receipt" <<'PY'
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
for name in ('hall_of_interval_cuts','disjoint_repairs_iff_interval_cuts'):
    m = re.search(r"'RepairTransport517\."+name+r"' depends on axioms: \[([^\]]*)\]",s,re.S)
    if not m or set(map(str.strip,m[1].split(','))) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Bad or missing axiom report: "+name)
PY
! grep -En '\b(sorry|admit|native_decide|axiom)\b' "$dir/RepairTransport517.lean"
python3 "$dir/check.py"
python3 -O "$dir/check.py"
