#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
dir=research/confluent-lane-image-517
receipt=$(mktemp)
trap 'rm -f "$receipt"' EXIT
lake env lean -DwarningAsError=true "$dir/ConfluentLaneImage517.lean" | tee "$receipt"
python3 - "$receipt" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
for name in ('deriv_equivariant', 'euler_singleton', 'two_even_image_exact',
             'one_even_image_exact', 'two_exponent_coefficients_unique',
             'two_slots_confluent_rank_two'):
    m = re.search(r"'ConfluentLaneImage517\." + name +
                  r"' depends on axioms: \[([^\]]*)\]", s, re.S)
    if not m or set(map(str.strip, m[1].split(','))) - {
            "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Bad or missing axiom report: " + name)
PY
! grep -En '\b(sorry|admit|native_decide|axiom)\b' "$dir/ConfluentLaneImage517.lean"
python3 "$dir/check.py"
python3 -O "$dir/check.py" > /dev/null
echo "VERIFY OK"
