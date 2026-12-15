#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe cache get
lake env lean -DwarningAsError=true research/antidecay-growth-517/AntiDecayGrowth517.lean | tee antidecay-growth.log
! grep -q "sorry" antidecay-growth.log
python3 -O research/antidecay-growth-517/check.py
echo "ANTIDECAY-GROWTH VERIFY OK"
