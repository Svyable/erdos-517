#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake env lean -DwarningAsError=true research/section-product-517/SectionProduct517.lean | tee /tmp/section-product-517.log
! grep -Eq "sorry|error" /tmp/section-product-517.log
python3 -O research/section-product-517/check.py
echo "section-product-517 VERIFY OK"
