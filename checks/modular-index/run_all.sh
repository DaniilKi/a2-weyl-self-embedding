#!/bin/bash
# Centre map of Phi modulo a prime p (default 31): degree exactly 4.  One process at a time, about 2 minutes, < 0.5 GB.
# Needs python3 with numpy and sympy.  Usage: bash run_all.sh [p]     (checked for p = 29, 31, 37)
cd "$(dirname "$0")"
set -eo pipefail
P="${1:-31}"
python -X utf8 -B fibre_form.py | tail -1            # S, T as operators in the fibre coordinate y, exact over Q
python -X utf8 -B fibre_centre.py "$P" 9 | tail -1   # S^p, T^p on the fibre, exact mod p
python -X utf8 -B degree.py "$P" 8 | tail -1         # quartic relation (degree <= 4), irreducibility, gcd step
python -X utf8 -B module_check.py "$P" 6 | tail -1   # direct check on p^2-dimensional A_2(F_p)-modules; 4-point fibre (degree >= 4)
echo ALL PASS
