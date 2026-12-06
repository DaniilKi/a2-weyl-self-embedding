#!/bin/bash
# Runs the exact checks of unit a2-01-07 one after the other (no parallelism). Total about 30 minutes, < 2 GB.
# Needs python3 with sympy.  Intended location in the public repository: checks/ at the repository root (so that the default paths below work).
# Variables: WITNESS (path of Witness.lean), OLDCHECKS (folder with check_fixed_fibre.py and check_coordinates.py;
#            repository: ../support/01).
cd "$(dirname "$0")"
set -eo pipefail
WITNESS="${WITNESS:-../lean/Witness.lean}"
OLDCHECKS="${OLDCHECKS:-../support/01}"
python -X utf8 check_fibre_order.py | tail -1            # abstract Ore algebra, basis calculation (9 s)
python -X utf8 r2_fibre_numeric.py | tail -1              # right-ordered Ore algebra, numeric a (seconds)
python -X utf8 check_order_zero_action.py | tail -1       # differential operators on y^n, explicit b (5 min)
python -X utf8 r2_rebuild_operators.py | tail -1          # operators from the paper's formulas over Q(x,q) (4 min)
python -X utf8 check_paper_vs_lean_tables.py "$WITNESS" | tail -1   # paper formulas versus Lean tables (7 min)
python -X utf8 "$OLDCHECKS/check_fixed_fibre.py" | tail -1   # (5 s)
python -X utf8 "$OLDCHECKS/check_coordinates.py" | tail -1   # (7.5 min)
echo ALL PASS
