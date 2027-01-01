#!/bin/sh
# Compiles the programs and creates the list of placements for p. Needs a C++17 compiler, Python 3 and CaDiCaL 3.1.1.
set -e; cd "$(dirname "$0")"; CXX=${CXX:-c++}
"${CADICAL:-cadical}" --version
$CXX -O2 -std=c++17 rectangles/rect16.cpp -o rectangles/rect16 & $CXX -O2 -std=c++17 one/step1.cpp -o one/step1 &
$CXX -O2 -std=c++17 one/step2.cpp -o one/step2 & $CXX -O2 -std=c++17 two/csp13.cpp -o two/csp13 &
$CXX -O3 -std=c++17 weighted/beta13.cpp -o weighted/beta13 & $CXX -O2 -std=c++17 sat/f1_lratcheck.cpp -o sat/f1_lratcheck & wait
for f in rectangles/rect16 one/step1 one/step2 two/csp13 weighted/beta13 sat/f1_lratcheck; do [ -x "$f" ]; done
(cd p && python3 p16_cases.py | tail -1)
