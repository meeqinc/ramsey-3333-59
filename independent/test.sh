#!/bin/sh
# Short test: one light instance per input, about a minute. Every line must report no solution.
cd "$(dirname "$0")"; export LIMIT=600; o=$(mktemp -d)
i=0; while read a; do i=$((i+1)); (r=$(sh run.sh $a 2>&1 | tr '\n' ' '); case $r in *解なし*|*INFEAS*|*"result 20"*PASS*|*不可*) v=OK;; *) v="NOT OK";; esac; echo "$v  $a  | $(echo "$r" | cut -c1-110)" > "$o/$i") &
 [ $((i % 3)) = 0 ] && wait; done <<X
m16 U- U
one1 T 0
two7 U 352
weighted U 110
nmS 14
nmE 4728
x 7
five 120
p 0
X
wait; cat "$o"/*; [ "$(grep -l '^OK' "$o"/* | wc -l)" -eq "$i" ] && echo "test passed"; rm -r "$o"
