#!/bin/sh
# Solves one instance and prints one ledger line. Usage:
#   sh run.sh m15|m16 U-|T- <Y table>     sh run.sh one1 U|T <0..650>    sh run.sh one2|one3 U|T <0..650>
#   sh run.sh two7|two0 U|T <0..650>      sh run.sh weighted U|T <0..650>
#   sh run.sh nmS|nmE|x <id>              sh run.sh five|four <id>       sh run.sh p <0..19862>
cd "$(dirname "$0")" || exit 1; LIM=${LIMIT:-7200}; T14=../tables/tables14.txt; A="DEEPFROM=10 NOPRE=1 NOLEAF=1 DEEP=1"
o=$(mktemp -d); trap 'rm -rf "$o"' EXIT
case $1 in
m15|m16) cd rectangles; MODE=MIXED K14=$T14 ./rect16 ../tables/U.txt ../tables/T.txt "$2" "$3" "$LIM";;
one1) cd one; ./step1 ../tables/"$2".txt $T14 "$3" free - 0 "$LIM" | cut -f1-10;;
one2) cd one; env $A FREE0=1 WILDMAX=7 ./step2 ../tables/"$2".txt $T14 "$3" "$LIM" all651.txt | grep '^結果';;
one3) cd one; env $A WILD4=1 FULL=1 WILDMAX=7 ./step2 ../tables/"$2".txt $T14 "$3" "$LIM" all651.txt | grep '^結果\|^4個の行'
      env $A FULL=1 WILDMAX=8 ./step2 ../tables/"$2".txt $T14 "$3" "$LIM" all651.txt | grep '^結果';;
two7|two0) cd two; [ "$1" = two7 ] && w=7 || w=2; env $A H4=1 SYM=1 FREE2=1 WILDMAX=$w ./csp13 ../tables/"$2".txt $T14 "$3" "$LIM" all651.txt | grep '^結果';;
weighted) cd weighted; echo "$3 $2" | ./beta13 "$LIM";;
nmS) python3 sat/e3_run.py "$o/a" "$LIM" S relax "$2" | head -1;;
nmE) python3 sat/e3_run.py "$o/a" "$LIM" E relaxsort "$2" | head -1;;
x) python3 sat/e3_run.py "$o/a" "$LIM" X relaxsort "$2" | head -1;;
five|four) echo "$2" > "$o/i"; [ "$1" = five ] && L=flat || L=e1414; python3 sat/j5_full.py "$o/a" "$o/i" + $L:1:"$LIM" | head -1;;
p) cd p; python3 -c "exec(open('p16_all.py').read().split('# 全件')[0]); G=grouped(4); k=sorted(G)[$2]; print($2, len(G[k]), *solve(k[0], G[k], $LIM))";;
*) sed -n 2,6p run.sh; exit 1;; esac
