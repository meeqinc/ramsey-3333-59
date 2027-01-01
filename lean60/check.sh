#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir checked
export LEAN_PATH="$PWD/checked"
export LEAN_NUM_THREADS=1
lean --version
while read -r mod; do
  echo "$mod"
  lean -s 524288 -j1 -o "checked/$mod.olean" "$mod.lean"
done < order.txt
