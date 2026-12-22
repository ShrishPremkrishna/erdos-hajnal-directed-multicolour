#!/usr/bin/env bash
# Replays every declaration of this project in a fresh kernel, one module at a time, after ./check.sh.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./recheck.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
LIBS=$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)
PATH="$PATH:$HOME/.elan/bin"
CHECKER="$(elan which lean | xargs dirname)/leanchecker"
for m in Statement ConstructionStatement \
  Construction.{Counting,Dependency,Roles,Spread,Words,Comparison,Extraction} ConstructionProof \
  Host Cut Rates Directed Multicolour Main; do
  LEAN_PATH=".lake/direct:$LIBS" "$CHECKER" "ErdosHajnal.$m"
  echo "replayed $m"
done
