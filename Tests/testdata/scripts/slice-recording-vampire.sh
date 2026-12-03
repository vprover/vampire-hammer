#!/bin/sh
# Records each call as "<ho|fo> <time limit> <plain|abstraction>" in
# $VAMPIRE_SLICE_LOG (default artifacts/vampire-slices.log), then answers at
# once without searching: Timeout for a higher-order (THF) problem and
# Satisfiable, an early end, for a first-order one.
log="${VAMPIRE_SLICE_LOG:-artifacts/vampire-slices.log}"
limit=""
mode=plain
while [ $# -gt 0 ]; do
  case "$1" in
    --time_limit) limit="$2"; shift ;;
    --func_ext) [ "$2" = abstraction ] && mode=abstraction; shift ;;
  esac
  shift
done
input=$(cat)
case "$input" in
  *"thf("*) dialect=ho; status=Timeout ;;
  *) dialect=fo; status=Satisfiable ;;
esac
mkdir -p "$(dirname "$log")"
echo "$dialect $limit $mode" >> "$log"
echo "% SZS status $status for mock"
