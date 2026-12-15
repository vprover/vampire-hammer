#!/usr/bin/env bash
# Keep the focused polymorphic refutation but simulate a short-budget
# ground failure. Delegate a larger ground search to the real prover.
set -eu

limit=0
seed=0
args=("$@")
while (($#)); do
    case "$1" in
        --time_limit) limit="$2"; shift ;;
        --random_seed) seed="$2"; shift ;;
    esac
    shift
done

input=$(mktemp)
trap 'rm -f -- "$input"' EXIT
cat >"$input"
if grep -qF '!>' "$input"; then
    sleep 0.62
elif [[ "$limit" =~ ^[1-3]d$ ]]; then
    if [[ "$seed" == 1701 ]]; then
        printf '%% SZS status GaveUp\n'
    else
        printf '%% SZS status Timeout\n'
    fi
    exit 0
fi
"${VAMPIRE_BIN:-.lake/vampire/build/vampire}" "${args[@]}" <"$input"
