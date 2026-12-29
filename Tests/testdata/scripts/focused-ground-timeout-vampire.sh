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
if [[ "$seed" == 1707 ]]; then
    # Return a model only for a polymorphic query. Require a real
    # refutation of the specialized rendering.
    if grep -qF '!>' "$input"; then
        printf '%% SZS status Satisfiable\n'
        exit 0
    fi
elif [[ "$seed" == 1706 ]]; then
    # Simulate a full focused timeout. Let Vampire handle the smaller
    # plan input and the ordinary wide search in the opt-out cases.
    if [[ "$limit" == 10d ]]; then
        sleep 0.93
        printf '%% SZS status Timeout\n'
        exit 0
    fi
elif [[ "$seed" == 1703 || "$seed" == 1705 ]]; then
    # Simulate only native higher-order timeouts. First-order problems
    # and their ground replays still go to the real prover.
    if grep -q '^thf(' "$input"; then
        [[ "$seed" == 1705 || "$limit" == 5d ]]
        printf '%% SZS status Timeout\n'
        exit 0
    fi
elif [[ "$seed" == 1704 ]]; then
    if grep -q '^thf(' "$input" && grep -qF '$tType]' "$input"; then
        [[ "$limit" == 10d ]]
    fi
elif [[ "$seed" == 1702 ]]; then
    # The first staged query gets 200 ms. Spend over 100 ms of it so
    # ground replay must use the rest of the combined staged allowance.
    if grep -qF '!>' "$input"; then
        [[ "$limit" == 2d ]]
        sleep 0.11
    else
        [[ "$limit" =~ ^[12]d$ ]]
    fi
elif grep -qF '!>' "$input"; then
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
