#!/bin/sh
set -eu

seed=
ext=
previous=
for arg do
    case "$previous" in
        --random_seed) seed=$arg ;;
        --func_ext) ext=$arg ;;
    esac
    previous=$arg
done

input=$(cat)
# The polymorphic search reports a refutation with a decodable certificate,
# while its ground retry returns a model.
if [ "$seed" = 25 ]; then
    case "$input" in
        *'!>'*) seed=23 ;;
        *) seed=18 ;;
    esac
fi
case "$seed" in
    17) echo '% SZS status Timeout for mock' ;;
    18) echo '% SZS status Satisfiable for mock' ;;
    19) echo '% SZS status GaveUp for mock' ;;
    20)
        echo 'mock process error' >&2
        exit 1
        ;;
    21)
        cat <<'PROOF'
% SZS status Theorem for mock
% SZS output start Proof for mock
tff(broken,plain,).
% SZS output end Proof for mock
PROOF
        ;;
    22)
        case "$input" in
            *"thf("*) echo '% SZS status Timeout for mock' ;;
            *) echo '% SZS status Satisfiable for mock' ;;
        esac
        ;;
    23)
        cat <<'PROOF'
% SZS status Theorem for mock
% SZS output start Proof for mock
tff(tautology,plain,$true).
% SZS output end Proof for mock
PROOF
        ;;
    24)
        if [ "$ext" = abstraction ]; then
            echo '% SZS status GaveUp for mock'
        else
            echo '% SZS status Satisfiable for mock'
        fi
        ;;
    26)
        case "$input" in
            *"thf("*) echo '% SZS status Satisfiable for mock' ;;
            *) echo '% SZS status CounterSatisfiable for mock' ;;
        esac
        ;;
    *) exit 2 ;;
esac
