#!/bin/sh
set -eu

mode=vampire
seed=
previous=
for arg do
    case "$previous" in
        --mode) mode=$arg ;;
        --random_seed) seed=$arg ;;
    esac
    previous=$arg
done

printf '%s %s\n' "$mode" "$seed" >> artifacts/vampire-portfolio-recovery.log
if [ "$mode" = vampire ]; then
    exec "${VAMPIRE_BIN:-.lake/vampire/build/vampire}" "$@"
fi
cat >/dev/null
case "$seed" in
    17)
        printf '%%  found proof, printing to "/unavailable/vampire-proof"...\n'
        printf '%% ...printing failed.\n'
        exit 1
        ;;
    18)
        printf '%% SZS status Unknown\n'
        ;;
    19)
        printf '%% SZS status Timeout\n'
        ;;
    *)
        exit 2
        ;;
esac
