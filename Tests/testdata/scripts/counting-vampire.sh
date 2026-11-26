#!/bin/sh
set -eu
# Count invocations in $VAMPIRE_COUNT_FILE (default artifacts/vampire-count), then
# run the replay-enabled Vampire.
echo run >> "${VAMPIRE_COUNT_FILE:-artifacts/vampire-count}"
exec "${VAMPIRE_BIN:-.lake/vampire/build/vampire}" "$@"
