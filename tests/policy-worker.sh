#!/bin/sh
set -eu
case "$1" in
    capabilities|serve)
        LEAN_PATH="$LECK_TEST_LIB${LEAN_PATH:+:$LEAN_PATH}" exec lean --run "$LECK_TEST_ROOT/examples/Policy.lean" "$@" ;;
    *) exec "$LECK_DEFAULT_WORKER" "$@" ;;
esac
