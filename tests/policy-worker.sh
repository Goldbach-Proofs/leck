#!/bin/sh
set -eu
case "$1" in
    capabilities|serve)
        LD_LIBRARY_PATH="$(lean --print-prefix)/lib/lean${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
        export LD_LIBRARY_PATH
        LEAN_PATH="$LECK_TEST_LIB${LEAN_PATH:+:$LEAN_PATH}" exec lean \
            --load-dynlib="$LECK_TEST_ROOT/.lake/build/lib/libleck_Leck.so" \
            --run "${LECK_TEST_POLICY:-$LECK_TEST_ROOT/examples/Policy.lean}" "$@" ;;
    *) exec "$LECK_DEFAULT_WORKER" "$@" ;;
esac
