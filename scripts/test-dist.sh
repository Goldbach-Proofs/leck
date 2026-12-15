#!/bin/sh
# Keep the original entry point and run the same checks as the release workflow.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 "$root/scripts/test-dist.py" "$@"
