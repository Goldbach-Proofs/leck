#!/usr/bin/env python3
"""Stop after taking a real store lock. The test kills the owner and retries."""
import json
import os
from pathlib import Path
import sys
import time

if sys.argv[1:] != ["serve"]:
    worker = os.environ["LECK_DEFAULT_WORKER"]
    os.execv(worker, [worker, *sys.argv[1:]])
options = json.loads(sys.stdin.readline())
print(json.dumps({"state": "ready", "independentKernel": int(options.get("independent", False)), "githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}), flush=True)
sys.stdin.readline()
Path(os.environ["LECK_TEST_STARTED"]).write_text(str(os.getpid()))
# Model a worker inside a calculation that never reads its controller's pipe.
time.sleep(60)
