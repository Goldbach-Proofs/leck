#!/usr/bin/env python3
"""Simulate workers predating applied goals, with and without a stale capability claim."""
import json
import os
from pathlib import Path
import subprocess
import sys

worker = os.environ["LECK_WORKER"]
if sys.argv[1:] == ["capabilities"] and Path(__file__).name == "legacy":
    caps = json.loads(subprocess.check_output([worker, "capabilities"]))
    caps.pop("goalApplications")
    print(json.dumps(caps))
elif sys.argv[1:] == ["serve"]:
    with subprocess.Popen([worker, "serve"], stdin=subprocess.PIPE) as child:
        for line in sys.stdin:
            request = json.loads(line)
            request.get("query", {}).pop("goalOperator", None)
            child.stdin.write(json.dumps(request).encode() + b"\n")
            child.stdin.flush()
        child.stdin.close()
else:
    os.execv(worker, [worker, *sys.argv[1:]])
