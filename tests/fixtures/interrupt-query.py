#!/usr/bin/env python3
"""Drop exactly one theorem query after the real worker has checked its target."""
import json
import os
from pathlib import Path
import subprocess
import sys

worker = os.environ["LECK_WORKER"]
marker = Path(__file__).with_name("interrupt-next-query")
if sys.argv[1:] != ["serve"] or not marker.exists():
    os.execv(worker, [worker, *sys.argv[1:]])

with subprocess.Popen([worker, "serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
    try:
        for line in sys.stdin.buffer:
            if "query" in json.loads(line):
                marker.unlink()
                break
            child.stdin.write(line)
            child.stdin.flush()
            for reply in child.stdout:
                sys.stdout.buffer.write(reply)
                sys.stdout.buffer.flush()
                if json.loads(reply)["state"] != "running":
                    break
    finally:
        child.kill()
