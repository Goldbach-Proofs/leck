"""Run after lake build Leck.Goal using lake env python tests/mixed-goal/run.py."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

fixtures = Path(__file__).resolve().parent
env = os.environ.copy()
paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
with tempfile.TemporaryDirectory() as work:
    env["LEAN_PATH"] = os.pathsep.join([work, *paths])
    for src in fixtures.glob("*.lean"):
        shutil.copyfile(src, Path(work) / src.name)
    for name in ("Split", "Ordinary"):
        subprocess.run(["lean", "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
    subprocess.run(["lean", "--run", "Test.lean"], cwd=work, env=env, check=True)
