"""Write the two controller-owned manifests for the documented batch example."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARTIFACTS = Path(".lake/build/lib/lean")


def binding(name):
    artifact = ARTIFACTS / (name.replace(".", "/") + ".olean")
    parts = [artifact]
    if (ROOT / (str(artifact) + ".private")).is_file():
        parts += [Path(str(artifact) + suffix) for suffix in (".server", ".private")]
    return {"name": name, "path": str(artifact), "sha256": [
        hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in parts]}


for filename, target, names in [
    ("library.json", "Lab.Spec", ["Lab.Spec"]),
    ("proof.json", "Lab.Proof", ["Lab.Spec", "Lab.Proof"]),
]:
    manifest = {"targets": [target], "modules": [binding(n) for n in names]}
    (ROOT / filename).write_text(json.dumps(manifest, indent=2) + "\n")
