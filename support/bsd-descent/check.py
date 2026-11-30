"""Rebuild the research modules after tools/oma.sh setup. Run with python3 check.py."""

import json
import os
from graphlib import TopologicalSorter
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
FC = Path(os.environ.get("OMA_FC", REPO / ".oma/formal-conjectures")).resolve()


def output(*args):
    return subprocess.check_output(args, cwd=FC, text=True).strip()


def main():
    pin = json.loads((REPO / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    if output("git", "rev-parse", "HEAD") != pin:
        raise SystemExit(f"Expected formal-conjectures at {pin}. Run tools/oma.sh setup.")

    sources = {p.stem: p for p in HERE.glob("*.lean")}
    for suffix in ("R1", "R1.H2.R1"):
        name = f"WeierstrassCurve.Affine.Rat.weakBSD.{suffix}"
        sources["OMAReductions.R_" + name.replace(".", "_")] = REPO / "reductions" / (name + ".lean")
    sources["MergedShaTwo"] = REPO / "proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean"
    order = TopologicalSorter()
    for name, source in sources.items():
        imports = [word for line in source.read_text().splitlines()
                   if line.startswith("import ") for word in line.split()[1:]]
        order.add(name, *(dep for dep in imports if dep in sources))

    dependencies = output("lake", "env", "printenv", "LEAN_PATH")
    lean = output("lake", "env", "which", "lean")
    with TemporaryDirectory(dir=REPO / ".oma") as directory:
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + dependencies)
        for name in order.static_order():
            path = Path(directory, *name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[name], path)
            print(f"Checking {name}", flush=True)
            subprocess.run([lean, "--root=" + directory, "-o", path.with_suffix(".olean"), path],
                           cwd=FC, env=env, check=True)


if __name__ == "__main__":
    main()
