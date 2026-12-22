"""Replay all production sources in small batches to bound peak memory use."""
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def replay(modules):
    env = dict(os.environ, LEANREGRET_MODULES=" ".join(modules), LEAN_NUM_THREADS="1")
    result = subprocess.run(["lean", "-DwarningAsError=true", "scripts/Replay.lean"],
                            env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    checked = [line.removeprefix("replayed ") for line in result.stdout.splitlines()
               if line.startswith("replayed ")]
    if checked != modules:
        raise SystemExit(f"Incomplete kernel replay for {modules}")


def main():
    modules = []
    for root in ("LeanOptimization", "LeanOCO", "LeanOptML", "LeanControl", "LeanRegret", "OCOSolutions", "OptMLSolutions", "ControlSolutions"):
        paths = [Path(root + ".lean"), *sorted(Path(root).rglob("*.lean"))]
        for path in paths:
            compiled = Path(".lake/build/lib/lean") / path.with_suffix(".olean")
            if not compiled.is_file():
                raise SystemExit(f"Missing {compiled}. Run lake build first.")
            modules.append(".".join(path.with_suffix("").parts))
    batches = [modules[i:i + 12] for i in range(0, len(modules), 12)]
    workers = int(os.environ.get("LEANREGRET_WORKERS", "2"))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(replay, batches))
    print(f"Replayed all {len(modules)} production modules.")


if __name__ == "__main__":
    main()
