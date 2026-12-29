"""Run verification, table generation, replay, and experimental evaluation."""

from pathlib import Path
import argparse, os, subprocess, sys

ROOT = Path(__file__).resolve().parent
COMMANDS = {
    "verify": "experiments/verify.py",
    "tables": "experiments/tables.py",
    "replay": "experiments/replay.py",
    "synthesize": "experiments/synthesize.py",
    "classify": "experiments/classify.py",
    "run": "experiments/run.py",
    "scaling": "experiments/scaling/scaling_sampled.py",
    "census-decisions": "experiments/runtime/census_decisions.py",
    "inputs": "experiments/inputs.py",
    "fetch": "vendor/fetch.py",
    "test": "tests/run_all.py",
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("command", choices=COMMANDS)
    p.add_argument("args", nargs=argparse.REMAINDER)
    a = p.parse_args()
    env = dict(os.environ)
    env.setdefault("PYTHONHASHSEED", "0")
    return subprocess.call(
        [sys.executable, str(ROOT / COMMANDS[a.command]), *a.args], cwd=ROOT, env=env
    )


if __name__ == "__main__":
    raise SystemExit(main())
