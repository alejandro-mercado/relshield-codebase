"""Locate pinned benchmark sources and private adapter scratch space."""

from __future__ import annotations
import os
from pathlib import Path

ARTIFACT_ROOT = Path(__file__).resolve().parents[2]
VENDOR = Path(os.environ.get("RELSHIELD_VENDOR") or ARTIFACT_ROOT / "vendor")


def _root(env_var: str, name: str) -> Path:
    return Path(os.environ.get(env_var) or VENDOR / name)


TAU2_BENCH = _root("TAU2_BENCH_ROOT", "tau2-bench")
WORKBENCH = _root("WORKBENCH_ROOT", "WorkBench")
APPWORLD = _root("APPWORLD_ROOT", "appworld")
SCRATCH = Path(
    os.environ.get("RELSHIELD_SCRATCH") or ARTIFACT_ROOT / "output" / "adapter_scratch"
)


def require(
    path: Path, what: str, fetch_hint: str = "python reproduce.py fetch"
) -> Path:
    if not path.exists():
        raise FileNotFoundError(
            f"{what} is not present at {path}.\nRun `{fetch_hint}` to clone it at the revision pinned in vendor/LOCK.json."
        )
    return path
