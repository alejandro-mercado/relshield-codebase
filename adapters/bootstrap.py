"""Load the compiler and domain adapters from the artifact directory."""

from __future__ import annotations
import sys
import types
from pathlib import Path
from typing import Dict, List

HERE = Path(__file__).resolve().parent
ENV = HERE / "environments"
DIRS: List[Path] = [
    ENV,
    ENV / "tau2",
    ENV / "authored",
    ENV / "families",
    ENV / "workbench",
    ENV / "appworld",
]
_DONE = False


def _ensure_compiler() -> None:
    try:
        import relshield

        if getattr(relshield, "__file__", None):
            return
        del sys.modules["relshield"]
    except ImportError:
        pass
    src = HERE.parent / "relshield" / "src"
    if not (src / "relshield" / "__init__.py").is_file():
        raise SystemExit(
            f"the RelShield compiler is not importable and is not in this tree at {src}.\n  install it with:  pip install ./relshield"
        )
    sys.path.insert(0, str(src))
    import relshield


def _republish(dotted: str, directory: Path) -> None:
    if dotted in sys.modules or not directory.is_dir():
        return
    parent, _, leaf = dotted.rpartition(".")
    mod = types.ModuleType(dotted)
    mod.__path__ = [str(directory)]
    mod.__doc__ = (
        f"Bound by adapters.bootstrap: the modules of {directory} as {dotted}."
    )
    sys.modules[dotted] = mod
    if parent:
        __import__(parent)
        setattr(sys.modules[parent], leaf, mod)


def install() -> Dict[str, str]:
    global _DONE
    if not _DONE:
        for d in DIRS:
            if str(d) not in sys.path:
                sys.path.insert(0, str(d))
        _ensure_compiler()
        _republish("relshield.adapters", ENV / "tau2")
        _DONE = True
    import relshield

    return {
        "relshield": str(Path(relshield.__file__).resolve().parent),
        "adapters": str(HERE),
        "relshield.adapters": str(ENV / "tau2"),
    }
