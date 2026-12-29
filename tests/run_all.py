"""Run compiler, shield semantics, and runtime evaluator tests."""

from pathlib import Path
import sys, unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "relshield/src"))

if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(
        str(HERE), pattern="test_*.py", top_level_dir=str(HERE)
    )
    raise SystemExit(
        0 if unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful() else 1
    )
