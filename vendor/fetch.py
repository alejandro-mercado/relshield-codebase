"""Fetch pinned upstream sources and verify the benchmark files used by adapters."""

from pathlib import Path
import argparse, hashlib, json, os, subprocess

ROOT = Path(__file__).resolve().parents[1]
ENV = {
    "tau2-bench": "TAU2_BENCH_ROOT",
    "WorkBench": "WORKBENCH_ROOT",
    "appworld": "APPWORLD_ROOT",
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify", action="store_true")
    p.add_argument("--only", choices=ENV)
    a = p.parse_args()
    lock = json.loads((ROOT / "vendor/LOCK.json").read_text())
    errors = []
    for r in lock["repositories"]:
        if a.only and r["name"] != a.only:
            continue
        dest = Path(os.environ.get(ENV[r["name"]], str(ROOT / r["dest"])))
        if not a.verify:
            if not dest.exists():
                subprocess.run(
                    ["git", "clone", "--no-checkout", r["url"], str(dest)], check=True
                )
            elif subprocess.run(
                ["git", "-C", str(dest), "status", "--porcelain"],
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip():
                raise RuntimeError(
                    f"Refusing to change a checkout with local edits: {dest}"
                )
            subprocess.run(
                ["git", "-C", str(dest), "checkout", "--detach", r["commit"]],
                check=True,
            )
            if r["name"] == "appworld":
                subprocess.run(["git", "-C", str(dest), "lfs", "pull"], check=True)
                print(
                    "Install the AppWorld package and data as described in README.md, then run fetch --verify."
                )
        if not a.verify and r["name"] == "appworld":
            continue
        for rel, want in r["verify_files"].items():
            f = dest / rel
            if not f.is_file():
                errors.append(f'{r["name"]}/{rel}: missing')
                continue
            got = hashlib.md5(f.read_bytes()).hexdigest()
            if got != want:
                errors.append(f'{r["name"]}/{rel}: digest mismatch')
        print(r["name"], r["commit"])
    if errors:
        print("\n".join(errors))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
