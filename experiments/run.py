"""Run synthesis, classification, runtime measurements, and scaling studies."""

from pathlib import Path
import argparse, json, os, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=ROOT / "output/evaluation")
    p.add_argument("--workers", type=int, default=4)
    a = p.parse_args()
    a.out = a.out.resolve()
    a.out.mkdir(parents=True, exist_ok=True)

    def run(*args):
        subprocess.run(
            [sys.executable, *map(str, args)],
            cwd=ROOT,
            check=True,
            env=dict(os.environ, PYTHONHASHSEED="0"),
        )

    populations = json.loads((ROOT / "experiments/populations.json").read_text())
    ids = a.out / "configurations.json"
    ids.write_text(json.dumps(populations["main"] + populations["extensions"]))
    for name, flags in [("paper", []), ("ablated", ["--ablated"])]:
        directory = a.out / "runs" / name
        run(
            "reproduce.py",
            "synthesize",
            "--ids-file",
            ids,
            "--workers",
            a.workers,
            "--out",
            directory,
            *flags
        )
        run("reproduce.py", "classify", directory, "--workers", a.workers, *flags)
        rows = json.loads((directory / "synthesis.json").read_text())
        selected = [
            r["id"]
            for r in rows
            if r.get("exact_interface_certified")
            and r.get("synthesis_route") == "GLOBAL_SYMBOLIC"
        ]
        finite_ids = a.out / (name + "_finite.json")
        finite_ids.write_text(json.dumps(selected))
        if selected:
            run(
                "reproduce.py",
                "synthesize",
                "--ids-file",
                finite_ids,
                "--workers",
                a.workers,
                "--out",
                a.out / "runs" / ("finite_" + name),
                "--budget-file",
                "experiments/budget_finite_only.json",
                *flags
            )
        (a.out / "runtime").mkdir(exist_ok=True)
        run(
            "reproduce.py",
            "census-decisions",
            a.out / "runtime" / ("census_" + name + ".json"),
            directory,
            *flags
        )
    run("experiments/guard_sizes.py", a.out / "guard_sizes.json", a.out / "runs")
    run("experiments/model_sizes.py", a.out / "model_sizes.json")
    run("experiments/spec_effort.py", a.out / "spec_effort.json")
    run(
        "reproduce.py",
        "scaling",
        a.out / "scaling",
        "--shield-dir",
        a.out / "runs/paper",
    )
    for cid in (
        "banking/dispute_discipline",
        "banking/turn_taking",
        "dcb084/C3_bounded_uncontrollable",
    ):
        run(
            "experiments/scaling/dispute_obligation.py",
            a.out / "scaling/dispute_obligation",
            "--only",
            cid,
        )
    run("reproduce.py", "tables", "--evidence", a.out, "--out", a.out / "paper")


if __name__ == "__main__":
    main()
