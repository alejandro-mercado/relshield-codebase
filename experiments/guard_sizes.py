"""Measure the deployed guards of synthesized shields."""

import json, pickle, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "relshield/src"))
RUNS = ("paper", "ablated", "finite_paper", "finite_ablated")


def main():
    from relshield.logic.formula import size

    F = Path(sys.argv[2])
    out = {}
    for run in RUNS:
        if not (F / run).is_dir():
            continue
        for d in sorted(p for p in (F / run).iterdir() if (p / "shield.pkl").exists()):
            cid = json.loads((d / "configuration.json").read_text())["id"]
            t0 = time.time()
            with (d / "shield.pkl").open("rb") as f:
                sh = pickle.load(f)
            kind = type(sh).__name__
            row = {"run": run, "id": cid, "kind": kind}
            guards = None
            if kind == "SymbolicShield":
                row["guards_cached"] = hasattr(sh, "_gcache")
                row["coverage"] = sh.coverage is not None
                row["W_size"] = size(sh.W)
                row["W_proof_size"] = (
                    size(sh.W_proof) if sh.W_proof is not None else None
                )
                guards = sh._guards()
            elif kind == "FiniteOneStepShield":
                guards = sh.guards
            if guards is not None:
                row["guard_sizes"] = {k: size(v) for k, v in sorted(guards.items())}
                row["guard_total"] = sum(row["guard_sizes"].values())
                row["guard_max"] = max(row["guard_sizes"].values(), default=0)
                row["native_sizes"] = {
                    t.name: size(t.guard) for t in sh.domain.controllable_tools
                }
                row["native_total"] = sum(row["native_sizes"].values())
            row["load_s"] = round(time.time() - t0, 2)
            out[f"{run}|{cid}"] = row
            print(
                run,
                cid,
                kind,
                row.get("guard_total"),
                row.get("guard_max"),
                row.get("W_size"),
                row.get("native_total"),
                row["load_s"],
                flush=True,
            )
            del sh
    Path(sys.argv[1]).write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
