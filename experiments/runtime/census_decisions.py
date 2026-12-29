"""Measure and compare indexed and selective evaluators on grounded census calls."""

import argparse, json, pickle, random, statistics, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODE = HERE.parents[1]
sys.path[:0] = [
    str(HERE),
    str(CODE / "relshield/src"),
    str(CODE),
    str(CODE / "experiments"),
]
import planned_eval as P


def ms(xs, f):
    return round(1e3 * f(xs), 3) if xs else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("dirs", nargs="+", type=Path)
    ap.add_argument("--ablated", action="store_true")
    ap.add_argument("--per-tool", type=int, default=4)
    ap.add_argument("--row-wall", type=float, default=600)
    a = ap.parse_args()
    from adapters import build
    from relshield.semantics.concrete import Semantics
    from relshield.synthesis.pipeline import normalise

    configs = {
        c["id"]: c
        for c in json.loads((CODE / "experiments/configs.json").read_text())["rows"]
    }
    out = {}
    for d in a.dirs:
        for rp in sorted(d.glob("*/report.json")):
            r = json.loads(rp.read_text())
            if not (
                r.get("exact_interface_certified")
                and r.get("synthesis_route") == "GLOBAL_SYMBOLIC"
            ):
                continue
            cid = r["id"]
            problem = build(configs[cid])
            if a.ablated:
                from ablate import ablate

                problem, _ = ablate(problem)
            problem = normalise(problem)
            shield = pickle.loads((rp.parent / "shield.pkl").read_bytes())
            sem = Semantics(problem.domain)
            t0, checks, complete = time.monotonic(), [], True
            for si, s in enumerate(problem.init):
                calls = sorted(
                    sem.enabled_controllable(s),
                    key=lambda c: (c.tool, tuple(map(str, c.args))),
                )
                by = {}
                for c in calls:
                    by.setdefault(c.tool, []).append(c)
                plan = []
                for tool, cs in sorted(by.items()):
                    plan += [cs[0]] + random.Random(f"{cid}|{si}|{tool}").sample(
                        cs[1:], min(a.per_tool, len(cs) - 1)
                    )
                if plan:
                    shield.is_permitted(s, plan[0])
                for c in plan:
                    if time.monotonic() - t0 > a.row_wall:
                        complete = False
                        break
                    tf = time.perf_counter()
                    f = bool(shield.is_permitted(s, c))
                    tf = time.perf_counter() - tf
                    tp = time.perf_counter()
                    p = bool(P.is_permitted(shield, s, c))
                    tp = time.perf_counter() - tp
                    checks.append(
                        {
                            "state": si,
                            "tool": c.tool,
                            "args": [str(v) for v in c.args],
                            "frozen_s": round(tf, 6),
                            "planned_s": round(tp, 6),
                            "permitted": f,
                            "agree": f == p,
                        }
                    )
                if not complete:
                    break
            fr, pl = [x["frozen_s"] for x in checks], [x["planned_s"] for x in checks]
            out[cid] = {
                "facts": (
                    sum(len(v) for v in problem.init[0].facts.values())
                    if problem.init
                    else None
                ),
                "initial_states": len(problem.init),
                "checked": len(checks),
                "complete": complete,
                "blocked": sum(not x["permitted"] for x in checks),
                "disagree": sum(not x["agree"] for x in checks),
                "frozen_median_ms": ms(fr, statistics.median),
                "frozen_max_ms": ms(fr, max),
                "planned_median_ms": ms(pl, statistics.median),
                "planned_max_ms": ms(pl, max),
                "checks": checks,
            }
            print(cid, {k: v for k, v in out[cid].items() if k != "checks"}, flush=True)
            a.out.write_text(json.dumps(out, indent=1))
    a.out.write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
