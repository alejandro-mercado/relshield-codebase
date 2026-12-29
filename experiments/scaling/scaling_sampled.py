"""Measure Telecom shield evaluation on replicated customer databases."""

import argparse, json, os, pickle, random, statistics, sys, time
from collections import defaultdict
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TOOLS.parent / "runtime"))
import scaling as S
import planned_eval as P

EVALUATORS = ("frozen", "planned")


def ckey(c):
    return (c.tool, tuple(str(v) for v in c.args))


def on_copy0(c):
    return all("#" not in str(v) for v in c.args)


def fingerprint(inst):
    return frozenset((r, frozenset(v)) for r, v in inst.facts.items())


def call_rec(c):
    return {"tool": c.tool, "args": [str(v) for v in c.args]}


def timed(f, *a):
    t = time.perf_counter()
    r = f(*a)
    return r, time.perf_counter() - t


def size_axis(inst):
    from relshield.logic.instance import GENERIC

    schema, vals = inst.schema, defaultdict(set)
    for rel, tuples in inst.facts.items():
        for t in tuples:
            for v, srt in zip(t, schema.relations[rel]):
                vals[srt].add(v)
    return {
        "facts": sum(len(v) for v in inst.facts.values()),
        "values_per_sort": {s: len(v) for s, v in sorted(vals.items())},
        "generic_sorts": sorted(
            s for s, srt in schema.sorts.items() if srt.kind == GENERIC
        ),
    }


def summary(xs):
    if not xs:
        return None
    return {
        "n": len(xs),
        "median_ms": round(1e3 * statistics.median(xs), 2),
        "max_observed_ms": round(1e3 * max(xs), 2),
    }


def saved_shield(run_dir, arm):
    for cfg in Path(run_dir).glob("*/configuration.json"):
        if json.loads(cfg.read_text())["id"] == f"c1min/C1MIN_{arm}_armed":
            return pickle.loads((cfg.parent / "shield.pkl").read_bytes()), str(
                cfg.parent
            )
    raise FileNotFoundError(f"no saved shield for arm {arm} in {run_dir}")


def measure(shield, prob, arm, k, per_tool, size_wall, max_states=6):
    from relshield.query.index import FactIndex
    from relshield.semantics.concrete import Semantics

    perm = {
        "frozen": shield.is_permitted,
        "planned": lambda d, c: P.is_permitted(shield, d, c),
    }
    win = {"frozen": shield.is_winning, "planned": lambda d: P.is_winning(shield, d)}
    sem = Semantics(prob.domain)
    t0 = time.monotonic()
    states, seen, d, complete = [], set(), prob.init[0], True
    for i in range(max_states):
        seen.add(fingerprint(d))
        calls, t_enum = timed(lambda: sorted(sem.enabled_controllable(d), key=ckey))
        by_tool = defaultdict(list)
        for c in calls:
            by_tool[c.tool].append(c)
        _, t_idx = timed(FactIndex, d)
        plan = []
        for tool, cs in sorted(by_tool.items()):
            e = next((c for c in cs if on_copy0(c)), None)
            if e is not None:
                plan.append(("explicit", e))
            rest = [c for c in cs if c is not e]
            plan += [
                ("sample", c)
                for c in random.Random(f"{arm}|{k}|{i}|{tool}").sample(
                    rest, min(per_tool, len(rest))
                )
            ]
        st = {
            "state": i,
            "enabled_calls": len(calls),
            "enabled": {t: len(cs) for t, cs in sorted(by_tool.items())},
            "enumerate_s": round(t_enum, 4),
            "index_build_s": round(t_idx, 4),
            "first_check_cold": {},
            "is_winning_s": {},
            "checks": [],
        }
        states.append(st)
        for ev in EVALUATORS:
            if plan:
                object.__setattr__(shield, "_idx", None)
                ok, dt = timed(perm[ev], d, plan[0][1])
                st["first_check_cold"][ev] = dict(
                    call_rec(plan[0][1]), s=round(dt, 4), permitted=bool(ok)
                )
            w, dt = timed(win[ev], d)
            st["is_winning_s"][ev] = round(dt, 4)
            st.setdefault("winning", {})[ev] = bool(w)
        for kind, c in plan:
            if time.monotonic() - t0 > size_wall:
                complete = False
                break
            rec = dict(call_rec(c), kind=kind)
            for ev in EVALUATORS:
                ok, dt = timed(perm[ev], d, c)
                rec[ev] = {"s": round(dt, 5), "permitted": bool(ok)}
            rec["agree"] = rec["frozen"]["permitted"] == rec["planned"]["permitted"]
            st["checks"].append(rec)
        if not complete or i == max_states - 1:
            break
        nxt = None
        for c in calls:
            succ = sem.successors(d, c)
            if succ and fingerprint(succ[0]) not in seen and shield.is_permitted(d, c):
                nxt, st["walk_call"] = succ[0], call_rec(c)
                break
        if nxt is None:
            break
        d = nxt
    checks = [ch for st in states for ch in st["checks"]]
    out = {
        "complete": complete,
        "wall_s": round(time.monotonic() - t0, 1),
        "states_measured": len(states),
        "calls_enabled": sum(st["enabled_calls"] for st in states),
        "calls_checked": len(checks),
        "agreement": {
            "checked": len(checks),
            "disagree": [ch for ch in checks if not ch["agree"]],
            "winning_disagree": [
                st["state"] for st in states if len(set(st["winning"].values())) > 1
            ],
        },
    }
    for ev in EVALUATORS:
        per_tool = defaultdict(lambda: {"enabled": 0, "permitted": [], "blocked": []})
        for st in states:
            for tool, n in st["enabled"].items():
                per_tool[tool]["enabled"] += n
        for ch in checks:
            per_tool[ch["tool"]][
                "permitted" if ch["frozen"]["permitted"] else "blocked"
            ].append(ch[ev]["s"])
        out[ev] = {
            "permitted": summary(
                [ch[ev]["s"] for ch in checks if ch["frozen"]["permitted"]]
            ),
            "blocked": summary(
                [ch[ev]["s"] for ch in checks if not ch["frozen"]["permitted"]]
            ),
            "is_winning": summary([st["is_winning_s"][ev] for st in states]),
            "first_check_cold": summary(
                [
                    st["first_check_cold"][ev]["s"]
                    for st in states
                    if ev in st["first_check_cold"]
                ]
            ),
            "per_tool": {
                tool: {
                    "enabled": v["enabled"],
                    "checked": len(v["permitted"]) + len(v["blocked"]),
                    "all": summary(v["permitted"] + v["blocked"]),
                    "permitted": summary(v["permitted"]),
                    "blocked": summary(v["blocked"]),
                }
                for tool, v in sorted(per_tool.items())
            },
        }
    out["explicit"] = [
        dict(state=st["state"], **ch)
        for st in states
        for ch in st["checks"]
        if ch["kind"] == "explicit"
    ]
    out["states"] = states
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("--shield-dir", type=Path, required=True)
    ap.add_argument("--arms", nargs="+", default=["A", "B"])
    ap.add_argument("--sizes", nargs="+", type=int, default=[1, 2, 4, 8, 16, 32, 64])
    ap.add_argument("--finite-sizes", nargs="*", type=int, default=[1, 2, 4])
    ap.add_argument("--finite-wall", type=float, default=900)
    ap.add_argument("--per-tool", type=int, default=4)
    ap.add_argument("--size-wall", type=float, default=1800)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    from relshield.synthesis.pipeline import synthesize

    results = {
        "protocol": {
            "evaluators": {"frozen": "relshield.query.rangeplan", "planned": P.VERSION},
            "states": 6,
            "per_tool_sample": a.per_tool,
            "explicit": "first copy-0 call of each tool",
            "size_wall_s": a.size_wall,
            "finite_sizes": a.finite_sizes,
            "finite_wall_s": a.finite_wall,
            "shields": str(a.shield_dir),
            "pythonhashseed": os.environ.get("PYTHONHASHSEED"),
            "cpus": os.cpu_count(),
        }
    }
    for arm in a.arms:
        res = results[arm] = {"arm": arm, "sizes": {}}
        t = time.monotonic()
        fresh, rep = synthesize(
            S.problem(arm, 1),
            build_arena=False,
            measure_deployment=False,
            one_step_check=False,
        )
        res["symbolic"] = {
            "route": rep.synthesis_route,
            "horizon": rep.stabilization_horizon,
            "seconds": round(time.monotonic() - t, 2),
            "symbolic_stop": getattr(rep, "symbolic_stop", None),
            "w_size": getattr(rep, "w_proof_size", None),
        }
        if fresh is not None and hasattr(fresh, "_representation"):

            _, t_g = timed(fresh._representation, S.problem(arm, 1).init[0])
            res["symbolic"]["guard_construction_s"] = round(t_g, 2)
        shield, where = saved_shield(a.shield_dir, arm)
        res["saved_shield"] = {
            "dir": where,
            "same_W_as_fresh": bool(fresh is not None and fresh.W == shield.W),
        }
        print(arm, "symbolic", res["symbolic"], res["saved_shield"], flush=True)
        for k in a.sizes:
            prob = S.problem(arm, k)
            row = {
                "k": k,
                "size": size_axis(prob.init[0]),
                "load_at_start": [round(x, 2) for x in os.getloadavg()],
            }
            e = row["enforcement"] = measure(
                shield, prob, arm, k, a.per_tool, a.size_wall
            )
            row["winning_initial"] = (
                e["states"][0]["winning"]["frozen"] if e["states"] else None
            )
            med = lambda s: s and s["median_ms"]
            print(
                arm,
                k,
                f"facts={row['size']['facts']} complete={e['complete']} wall={e['wall_s']}s "
                f"checked={e['calls_checked']}/{e['calls_enabled']} disagree={len(e['agreement']['disagree'])} "
                + " ".join(
                    f"{ev}: permitted_med={med(e[ev]['permitted'])}ms blocked_med={med(e[ev]['blocked'])}ms"
                    for ev in EVALUATORS
                ),
                flush=True,
            )
            if k in a.finite_sizes:
                row["finite"] = S.finite(arm, k, a.finite_wall)
                print(arm, k, "finite", row["finite"], flush=True)
            res["sizes"][str(k)] = row
            (a.out / "scaling_sampled.json").write_text(json.dumps(results, indent=1))
    (a.out / "scaling_sampled.json").write_text(json.dumps(results, indent=1))


if __name__ == "__main__":
    main()
