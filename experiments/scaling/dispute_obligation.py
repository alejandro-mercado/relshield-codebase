"""Measure finite synthesis and enforcement as dispute obligations increase."""

import argparse, dataclasses, json, multiprocessing as mp, queue, resource, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [
    str(ROOT / "relshield/src"),
    str(ROOT),
    str(ROOT / "experiments"),
    str(ROOT / "experiments/scaling"),
]
from scaling import replicate

IDS = [
    "dcb084/C3_bounded_uncontrollable",
    "banking/dispute_discipline",
    "banking/turn_taking",
]
SYNTH_WALL, EXPLORE_MAX, EXPLORE_WALL = 900.0, 5000, 300.0


def problem(cid, k):
    from adapters import build

    cfg = {
        c["id"]: c
        for c in json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
    }[cid]
    p = build(cfg)
    return dataclasses.replace(p, init=tuple(replicate(s, k) for s in p.init))


def size_of(inst):
    f = inst.facts
    disputed = {t for (t,) in f.get("Disputed", ())}
    return {
        "facts": sum(len(v) for v in f.values()),
        "accounts": len({a for (_, a) in f.get("TxnAccount", ())}),
        "obligations": sum(t not in disputed for (t,) in f.get("Raised", ())),
        "open_disputes": len(f.get("OpenDispute", ())),
    }


def child(cid, k, q):
    from relshield.synthesis.pipeline import normalise, synthesize
    from classify import explore

    t = time.monotonic()
    prob = problem(cid, k)
    rec = {"id": cid, "k": k, **size_of(prob.init[0])}
    shield, rep = synthesize(
        prob,
        symbolic_phase=False,
        max_states=20000,
        build_arena=True,
        measure_deployment=False,
        one_step_check=False,
    )
    rec.update(
        status=rep.outcome,
        route=rep.synthesis_route,
        certified=bool(rep.exact_interface_certified),
        arena_states=rep.arena_states,
        finite_stop=getattr(rep, "finite_stop", None),
        initial_states_winning=getattr(rep, "initial_states_winning", None),
        shield_kind=type(shield).__name__,
        synth_s=round(time.monotonic() - t, 2),
        synth_peak_mb=round(
            resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1
        ),
    )
    q.put(("synth", rec))
    if rec["certified"]:
        t = time.monotonic()
        ex = explore(normalise(prob), shield, EXPLORE_MAX, EXPLORE_WALL)
        q.put(
            (
                "explore",
                {
                    "n_states": ex.get("n_states"),
                    "closed": ex.get("closed"),
                    "stopped": ex.get("stopped"),
                    "n_offers": ex.get("n_offers"),
                    "n_blocked": ex.get("n_blocked"),
                    "n_beyond": ex.get("n_beyond"),
                    "off_scope": ex.get("off_scope"),
                    "decision_latency": ex.get("decision_latency"),
                    "seconds": round(time.monotonic() - t, 2),
                    "peak_mb": round(
                        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1
                    ),
                },
            )
        )


def one(cid, k):
    q = mp.Queue()
    p = mp.Process(target=child, args=(cid, k, q))
    p.start()
    try:
        _, rec = q.get(timeout=SYNTH_WALL)
    except queue.Empty:
        p.kill()
        p.join()
        return {
            "id": cid,
            "k": k,
            "status": "TIMEOUT",
            "certified": False,
            "synth_s": SYNTH_WALL,
            "exitcode": p.exitcode,
        }
    if rec["certified"]:
        try:
            rec["explore"] = q.get(timeout=EXPLORE_WALL + 60)[1]
        except queue.Empty:
            rec["explore"] = {"status": "TIMEOUT"}
    p.join(30)
    if p.is_alive():
        p.kill()
        p.join()
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("--only", choices=IDS, required=True)
    ap.add_argument(
        "--sizes", type=int, nargs="+", choices=range(1, 6), default=[1, 2, 3, 4, 5]
    )
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    slug = a.only.replace("/", "__")
    rows = []
    for k in a.sizes:
        rec = one(a.only, k)
        rows.append(rec)
        print(json.dumps(rec), flush=True)
        if not rec.get("certified"):
            break
    (a.out / f"{slug}.json").write_text(
        json.dumps(
            {
                "id": a.only,
                "sizes": a.sizes,
                "synth_wall_s": SYNTH_WALL,
                "explore": [EXPLORE_MAX, EXPLORE_WALL],
                "rows": rows,
            },
            indent=1,
        )
        + "\n"
    )


if __name__ == "__main__":
    main()
