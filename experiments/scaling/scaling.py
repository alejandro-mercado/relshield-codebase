"""Construct replicated Telecom models and run bounded finite synthesis."""

import argparse, json, multiprocessing as mp, pickle, resource, statistics, sys, time
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE))
sys.path.insert(0, str(CODE / "relshield/src"))


def setup():
    import importlib

    B = importlib.import_module("adapters.build")
    B.bootstrap()
    C1, TEL = B._c1()
    return C1, TEL


def replicate(inst, k):

    from relshield.logic.instance import GENERIC, Instance

    schema = inst.schema
    gen = {s for s, srt in schema.sorts.items() if srt.kind == GENERIC}
    facts = {r: set() for r in schema.relations}
    for i in range(k):
        for rel, tuples in inst.facts.items():
            sig = schema.relations[rel]
            for t in tuples:
                facts[rel].add(
                    tuple(
                        f"{v}#{i}" if (srt in gen and i > 0) else v
                        for v, srt in zip(t, sig)
                    )
                )
    return Instance.build(schema, facts)


def problem(arm, k):
    from relshield.spec.domain import Problem

    C1, TEL = setup()
    return Problem(
        domain=C1.c1_min_domain(arm),
        policy=TEL.no_service_with_overdue_bill(),
        init=(replicate(C1.d0_armed(), k),),
    )


def _finite_child(arm, k, q):
    from relshield.synthesis.pipeline import synthesize

    t = time.monotonic()
    try:
        shield, rep = synthesize(
            problem(arm, k),
            symbolic_phase=False,
            max_states=20000,
            build_arena=True,
            measure_deployment=False,
            one_step_check=False,
        )
        q.put(
            {
                "status": rep.outcome,
                "route": rep.synthesis_route,
                "arena_states": rep.arena_states,
                "finite_stop": getattr(rep, "finite_stop", None),
                "seconds": round(time.monotonic() - t, 2),
                "peak_rss_mb": round(
                    resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1
                ),
            }
        )
    except Exception as e:
        q.put(
            {
                "status": "ERROR",
                "error": repr(e)[:300],
                "seconds": round(time.monotonic() - t, 2),
            }
        )


def finite(arm, k, wall_s):
    q = mp.Queue()
    p = mp.Process(target=_finite_child, args=(arm, k, q))
    p.start()
    p.join(wall_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": "TIMEOUT", "seconds": wall_s}
    return q.get() if not q.empty() else {"status": "FAILURE", "exitcode": p.exitcode}


def stats(xs):
    if not xs:
        return None
    xs = sorted(xs)
    return {
        "n": len(xs),
        "median_us": round(statistics.median(xs), 1),
        "p90_us": round(xs[min(len(xs) - 1, int(0.9 * len(xs)))], 1),
        "max_us": round(xs[-1], 1),
    }
