"""Classify synthesized shields using reachability exploration and symbolic preservation checks."""

from __future__ import annotations

import argparse, collections, json, pickle, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "experiments"))


def explore(
    problem, shield, max_states, wall_s, validate_facts=4000, max_latency_samples=2000
):

    import statistics
    from relshield.logic.evaluate import EvalDomain, holds
    from relshield.logic.instance import canonical_form
    from relshield.query import rangeplan
    from relshield.query.index import FactIndex
    from relshield.semantics.concrete import Semantics

    sem = Semantics(problem.domain)
    psi = problem.policy.psi
    rigid = problem.rigid_set()
    lat_us, win_us = [], []
    checks = {"indexed": 0, "validated": 0, "mismatch": 0}

    def key(inst):

        return canonical_form(inst, rigid)[0]

    def n_facts(inst):
        try:
            return sum(len(v) for v in inst.facts.values())
        except Exception:
            return None

    def sat_psi(inst):
        v = rangeplan.holds(
            inst, psi, {}, EvalDomain(inst), FactIndex(inst), rangeplan.Stats()
        )
        checks["indexed"] += 1
        nf = n_facts(inst)
        if nf is not None and nf <= validate_facts:
            checks["validated"] += 1
            if holds(inst, psi, {}, EvalDomain(inst)) != v:
                checks["mismatch"] += 1
        return v

    t0 = time.monotonic()
    seen = {}
    queue = collections.deque()
    for d in problem.init:
        if key(d) not in seen:
            seen[key(d)] = d
            queue.append(d)
    out = dict(
        n_states=0,
        n_offers=0,
        n_blocked=0,
        n_beyond=0,
        off_scope=0,
        off_W=0,
        B_witness=None,
        L_witness=None,
        closed=False,
        stopped=None,
    )
    while queue:
        if out["n_states"] >= max_states:
            out["stopped"] = "max_states"
            break
        if time.monotonic() - t0 > wall_s:
            out["stopped"] = "wall"
            break
        d = queue.popleft()
        out["n_states"] += 1
        try:
            tw = time.perf_counter()
            winning = shield.is_winning(d)
            win_us.append((time.perf_counter() - tw) * 1e6)
            if not winning:
                out["off_W"] += 1
                continue
        except Exception:
            out["off_scope"] += 1
            continue
        for c in sem.enabled_controllable(d):
            if time.monotonic() - t0 > wall_s:
                out["stopped"] = "wall"
                break
            out["n_offers"] += 1
            try:
                tp = time.perf_counter()
                ok = bool(shield.is_permitted(d, c))
                if len(lat_us) < max_latency_samples:
                    lat_us.append((time.perf_counter() - tp) * 1e6)
            except Exception:
                out["off_scope"] += 1
                continue
            succ = sem.successors(d, c)
            s1 = all(sat_psi(s) for s in succ)
            if not ok:
                out["n_blocked"] += 1
                if out["B_witness"] is None:
                    out["B_witness"] = [str(c), len(d.adom_all())]
                if s1:
                    out["n_beyond"] += 1
                    if out["L_witness"] is None:
                        out["L_witness"] = [str(c), len(d.adom_all())]
                continue
            for s in succ:
                k = key(s)
                if k not in seen:
                    seen[k] = s
                    queue.append(s)
        for c in sem.enabled_uncontrollable(d):
            for s in sem.successors(d, c):
                k = key(s)
                if k not in seen:
                    seen[k] = s
                    queue.append(s)
    else:
        out["closed"] = out["stopped"] is None
    out["seconds"] = round(time.monotonic() - t0, 2)

    def stats(xs):
        if not xs:
            return None
        xs = sorted(xs)
        q = lambda f: xs[min(len(xs) - 1, int(f * len(xs)))]
        return {
            "n": len(xs),
            "median_us": round(statistics.median(xs), 1),
            "p90_us": round(q(0.9), 1),
            "p99_us": round(q(0.99), 1),
            "max_us": round(xs[-1], 1),
        }

    out["decision_latency"] = stats(lat_us)
    out["is_winning_latency"] = stats(win_us)
    out["evaluator_checks"] = checks
    return out


def tools_keep_psi(problem, timeout_ms=10000):
    from relshield.synthesis import smt
    from relshield.synthesis.wp import all_calls_keep

    dom, psi = problem.domain, problem.policy.psi
    res = {}
    for t in dom.tools:
        r = smt.implies_valid(
            dom.schema, psi, all_calls_keep(dom, psi, tools=[t]), timeout_ms
        )
        res[t.name] = r.status
    return res


def classify_row(directory, ablated, max_states, wall_s):
    from adapters import build
    from relshield.synthesis.pipeline import normalise

    r = json.loads((directory / "report.json").read_text())
    cid = r["id"]
    out = {"id": cid, "route": r.get("synthesis_route"), "status": r.get("status")}
    if not r.get("exact_interface_certified"):
        out["class"] = "NC"
        return out
    iw = r.get("initial_states_winning") or []
    out["init_all_winning"] = bool(iw) and all(iw)
    if iw and not all(iw):
        out["class"] = "unenforceable"
        return out
    cfg = next(
        c
        for c in json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
        if c["id"] == cid
    )
    problem = build(cfg)
    if ablated:
        from ablate import ablate

        problem, _ = ablate(problem)
    problem = normalise(problem)
    with (directory / "shield.pkl").open("rb") as f:
        shield = pickle.load(f)
    w_eq_q = (
        r.get("synthesis_route") == "GLOBAL_SYMBOLIC"
        and r.get("stabilization_horizon") == 1
    )
    ex = explore(problem, shield, max_states, wall_s)
    out["explore"] = ex
    out["one_step_equiv_on_winning"] = r.get("one_step_equiv_on_winning")
    if ex["n_beyond"] or r.get("one_step_equiv_on_winning") == "REFUTED":
        out["class"] = "beyond"
    elif ex["n_blocked"]:
        out["class"] = "one-step"
        out["one_step_proved"] = r.get("one_step_equiv_on_winning") == "PROVED"
    elif ex["closed"] and not ex["off_scope"]:
        out["class"] = "none"
    else:
        keep = tools_keep_psi(problem)
        out["tools_keep_psi"] = keep
        ctrl_ok = all(
            keep[t.name] == "PROVED" for t in problem.domain.controllable_tools
        )
        env_ok = all(
            keep[t.name] == "PROVED" for t in problem.domain.uncontrollable_tools
        )
        out["class"] = "none" if ctrl_ok and (w_eq_q or env_ok) else "unverified"
    return out


def _one(args):
    d, ablated, max_states, wall = args
    cid = json.loads((Path(d) / "report.json").read_text())["id"]
    try:
        return cid, classify_row(Path(d), ablated, max_states, wall)
    except Exception as e:
        return cid, {"id": cid, "class": "error", "error": repr(e)[:500]}


def main():
    import concurrent.futures

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run_dir", type=Path)
    p.add_argument("--ablated", action="store_true")
    p.add_argument("--max-states", type=int, default=5000)
    p.add_argument("--wall", type=float, default=300.0)
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--only")
    a = p.parse_args()
    target = a.run_dir / "classes.json"
    done = json.loads(target.read_text()) if target.exists() else {}
    todo = []
    for d in sorted(a.run_dir.iterdir()):
        if not (d / "report.json").exists():
            continue
        cid = json.loads((d / "report.json").read_text())["id"]
        if a.only and cid != a.only:
            continue
        if cid in done and not a.only:
            continue
        todo.append((str(d), a.ablated, a.max_states, a.wall))
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.workers) as pool:
        for cid, res in pool.map(_one, todo):
            done[cid] = res
            print(cid, res["class"], flush=True)
            target.write_text(json.dumps(done, indent=1, default=str) + "\n")


if __name__ == "__main__":
    main()
