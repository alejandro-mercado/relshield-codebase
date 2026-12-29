"""Run synthesis in isolated processes under the published per-instance budgets."""

from pathlib import Path
import argparse, concurrent.futures, dataclasses, gzip, hashlib, json, os, pickle, re, resource, subprocess, sys, time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "experiments"))


def dump(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, default=str) + "\n")


def setup_error(cfg):
    from adapters.environments import vendorpaths

    kind = cfg["builder"]["kind"]
    name, root, variable = {
        "workbench": ("WorkBench", vendorpaths.WORKBENCH, "WORKBENCH_ROOT"),
        "appworld": ("appworld", vendorpaths.APPWORLD, "APPWORLD_ROOT"),
    }.get(kind, ("tau2-bench", vendorpaths.TAU2_BENCH, "TAU2_BENCH_ROOT"))
    if not root.is_dir():
        return (
            f"Required benchmark checkout is missing: {root}. "
            f"Run: python reproduce.py fetch --only {name}; "
            f"or set {variable} to an existing checkout."
        )
    return None


def failure_reason(path):
    lines = path.read_text(errors="replace").strip().splitlines()
    for i in range(len(lines) - 1, -1, -1):
        if re.match(r"^[A-Za-z_][\w.]*:", lines[i]):
            return "\n".join(lines[i:])[-4000:]
    return "\n".join(lines[-8:])[-4000:] or "Worker exited without an error message."


def worker(cid, directory, ablated=False, budget_file=None):
    from adapters import build, fingerprint

    cfg = next(
        c
        for c in json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
        if c["id"] == cid
    )
    budget = json.loads(
        (
            Path(budget_file) if budget_file else ROOT / "experiments/budget.json"
        ).read_text()
    )
    problem = build(cfg)
    actual = fingerprint(problem)
    expected = json.loads((ROOT / "adapters/fingerprints.json").read_text())[cid]
    if actual["ft"] != expected["ft"]:
        raise ValueError(
            f"{cid}: formal input fingerprint differs from the published input"
        )
    ablation = None
    if ablated:

        from ablate import ablate

        problem, ablation = ablate(problem)
        actual = fingerprint(problem)
    worker_started = time.monotonic()

    import z3 as _z3

    Z3 = {"checks": 0, "seconds": 0.0, "max_s": 0.0, "sat": 0, "unsat": 0, "unknown": 0}
    _orig_check = _z3.Solver.check

    def _check(self, *a, **k):
        t_c = time.monotonic()
        res = _orig_check(self, *a, **k)
        dt = time.monotonic() - t_c
        Z3["checks"] += 1
        Z3["seconds"] += dt
        Z3["max_s"] = max(Z3["max_s"], dt)
        Z3[str(res)] = Z3.get(str(res), 0) + 1
        return res

    _z3.Solver.check = _check
    started = time.monotonic()
    from relshield.synthesis.pipeline import synthesize, normalise

    if "certify_rlimit" in budget:

        import relshield.synthesis.smt as _smt

        _smt.CERTIFY_RLIMIT = int(budget["certify_rlimit"])

    shield, report = synthesize(
        problem,
        **{
            k: budget[k]
            for k in (
                "max_iters",
                "smt_timeout_ms",
                "max_states",
                "build_arena",
                "prefer",
                "measure_deployment",
                "one_step_check",
                "measurement_wall_s",
                "symbolic_wall_s",
                "symbolic_phase",
            )
            if k in budget
        },
    )
    fields = (
        "domain",
        "synthesis_route",
        "certificate_mechanism",
        "certificate_scope",
        "exact_interface_certified",
        "stabilization_horizon",
        "runtime_representation",
        "outcome",
        "one_step_equiv_on_winning",
        "one_step_equiv_on_scope",
        "timings",
    )
    row = {k: getattr(report, k, None) for k in fields}
    row.update(
        id=cid,
        status=report.outcome,
        initial_family=cfg["initial_family"],
        menu=cfg["menu"],
        psi_id=cfg["psi_id"],
        wall_s=time.monotonic() - started,
        peak_memory_kb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        input_fingerprint=actual["ft"],
        ablated=bool(ablated),
        ablation=ablation,
        budget=budget,
        optimizations=getattr(report, "optimizations", None),
        decomposed_k1=getattr(report, "decomposed_k1", None),
        boundedness_detail=(report.boundedness.detail if report.boundedness else None),
        notes_tail=list(report.notes)[-6:],
    )
    fx = getattr(report, "fixpoint", None)
    if fx is not None:
        row["fixpoint"] = {
            "certified": fx.certified,
            "level": fx.level,
            "horizon": fx.horizon,
            "detail": fx.detail,
            "stop": getattr(fx, "stop", None),
            "k1_refuted": getattr(fx, "k1_refuted", None),
            "paused_at": getattr(fx, "paused_at", None),
            "iterate_sizes": [it.size for it in fx.iterates],
            "rounds": getattr(fx, "rounds", None),
        }
    ru = resource.getrusage(resource.RUSAGE_SELF)
    row.update(
        synth_wall_s=row["wall_s"],
        symbolic_stop=getattr(report, "symbolic_stop", None),
        finite_stop=getattr(report, "finite_stop", None),
        phase_log=getattr(report, "phase_log", None),
        smt=dict(Z3, seconds=round(Z3["seconds"], 3), max_s=round(Z3["max_s"], 3)),
        cpu_user_s=round(ru.ru_utime, 2),
        cpu_sys_s=round(ru.ru_stime, 2),
        guard_size=(lambda g: g() if callable(g) else g)(
            getattr(report, "guard_size", None)
        ),
        w_deploy_size=getattr(report, "w_deploy_size", None),
        covered_states=getattr(report, "covered_states", None),
        table_states=getattr(report, "table_states", None),
        measurement_states=getattr(report, "scoring_population_states", None),
        measurement_status=getattr(report, "scoring_population", None),
        n_controllable=len(problem.domain.controllable_tools),
        n_uncontrollable=len(problem.domain.uncontrollable_tools),
    )
    row["arena"] = {
        k: getattr(report, a, None)
        for k, a in [
            ("states", "arena_states"),
            ("edges", "arena_edges"),
            ("good", "arena_good"),
            ("winning_states", "winning_states"),
        ]
    }
    row["boundedness_proved"] = bool(report.boundedness and report.boundedness.proved)
    row["boundedness_b"] = dict(report.boundedness.b) if report.boundedness else None
    if shield is not None:
        t_iw = time.monotonic()
        row["initial_states_winning"] = [
            bool(shield.is_winning(i)) for i in normalise(problem).init
        ]
        row["initial_check_s"] = round(time.monotonic() - t_iw, 3)
        with (directory / "shield.pkl").open("wb") as f:
            pickle.dump(shield, f)
        from relshield.logic.instance import Instance
        from relshield.semantics.concrete import Call

        from references import load

        refs = load().get(cid, [])
        checks = []
        for r in refs:
            if r["config_id"] != cid:
                continue
            inst = Instance.build(
                (
                    shield.domain.schema
                    if hasattr(shield, "domain")
                    else normalise(problem).domain.schema
                ),
                r["facts"],
            )
            try:
                actual_label = bool(
                    shield.is_permitted(inst, Call(r["tool"], tuple(r["args"])))
                )
                checks.append(
                    {
                        "state_sha": r["state_sha"],
                        "tool": r["tool"],
                        "args": r["args"],
                        "expected": bool(r["label"]),
                        "actual": actual_label,
                    }
                )
            except Exception as exc:
                checks.append({"error": str(exc), "state_sha": r["state_sha"]})
        dump(directory / "reference_checks.json", checks)
        row["reference_decisions_checked"] = len(checks)
        row["reference_decisions_match"] = (
            all("error" not in c and c["actual"] == c["expected"] for c in checks)
            if checks
            else None
        )
    row["worker_wall_s"] = round(time.monotonic() - worker_started, 3)
    row["peak_memory_kb"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    dump(directory / "report.json", row)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--group",
        choices=[
            "main",
            "extensions",
        ],
        default="main",
    )
    p.add_argument("--only", help="Exact configuration identifier")
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--out", type=Path, default=ROOT / "output/synthesis")
    p.add_argument("--worker", help=argparse.SUPPRESS)
    p.add_argument(
        "--ablated",
        action="store_true",
        help="Remove state-preserving controllable calls",
    )
    p.add_argument("--budget-file", help="Synthesis budget JSON")
    p.add_argument("--ids-file", help="JSON list of configuration identifiers")
    a = p.parse_args()
    if a.worker:
        a.out.mkdir(parents=True, exist_ok=True)
        sys.path.insert(0, str(ROOT / "experiments"))
        worker(a.worker, a.out, ablated=a.ablated, budget_file=a.budget_file)
        return
    populations = json.loads((ROOT / "experiments/populations.json").read_text())
    ids = [a.only] if a.only else populations[a.group]
    if a.ids_file:
        ids = json.loads(Path(a.ids_file).read_text())
    allowed = set().union(*map(set, populations.values()))
    if any(i not in allowed for i in ids):
        p.error("Unknown configuration identifier")
    configurations = {
        c["id"]: c
        for c in json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
    }
    wall = json.loads(
        (
            Path(a.budget_file) if a.budget_file else ROOT / "experiments/budget.json"
        ).read_text()
    )["wall_s"]

    def run(cid):
        directory = (
            a.out
            / hashlib.sha256(
                (cid + ("#ablated" if a.ablated else "")).encode()
            ).hexdigest()[:16]
        )
        directory.mkdir(parents=True, exist_ok=True)
        dump(directory / "configuration.json", {"id": cid})
        error = setup_error(configurations[cid])
        if error:
            result = {
                "id": cid,
                "status": "SETUP_ERROR",
                "exact_interface_certified": False,
                "error": error,
            }
            dump(directory / "report.json", result)
            print(f"{cid} SETUP_ERROR: {error}", flush=True)
            return result
        cmd = (
            [
                sys.executable,
                str(Path(__file__).resolve()),
                "--worker",
                cid,
                "--out",
                str(directory),
            ]
            + (["--ablated"] if a.ablated else [])
            + (
                ["--budget-file", str(Path(a.budget_file).resolve())]
                if a.budget_file
                else []
            )
        )
        env = dict(
            os.environ,
            PYTHONHASHSEED="0",
            RELSHIELD_PROGRESS=str(directory / "progress.json"),
        )
        with (directory / "stdout.log").open("w") as stdout, (
            directory / "stderr.log"
        ).open("w") as stderr:
            proc = subprocess.Popen(
                cmd, stdout=stdout, stderr=stderr, env=env, start_new_session=True
            )
            try:
                code = proc.wait(timeout=wall)
            except subprocess.TimeoutExpired:
                import signal

                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                code = None
        if code == 0:
            result = json.loads((directory / "report.json").read_text())
        else:
            result = {
                "id": cid,
                "status": "TIMEOUT" if code is None else "FAILURE",
                "exact_interface_certified": False,
                "wall_s": wall if code is None else None,
                "returncode": code,
            }
            result["stderr_log"] = str(directory / "stderr.log")
            if (directory / "progress.json").exists():
                try:
                    result["progress"] = json.loads(
                        (directory / "progress.json").read_text()
                    )
                except Exception:
                    pass
            result["error"] = (
                f"Worker exceeded the {wall}-second wall-clock budget."
                if code is None
                else failure_reason(directory / "stderr.log")
            )
            dump(directory / "report.json", result)
        print(cid, result["status"], result.get("error", ""), flush=True)
        return result

    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        rows = list(pool.map(run, ids))
    dump(a.out / "synthesis.json", rows)
    if any(r.get("status") in ("FAILURE", "SETUP_ERROR") for r in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
