"""Construct retained synthesis problems and fingerprint their formal inputs."""

from __future__ import annotations
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
from typing import Dict
from .bootstrap import install as _bootstrap_paths

HERE = Path(__file__).resolve().parent
_BOOTSTRAPPED = False


def bootstrap():
    global _BOOTSTRAPPED
    if not _BOOTSTRAPPED:
        _bootstrap_paths()
        _BOOTSTRAPPED = True


def _sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()[:16]


def _inst_digest(inst) -> str:
    return _sha(
        json.dumps(
            {r: sorted(map(str, ts)) for r, ts in inst.facts.items()}, sort_keys=True
        )
    )


def alpha(f, n=None):
    from relshield.logic.formula import substitute, Var

    if n is None:
        n = [0]
    cls = type(f).__name__
    if cls in ("Forall", "Exists", "AtLeast"):
        new = f"_v{n[0]}"
        n[0] += 1
        body = alpha(substitute(f.body, {f.var: Var(new)}), n)
        return type(f)(
            **{
                **{k: getattr(f, k) for k in f.__dataclass_fields__},
                "var": new,
                "body": body,
            }
        )
    if hasattr(f, "subs"):
        return type(f)(subs=tuple((alpha(s, n) for s in f.subs)))
    if hasattr(f, "sub"):
        return type(f)(sub=alpha(f.sub, n))
    if hasattr(f, "body"):
        return type(f)(
            **{
                **{k: getattr(f, k) for k in f.__dataclass_fields__},
                "body": alpha(f.body, n),
            }
        )
    return f


def fourtuple(problem) -> Dict[str, str]:
    from relshield.logic.formula import size

    d = problem.domain
    sd = _sha(repr(d.schema))
    td = _sha("|".join((_sha(repr(t)) for t in sorted(d.tools, key=lambda x: x.name))))
    idd = _sha("|".join((_inst_digest(i) for i in problem.init)))
    ad = _sha(repr(alpha(problem.policy.psi)))
    return {
        "schema_digest": sd,
        "tools_digest": td,
        "init_digest": idd,
        "psi_alpha_digest": ad,
        "ft": _sha("|".join([sd, td, idd, ad])),
        "domain_name": d.name,
        "n_tools": len(d.tools),
        "n_controllable": len(d.controllable_tools),
        "init_facts": sum((len(v) for v in problem.init[0].facts.values())),
        "psi_size": size(problem.policy.psi),
    }


_CACHE: Dict[str, object] = {}


def _c1():
    if "c1" not in _CACHE:
        bootstrap()
        import c1_domain as C1
        import telecom as TEL

        _CACHE["c1"] = (C1, TEL)
    return _CACHE["c1"]


def _wd():
    if "wd" not in _CACHE:
        bootstrap()
        import telecom as TEL
        from relshield.spec.schedule import key_scheduled
        from relshield.adapters.tau2_telecom import load_instance

        _CACHE["wd"] = (
            TEL,
            key_scheduled(TEL.WRITE_DOMAIN, "customer"),
            load_instance(schema=TEL.SCHEMA),
        )
    return _CACHE["wd"]


def _workbench():
    if "wb" not in _CACHE:
        bootstrap()
        import vendorpaths as VP

        cwd = os.getcwd()
        os.chdir(VP.require(VP.WORKBENCH, "the WorkBench checkout"))
        try:
            import workbench_domain as WB
            import slices as RC

            insts = {}
            for dep in RC.DEPS:
                insts[dep] = WB.instance_from_state(
                    RC.slice_state(crm_small=dep.startswith("wb-crm"))
                )
            _CACHE["wb"] = (WB, RC, insts)
        finally:
            os.chdir(cwd)
    return _CACHE["wb"]


def _appworld(app: str):
    key = f"aw:{app}"
    if key not in _CACHE:
        bootstrap()
        import appworld_projected as ap
        from database import World, disk_snapshot, pick_todoist_user
        from shrink import shrink_todoist, shrink_simple_note

        if app == "todoist":
            w = World(["todoist"], disk_snapshot("registry_td", ["todoist"]))
            me = pick_todoist_user(w)
            shrink_todoist(w, me, keep_projects=1, keep_tasks=1, keep_sections=0)
            U0 = ap.td_principals(w.models, me)
            P0 = ap.td_base_projects(w.models, me)
            T = w.models.todoist
            projects = [p for p in T.Project.all() if p.id in P0 or p.user_id == me]
            secs = [
                s for s in T.Section.all() if s.project_id in {p.id for p in projects}
            ]
            inst = ap.td_project(
                w.models,
                me,
                U0,
                P0,
                [p.name for p in projects] + ["R81 unused project name"],
                [s.name for s in secs] + ["R81 unused section name"],
            )
            _CACHE[key] = (ap, inst)
        else:
            w = World(["simple_note"], disk_snapshot("registry_sn", ["simple_note"]))
            me = w.models.simple_note.User.all()[0].id
            U0 = ap.sn_principals(w.models, me)
            shrink_simple_note(w, me)
            notes = [n for n in w.models.simple_note.Note.all() if n.user_id in U0]
            inst = ap.sn_project(
                w.models, me, U0, [n.title for n in notes] + ["PORT3 unused note title"]
            )
            _CACHE[key] = (ap, inst)
    return _CACHE[key]


def _airline_projected():
    if "apj" not in _CACHE:
        bootstrap()
        import airline_projected as APJ

        _CACHE["apj"] = APJ
    return _CACHE["apj"]


def _banking_p4():
    if "bk" not in _CACHE:
        bootstrap()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(
            io.StringIO()
        ):
            import bk_domain as B
        _CACHE["bk"] = B
    return _CACHE["bk"]


X19_DEPLOY = {
    "common": (("I6M8JQ",), ("HAT001",), 1, 4),
    "commoncert": (("K1NW8N",), (), 1, 4),
    "teethbag": (("T1QOBS",), (), 3, 4),
    "teethitin": (("T1QOBS",), ("HAT001", "HAT002"), 2, 4),
    "teethcert": (("AQHB3C", "66NJCE"), (), 2, 4),
}
SHORT2POL = {
    "NCAF": "no_cancel_after_flown",
    "CGRD": "cancellation_grounds",
    "AM5P": "at_most_five_passengers",
    "ITIN": "itinerary_endpoints_preserved",
    "BAGS": "baggage_allowance_consistency",
    "CERT": "certificate_eligibility",
}
BK_RUNS = {
    "BK_BK4c_BKACC": ("BK-ACC", "BK-4c", ["ar72c5d8e3"], {"account": 5, "_in_psi": 1}),
    "BK_BK3c_BKCARD": ("BK-CARD", "BK-3c", ["kj93a7b2e1"], {"card": 4, "_in_psi": 1}),
    "BK_BK3f_BKCARD": ("BK-CARD", "BK-3f", ["kj93a7b2e1"], {"card": 4}),
    "BK_BK6_BKCCNF": ("BK-CC-NF", "BK-6", ["e3f4a5b6c7"], {}),
}
BK_ALIAS = {"BK-3f": "BK-3", "BK-4c": "BK-4", "BK-3c": "BK-3"}


def build(cfg) -> "object":
    bootstrap()
    if isinstance(cfg, str):
        cfg = {"id": cfg, "builder": {"kind": "native", "config": cfg}}
    b = cfg["builder"]
    kind = b["kind"]
    from relshield.spec.domain import Policy, Problem

    if kind == "native":
        import registry

        return registry.build(b["config"])
    if kind == "c1min":
        C1, TEL = _c1()
        dom = C1.c1_min_domain(b["arm"])
        return Problem(
            domain=dom, policy=TEL.no_service_with_overdue_bill(), init=(C1.d0_armed(),)
        )
    if kind == "wd":
        TEL, dom, db = _wd()
        return Problem(domain=dom, policy=getattr(TEL, b["policy_fn"])(), init=(db,))
    if kind == "workbench":
        WB, RC, insts = _workbench()
        pol = next((f() for f in WB.PSI_FAMILY if f().name == b["psi_name"]))
        return Problem(
            domain=RC.DEPS[b["deployment"]], policy=pol, init=(insts[b["deployment"]],)
        )
    if kind == "appworld":
        ap, inst = _appworld(b["app"])
        if b["app"] == "todoist":
            dom = ap.td_domain(getattr(ap, b["menu_const"]))
            prov, mk = ap.TD_POLICIES[b["psi_name"]]
        else:
            dom = ap.sn_domain(getattr(ap, b["menu_const"]), name=b["domain_name"])
            prov, mk = ap.SN_POLICIES[b["psi_name"]]
        psi = mk() if callable(mk) else mk
        return Problem(
            domain=dom,
            policy=Policy(name=b["psi_name"], psi=psi),
            init=(inst,),
            rigid_from_init=False,
        )
    if kind == "airline_projected":
        APJ = _airline_projected()
        ids, extra, mb, mp = X19_DEPLOY[b["deployment"]]
        menu = APJ.FROZEN_MENU if b["menu"] == "frozen" else APJ.FULL_MENU
        prob, _, _ = APJ.problem(
            SHORT2POL[b["policy_short"]],
            ids,
            extra,
            tools=menu,
            max_bags=mb,
            max_pax=mp,
        )
        return prob
    if kind == "banking":
        B = _banking_p4()
        from relshield.logic.formula import conj as _conj
        from relshield.synthesis.pipeline import capacity_sentence

        dep, pid, users, cap = BK_RUNS[b["run"]]
        cap2 = {k: v for k, v in (cap or {}).items() if not k.startswith("_")}
        prob = B.problem(dep, BK_ALIAS.get(pid, pid), users, cap2 or None)
        if (cap or {}).get("_in_psi"):
            extra = [
                capacity_sentence(prob.domain.schema, s, n) for s, n in cap2.items()
            ]
            prob = Problem(
                domain=prob.domain,
                policy=Policy(
                    name=prob.policy.name + "+cap",
                    psi=_conj(prob.policy.psi, *extra),
                    capacity=cap2,
                ),
                init=prob.init,
            )
        return prob
    raise KeyError(f"no builder for kind {kind!r} (row {cfg['id']!r})")


def fingerprint(problem) -> Dict[str, str]:
    return fourtuple(problem)
