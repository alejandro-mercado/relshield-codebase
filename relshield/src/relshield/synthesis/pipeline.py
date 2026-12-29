"""Coordinate symbolic synthesis, boundedness proofs, and finite-game solving."""

from __future__ import annotations
import time
from dataclasses import dataclass, field, replace
from time import monotonic as _monotonic
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from ..logic.formula import (
    Atom,
    AtLeast,
    Exists,
    Formula,
    Not,
    Top,
    Var,
    conj,
    implies,
    size,
)
from ..logic.instance import GENERIC, Instance, Schema, Value
from ..runtime.shield import Shield, SymbolicShield
from ..spec.domain import Domain, Policy, Problem
from . import smt
from .boundedness import (
    BoundednessCertificate,
    _init_satisfies,
    capacity_sentence,
    certify_boundedness,
    occurs_formula,
)
from .fixpoint import Certifier, FixpointResult, default_certifiers, iterate_fixpoint
from .fragment import FragmentReport, StarvationReport, classify, starvation_check
from .game import ArenaOverflow, GameShield, synthesize_game
from .lowering import Certificate, choose_deployment, lower_guards
from .wp import F, all_calls_keep, env_closed, forall_active, identity_branches_of, wp

_forall_active = forall_active


def init_satisfies_integrity(problem: Problem) -> Tuple[int, int, List[str]]:
    from ..logic.evaluate import EvalDomain, holds

    ics = list(problem.domain.integrity)
    if not ics or not problem.init:
        return (0, 0, [])
    ok = 0
    notes: List[str] = []
    from ..query import rangeplan
    from ..query.index import FactIndex

    for i, d in enumerate(problem.init):
        dom = EvalDomain(d)
        idx = FactIndex(d)
        for j, ic in enumerate(ics):
            if rangeplan.holds(d, ic, {}, dom, idx, rangeplan.Stats()):
                ok += 1
            else:
                notes.append(
                    f"initial state {i} FALSIFIES declared integrity constraint {j}"
                )
    return (ok, len(problem.init) * len(ics), notes)


def inductive_integrity(
    problem: Problem, timeout_ms: int = 10000
) -> Tuple[List[Formula], List[str]]:
    schema = problem.domain.schema
    candidates: List[Formula] = list(problem.domain.integrity)
    notes: List[str] = []
    if not candidates:
        return ([], notes)


    import os
    proof_forms = {id(ic): ic for ic in candidates}
    if os.environ.get("RELSHIELD_DECOMPOSED_PROOFS", "1") == "1":
        from .proof_opt import reduce_adom
        for ic in candidates:
            proof_forms[id(ic)], _ = reduce_adom(problem.domain, ic, min(timeout_ms, 1000))

    def preserved(ic: Formula, assume: Sequence[Formula]) -> Tuple[bool, str]:
        for t in problem.domain.tools:
            f = wp(problem.domain, t, proof_forms[id(ic)], identity_fast_path=True)
            for p, srt in reversed(t.params):
                f = _forall_active(schema, p, srt, f)
            r = smt.implies_valid(schema, conj(*(proof_forms[id(a)] for a in assume)), f, timeout_ms)
            if not r.proved:
                return (False, f"not preserved by {t.name}: {r.detail}")
        return (True, "preserved by every tool")

    changed = True
    while changed and candidates:
        changed = False
        for ic in list(candidates):
            ok, why = preserved(ic, candidates)
            if not ok:
                candidates.remove(ic)
                notes.append(f"integrity constraint dropped ({why})")
                changed = True
                break
    for _ in candidates:
        notes.append("integrity constraint proved inductive (jointly)")
    return (candidates, notes)


@dataclass
class SynthesisReport:
    domain: str
    policy: str
    static_errors: List[str] = field(default_factory=list)
    integrity_notes: List[str] = field(default_factory=list)
    boundedness: Optional[BoundednessCertificate] = None
    fragment: Optional[FragmentReport] = None
    starvation: Optional[StarvationReport] = None
    fixpoint: Optional[FixpointResult] = None
    synthesis_route: str = "NONE"
    certificate_mechanism: str = "NONE"
    certificate_scope: str = "NONE"
    stabilization_horizon: Optional[int] = None
    runtime_representation: str = "NONE"
    outcome: str = "NO_CERTIFICATE"
    exact_interface_certified: bool = False
    finite_licence: Optional[object] = None
    renaming_condition: str = "NOT_NEEDED"
    renaming_checks: Dict[str, str] = field(default_factory=dict)
    coverage_mode: str = "NONE"
    covered_states: Optional[int] = None
    table_states: Optional[int] = None
    boundedness_consumed_by_route: bool = False
    scoring_population: str = "NONE"
    scoring_population_states: Optional[int] = None
    scoring_population_budget: Dict[str, object] = field(default_factory=dict)
    scoring_population_detail: str = ""
    tier: str = "none"
    horizon: Optional[int] = None
    certificate: str = "NONE"
    scope: str = "none"
    w_proof_size: Optional[int] = None
    w_deploy_size: Optional[int] = None
    emitted_guard_total: Optional[int] = None
    emitted_guard_max: Optional[int] = None
    emitted_guard_sizes: Optional[Dict[str, int]] = None
    deploy_representation: str = "none"
    deploy_provenance: str = "none"
    deploy_scope: str = "none"
    deploy_coverage: Optional[int] = None
    rewrites: List[str] = field(default_factory=list)
    deploy_candidates: List[str] = field(default_factory=list)
    identity_branches: List[str] = field(default_factory=list)
    native_enabledness: Dict[str, int] = field(default_factory=dict)
    arena_states: Optional[int] = None
    arena_edges: Optional[int] = None
    arena_good: Optional[int] = None
    arena_first_bad: Optional[int] = None
    winning_states: Optional[int] = None
    timings: Dict[str, float] = field(default_factory=dict)
    notes: List[str] = field(default_factory=list)
    n_uncontrollable: int = 0
    ic_base_case: Optional[Tuple[int, int]] = None
    env_closed: Optional[bool] = None
    env_closed_detail: str = ""
    one_step_equiv_on_winning: str = "UNKNOWN"
    one_step_equiv_on_scope: str = "UNKNOWN"
    one_step_equiv_scope: str = "NONE"
    n_separating_decisions: Optional[int] = None
    n_separating_decisions_in_scope: Optional[int] = None
    one_step_equiv_coincide: bool = False
    one_step_equiv_detail: str = ""
    guard_representation: str = "none"
    guard_provenance: str = "none"

    @property
    def guard_size(self) -> Optional[int]:
        return self.w_proof_size

    def deployment_certificate(self) -> str:
        lines = [
            f"DEPLOYMENT CERTIFICATE  {self.domain} / {self.policy}",
            f"  requirement      AG psi ({self.policy})",
            f"  route            {self.synthesis_route}   mechanism={self.certificate_mechanism}   k*={self.stabilization_horizon}",
            f"  cert scope       {self.certificate_scope}",
            f"  runtime repr     {self.runtime_representation}",
            f"  outcome          {self.outcome}   exact_interface_certified={self.exact_interface_certified}",
            (
                f"  regime           arena good={self.arena_good} winning={self.winning_states}"
                if self.arena_states is not None
                else "  regime           no arena built"
            ),
            f"  runtime backend  {('finite table over canonical representatives' if self.tier == 'game' else 'symbolic (first-order guard per tool)')}",
            f"  representation   {self.deploy_representation}   provenance={self.deploy_provenance}   licensed on={self.deploy_scope}"
            + (
                f"   confined to {self.deploy_coverage} certified states"
                if self.deploy_coverage is not None
                else ""
            ),
            f"  |W_proof|        {self.w_proof_size}",
            f"  |W_deploy|       {self.w_deploy_size}",
        ]
        if self.emitted_guard_total is not None:
            lines.append(
                f"  sum_a |G_a|      {self.emitted_guard_total}   (max {self.emitted_guard_max})"
            )
        elif self.deploy_representation in ("finite-table", "arena-table"):
            lines.append("  sum_a |G_a|      n/a -- this shield deploys no formula")
        else:
            lines.append(
                "  sum_a |G_a|      not measured (synthesize(..., measure_deployment=True) to fill it in)"
            )
        if self.boundedness is not None:
            lines.append(
                f"  boundedness      proved={self.boundedness.proved} b={self.boundedness.b}"
            )
        if self.ic_base_case is not None:
            ok, tot = self.ic_base_case
            lines.append(
                f"  IC base case     {ok}/{tot} CHECKED BY EVALUATION on the declared initial family (the STEP is proved; the base case is not, and no deployed rewrite is IC-dependent)"
            )
        if self.covered_states is not None:
            lines.append(
                f"  coverage         covered(D) over {self.covered_states} good, expanded canonical states of {self.table_states} table states, decided by {self.coverage_mode}"
            )
            lines.append(
                "  off-scope        FAIL CLOSED: permitted(D) = [], is_permitted = False, is_winning = False.  No exception is the safety policy; scope_status(D) reports the condition so a harness can count it"
            )
        if self.finite_licence is not None:
            lines.append("  finite licence   " + self.finite_licence.line())
        if self.scoring_population not in ("NONE", ""):
            lines.append(
                f"  measurement pop  {self.scoring_population} -- {self.scoring_population_detail}"
            )
        if self.n_uncontrollable:
            lines.append(
                f"  uncontrollable   {self.n_uncontrollable} tool(s); Q_psi closed under G_u: {self.env_closed}"
            )
        if self.identity_branches:
            lines.append("  identity lowering " + ", ".join(self.identity_branches))
        for r in self.rewrites:
            lines.append("  rewrite          " + r)
        for c in self.deploy_candidates:
            lines.append("  candidate        " + c)
        if self.emitted_guard_sizes:
            lines.append(
                "  per controllable tool:   |Pre_a| = native enabledness, |G_a| = the check the deployment evaluates"
            )
            for name, g in sorted(self.emitted_guard_sizes.items()):
                pre = self.native_enabledness.get(name)
                lines.append(f"    {name:<28} |Pre_a|={pre:<6} |G_a|={g}")
        return "\n".join(lines)

    def summary(self) -> str:
        lines = [
            f"domain={self.domain} policy={self.policy}",
            f"route={self.synthesis_route} mechanism={self.certificate_mechanism} scope={self.certificate_scope} representation={self.runtime_representation} outcome={self.outcome} exact={self.exact_interface_certified} k*={self.stabilization_horizon}",
        ]
        if self.boundedness:
            lines.append(
                f"boundedness: proved={self.boundedness.proved} b={self.boundedness.b} ({self.boundedness.detail})"
            )
        if self.n_uncontrollable:
            lines.append(
                f"uncontrollable tools={self.n_uncontrollable} Q_psi closed under G_u: {self.env_closed} ({self.env_closed_detail})"
            )
        if self.fragment:
            lines.append(self.fragment.summary())
        if self.w_proof_size is not None:
            lines.append(
                f"|W_proof|={self.w_proof_size} (certified iterate; NOT a deployed check) |W_deploy|={self.w_deploy_size} representation={self.deploy_representation} provenance={self.deploy_provenance} licensed-on={self.deploy_scope}"
            )
        if self.emitted_guard_total is not None:
            lines.append(
                f"emitted guards: sum_a |G_a|={self.emitted_guard_total} max_a |G_a|={self.emitted_guard_max} over {len(self.emitted_guard_sizes or {})} controllable tools"
            )
        if self.arena_states is not None:
            lines.append(
                f"arena: {self.arena_states} states / {self.arena_edges} edges (good={self.arena_good}, first-bad={self.arena_first_bad}, winning={self.winning_states})"
            )
        lines.append(
            "timings: " + ", ".join((f"{k}={v:.3f}s" for k, v in self.timings.items()))
        )
        for n in self.notes:
            lines.append("note: " + n)
        for e in self.static_errors:
            lines.append("ERROR: " + e)
        return "\n".join(lines)


def normalise(problem: Problem) -> Problem:
    from ..logic.relativise import explicit_adom
    from ..spec.domain import Domain, Policy, Problem as _P

    sch = problem.domain.schema
    dom = Domain(
        name=problem.domain.name,
        schema=sch,
        tools=problem.domain.tools,
        integrity=tuple((explicit_adom(sch, ic) for ic in problem.domain.integrity)),
        integrity_provenance=tuple((p for _, p in problem.domain.integrity_items())),
    )
    pol = Policy(
        name=problem.policy.name,
        psi=explicit_adom(sch, problem.policy.psi),
        capacity=problem.policy.capacity,
    )
    return _P(
        domain=dom,
        policy=pol,
        init=problem.init,
        rigid_from_init=problem.rigid_from_init,
    )


def synthesize(
    problem: Problem,
    fresh_pool: Optional[Mapping[str, Sequence[Value]]] = None,
    max_iters: int = 6,
    smt_timeout_ms: int = 30000,
    finite_phase: bool = True,
    max_states: int = 20000,
    measure_deployment: bool = False,
    one_step_check: bool = True,
    *,
    build_arena: Optional[bool] = None,
    prefer: Optional[str] = None,
    enum_only_diagnostic: bool = False,
    measurement_population: bool = True,
    measurement_max_states: int = 2000,
    measurement_wall_s: Optional[float] = None,
    symbolic_wall_s: Optional[float] = None,
    symbolic_phase: bool = True,
) -> Tuple[Optional[Shield], SynthesisReport]:
    from .coverage import covered_scope_of
    from .finite_licence import finite_licence
    from .taxonomy import (
        CERTIFIED_FINITE as SCOPE_CERTIFIED_FINITE,
        DERIVED,
        DISABLED,
        ENUM_ONLY,
        FINITE_CERTIFIED,
        FINITE_GAME_LIFT,
        FINITE_TABLE,
        GLOBAL as SCOPE_GLOBAL,
        GLOBAL_SMT,
        GLOBAL_SYMBOLIC,
        LEVEL_BY_CERTIFICATE,
        SCOPE_NAMES,
        NORMALIZED_IDENTITY,
        NO_CERTIFICATE,
        OK,
        ONE_STEP,
        SYMBOLIC_WINNING,
        UNAVAILABLE,
    )

    if build_arena is not None:
        finite_phase = bool(build_arena)
    if prefer not in (None, "symbolic"):
        raise ValueError(
            f"prefer={prefer!r} is unsupported: the finite phase is reachable ONLY when the global symbolic budget is exhausted (the synthesis contract), so a caller cannot ask for the finite table on a row that certified globally."
        )
    rep = SynthesisReport(domain=problem.domain.name, policy=problem.policy.name)
    T_SYN = _monotonic()
    rep.phase_log = []

    import json as _json, os as _os
    from . import fixpoint as _fxmod

    _prog = _os.environ.get("RELSHIELD_PROGRESS")

    def progress(current, rounds=None):
        if _prog:
            try:
                with open(_prog, "w") as fh:
                    _json.dump({"current": current, "t_s": round(_monotonic() - T_SYN, 1),
                                "done": rep.phase_log, "rounds": rounds}, fh)
            except Exception:
                pass

    def mark(name, t_from):
        import resource as _res

        rep.phase_log.append({"phase": name, "start_s": round(t_from - T_SYN, 3), "end_s": round(_monotonic() - T_SYN, 3),
                              "peak_rss_kb_so_far": _res.getrusage(_res.RUSAGE_SELF).ru_maxrss})
        progress(f"after {name}")

    _fxmod.PROGRESS_HOOK = (lambda rounds: progress("symbolic", rounds)) if _prog else None

    problem = normalise(problem)
    t0 = time.time()
    m_static = _monotonic()
    bad = problem.domain.creates_values_of_rigid_sort()
    rep.static_errors.extend(bad)
    if bad:
        rep.timings["static"] = time.time() - t0
        rep.outcome = "FAILURE"
        return (None, rep)
    ics, notes = inductive_integrity(problem, smt_timeout_ms // 3)
    rep.integrity_notes = notes


    rep.integrity_notes.append(
        "Integrity base-case evaluation is deferred until a certificate relies on it"
    )
    rep.n_uncontrollable = len(problem.domain.uncontrollable_tools)
    if rep.n_uncontrollable:
        r = env_closed(problem.domain, problem.policy.psi, ics, smt_timeout_ms // 3)
        rep.env_closed = bool(r and r.proved)
        rep.env_closed_detail = r.detail if r is not None else ""
        rep.notes.append(
            "Q_psi is provably closed under the uncontrollable interface: the uncontrollable conjunct of F_psi is vacuous, so the collapse of prop:stutter survives here"
            if rep.env_closed
            else "Q_psi is NOT provably closed under the uncontrollable interface: the environment may leave the one-step-safe region on its own, so S_1 is not sound and the fixpoint is doing real work"
        )
    rep.fragment = classify(problem)
    rep.starvation = starvation_check(problem)
    if rep.starvation.starves:
        rep.notes.extend(rep.starvation.detail)
        rep.notes.append(
            "the winning region will be empty for a reason attributable to the declared capacity, not to the policy; report unrealizable AT THIS CAPACITY"
        )
    rep.timings["static"] = time.time() - t0
    mark("static", m_static)


    rep.optimizations = {"start_at_requirement": True, "decomposed_first_step": True, "deferred_integrity_checks": True,
                 "reorder_size_before_certify": True, "indexed_evaluator": True,
                 "symbolic_wall_s": symbolic_wall_s, "symbolic_phase": symbolic_phase}
    m_sym = _monotonic()
    progress("symbolic")
    if symbolic_phase:
        fx = _global_symbolic_phase(problem, rep, max_iters, smt_timeout_ms, ics=ics, wall_s=symbolic_wall_s)
    else:
        fx = FixpointResult([], False, "NONE", None, "symbolic phase skipped (finite-only ablation)", stop="skipped")
        rep.fixpoint = fx
        rep.timings["fixpoint"] = 0.0
    mark("symbolic", m_sym)
    rep.symbolic_stop = fx.stop

    def symbolic_finish(fx, pool):
        rep.synthesis_route = GLOBAL_SYMBOLIC
        rep.certificate_mechanism = (
            NORMALIZED_IDENTITY if fx.level == "L0" else GLOBAL_SMT
        )
        rep.certificate_scope = SCOPE_GLOBAL
        rep.stabilization_horizon = fx.horizon
        rep.tier = "symbolic"
        rep.horizon = fx.horizon
        rep.certificate = fx.level
        rep.scope = "global"
        rep.notes.append(fx.detail)
        game = None
        m_meas = _monotonic()
        progress("measurement")
        if finite_phase and measurement_population:
            game = _measurement_population(
                problem, rep, pool, measurement_max_states, measurement_wall_s
            )
        else:
            rep.scoring_population = DISABLED
            rep.scoring_population_detail = "measurement population switched off by the caller; the Delta(E) columns are null and nothing else is affected"
        mark("measurement", m_meas)
        m_fin = _monotonic()
        progress("finish")
        out = _finish(
            problem,
            rep,
            fx,
            game=game,
            pool=pool,
            coverage=None,
            level=LEVEL_BY_CERTIFICATE[GLOBAL_SYMBOLIC, rep.certificate_mechanism],
            cert_scope="global",
            smt_timeout_ms=smt_timeout_ms,
            one_step_check=one_step_check,
            measure_deployment=measure_deployment,
            symbolic_region=True,
        )
        mark("finish", m_fin)
        return out

    if fx.certified:
        return symbolic_finish(fx, fresh_pool)
    rep.notes.append("global symbolic phase stopped: " + fx.detail)
    if not finite_phase:
        return _no_certificate(rep, "the finite phase was disabled by the caller")
    t0 = time.time()
    m_bnd = _monotonic()
    progress("boundedness")
    rep.boundedness = certify_boundedness(problem, ics, timeout_ms=smt_timeout_ms // 3)
    rep.timings["boundedness"] = time.time() - t0
    mark("boundedness", m_bnd)
    pool = _derived_pool(problem, rep, fresh_pool)
    m_fp = _monotonic()
    progress("finite")
    finished, why = _finite_attempt(
        problem, rep, fx, pool, max_states=max_states, smt_timeout_ms=smt_timeout_ms,
        one_step_check=one_step_check, measure_deployment=measure_deployment,
        enum_only_diagnostic=enum_only_diagnostic,
    )
    mark("finite", m_fp)
    rep.finite_stop = "certified" if finished is not None else why
    if finished is not None:
        return finished
    if why == "__enum_only__":
        return _enum_only(problem, rep, pool, max_states)
    return _no_certificate(rep, why)


def _finite_attempt(
    problem, rep, fx, pool, *, max_states, smt_timeout_ms, one_step_check,
    measure_deployment, enum_only_diagnostic,
):

    from .coverage import covered_scope_of
    from .finite_licence import finite_licence
    from .taxonomy import CERTIFIED_FINITE as SCOPE_CERTIFIED_FINITE, FINITE_CERTIFIED, FINITE_GAME_LIFT

    lic = finite_licence(problem, rep.boundedness, pool)
    rep.finite_licence = lic
    rep.renaming_condition = lic.renaming_condition
    rep.renaming_checks = dict(lic.renaming_checks)
    if not lic.pre_ok:
        rep.notes.append(lic.line(pre=True))
        return (None, "__enum_only__" if enum_only_diagnostic else lic.line(pre=True))
    t0 = time.time()
    try:
        game = synthesize_game(
            problem, fresh_pool=pool, quotient=True, max_states=max_states
        )
    except ArenaOverflow as e:
        rep.timings["finite"] = time.time() - t0
        rep.finite_licence = finite_licence(
            problem, rep.boundedness, pool, arena_overflow=True, reason=str(e)
        )
        rep.notes.append(str(e))
        return (None, str(e))
    rep.timings["finite"] = time.time() - t0
    rep.arena_states = game.arena.size()
    rep.arena_edges = game.arena.edges()
    rep.arena_good = game.arena.n_good()
    rep.arena_first_bad = game.arena.n_first_bad()
    rep.winning_states = sum(game.win)
    covered = covered_scope_of(game)
    rep.finite_licence = lic = finite_licence(
        problem,
        rep.boundedness,
        pool,
        coverage_present=bool(len(covered)),
        game=game,
        coverage=covered,
    )
    rep.renaming_condition = lic.renaming_condition
    rep.renaming_checks = dict(lic.renaming_checks)
    if not lic.ok:
        rep.notes.append(lic.line())
        return (None, "__enum_only__" if enum_only_diagnostic else lic.line())
    rep.synthesis_route = FINITE_CERTIFIED
    rep.certificate_mechanism = FINITE_GAME_LIFT
    rep.certificate_scope = SCOPE_CERTIFIED_FINITE
    rep.stabilization_horizon = None
    rep.horizon = None
    rep.boundedness_consumed_by_route = True
    rep.tier = "game"
    rep.certificate = "ARENA"
    rep.scope = "arena"
    rep.coverage_mode = "CANONICAL_QUOTIENT" if game.quotient else "RAW_KEY"
    rep.covered_states = len(covered)
    rep.table_states = game.arena.size()
    rep.notes.append(lic.line())
    return (
        _finish(
            problem,
            rep,
            fx,
            game=game,
            pool=pool,
            coverage=covered,
            level="ARENA",
            cert_scope="certified-finite",
            smt_timeout_ms=smt_timeout_ms,
            one_step_check=one_step_check,
            measure_deployment=measure_deployment,
            symbolic_region=False,
        ),
        None,
    )


def _derived_pool(problem, rep, fresh_pool):
    if fresh_pool is not None:
        rep.notes.append(
            "finite domain U_f supplied by the caller; the width condition is checked against it exactly as it is against a derived pool, so a hand-supplied pool cannot turn an uncertified enumeration into an exact result"
        )
        return fresh_pool
    if rep.boundedness is not None and rep.boundedness.proved:
        from .game import derive_fresh_pool

        pool = derive_fresh_pool(problem, rep.boundedness.bounds)
        rep.notes.append(
            "finite domain U_f derived from the boundedness certificate: "
            + ", ".join((f"{k}:{len(v)}" for k, v in sorted(pool.items())))
        )
        return pool
    return None


def _global_symbolic_phase(
    problem: Problem,
    rep: "SynthesisReport",
    max_iters: int,
    smt_timeout_ms: int,
    *,
    ics: Sequence[Formula] = (),
    pause_on_k1_refutation: bool = False,
    wall_s: Optional[float] = None,
) -> FixpointResult:
    import signal as _signal
    from .decomposed import DecomposedK1
    from .fixpoint import SymbolicBudgetExceeded, syntactic_certifier, smt_certifier

    t0 = time.time()
    deadline = None if wall_s is None else _monotonic() + float(wall_s)
    dec = DecomposedK1(
        problem, ics, smt_timeout_ms // 3, base_case=lambda: init_satisfies_integrity(problem),
        outer_deadline=deadline,
    )
    short = smt_certifier(problem.domain.schema, smt_timeout_ms // 3, certifying=False)

    def short_screen(x, y):


        import os
        if os.environ.get("RELSHIELD_DECOMPOSED_PROOFS", "1") != "1":
            return short(x, y)
        previous_deadline = smt.DEADLINE
        end = _monotonic() + 2.0
        smt.DEADLINE = min(end, previous_deadline) if previous_deadline is not None else end
        try:
            return short(x, y)
        except SymbolicBudgetExceeded:
            if previous_deadline is not None and _monotonic() >= previous_deadline:
                raise
            return False, "NONE", "UNKNOWN: short screening budget exhausted"
        finally:
            smt.DEADLINE = previous_deadline


    certs = [
        ("syntactic", syntactic_certifier),
        ("split-short", short_screen),
        ("decomposed-first-step", dec),
        ("split-full", smt_certifier(problem.domain.schema, smt_timeout_ms, certifying=True)),
    ]

    def _expired(signum, frame):
        raise SymbolicBudgetExceeded()

    previous = None
    if wall_s is not None:


        previous = _signal.signal(_signal.SIGALRM, _expired)
        _signal.setitimer(_signal.ITIMER_REAL, max(1.0, float(wall_s)))
    smt.DEADLINE = deadline
    try:
        fx = iterate_fixpoint(
            problem, certs, max_iters=max_iters, pause_on_k1_refutation=pause_on_k1_refutation,
            deadline=deadline,
        )
    finally:
        smt.DEADLINE = None
        if wall_s is not None:
            _signal.setitimer(_signal.ITIMER_REAL, 0)
            _signal.signal(_signal.SIGALRM, previous)
    rep.fixpoint = fx
    rep.decomposed_k1 = dict(dec.record)
    if dec.record.get("base_case"):
        rep.ic_base_case = tuple(dec.record["base_case"])
    rep.timings["fixpoint"] = time.time() - t0
    rep.w_proof_size = size(fx.W) if fx.W is not None else None
    rep.identity_branches = [
        f"{t}/{b}" for t, b in identity_branches_of(problem.domain)
    ]
    rep.native_enabledness = {
        t.name: size(t.guard) for t in problem.domain.controllable_tools
    }
    return fx


def _measurement_population(
    problem: Problem,
    rep: "SynthesisReport",
    pool,
    max_states: int,
    wall_s: Optional[float],
):
    from .game import ArenaOverflow as _AO

    t0 = time.time()
    deadline = None if wall_s is None else _monotonic() + wall_s


    import signal as _signal

    def _expired(signum, frame):
        raise _AO("measurement population exceeded its declared wall-clock budget")

    previous = None
    if wall_s is not None:
        previous = _signal.signal(_signal.SIGALRM, _expired)
        _signal.setitimer(_signal.ITIMER_REAL, max(1.0, float(wall_s)))
    try:
        game = synthesize_game(
            problem,
            fresh_pool=pool,
            quotient=True,
            max_states=max_states,
            deadline=deadline,
        )
    except _AO as e:
        rep.timings["measurement"] = time.time() - t0
        rep.scoring_population = "UNAVAILABLE"
        rep.scoring_population_detail = f"measurement population UNAVAILABLE ({e}); the Delta(E) columns are null.  This licenses nothing and changes no certificate: synthesis had already succeeded globally before this population was attempted"
        rep.notes.append(rep.scoring_population_detail)
        return None
    finally:
        if wall_s is not None:
            _signal.setitimer(_signal.ITIMER_REAL, 0)
            _signal.signal(_signal.SIGALRM, previous)
    rep.timings["measurement"] = time.time() - t0
    rep.arena_states = game.arena.size()
    rep.arena_edges = game.arena.edges()
    rep.arena_good = game.arena.n_good()
    rep.arena_first_bad = game.arena.n_first_bad()
    rep.winning_states = sum(game.win)
    rep.scoring_population = "DERIVED"
    rep.scoring_population_states = game.arena.size()
    rep.scoring_population_budget = {"max_states": max_states, "wall_s": wall_s}
    rep.scoring_population_detail = f"measurement population DERIVED after the global certificate under its own budget (max_states={max_states}, wall_s={wall_s}): {game.arena.size()} states, {game.arena.n_good()} good.  IT CERTIFIES NOTHING -- on a global certificate a concrete separator can only refute, and the positive direction is the per-tool SMT query, which does not read it"
    rep.notes.append(rep.scoring_population_detail)
    return game


def _no_certificate(rep: "SynthesisReport", why: str) -> Tuple[None, "SynthesisReport"]:
    from .taxonomy import NO_CERTIFICATE

    rep.outcome = NO_CERTIFICATE
    rep.exact_interface_certified = False
    rep.synthesis_route = "NONE"
    rep.certificate_scope = "NONE"
    rep.runtime_representation = "NONE"
    rep.notes.append("no certificate: " + why)
    return (None, rep)


def _enum_only(problem: Problem, rep: "SynthesisReport", pool, max_states: int):
    from .taxonomy import ENUM_ONLY

    t0 = time.time()
    try:
        game = synthesize_game(
            problem, fresh_pool=pool, quotient=True, max_states=max_states
        )
        rep.arena_states = game.arena.size()
        rep.arena_edges = game.arena.edges()
        rep.arena_good = game.arena.n_good()
        rep.arena_first_bad = game.arena.n_first_bad()
        rep.winning_states = sum(game.win)
        rep.table_states = game.arena.size()
    except ArenaOverflow as e:
        rep.notes.append(str(e))
    rep.timings["finite"] = time.time() - t0
    rep.outcome = ENUM_ONLY
    rep.exact_interface_certified = False
    rep.synthesis_route = "NONE"
    rep.certificate_scope = "NONE"
    rep.runtime_representation = "NONE"
    rep.notes.append(
        "ENUM_ONLY: the finite lifting hypotheses were NOT discharged, so this graph proves facts about the states enumerated and nothing about the deployment.  It may not enter an exact count, a one-step certified count, or any runtime guarantee, and no shield is emitted"
    )
    return (None, rep)


def _finish(
    problem: Problem,
    rep: "SynthesisReport",
    fx: FixpointResult,
    *,
    game,
    pool,
    coverage,
    level: str,
    cert_scope: str,
    smt_timeout_ms: int,
    one_step_check: bool,
    measure_deployment: bool,
    symbolic_region: bool,
):
    from .taxonomy import FINITE_CERTIFIED, FINITE_TABLE, OK, ONE_STEP, SYMBOLIC_WINNING

    t0 = time.time()
    cert = Certificate(
        level=level,
        scope=cert_scope,
        horizon=fx.horizon,
        W_proof=fx.W,
        detail=fx.detail,
        population_size=game.arena.size() if game is not None else 0,
        population_good=game.arena.n_good() if game is not None else 0,
        boundedness_proved=bool(rep.boundedness and rep.boundedness.proved),
    )
    population = tuple(game.arena.states) if game is not None else ()
    good = (
        tuple((s and e for s, e in zip(game.arena.safe, game.arena.expanded)))
        if game is not None
        else ()
    )
    dep = None
    if symbolic_region:
        dep = choose_deployment(
            problem,
            cert,
            population=population,
            good=good,
            rigid=problem.rigid_set(),
            quotient=game.quotient if game is not None else True,
            smt_timeout_ms=smt_timeout_ms,
        )
        rep.w_deploy_size = size(dep.W_deploy)
        rep.deploy_representation = dep.representation
        rep.deploy_provenance = dep.provenance
        rep.deploy_scope = dep.scope
        rep.deploy_coverage = len(dep.coverage) if dep.coverage is not None else None
        rep.rewrites = [r.line() for r in dep.rewrites]
        rep.deploy_candidates = [c.line() for c in dep.candidates]
        for r in dep.rewrites:
            if not r.applied and r.provenance != "BY_CONSTRUCTION":
                rep.notes.append("rewrite not deployed -- " + r.line())
        if dep.coverage is not None:
            rep.notes.append(
                "the deployed representation is licensed on a FINITE REGION and the shield checks membership before using it; outside that region it evaluates the retained proof representation, exactly as it did before this rewrite existed"
            )
    else:
        rep.w_deploy_size = None
        rep.deploy_representation = "finite-table"
        rep.deploy_provenance = "BY_CONSTRUCTION"
        rep.deploy_scope = "certified-finite"
        rep.deploy_coverage = len(coverage) if coverage is not None else None
    rep.timings["lowering"] = time.time() - t0
    gl = None
    if one_step_check and (fx.W is not None or game is not None):
        from .one_step import (
            PROVED as _OS_PROVED,
            check_finite,
            check_finite_game,
            check_global,
        )

        t0 = time.time()
        from ..logic.simplify import simplify as _simplify

        psi_s = _simplify(problem.policy.psi)
        cs = dep.rewrite("collapse-substitution") if dep is not None else None
        w_eq_q = (
            _OS_PROVED
            if cs is not None and cs.provenance == "CERTIFIED" and cert.is_global
            else "UNKNOWN"
        )
        if cert.is_global:
            verdict = check_global(
                problem,
                fx.W,
                psi_s,
                population=population,
                fresh_pool=pool,
                smt_timeout_ms=smt_timeout_ms,
                w_eq_q=w_eq_q,
            )
        elif fx.W is not None:
            covered_states = tuple((d for d, g in zip(population, good) if g))
            verdict = check_finite(
                problem,
                fx.W,
                psi_s,
                covered_states,
                fresh_pool=pool,
                w_eq_q=w_eq_q,
                detail="the good states of the certified arena",
            )
        else:
            verdict = check_finite_game(
                problem,
                game,
                psi_s,
                fresh_pool=pool,
                detail="the certified covered scope of the solved quotient",
            )
        rep.timings["one_step"] = time.time() - t0
        rep.one_step_equiv_on_winning = verdict.on_winning
        rep.one_step_equiv_on_scope = verdict.on_scope
        rep.one_step_equiv_scope = verdict.scope
        rep.n_separating_decisions = verdict.n_separating_decisions
        rep.n_separating_decisions_in_scope = verdict.n_separating_decisions_in_scope
        rep.one_step_equiv_coincide = verdict.coincide
        rep.one_step_equiv_detail = verdict.line()
        gl = lower_guards(problem, cert, verdict, coverage=coverage)
        rep.guard_representation = gl.representation
        rep.guard_provenance = gl.provenance
        rep.rewrites.append(gl.line())
        if dep is not None:
            if gl.lowered and dep.representation != "psi":
                dep = replace(dep, emitted_guards=gl.guards, guard_source="psi")
            elif dep.representation == "psi":
                rep.guard_representation = "psi"
                rep.guard_provenance = dep.provenance
    elif dep is not None and dep.representation == "psi":
        rep.guard_representation = "psi"
        rep.guard_provenance = dep.provenance
    elif dep is not None:
        rep.guard_representation = "certified-iterate"
        rep.guard_provenance = dep.provenance
    lowered = bool(gl is not None and gl.lowered)
    if symbolic_region:
        shield: Shield = SymbolicShield(
            problem.domain,
            dep.W_deploy,
            fx.horizon,
            level,
            scope=cert_scope,
            iterates=[it.formula for it in fx.iterates],
            W_proof=fx.W,
            coverage=dep.coverage,
            deployment=dep,
        )
        rep.runtime_representation = ONE_STEP if lowered else SYMBOLIC_WINNING
        if measure_deployment:
            t0 = time.time()
            rep.emitted_guard_sizes = {k: size(v) for k, v in shield._guards().items()}
            rep.emitted_guard_total = sum(rep.emitted_guard_sizes.values())
            rep.emitted_guard_max = max(rep.emitted_guard_sizes.values(), default=0)
            rep.timings["guards"] = time.time() - t0
    else:
        from ..runtime.shield import FiniteOneStepShield, FiniteTableShield

        if lowered:
            assert (
                gl.requires_coverage and coverage is not None
            ), "a finite one-step lowering reached the installer without a coverage object"
            shield = FiniteOneStepShield(
                coverage=coverage, domain=problem.domain, guards=gl.guards, table=game
            )
            rep.runtime_representation = ONE_STEP
            rep.deploy_representation = "finite-one-step"
            rep.deploy_provenance = gl.provenance
            if measure_deployment:
                t0 = time.time()
                rep.emitted_guard_sizes = {k: size(v) for k, v in gl.guards.items()}
                rep.emitted_guard_total = sum(rep.emitted_guard_sizes.values())
                rep.emitted_guard_max = max(rep.emitted_guard_sizes.values(), default=0)
                rep.timings["guards"] = time.time() - t0
        else:
            shield = FiniteTableShield(coverage=coverage, game=game)
            rep.runtime_representation = FINITE_TABLE
    rep.outcome = OK
    rep.exact_interface_certified = True
    return (shield, rep)
