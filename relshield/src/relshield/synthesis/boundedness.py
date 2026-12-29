"""Derive finite active-domain bounds from relational transition semantics."""

from __future__ import annotations
import hashlib
import time
from dataclasses import dataclass, field
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from ..logic.formula import Formula, at_most, conj
from ..logic.instance import GENERIC, Schema
from ..spec.domain import Problem
from . import smt
from .wp import all_calls_keep, pre_adom

NO_CREATE = "NO_CREATE"
ENTAILMENT = "ENTAILMENT"
PSI_INDUCTION = "PSI_INDUCTION"
TOOL_ONLY_INDUCTION = "TOOL_ONLY_INDUCTION"
CREATED_SORT_MODES: Tuple[str, ...] = (ENTAILMENT, PSI_INDUCTION, TOOL_ONLY_INDUCTION)
MODE_REASON = {
    NO_CREATE: "no tool creates {sort} values",
    ENTAILMENT: "entailed by psi",
    PSI_INDUCTION: "inductive relative to psi and the tool guards",
    TOOL_ONLY_INDUCTION: "inductive from the tool guards alone (psi not needed)",
}
SOLVER_STATUS = {
    "PROVED": "PROVED",
    "COUNTEREXAMPLE": "REFUTED",
    "UNKNOWN": "UNKNOWN",
    "UNAVAILABLE": "UNAVAILABLE",
}
RESOURCE_LIMIT = smt.RESOURCE_LIMIT
TIMEOUT = smt.WALL_TIMEOUT
NOT_ATTEMPTED = "NOT_ATTEMPTED"


def occurs_formula(schema: Schema, sort: str, var: str) -> Formula:
    return pre_adom(schema, sort, var)


def capacity_sentence(schema: Schema, sort: str, n: int) -> Formula:
    return at_most(n, "__cap", sort, occurs_formula(schema, sort, "__cap"))


def _digest(f: Formula) -> str:
    return hashlib.sha256(repr(f).encode()).hexdigest()[:12]


@dataclass(frozen=True)
class ModeAttempt:
    mode: str
    n: int
    status: str
    detail: str = ""
    elapsed_ms: int = 0
    phase: str = ""
    used_psi: bool = False
    used_ics: Tuple[int, ...] = ()
    used_bounds: Mapping[str, int] = field(default_factory=dict)
    skipped_because: str = ""


@dataclass(frozen=True)
class SortRecord:
    sort: str
    initial_nonrigid_count: int
    fresh_width: int
    base_n: int
    capacity_search_hint: Optional[int] = None
    candidates: Tuple[int, ...] = ()
    modes_attempted: Tuple[str, ...] = ()
    modes_proved: Tuple[str, ...] = ()
    smallest_n_by_mode: Mapping[str, int] = field(default_factory=dict)
    attempts: Tuple[ModeAttempt, ...] = ()
    selected_mode: Optional[str] = None
    psi_in_antecedent_of_selected: Optional[bool] = None
    ic_in_antecedent_of_selected: Optional[bool] = None
    psi_needed: Optional[bool] = None
    ic_needed: Optional[bool] = None
    ic_needed_note: str = ""
    ics_in_antecedent: Tuple[Mapping[str, str], ...] = ()
    previous_bounds_used: Mapping[str, int] = field(default_factory=dict)
    n: Optional[int] = None
    b: Optional[int] = None
    proved: bool = False
    resolved_in: str = ""
    init_satisfies_selected: Optional[bool] = None
    failure_detail: str = ""


@dataclass
class BoundednessCertificate:
    proved: bool
    bounds: Dict[str, int]
    fresh: Dict[str, int]
    b: Dict[str, int]
    detail: str = ""
    sorts: Dict[str, SortRecord] = field(default_factory=dict)
    unresolved: Tuple[str, ...] = ()
    passes: int = 0
    capacity_search_hint: Mapping[str, int] = field(default_factory=dict)
    record_all_modes: bool = True


def _init_satisfies(problem: Problem, schema: Schema, sort: str, n: int) -> bool:
    from ..logic.evaluate import EvalDomain, holds

    cap = capacity_sentence(schema, sort, n)
    return all((holds(d, cap, {}, EvalDomain(d)) for d in problem.init))


def _ask(
    schema: Schema, x: Formula, y: Formula, timeout_ms: int
) -> Tuple[str, str, int]:
    t0 = time.time()
    r = smt.implies_valid(schema, x, y, timeout_ms)
    status = SOLVER_STATUS.get(r.status, r.status)
    detail = r.detail
    if r.status == "UNKNOWN":
        status = r.unknown_kind or "UNKNOWN"
        detail = f"{r.detail} [reason_unknown={r.reason_unknown!r} rlimit={r.rlimit_used}/{r.rlimit_budget}]"
    return (status, detail, int((time.time() - t0) * 1000))


class _Antecedent:

    def __init__(self, psi: Formula, extra: Sequence[Formula]) -> None:
        self.psi = psi
        self.extra = tuple(extra)
        self.psi_ic = conj(psi, *self.extra)
        self.established: List[Formula] = list(self.extra)
        self.bounds: Dict[str, int] = {}

    def add_bound(self, sort: str, n: int, cap: Formula) -> None:
        self.established.append(cap)
        self.bounds[sort] = n

    def formula(self, *more: Formula) -> Formula:
        return conj(self.psi_ic, *more, *self.established)

    def ic_indices(self) -> Tuple[int, ...]:
        return tuple(range(len(self.extra)))

    def ic_records(self) -> Tuple[Mapping[str, str], ...]:
        return tuple(
            (
                {"index": str(i), "digest": _digest(f), "text": str(f)[:400]}
                for i, f in enumerate(self.extra)
            )
        )

    def snapshot(self) -> Dict[str, int]:
        return dict(self.bounds)


def _attempt_created_sort(
    problem: Problem,
    schema: Schema,
    name: str,
    ante: _Antecedent,
    candidates: Sequence[int],
    timeout_ms: int,
    phase: str,
    record_all_modes: bool,
) -> Tuple[Optional[int], Optional[str], List[ModeAttempt]]:
    attempts: List[ModeAttempt] = []
    for n in candidates:
        cap = capacity_sentence(schema, name, n)
        proved_here: Dict[str, ModeAttempt] = {}
        st, detail, ms = _ask(schema, ante.formula(), cap, timeout_ms)
        a = ModeAttempt(
            mode=ENTAILMENT,
            n=n,
            status=st,
            detail=detail,
            elapsed_ms=ms,
            phase=phase,
            used_psi=True,
            used_ics=ante.ic_indices(),
            used_bounds=ante.snapshot(),
        )
        attempts.append(a)
        if st == "PROVED":
            proved_here[ENTAILMENT] = a
            if not record_all_modes:
                return (n, ENTAILMENT, attempts)
        base_ok = _init_satisfies(problem, schema, name, n)
        if not base_ok:
            why = f"Init does not satisfy Cap_{n}({name}); both induction routes need the base case"
            for mode in (PSI_INDUCTION, TOOL_ONLY_INDUCTION):
                attempts.append(
                    ModeAttempt(
                        mode=mode,
                        n=n,
                        status=NOT_ATTEMPTED,
                        phase=phase,
                        skipped_because=why,
                    )
                )
        else:
            step = all_calls_keep(problem.domain, cap)
            st, detail, ms = _ask(schema, ante.formula(cap), step, timeout_ms)
            a = ModeAttempt(
                mode=PSI_INDUCTION,
                n=n,
                status=st,
                detail=detail,
                elapsed_ms=ms,
                phase=phase,
                used_psi=True,
                used_ics=ante.ic_indices(),
                used_bounds=ante.snapshot(),
            )
            attempts.append(a)
            if st == "PROVED":
                proved_here[PSI_INDUCTION] = a
                if not record_all_modes and (not proved_here.get(ENTAILMENT)):
                    return (n, PSI_INDUCTION, attempts)
            st, detail, ms = _ask(schema, cap, step, timeout_ms)
            a = ModeAttempt(
                mode=TOOL_ONLY_INDUCTION,
                n=n,
                status=st,
                detail=detail,
                elapsed_ms=ms,
                phase=phase,
                used_psi=False,
                used_ics=(),
                used_bounds={},
            )
            attempts.append(a)
            if st == "PROVED":
                proved_here[TOOL_ONLY_INDUCTION] = a
        if proved_here:
            for mode in CREATED_SORT_MODES:
                if mode in proved_here:
                    return (n, mode, attempts)
    return (None, None, attempts)


def certify_boundedness(
    problem: Problem,
    extra: Sequence[Formula] = (),
    slack: Sequence[int] = (0, 1, 2, 4, 8, 16),
    timeout_ms: int = 10000,
    *,
    record_all_modes: bool = True,
    probe_no_create_alternatives: bool = False,
) -> BoundednessCertificate:
    schema = problem.domain.schema
    fresh = problem.domain.max_fresh()
    declared = dict(problem.policy.capacity or {})
    generic = [n for n, s in schema.sorts.items() if s.kind == GENERIC]
    initial_count: Dict[str, int] = {}
    base: Dict[str, int] = {}
    for name in generic:
        seen = max((d.non_rigid_size().get(name, 0) for d in problem.init), default=0)
        initial_count[name] = seen
        base[name] = max(seen, declared.get(name, 0), 1)
    ante = _Antecedent(problem.policy.psi, extra)
    records: Dict[str, SortRecord] = {}
    reasons: List[str] = []
    resolved: Dict[str, int] = {}
    attempts_by_sort: Dict[str, List[ModeAttempt]] = {n: [] for n in generic}

    def finish(name: str, n: int, mode: str, phase: str) -> None:
        used_bounds = ante.snapshot()
        used_ics = ante.ic_records() if mode in (ENTAILMENT, PSI_INDUCTION) else ()
        atts = tuple(attempts_by_sort[name])
        proved_modes = tuple(
            (
                m
                for m in (NO_CREATE,) + CREATED_SORT_MODES
                if any((a.mode == m and a.status == "PROVED" for a in atts))
            )
        )
        smallest = {}
        for m in (NO_CREATE,) + CREATED_SORT_MODES:
            ns = [a.n for a in atts if a.mode == m and a.status == "PROVED"]
            if ns:
                smallest[m] = min(ns)
        psi_free = (NO_CREATE, TOOL_ONLY_INDUCTION)
        if any((m in proved_modes for m in psi_free)):
            psi_needed = False
        elif any(
            (
                a.mode in psi_free
                and a.n == n
                and (a.status not in (NOT_ATTEMPTED, "UNAVAILABLE"))
                for a in atts
            )
        ):
            psi_needed = True
        else:
            psi_needed = None
        if not ante.extra:
            ic_needed, ic_note = (
                False,
                "no proved integrity constraint was supplied at all",
            )
        elif mode in (NO_CREATE, TOOL_ONLY_INDUCTION):
            ic_needed, ic_note = (
                False,
                f"the selected mechanism {mode} has no IC in its antecedent, so the bound holds without one",
            )
        else:
            ic_needed, ic_note = (
                None,
                f"{len(ante.extra)} proved IC(s) were in the antecedent of the selected mechanism {mode}; whether any was REQUIRED is spec 9 arm B (extra=()), not something an SMT answer reports",
            )
        records[name] = SortRecord(
            sort=name,
            initial_nonrigid_count=initial_count[name],
            fresh_width=fresh.get(name, 0),
            base_n=base[name],
            capacity_search_hint=declared.get(name),
            candidates=tuple(sorted({a.n for a in atts})),
            modes_attempted=tuple(
                dict.fromkeys((a.mode for a in atts if a.status != NOT_ATTEMPTED))
            ),
            modes_proved=proved_modes,
            smallest_n_by_mode=smallest,
            attempts=atts,
            selected_mode=mode,
            psi_in_antecedent_of_selected=mode in (ENTAILMENT, PSI_INDUCTION),
            ic_in_antecedent_of_selected=bool(ante.extra)
            and mode in (ENTAILMENT, PSI_INDUCTION),
            psi_needed=psi_needed,
            ic_needed=ic_needed,
            ic_needed_note=ic_note,
            ics_in_antecedent=used_ics,
            previous_bounds_used=used_bounds,
            n=n,
            b=n + fresh.get(name, 0),
            proved=True,
            resolved_in=phase,
            init_satisfies_selected=_init_satisfies(problem, schema, name, n),
        )
        resolved[name] = n
        reasons.append(f"{name}<={n} ({MODE_REASON[mode].format(sort=name)})")
        ante.add_bound(name, n, capacity_sentence(schema, name, n))

    for name in generic:
        if fresh.get(name, 0) == 0:
            attempts_by_sort[name].append(
                ModeAttempt(
                    mode=NO_CREATE,
                    n=base[name],
                    status="PROVED",
                    phase="A",
                    detail="structural: no branch of any tool creates values of this sort",
                    used_psi=False,
                    used_ics=(),
                    used_bounds=ante.snapshot(),
                )
            )
            if probe_no_create_alternatives:
                n0, _mode, alt = _attempt_created_sort(
                    problem,
                    schema,
                    name,
                    ante,
                    (base[name],),
                    timeout_ms,
                    "A",
                    record_all_modes=True,
                )
                attempts_by_sort[name].extend(alt)
            finish(name, base[name], NO_CREATE, "A")
    unresolved = [n for n in generic if n not in resolved]
    rounds = 0
    while unresolved:
        rounds += 1
        progress = False
        for name in list(unresolved):
            candidates = [base[name] + s for s in slack]
            n, mode, atts = _attempt_created_sort(
                problem,
                schema,
                name,
                ante,
                candidates,
                timeout_ms,
                str(rounds),
                record_all_modes=record_all_modes,
            )
            attempts_by_sort[name].extend(atts)
            if n is not None and mode is not None:
                finish(name, n, mode, str(rounds))
                unresolved.remove(name)
                progress = True
        if not progress:
            break
    for name in unresolved:
        atts = tuple(attempts_by_sort[name])
        tried = sorted({a.n for a in atts})
        records[name] = SortRecord(
            sort=name,
            initial_nonrigid_count=initial_count[name],
            fresh_width=fresh.get(name, 0),
            base_n=base[name],
            capacity_search_hint=declared.get(name),
            candidates=tuple(tried),
            modes_attempted=tuple(
                dict.fromkeys((a.mode for a in atts if a.status != NOT_ATTEMPTED))
            ),
            modes_proved=(),
            smallest_n_by_mode={},
            attempts=atts,
            selected_mode=None,
            psi_in_antecedent_of_selected=None,
            ic_in_antecedent_of_selected=None,
            psi_needed=None,
            ic_needed=None,
            ic_needed_note="the sort was never resolved, so no mechanism has an antecedent",
            ics_in_antecedent=ante.ic_records(),
            previous_bounds_used=ante.snapshot(),
            n=None,
            b=None,
            proved=False,
            resolved_in="",
            failure_detail=f"no capacity provable for sort {name} (tried {base[name]}..{base[name] + list(slack)[-1]}) after {rounds} worklist round(s) with bounds {ante.snapshot()} established",
        )
    ordered = {name: records[name] for name in generic if name in records}
    resolved = {name: resolved[name] for name in generic if name in resolved}
    if unresolved:
        first = unresolved[0]
        return BoundednessCertificate(
            False,
            dict(resolved),
            fresh,
            {},
            f"no capacity provable for sort(s) {', '.join(unresolved)} after {rounds} worklist round(s); first unresolved {first} (tried {base[first]}..{base[first] + list(slack)[-1]}); declare a capacity conjunct in the policy to obtain one by construction",
            sorts=ordered,
            unresolved=tuple(unresolved),
            passes=rounds,
            capacity_search_hint=dict(declared),
            record_all_modes=record_all_modes,
        )
    b = {s: resolved.get(s, 0) + fresh.get(s, 0) for s in schema.sorts}
    return BoundednessCertificate(
        True,
        dict(resolved),
        fresh,
        b,
        "; ".join(reasons),
        sorts=ordered,
        unresolved=(),
        passes=rounds,
        capacity_search_hint=dict(declared),
        record_all_modes=record_all_modes,
    )
