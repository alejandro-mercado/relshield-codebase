"""Provide renaming operations for relational shield synthesis."""

from __future__ import annotations
import typing
from dataclasses import dataclass, field
from typing import Any, Dict, Mapping, Optional, Sequence, Tuple
from ..logic import formula as _formula
from ..logic.formula import Formula
from ..logic.instance import Value
from ..spec.domain import Problem

PASS = "PASS"
FAIL = "FAIL"
NOT_APPLICABLE = "NOT_APPLICABLE"
BY_CONSTRUCTION = "BY_CONSTRUCTION"
REFUSED = "REFUSED"
GENERIC_LANGUAGE_NODES = frozenset(
    {
        "Var",
        "Const",
        "Top",
        "Bot",
        "Atom",
        "Eq",
        "Adom",
        "Not",
        "And",
        "Or",
        "Forall",
        "Exists",
        "AtLeast",
    }
)
CHECK_ORDER: Tuple[str, ...] = (
    "named_constant_closure",
    "no_fresh_rigid_values",
    "generic_identifier_operations",
    "controllability_schema_level",
    "canonicalization_fixes_C",
)
CLAIM = "RelShield discharges the renaming side condition through static well-formedness checks whose soundness follows from the genericity theorem over its input language.  These checks make the structural theorem APPLICABLE to this deployment; they are not a proof of invariance, and no SMT query over renamings is run anywhere in this compiler."
REFUSAL_CLAIM = "The renaming side condition is NOT discharged for this deployment: at least one static well-formedness check failed, so the genericity theorem's applicability conditions do not hold and finite lifting is REFUSED rather than assumed."


@dataclass(frozen=True)
class RenamingCheck:
    name: str
    verdict: str
    why: str
    site: str = ""
    detail: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class RenamingLicence:
    condition: str
    checks: Mapping[str, str]
    records: Tuple[RenamingCheck, ...]
    claim: str
    objects_checked: bool = False

    @property
    def ok(self) -> bool:
        return self.condition == BY_CONSTRUCTION

    def failures(self) -> Tuple[str, ...]:
        return tuple((r.name for r in self.records if r.verdict == FAIL))

    def line(self) -> str:
        if self.ok:
            return f"renaming {BY_CONSTRUCTION}: " + ", ".join(
                (f"{k}={self.checks[k]}" for k in CHECK_ORDER if k in self.checks)
            )
        return (
            "renaming "
            + REFUSED
            + ": "
            + ", ".join(
                (
                    f"{r.name} FAILED ({r.why})"
                    for r in self.records
                    if r.verdict == FAIL
                )
            )
        )


def _node_types(f: Any, out: Dict[str, int]) -> None:
    out[type(f).__name__] = out.get(type(f).__name__, 0) + 1
    for attr in ("sub", "body", "left", "right", "arg"):
        s = getattr(f, attr, None)
        if s is not None and hasattr(s, "__dataclass_fields__"):
            _node_types(s, out)
    for s in getattr(f, "subs", ()) or ():
        _node_types(s, out)
    for t in getattr(f, "args", ()) or ():
        if hasattr(t, "__dataclass_fields__"):
            _node_types(t, out)


def specification_formulas(problem: Problem) -> Tuple[Formula, ...]:
    out = [problem.policy.psi]
    out.extend(problem.domain.integrity)
    for t in problem.domain.tools:
        out.append(t.guard)
        for b in t.branches:
            out.append(b.pre)
            out.append(b.choose_cond)
            for a in b.assign.values():
                out.append(a.body)
    return tuple((f for f in out if f is not None))


def _check_named_constant_closure(problem: Problem) -> RenamingCheck:
    named = problem.named_constants()
    C = problem.rigid_set()
    missing = sorted(map(repr, named - C))
    return RenamingCheck(
        name="named_constant_closure",
        verdict=PASS if not missing else FAIL,
        why=(
            "every value the specification names is in C"
            if not missing
            else f"{len(missing)} specification-named value(s) are outside C and would be permuted by canonicalisation: {missing[:8]}"
        ),
        site="spec/domain.py Problem.named_constants / Problem.rigid_set; asserted again in synthesis/game.py ArenaBuilder.__init__",
        detail={"n_named": len(named), "n_C": len(C), "named_outside_C": missing[:20]},
    )


def _check_no_fresh_rigid_values(problem: Problem) -> RenamingCheck:
    bad = list(problem.domain.creates_values_of_rigid_sort())
    return RenamingCheck(
        name="no_fresh_rigid_values",
        verdict=PASS if not bad else FAIL,
        why=(
            "no branch mints a value of a rigid sort"
            if not bad
            else f"{len(bad)} branch(es) mint rigid values: {bad[:8]}"
        ),
        site="spec/domain.py Domain.creates_values_of_rigid_sort; refused in synthesis/pipeline.py's static phase before any certificate",
        detail={"offenders": bad},
    )


def _check_generic_identifier_operations(problem: Problem) -> RenamingCheck:
    declared = {t.__name__ for t in typing.get_args(_formula.Formula)}
    declared |= {_formula.Var.__name__, _formula.Const.__name__}
    unknown_in_language = sorted(declared - GENERIC_LANGUAGE_NODES)
    used: Dict[str, int] = {}
    for f in specification_formulas(problem):
        _node_types(f, used)
    unknown_in_problem = sorted(set(used) - GENERIC_LANGUAGE_NODES)
    bad = unknown_in_language or unknown_in_problem
    return RenamingCheck(
        name="generic_identifier_operations",
        verdict=PASS if not bad else FAIL,
        why=(
            "the language and this problem use only the {n} generic node types: no arithmetic, no ordering, no hashing, no operation that can distinguish two generic identifiers except by relational structure and equality".format(
                n=len(GENERIC_LANGUAGE_NODES)
            )
            if not bad
            else f"node type(s) outside the generic language: in the declared union {unknown_in_language}, in this problem's formulas {unknown_in_problem}"
        ),
        site="logic/formula.py (the Formula union) vs synthesis/renaming.py GENERIC_LANGUAGE_NODES",
        detail={
            "declared_language": sorted(declared),
            "node_types_used": sorted(used),
            "node_counts": dict(sorted(used.items())),
            "unknown_in_language": unknown_in_language,
            "unknown_in_problem": unknown_in_problem,
        },
    )


def _check_controllability_schema_level(problem: Problem) -> RenamingCheck:
    from ..semantics.concrete import Call

    nonbool = [
        t.name for t in problem.domain.tools if not isinstance(t.controllable, bool)
    ]
    call_fields = tuple(getattr(Call, "__dataclass_fields__", {}) or ())
    call_leak = [f for f in call_fields if "control" in f.lower()]
    bad = nonbool or call_leak
    return RenamingCheck(
        name="controllability_schema_level",
        verdict=PASS if not bad else FAIL,
        why=(
            "the controllable/uncontrollable partition is a property of the tool schema, and a grounded call carries no controllability of its own, so the partition is C-equivariant"
            if not bad
            else f"state- or call-dependent controllability: tools {nonbool}, Call fields {call_leak}"
        ),
        site="spec/domain.py ToolSpec.controllable and Domain.controllable_tools; semantics/concrete.py Call",
        detail={
            "n_controllable": len(problem.domain.controllable_tools),
            "n_uncontrollable": len(problem.domain.uncontrollable_tools),
            "non_bool_controllable": nonbool,
            "call_fields": list(call_fields),
        },
    )


def _check_canonicalization_fixes_C(
    problem: Problem,
    pool: Optional[Mapping[str, Sequence[Value]]],
    game: Any,
    coverage: Any,
) -> RenamingCheck:
    C = problem.rigid_set()
    parts = []
    verdict = PASS
    declared_rigid = set(problem.domain.schema.rigid_values)
    outside = sorted(map(repr, declared_rigid - C))
    parts.append(
        {
            "component": "declared_rigid_values_in_C",
            "n": len(declared_rigid),
            "outside_C": outside[:20],
            "ok": not outside,
        }
    )
    if outside:
        verdict = FAIL
    if pool is not None:
        clash = sorted({repr(v) for vs in pool.values() for v in vs if v in C})
        parts.append(
            {
                "component": "carrier_disjoint_from_C",
                "n_carrier": sum((len(list(v)) for v in pool.values())),
                "in_C": clash[:20],
                "ok": not clash,
            }
        )
        if clash:
            verdict = FAIL
    else:
        parts.append(
            {
                "component": "carrier_disjoint_from_C",
                "ok": None,
                "why": "no finite carrier has been derived at this point",
            }
        )
    for label, obj in (("GameShield.rigid", game), ("coverage.rigid", coverage)):
        if obj is None:
            continue
        rig = getattr(obj, "rigid", None)
        if rig is None:
            continue
        same = set(rig) == set(C)
        parts.append(
            {"component": label, "n": len(set(rig)), "equals_C": same, "ok": same}
        )
        if not same:
            verdict = FAIL
    return RenamingCheck(
        name="canonicalization_fixes_C",
        verdict=verdict,
        why=(
            "the quotient's fixed set is C: the declared rigid values are inside it, the finite carrier is disjoint from it, and every finite object built so far stores exactly it"
            if verdict == PASS
            else "the quotient would not fix C pointwise: "
            + repr([p for p in parts if p.get("ok") is False])
        ),
        site="logic/instance.py canonical_form; synthesis/game.py ArenaBuilder.rigid; semantics/concrete.py FreshSupply(reserved=...)",
        detail={"n_C": len(C), "components": parts},
    )


def renaming_licence(
    problem: Problem,
    *,
    pool: Optional[Mapping[str, Sequence[Value]]] = None,
    game: Any = None,
    coverage: Any = None,
) -> RenamingLicence:
    language = _check_generic_identifier_operations(problem)
    if language.verdict == FAIL:
        why = "the input language is outside the generic fragment, so C is not computable and the question does not arise; finite lifting is refused on the language check alone"
        records = tuple(
            (
                (
                    language
                    if name == "generic_identifier_operations"
                    else RenamingCheck(name=name, verdict=NOT_APPLICABLE, why=why)
                )
                for name in CHECK_ORDER
            )
        )
    else:
        by_name = {
            "named_constant_closure": _check_named_constant_closure(problem),
            "no_fresh_rigid_values": _check_no_fresh_rigid_values(problem),
            "generic_identifier_operations": language,
            "controllability_schema_level": _check_controllability_schema_level(
                problem
            ),
            "canonicalization_fixes_C": _check_canonicalization_fixes_C(
                problem, pool, game, coverage
            ),
        }
        records = tuple((by_name[name] for name in CHECK_ORDER))
    checks = {r.name: r.verdict for r in records}
    failed = any((r.verdict == FAIL for r in records))
    return RenamingLicence(
        condition=REFUSED if failed else BY_CONSTRUCTION,
        checks=checks,
        records=records,
        claim=REFUSAL_CLAIM if failed else CLAIM,
        objects_checked=bool(game is not None or coverage is not None),
    )
