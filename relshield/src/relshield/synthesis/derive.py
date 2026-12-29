"""Provide derive operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Sequence, Tuple
from ..logic.formula import (
    Atom,
    Bot,
    Eq,
    Forall,
    Formula,
    Not,
    Var,
    conj,
    constants_of,
    implies,
)
from ..logic.simplify import simplify
from ..spec.domain import COMPILER_DERIVED, Domain, Problem

STATIC_EMPTY = "STATIC_EMPTY"
FUNCTIONAL = "FUNCTIONAL"
DEFAULT_RULES: Tuple[str, ...] = (STATIC_EMPTY,)
_VAR = "_derived"


@dataclass(frozen=True)
class DerivedInvariant:
    rule: str
    relation: str
    formula: Formula
    why: str
    duplicate_of_declared: bool = False
    detail: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class DerivationReport:
    derived: Tuple[DerivedInvariant, ...] = ()
    rejected: Tuple[Mapping[str, Any], ...] = ()
    examined: Mapping[str, str] = field(default_factory=dict)

    @property
    def formulas(self) -> Tuple[Formula, ...]:
        return tuple((d.formula for d in self.derived))


def _empty_sentence(schema, rel: str, sig: Sequence[str]) -> Formula:
    vs = tuple((f"{_VAR}{i}" for i in range(len(sig))))
    f: Formula = Not(Atom(rel, tuple((Var(v) for v in vs))))
    for v, sort in reversed(list(zip(vs, sig))):
        f = Forall(v, sort, f)
    return f


def _alpha_key(f: Formula) -> str:
    from ..logic.formula import Var as _Var, substitute as _subst

    def go(g, n):
        cls = type(g).__name__
        if cls in ("Forall", "Exists", "AtLeast"):
            new = f"_a{n[0]}"
            n[0] += 1
            body = go(_subst(g.body, {g.var: _Var(new)}), n)
            return type(g)(
                **{
                    **{k: getattr(g, k) for k in g.__dataclass_fields__},
                    "var": new,
                    "body": body,
                }
            )
        if hasattr(g, "subs"):
            return type(g)(subs=tuple((go(s, n) for s in g.subs)))
        if hasattr(g, "sub"):
            return type(g)(sub=go(g.sub, n))
        if hasattr(g, "body"):
            return type(g)(
                **{
                    **{k: getattr(g, k) for k in g.__dataclass_fields__},
                    "body": go(g.body, n),
                }
            )
        return g

    return repr(go(f, [0]))


def _functional_sentence(rel: str, sig: Sequence[str], col: int) -> Formula:
    others = [(i, srt) for i, srt in enumerate(sig) if i != col]
    names = {i: f"{_VAR}k{i}" for i, _ in others}
    y1, y2 = (f"{_VAR}v1", f"{_VAR}v2")

    def atom(y: str) -> Formula:
        return Atom(
            rel, tuple((Var(y if i == col else names[i]) for i in range(len(sig))))
        )

    f: Formula = implies(conj(atom(y1), atom(y2)), Eq(Var(y1), Var(y2)))
    f = Forall(y2, sig[col], f)
    f = Forall(y1, sig[col], f)
    for i, srt in reversed(others):
        f = Forall(names[i], srt, f)
    return f


def _is_functional_in_init(problem: Problem, rel: str, col: int) -> bool:
    for d in problem.init:
        seen: Dict[Tuple, Any] = {}
        for t in d.facts.get(rel, ()):
            key = tuple((v for i, v in enumerate(t) if i != col))
            val = t[col]
            if key in seen and seen[key] != val:
                return False
            seen[key] = val
    return True


def _writers(domain: Domain, rel: str) -> List[Tuple[str, str, Formula]]:
    out = []
    for t in domain.tools:
        for b in t.branches:
            a = b.assign.get(rel)
            if a is not None:
                out.append((t.name, b.name, a.body))
    return out


def derive_invariants(
    problem: Problem, rules: Sequence[str] = DEFAULT_RULES
) -> DerivationReport:
    rules = tuple(rules)
    unknown = [r for r in rules if r not in (STATIC_EMPTY, FUNCTIONAL)]
    if unknown:
        raise KeyError(f"unknown derivation rule(s) {unknown}")
    schema = problem.domain.schema
    declared = {_alpha_key(ic) for ic in problem.domain.integrity}
    derived: List[DerivedInvariant] = []
    rejected: List[Dict[str, Any]] = []
    examined: Dict[str, str] = {}
    for rel, sig in schema.relations.items() if STATIC_EMPTY in rules else ():
        nonempty = [i for i, d in enumerate(problem.init) if d.facts.get(rel)]
        if nonempty:
            examined[rel] = f"non-empty in initial state(s) {nonempty[:5]}"
            continue
        if not problem.init:
            examined[rel] = (
                "no declared initial state, so emptiness in I is not a fact about I"
            )
            continue
        writers = _writers(problem.domain, rel)
        bad = [(t, b) for t, b, body in writers if not isinstance(simplify(body), Bot)]
        if bad:
            examined[rel] = (
                f"assigned by {len(writers)} branch(es), {len(bad)} with a body that does not simplify to Bot: {bad[:4]}"
            )
            continue
        f = _empty_sentence(schema, rel, sig)
        named = constants_of(f)
        if named:
            rejected.append(
                {
                    "relation": rel,
                    "rule": STATIC_EMPTY,
                    "why": "the derived sentence names a value, which would enlarge C",
                    "constants": sorted(map(repr, named)),
                }
            )
            examined[rel] = "REJECTED: would enlarge C"
            continue
        derived.append(
            DerivedInvariant(
                rule=STATIC_EMPTY,
                relation=rel,
                formula=f,
                why=f"{rel} is empty in all {len(problem.init)} declared initial state(s) and "
                + (
                    "no branch of any tool assigns it, so R' <-> R is the frame"
                    if not writers
                    else f"all {len(writers)} assigning branch(es) assign a body that simplifies to Bot"
                ),
                duplicate_of_declared=_alpha_key(f) in declared,
                detail={
                    "arity": len(sig),
                    "sorts": list(sig),
                    "n_writing_branches": len(writers),
                },
            )
        )
        examined[rel] = f"DERIVED {STATIC_EMPTY}"
    for rel, sig in schema.relations.items() if FUNCTIONAL in rules else ():
        if len(sig) < 2:
            continue
        if not problem.init:
            continue
        if not any((d.facts.get(rel) for d in problem.init)):
            continue
        for col in range(len(sig)):
            if not _is_functional_in_init(problem, rel, col):
                examined[rel] = (
                    (examined.get(rel) or "")
                    + f" | {FUNCTIONAL}[{col}]: not single-valued in some declared initial state"
                )
                continue
            f = _functional_sentence(rel, sig, col)
            named = constants_of(f)
            if named:
                rejected.append(
                    {
                        "relation": rel,
                        "rule": FUNCTIONAL,
                        "column": col,
                        "why": "the derived sentence names a value, enlarging C",
                        "constants": sorted(map(repr, named)),
                    }
                )
                continue
            derived.append(
                DerivedInvariant(
                    rule=FUNCTIONAL,
                    relation=rel,
                    formula=f,
                    why=f"{rel} is single-valued in column {col} given the others, in all {len(problem.init)} declared initial state(s); the preservation half is left to inductive_integrity, which drops the candidate if tau does not preserve it",
                    duplicate_of_declared=_alpha_key(f) in declared,
                    detail={
                        "arity": len(sig),
                        "sorts": list(sig),
                        "column": col,
                        "n_writing_branches": len(_writers(problem.domain, rel)),
                        "base_case": "CHECKED BY EVALUATION on the declared initial family",
                        "preservation": "NOT checked here; inductive_integrity discharges or drops it",
                    },
                )
            )
            examined[rel] = (
                examined.get(rel) or ""
            ) + f" | DERIVED {FUNCTIONAL}[{col}]"
    return DerivationReport(
        derived=tuple(derived), rejected=tuple(rejected), examined=examined
    )


def with_derived_invariants(
    problem: Problem, rules: Sequence[str] = DEFAULT_RULES
) -> Tuple[Problem, DerivationReport]:
    rep = derive_invariants(problem, rules)
    fresh = [d for d in rep.derived if not d.duplicate_of_declared]
    if not fresh:
        return (problem, rep)
    items = problem.domain.integrity_items()
    dom = problem.domain.with_integrity(
        tuple((ic for ic, _ in items)) + tuple((d.formula for d in fresh)),
        tuple((p for _, p in items)) + tuple((COMPILER_DERIVED for _ in fresh)),
    )
    from dataclasses import replace as _replace

    return (_replace(problem, domain=dom), rep)
