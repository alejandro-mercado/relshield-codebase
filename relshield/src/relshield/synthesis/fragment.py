"""Provide fragment operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, List, Set, Tuple
from ..logic.formula import (
    And,
    Atom,
    AtLeast,
    Bot,
    Eq,
    Exists,
    Formula,
    Forall,
    Not,
    Or,
    Top,
)
from ..logic.instance import GENERIC, RIGID, Schema
from ..spec.domain import Problem


def _shape(f: Formula, polarity: bool = True) -> Tuple[bool, bool]:
    if isinstance(f, (Top, Bot, Atom, Eq)):
        return (True, True)
    if isinstance(f, Not):
        return _shape(f.sub, not polarity)
    if isinstance(f, (And, Or)):
        us, es = (
            zip(*(_shape(s, polarity) for s in f.subs))
            if f.subs
            else ((True,), (True,))
        )
        return (all(us), all(es))
    if isinstance(f, Forall):
        u, e = _shape(f.body, polarity)
        return (u, False) if polarity else (False, e)
    if isinstance(f, (Exists, AtLeast)):
        u, e = _shape(f.body, polarity)
        return (False, e) if polarity else (u, False)
    raise TypeError(f"unknown formula node {f!r}")


def is_universal(f: Formula) -> bool:
    return _shape(f, True)[0]


def is_existential(f: Formula) -> bool:
    return _shape(f, True)[1]


@dataclass
class FragmentReport:
    in_epr: bool
    conditions: Dict[str, bool]
    failures: List[str] = field(default_factory=list)
    stratified_note: str = ""

    def summary(self) -> str:
        ok = ", ".join(
            (
                f"{k}={('ok' if v else 'FAIL')}"
                for k, v in sorted(self.conditions.items())
            )
        )
        s = f"decidable-stabilisation fragment: {('YES' if self.in_epr else 'no')} ({ok})"
        if self.failures:
            s += "\n  " + "\n  ".join(self.failures)
        if self.stratified_note:
            s += "\n  " + self.stratified_note
        return s


def classify(problem: Problem) -> FragmentReport:
    schema: Schema = problem.domain.schema
    cond: Dict[str, bool] = {}
    fails: List[str] = []
    cond["i_psi_universal"] = is_universal(problem.policy.psi)
    if not cond["i_psi_universal"]:
        fails.append(
            "(i) psi is not universal (it contains an existential or counting quantifier)"
        )
    qf_queries = True
    ex_branch_pre = True
    for t in problem.domain.tools:
        for b in t.branches:
            for rel, a in b.assign.items():
                if not (is_universal(a.body) and is_existential(a.body)):
                    qf_queries = False
                    fails.append(
                        f"(ii) defining query for {rel} in {t.name}/{b.name} is not quantifier-free"
                    )
            if not is_existential(b.pre):
                ex_branch_pre = False
                fails.append(
                    f"(iii) branch precondition of {t.name}/{b.name} is not existential"
                )
            if b.choose:
                ex_branch_pre = False
                fails.append(
                    f"(iii) {t.name}/{b.name} has a demonic choice, which adds a universal block inside the branch"
                )
    cond["ii_queries_quantifier_free"] = qf_queries
    cond["iii_branch_pre_existential"] = ex_branch_pre
    univ_guards = all(
        (is_universal(t.guard) for t in problem.domain.controllable_tools)
    )
    if not univ_guards:
        fails.append("(iv) some controllable tool guard is not universal")
    for t in problem.domain.uncontrollable_tools:
        if not is_existential(t.guard):
            univ_guards = False
            fails.append(
                f"(iv) uncontrollable tool {t.name} has a guard that is not existential; it occurs negatively in F_psi, so the polarity requirement is the opposite one"
            )
    cond["iv_guards_universal"] = univ_guards
    generic_params: Set[str] = set()
    for t in problem.domain.controllable_tools:
        for _, s in t.params:
            if schema.sorts[s].kind == GENERIC:
                generic_params.add(s)
    cond["v_action_existential_eliminated"] = not generic_params
    if generic_params:
        fails.append(
            "(v) tools take arguments of generic sort(s) "
            + ", ".join(sorted(generic_params))
            + ", so the action existential survives"
        )
    note = ""
    if generic_params:
        inv_sorts = _sorts_quantified_in(problem.policy.psi)
        clash = sorted(generic_params & inv_sorts)
        if clash:
            note = (
                "stratified-EPR test also fails: tool argument sort(s) "
                + ", ".join(clash)
                + " coincide with sorts quantified in psi, so the Skolem dependency graph is cyclic. A sound repair exists (instantiate the action existential over a finite set of terms, giving an under-approximation that is still sufficient for stabilisation); it is not implemented."
            )
        else:
            note = "the Skolem dependency graph may still be acyclic (stratified EPR); not checked."
    return FragmentReport(all(cond.values()), cond, fails, note)


def _sorts_quantified_in(f: Formula) -> Set[str]:
    if isinstance(f, (Top, Bot, Atom, Eq)):
        return set()
    if isinstance(f, Not):
        return _sorts_quantified_in(f.sub)
    if isinstance(f, (And, Or)):
        out: Set[str] = set()
        for s in f.subs:
            out |= _sorts_quantified_in(s)
        return out
    if isinstance(f, (Forall, Exists, AtLeast)):
        return {f.sort} | _sorts_quantified_in(f.body)
    raise TypeError(f"unknown formula node {f!r}")


@dataclass
class StarvationReport:
    starving_sorts: List[str] = field(default_factory=list)
    detail: List[str] = field(default_factory=list)

    @property
    def starves(self) -> bool:
        return bool(self.starving_sorts)


def starvation_check(problem: Problem) -> StarvationReport:
    schema = problem.domain.schema
    rep = StarvationReport()
    fresh = problem.domain.max_fresh()
    for name, sort in schema.sorts.items():
        if sort.kind != GENERIC or fresh.get(name, 0) == 0:
            continue
        creates_always = True
        may_remove = False
        for t in problem.domain.tools:
            for b in t.branches:
                if not any((s == name for _, s in b.fresh)):
                    creates_always = False
                for rel, sig in schema.relations.items():
                    if name not in sig:
                        continue
                    a = b.assign.get(rel)
                    if a is not None and _may_shrink(a.body, rel):
                        may_remove = True
        if creates_always and (not may_remove):
            rep.starving_sorts.append(name)
            rep.detail.append(
                f"sort {name}: every effect branch of every tool creates a fresh {name} value and none can remove one, so the live {name} count strictly increases on every transition; any capacity on {name} is unrealizable"
            )
    return rep


def _may_shrink(body: Formula, rel: str) -> bool:
    if isinstance(body, Atom) and body.rel == rel:
        return False
    if isinstance(body, Or):
        return all((_may_shrink(s, rel) for s in body.subs))
    return True
