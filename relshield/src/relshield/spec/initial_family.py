"""Provide initial family operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, replace
from typing import Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple
from ..logic.evaluate import EvalDomain, holds
from ..logic.formula import Atom, Bot, Const, Eq, Formula, Not, Top, Var, conj, disj
from ..logic.instance import (
    GENERIC,
    Instance,
    Schema,
    Sort,
    Value,
    canonical_form,
    invariant_hash,
)
from .domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

V = Var


def policy_rigid_set(domain: Domain, policy: Policy) -> FrozenSet[Value]:
    return Problem(
        domain=domain, policy=policy, init=(), rigid_from_init=False
    ).rigid_set()


@dataclass(frozen=True)
class FamilyReport:
    members: Tuple[Instance, ...]
    psi_ok: Tuple[bool, ...]
    classes: Tuple[Tuple[int, ...], ...]
    rigid: FrozenSet[Value]
    method: str
    seconds: float = 0.0

    @property
    def n_concrete(self) -> int:
        return len(self.members)

    @property
    def n_shapes(self) -> int:
        return len(self.classes)

    @property
    def admissible(self) -> bool:
        return all(self.psi_ok)

    def shapes(self) -> Tuple[Instance, ...]:
        return tuple((self.members[c[0]] for c in self.classes))

    def summary(self) -> str:
        bad = [i for i, ok in enumerate(self.psi_ok) if not ok]
        return "%d concrete members -> %d quotient shapes (%s, %.2fs); (I1) %s" % (
            self.n_concrete,
            self.n_shapes,
            self.method,
            self.seconds,
            (
                "holds for every member"
                if not bad
                else "FAILS for member(s) %s -- NOT an ordinary AG psi family" % bad
            ),
        )


def satisfies_psi(d: Instance, policy: Policy) -> bool:
    return bool(holds(d, policy.psi, {}, EvalDomain(d)))


def quotient(
    members: Sequence[Instance],
    rigid: Iterable[Value],
    exact: bool = True,
    exact_budget: int = 200000,
) -> Tuple[Tuple[Tuple[int, ...], ...], str]:
    rigid = frozenset(rigid)
    buckets: Dict[object, List[int]] = {}
    for i, d in enumerate(members):
        buckets.setdefault(invariant_hash(d, rigid), []).append(i)
    if all((len(b) == 1 for b in buckets.values())):
        return (
            tuple((tuple(b) for b in buckets.values())),
            "invariant-hash separated (exact)",
        )
    method = "invariant-hash + canonical_form"
    out: List[Tuple[int, ...]] = []
    for b in buckets.values():
        if len(b) == 1:
            out.append(tuple(b))
            continue
        if not exact or max((_perm_count(members[i], rigid) for i in b)) > exact_budget:
            method = "invariant-hash only; UPPER BOUND (exact split not run)"
            out.extend(((i,) for i in b))
            continue
        by_key: Dict[object, List[int]] = {}
        for i in b:
            by_key.setdefault(canonical_form(members[i], rigid)[0], []).append(i)
        out.extend((tuple(v) for v in by_key.values()))
    return (tuple(out), method)


def _perm_count(d: Instance, rigid: FrozenSet[Value]) -> int:
    import math

    n = 1
    for s, vs in d.active_domain().items():
        if d.schema.sorts[s].kind != GENERIC:
            continue
        n *= math.factorial(len(vs - rigid))
        if n > 10**15:
            return 10**15
    return n


def analyse(
    members: Sequence[Instance], domain: Domain, policy: Policy, exact: bool = True
) -> FamilyReport:
    import time

    seen: Dict[object, int] = {}
    uniq: List[Instance] = []
    for d in members:
        k = d.key()
        if k not in seen:
            seen[k] = len(uniq)
            uniq.append(d)
    C = policy_rigid_set(domain, policy)
    t0 = time.time()
    classes, method = quotient(uniq, C, exact=exact)
    return FamilyReport(
        members=tuple(uniq),
        psi_ok=tuple((satisfies_psi(d, policy) for d in uniq)),
        classes=classes,
        rigid=C,
        method=method,
        seconds=time.time() - t0,
    )


ROOT_REL = "Root"
INIT_TOOL = "init"


def demonic_root(
    problem: Problem, root_rel: str = ROOT_REL, tool_name: str = INIT_TOOL
) -> Problem:
    dom, pol, members = (problem.domain, problem.policy, problem.init)
    if not members:
        raise ValueError("demonic_root: the family is empty")
    sch = dom.schema
    if root_rel in sch.relations:
        raise ValueError(
            "demonic_root: %r is already a relation of the schema" % root_rel
        )
    C = policy_rigid_set(dom, pol)
    schema2 = Schema(sorts=dict(sch.sorts), relations={**sch.relations, root_rel: ()})
    at_root: Formula = Atom(root_rel, ())
    branches: List[Branch] = []
    for n, d in enumerate(members):
        movable = sorted((v for v in d.adom_all() if v not in C), key=repr)
        sort_of = {}
        for s, vs in d.active_domain().items():
            for v in vs:
                sort_of[v] = s
        var_of = {v: "_f%d_%d" % (n, i) for i, v in enumerate(movable)}
        fresh = tuple(((var_of[v], sort_of[v]) for v in movable))
        assign: Dict[str, Assign] = {root_rel: Assign((), Bot())}
        for rel, sig in sch.relations.items():
            if not sig:
                assign[rel] = Assign((), Top() if d.facts[rel] else Bot())
                continue
            ps = tuple(("_%d" % i for i in range(len(sig))))
            rows = [
                conj(
                    *[
                        Eq(V(p), V(var_of[v]) if v in var_of else Const(v))
                        for p, v in zip(ps, t)
                    ]
                )
                for t in sorted(d.facts[rel], key=repr)
            ]
            assign[rel] = Assign(ps, disj(*rows) if rows else Bot())
        branches.append(Branch(name="member%d" % n, fresh=fresh, assign=assign))
    init_tool = ToolSpec(
        name=tool_name,
        params=(),
        guard=at_root,
        branches=tuple(branches),
        controllable=True,
    )
    tools2 = tuple(
        (replace(t, guard=conj(Not(at_root), t.guard)) for t in dom.tools)
    ) + (init_tool,)
    root = Instance.build(
        schema2, {rel: ((),) if rel == root_rel else () for rel in schema2.relations}
    )
    return Problem(
        domain=Domain(
            name=dom.name + "+root",
            schema=schema2,
            tools=tools2,
            integrity=dom.integrity,
            integrity_provenance=tuple((p for _, p in dom.integrity_items())),
        ),
        policy=Policy(
            name=pol.name + "+root", psi=disj(at_root, pol.psi), capacity=pol.capacity
        ),
        init=(root,),
        rigid_from_init=False,
    )
