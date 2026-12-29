"""Remove state-preserving controllable calls and declare inductive catalogue constraints."""

from __future__ import annotations

from typing import Dict, List, Tuple

from relshield.logic.formula import Atom, Exists, Not, Var, conj, disj
from relshield.logic.instance import GENERIC
from relshield.spec.domain import Assign, Domain, Problem, ToolSpec
from relshield.synthesis.wp import after, is_identity_branch, pre_adom

CATALOGUES = ("Directory", "ValidStatus", "ValidInterest", "ValidList", "ValidBoard")


def _exists_over(schema, sig, names, body):
    for v, srt in reversed(list(zip(names, sig))):
        if schema.sorts[srt].kind == GENERIC:
            body = Exists(v, srt, conj(pre_adom(schema, srt, v), body))
        else:
            body = Exists(v, srt, body)
    return body


def _changes(schema, branch):

    if branch.fresh or branch.choose:
        return branch.pre
    resolved = branch.resolved_assign(schema)
    parts = []
    for rel, asg in resolved.items():
        sig = schema.relations[rel]
        if asg == Assign.frame(rel, len(sig)):
            continue
        names = [f"__nc{i}" for i in range(len(sig))]
        now = Atom(rel, tuple(Var(n) for n in names))
        nxt = after(schema, resolved, now)
        parts.append(
            _exists_over(
                schema, sig, names, disj(conj(now, Not(nxt)), conj(Not(now), nxt))
            )
        )
    return conj(branch.pre, disj(*parts)) if parts else None


def ablate(problem: Problem) -> Tuple[Problem, Dict[str, object]]:
    dom = problem.domain
    schema = dom.schema
    tools: List[ToolSpec] = []
    dropped, restricted = [], []
    for t in dom.tools:
        if not t.controllable:
            tools.append(t)
            continue
        if all(is_identity_branch(schema, b) for b in t.branches):
            dropped.append(t.name)
            continue
        effective = [
            c for c in (_changes(schema, b) for b in t.branches) if c is not None
        ]
        if not effective:
            dropped.append(t.name)
            continue
        tools.append(
            ToolSpec(
                name=t.name,
                params=t.params,
                guard=conj(t.guard, disj(*effective)),
                branches=t.branches,
                controllable=True,
            )
        )
        restricted.append(t.name)
    integrity = list(dom.integrity)
    provenance = [p for _, p in dom.integrity_items()]
    added = []
    if "workbench" in dom.name.lower():
        for rel in CATALOGUES:
            if rel in schema.relations:
                sig = schema.relations[rel]
                names = [f"__cat{i}" for i in range(len(sig))]
                integrity.append(
                    _exists_over(
                        schema, sig, names, Atom(rel, tuple(Var(n) for n in names))
                    )
                )
                provenance.append("ABLATION_CATALOGUE_NONEMPTY")
                added.append(f"{rel} is nonempty")
    new_dom = Domain(
        name=dom.name,
        schema=schema,
        tools=tuple(tools),
        integrity=tuple(integrity),
        integrity_provenance=tuple(provenance),
    )
    out = Problem(
        domain=new_dom,
        policy=problem.policy,
        init=problem.init,
        rigid_from_init=problem.rigid_from_init,
    )
    info = {
        "dropped_tools": dropped,
        "restricted_tools": restricted,
        "uncontrollable_tools": [t.name for t in dom.uncontrollable_tools],
        "added_integrity": added,
        "n_controllable_before": len(dom.controllable_tools),
        "n_controllable_after": len(new_dom.controllable_tools),
    }
    return out, info
