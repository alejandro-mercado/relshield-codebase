"""Provide schedule operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import replace
from typing import Dict, Optional, Sequence, Tuple
from ..logic.formula import Atom, Eq, Formula, Var, conj
from ..logic.instance import GENERIC, Instance, Schema, Sort
from .domain import Assign, Branch, Domain, ToolSpec


def scheduled_schema(schema: Schema, key_sort: str, req_rel: str = "Req") -> Schema:
    if key_sort not in schema.sorts:
        raise ValueError(f"unknown key sort {key_sort}")
    if schema.sorts[key_sort].kind != GENERIC:
        raise ValueError(f"key sort {key_sort} must be generic")
    if req_rel in schema.relations:
        raise ValueError(f"relation {req_rel} already exists")
    rels = dict(schema.relations)
    rels[req_rel] = (key_sort,)
    return Schema(sorts=schema.sorts, relations=rels)


def _key_param(tool: ToolSpec, key_sort: str) -> Optional[str]:
    for name, sort in tool.params:
        if sort == key_sort:
            return name
    return None


def key_scheduled(
    domain: Domain,
    key_sort: str,
    req_rel: str = "Req",
    req_var: str = "__req",
    name_suffix: str = "-scheduled",
) -> Domain:
    schema = scheduled_schema(domain.schema, key_sort, req_rel)
    reassign = Assign((f"{req_var}_0",), Eq(Var(f"{req_var}_0"), Var(req_var)))
    tools = []
    for t in domain.tools:
        k = _key_param(t, key_sort)
        guard = conj(t.guard, Atom(req_rel, (Var(k),))) if k else t.guard
        branches = []
        for b in t.branches:
            assign = dict(b.assign)
            assign[req_rel] = reassign
            branches.append(
                Branch(
                    name=b.name,
                    pre=b.pre,
                    fresh=b.fresh,
                    choose=tuple(b.choose) + ((req_var, key_sort),),
                    choose_cond=b.choose_cond,
                    assign=assign,
                )
            )
        tools.append(replace(t, guard=guard, branches=tuple(branches)))
    return Domain(
        name=domain.name + name_suffix,
        schema=schema,
        tools=tuple(tools),
        integrity=domain.integrity,
        integrity_provenance=tuple((p for _, p in domain.integrity_items())),
    )


def with_request(
    inst: Instance, schema: Schema, key: object, req_rel: str = "Req"
) -> Instance:
    facts = {r: set(ts) for r, ts in inst.facts.items()}
    facts[req_rel] = {(key,)}
    return Instance.build(schema, facts)


def keys_of(inst: Instance, key_sort: str) -> Tuple[object, ...]:
    return tuple(sorted(inst.active_domain().get(key_sort, frozenset()), key=repr))
