"""Provide monitor operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field, replace
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from ..logic.formula import Atom, Formula, Not, Top, conj, disj, free_vars
from ..logic.instance import Instance, Schema
from .domain import COMPILER_DERIVED, Assign, Branch, Domain, Policy, ToolSpec


@dataclass(frozen=True)
class MonitorEdge:
    src: str
    dst: str
    when: Formula
    tool: Optional[str] = None


@dataclass(frozen=True)
class Monitor:
    name: str
    states: Tuple[str, ...]
    init: str
    bad: Tuple[str, ...]
    edges: Tuple[MonitorEdge, ...] = ()

    def __post_init__(self) -> None:
        if self.init not in self.states:
            raise ValueError(f"monitor {self.name}: init {self.init!r} is not a state")
        for m in self.bad:
            if m not in self.states:
                raise ValueError(f"monitor {self.name}: bad state {m!r} is not a state")
        if not self.bad:
            raise ValueError(
                f"monitor {self.name}: no bad states, so it enforces nothing"
            )
        for e in self.edges:
            for m in (e.src, e.dst):
                if m not in self.states:
                    raise ValueError(
                        f"monitor {self.name}: edge mentions unknown state {m!r}"
                    )

    def flag(self, state: str, prefix: str = "At_") -> str:
        return f"{prefix}{self.name}_{state}"

    def out(self, src: str, tool: str) -> Tuple[MonitorEdge, ...]:
        return tuple((e for e in self.edges if e.src == src and e.tool in (None, tool)))


def monitored_schema(schema: Schema, monitor: Monitor, prefix: str = "At_") -> Schema:
    rels = dict(schema.relations)
    for m in monitor.states:
        f = monitor.flag(m, prefix)
        if f in rels:
            raise ValueError(f"relation {f} already exists")
        rels[f] = ()
    return Schema(sorts=schema.sorts, relations=rels)


def _step(monitor: Monitor, tool: str, src: str, dst: str, prefix: str) -> Formula:
    taken = [e.when for e in monitor.out(src, tool) if e.dst == dst]
    if src == dst:
        any_out = monitor.out(src, tool)
        if any_out:
            taken.append(Not(disj(*[e.when for e in any_out])))
        else:
            return Top()
    if not taken:
        from ..logic.formula import Bot

        return Bot()
    return disj(*taken)


def monitor_product(domain: Domain, monitor: Monitor, prefix: str = "At_") -> Domain:
    schema = monitored_schema(domain.schema, monitor, prefix)
    tools: List[ToolSpec] = []
    for t in domain.tools:
        branches: List[Branch] = []
        for b in t.branches:
            assign = dict(b.assign)
            for dst in monitor.states:
                body = disj(
                    *[
                        conj(
                            Atom(monitor.flag(src, prefix), ()),
                            _step(monitor, t.name, src, dst, prefix),
                        )
                        for src in monitor.states
                    ]
                )
                assign[monitor.flag(dst, prefix)] = Assign((), body)
            branches.append(
                Branch(
                    name=b.name,
                    pre=b.pre,
                    fresh=b.fresh,
                    choose=b.choose,
                    choose_cond=b.choose_cond,
                    assign=assign,
                )
            )
        tools.append(replace(t, branches=tuple(branches)))
    inherited = tuple((p for _, p in domain.integrity_items()))
    return Domain(
        name=f"{domain.name}+{monitor.name}",
        schema=schema,
        tools=tuple(tools),
        integrity=domain.integrity + (exactly_one_flag(monitor, prefix),),
        integrity_provenance=inherited + (COMPILER_DERIVED,),
    )


def exactly_one_flag(monitor: Monitor, prefix: str = "At_") -> Formula:
    flags = [Atom(monitor.flag(m, prefix), ()) for m in monitor.states]
    some = disj(*flags)
    at_most = []
    for i in range(len(flags)):
        for j in range(i + 1, len(flags)):
            at_most.append(Not(conj(flags[i], flags[j])))
    return conj(some, conj(*at_most) if at_most else Top())


def monitored_policy(policy: Policy, monitor: Monitor, prefix: str = "At_") -> Policy:
    bad = disj(*[Atom(monitor.flag(m, prefix), ()) for m in monitor.bad])
    return Policy(
        name=f"{policy.name}+{monitor.name}",
        psi=conj(policy.psi, Not(bad)),
        capacity=policy.capacity,
    )


def with_monitor(
    inst: Instance, schema: Schema, monitor: Monitor, prefix: str = "At_"
) -> Instance:
    facts = {r: set(ts) for r, ts in inst.facts.items()}
    for m in monitor.states:
        facts[monitor.flag(m, prefix)] = {()} if m == monitor.init else set()
    return Instance.build(schema, facts)


def check_deterministic(
    domain: Domain, monitor: Monitor, timeout_ms: int = 10000
) -> Tuple[bool, List[str]]:
    from ..logic.formula import Bot
    from ..synthesis import smt

    failures: List[str] = []
    for t in domain.tools:
        for src in monitor.states:
            out = monitor.out(src, t.name)
            for i in range(len(out)):
                for j in range(i + 1, len(out)):
                    if out[i].dst == out[j].dst:
                        continue
                    both = conj(out[i].when, out[j].when)
                    r = smt.implies_valid(
                        domain.schema, both, Bot(), timeout_ms=timeout_ms
                    )
                    if r.status != "PROVED":
                        failures.append(
                            f"{monitor.name}: at {src!r} under {t.name!r}, edges to {out[i].dst!r} and {out[j].dst!r} can fire together ({r.status})"
                        )
    return (not failures, failures)
