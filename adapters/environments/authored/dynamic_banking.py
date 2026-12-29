"""Define the Banking clock interventions and their controls."""

from __future__ import annotations
import json
import sys
import time
from dataclasses import replace
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple
import banking
from relshield.logic.formula import Atom, Forall, Not, Var as V, conj, implies
from relshield.logic.instance import Instance
from relshield.spec.domain import Domain, Problem, ToolSpec

TECHWORLD = "btxn_c2g7f43h6g89"


def in_window(t: str = "t"):
    return Forall(
        "td",
        "txndate",
        implies(
            Atom("TxnDate", (V(t), V("td"))),
            Forall(
                "now",
                "day",
                implies(
                    Atom("Today", (V("now"),)),
                    Not(Atom("SixtyDaysPast", (V("td"), V("now")))),
                ),
            ),
        ),
    )


def with_t1(spec: ToolSpec) -> ToolSpec:
    return replace(spec, guard=conj(in_window(), spec.guard))


def d0(agent_turn: bool) -> Instance:
    inst = banking.load_instance()
    facts = {rel: set(ts) for rel, ts in inst.facts.items()}
    facts["Raised"] = {(TECHWORLD,)}
    facts["ResolvesOn"] = set()
    facts["AgentTurn"] = {()} if agent_turn else set()
    return Instance.build(banking.SCHEMA, facts)


def problem_of(name: str, tools: Tuple[ToolSpec, ...], agent_turn: bool) -> Problem:
    return Problem(
        domain=Domain(name=f"dcb084-{name}", schema=banking.SCHEMA, tools=tools),
        policy=banking.dispute_discipline(True),
        init=(d0(agent_turn),),
    )


def tools_c1() -> Tuple[ToolSpec, ...]:
    return tuple(
        (
            with_t1(t) if t.name.startswith("file_") else t
            for t in banking.make_domain("frozen").tools
        )
    )


def tools_c3(t1: bool = True) -> Tuple[ToolSpec, ...]:
    f = banking.file_dispute(False, turn=True)
    return (
        with_t1(f) if t1 else f,
        banking.get_current_time(False, turn=True),
        banking.agent_idle(),
        banking.env_next_day(),
    )


def tools_c2() -> Tuple[ToolSpec, ...]:
    return tuple(
        (
            replace(t, controllable=True) if t.name == "env_next_day" else t
            for t in tools_c3()
        )
    )
