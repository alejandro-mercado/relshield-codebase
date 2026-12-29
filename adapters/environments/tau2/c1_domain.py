"""Define overdue-bill progression with and without native payment events."""

from __future__ import annotations
import sys
from pathlib import Path
from typing import Sequence, Tuple
import telecom
from relshield.logic.formula import Atom, Const, Exists, Var, conj
from relshield.logic.instance import Instance
from relshield.spec.domain import Branch, Domain, ToolSpec

V = Var
__all__ = [
    "ENV_BILL_FALLS_OVERDUE",
    "ENV_BILL_ISSUED",
    "ENV_BILL_FALLS_OVERDUE_NODATE",
    "c1_min_domain",
    "c1_rich_domain",
    "c1_nodate_domain",
    "d0_shipped",
    "d0_armed",
    "firing_set",
    "SIGMA_DELTA",
    "VARIANTS",
]
SIGMA_DELTA = {
    "sorts_added": (),
    "relations_added": (),
    "rigid_values_added": (),
    "arithmetic_added": False,
    "monitor_added": False,
    "clock_relation_added": False,
    "clock_advances": False,
    "fresh_values_created_by_added_tools": 0,
    "relations_read_by_the_added_arc": ("BillStatus", "BillDue", "Today", "DateBefore"),
    "relations_written_by_the_added_arc": ("BillStatus",),
    "policy_edited": False,
}
ENV_BILL_FALLS_OVERDUE = ToolSpec(
    name="env_bill_falls_overdue",
    params=(("b", "bill"),),
    guard=conj(
        Atom("BillStatus", (V("b"), Const(telecom.BILL_ISSUED))),
        Exists(
            "_dd",
            "date",
            conj(Atom("BillDue", (V("b"), V("_dd"))), telecom._in_the_past("_dd")),
        ),
    ),
    branches=(
        Branch(
            name="fall_overdue",
            assign={
                "BillStatus": telecom._set_status(
                    "BillStatus", "b", telecom.BILL_OVERDUE
                )
            },
        ),
    ),
    controllable=False,
)
ENV_BILL_ISSUED = ToolSpec(
    name="env_bill_issued",
    params=(("b", "bill"),),
    guard=Atom("BillStatus", (V("b"), Const(telecom.BILL_DRAFT))),
    branches=(
        Branch(
            name="issue",
            assign={
                "BillStatus": telecom._set_status(
                    "BillStatus", "b", telecom.BILL_ISSUED
                )
            },
        ),
    ),
    controllable=False,
)
ENV_BILL_FALLS_OVERDUE_NODATE = ToolSpec(
    name="env_bill_falls_overdue_nodate",
    params=(("b", "bill"),),
    guard=Atom("BillStatus", (V("b"), Const(telecom.BILL_ISSUED))),
    branches=(
        Branch(
            name="fall_overdue",
            assign={
                "BillStatus": telecom._set_status(
                    "BillStatus", "b", telecom.BILL_OVERDUE
                )
            },
        ),
    ),
    controllable=False,
)
_BASE_DOC = {
    "A": "telecom+env -- the 15 agent tools plus the NATIVE uncontrollable env_payment_received",
    "B": "telecom.DOMAIN -- the 15 agent tools, no native environment transition",
}


def _base(arm: str) -> Tuple[ToolSpec, ...]:
    if arm == "A":
        return tuple(telecom.domain_with_environment().tools)
    if arm == "B":
        return tuple(telecom.DOMAIN.tools)
    raise ValueError(
        f"arm must be 'A' (telecom+env) or 'B' (telecom.DOMAIN), got {arm!r}"
    )


def _mk(arm: str, extra: Sequence[ToolSpec], suffix: str) -> Domain:
    name = ("telecom+env" if arm == "A" else "telecom") + suffix
    return Domain(
        name=name,
        schema=telecom.SCHEMA,
        tools=_base(arm) + tuple(extra),
        integrity=telecom.INTEGRITY,
    )


def c1_min_domain(arm: str = "A") -> Domain:
    return _mk(arm, (ENV_BILL_FALLS_OVERDUE,), "+overdue")


def c1_rich_domain(arm: str = "A") -> Domain:
    return _mk(arm, (ENV_BILL_ISSUED, ENV_BILL_FALLS_OVERDUE), "+lifecycle")


def c1_nodate_domain(arm: str = "A") -> Domain:
    return _mk(arm, (ENV_BILL_FALLS_OVERDUE_NODATE,), "+overdue_nodate")


VARIANTS = {
    "C1-min": c1_min_domain,
    "C1-rich": c1_rich_domain,
    "C1-nodate": c1_nodate_domain,
}
C1_MIN_CUSTOMER = "C1001"


def d0_shipped(customer: str = C1_MIN_CUSTOMER) -> Instance:
    from relshield.adapters.tau2_telecom import load_instance, restrict_to_customers

    return restrict_to_customers(load_instance(schema=telecom.SCHEMA), (customer,))


def firing_set(inst: Instance) -> Tuple[str, ...]:
    today = {d for d, in inst.facts["Today"]}
    before = set(inst.facts["DateBefore"])
    due = {b: d for b, d in inst.facts["BillDue"]}
    issued = {b for b, s in inst.facts["BillStatus"] if s == telecom.BILL_ISSUED}
    return tuple(
        sorted(
            (
                b
                for b in issued
                if b in due and any(((due[b], t) in before for t in today))
            )
        )
    )


def _arm(d: Instance, only_active: bool) -> Instance:
    at_risk = set(firing_set(d))
    debtors = {c for c, b in d.facts["OwnsBill"] if b in at_risk}
    lines = {l for c, l in d.facts["OwnsLine"] if c in debtors}
    if only_active:
        active = {l for l, s in d.facts["LineStatus"] if s == telecom.LINE_ACTIVE}
        lines &= active
    facts = {r: set(ts) for r, ts in d.facts.items()}
    facts["LineStatus"] = {t for t in facts["LineStatus"] if t[0] not in lines} | {
        (l, telecom.LINE_SUSPENDED) for l in lines
    }
    facts["SuspensionStart"] = {
        t for t in facts["SuspensionStart"] if t[0] not in lines
    } | {(l, telecom.TODAY) for l in lines}
    return Instance.build(telecom.SCHEMA, facts)


def d0_armed(customer: str = C1_MIN_CUSTOMER) -> Instance:
    return _arm(d0_shipped(customer), only_active=True)


def d0_armed_derived_rule(customer: str = C1_MIN_CUSTOMER) -> Instance:
    return _arm(d0_shipped(customer), only_active=False)


INITIAL_STATES = {
    "D0-1_shipped": d0_shipped,
    "D0-2_armed": d0_armed,
    "D0-2b_armed_derived_rule": d0_armed_derived_rule,
}
