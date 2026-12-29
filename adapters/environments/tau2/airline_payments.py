"""Model Airline payment-source limits and payment tools."""

from __future__ import annotations
import json
from pathlib import Path
from typing import Dict, Sequence, Tuple
import airline
from relshield.logic.formula import Atom, Const, Forall, Var, at_most, conj
from relshield.logic.instance import GENERIC, RIGID, Instance, Schema, Sort
from relshield.spec.domain import Domain, Policy, Problem

V = Var
SRC_CREDIT = "credit_card"
SRC_GIFT = "gift_card"
SRC_CERT = "certificate"
PSOURCES: Tuple[str, ...] = (SRC_CREDIT, SRC_GIFT, SRC_CERT)
BOUNDS = ((SRC_CERT, 1), (SRC_CREDIT, 1), (SRC_GIFT, 3))


def make_schema(path: Path = airline.DB) -> Schema:
    base = airline.make_schema(path)
    sorts = dict(base.sorts)
    sorts["paymethod"] = Sort("paymethod", GENERIC)
    sorts["psource"] = Sort("psource", RIGID, PSOURCES)
    rels = dict(base.relations)
    rels["ResPayment"] = ("reservation", "paymethod")
    rels["PayMethodSource"] = ("paymethod", "psource")
    return Schema(sorts=sorts, relations=rels)


SCHEMA = make_schema()


def make_domain(tools: Sequence = None, name: str = "airline-pay") -> Domain:
    return Domain(
        name=name,
        schema=SCHEMA,
        tools=tuple(tools if tools is not None else (airline.CANCEL_RESERVATION,)),
        integrity=airline.INTEGRITY,
    )


MENU = (
    airline.CANCEL_RESERVATION,
    airline.LIST_ALL_AIRPORTS,
    airline.GET_RESERVATION_DETAILS,
    airline.GET_USER_DETAILS,
)


def payment_source_limits() -> Policy:
    psi = Forall(
        "r",
        "reservation",
        conj(
            *[
                at_most(
                    n,
                    "m",
                    "paymethod",
                    conj(
                        Atom("ResPayment", (V("r"), V("m"))),
                        Atom("PayMethodSource", (V("m"), Const(src))),
                    ),
                )
                for src, n in BOUNDS
            ]
        ),
    )
    return Policy(name="payment_source_limits", psi=psi)


def load_instance(
    path: Path = airline.DB, reservations: Sequence[str] | None = None
) -> Instance:
    base = airline.load_instance(path, reservations)
    raw = json.loads(Path(path).read_text())
    res, users = (raw["reservations"], raw["users"])
    keep = list(reservations) if reservations is not None else list(res)
    facts: Dict[str, list] = {rel: list(ts) for rel, ts in base.facts.items()}
    facts["ResPayment"] = []
    facts["PayMethodSource"] = []
    seen_methods = set()
    for rid in keep:
        r = res[rid]
        pm = users.get(r["user_id"], {}).get("payment_methods", {})
        for p in r.get("payment_history", []):
            mid = p["payment_id"]
            m = pm.get(mid)
            if m is None:
                continue
            facts["ResPayment"].append((rid, mid))
            if mid not in seen_methods:
                seen_methods.add(mid)
                facts["PayMethodSource"].append((mid, m["source"]))
    return Instance.build(SCHEMA, facts)


def problem(
    policy: Policy | None = None, reservations: Sequence[str] | None = None
) -> Problem:
    return Problem(
        domain=make_domain(MENU, name="airline-pay-menu"),
        policy=policy or payment_source_limits(),
        init=(load_instance(reservations=reservations),),
    )
