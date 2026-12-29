"""Model Airline reservation tools and their safety requirements."""

from __future__ import annotations
import json
from pathlib import Path
from typing import Any, Dict, Iterable, Sequence, Tuple
from relshield.logic.formula import (
    Atom,
    Const,
    Eq,
    Exists,
    Forall,
    Not,
    Var,
    at_most,
    conj,
    disj,
    implies,
)

V = Var
from relshield.logic.instance import GENERIC, RIGID, Instance, Schema, Sort
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

FS_AVAILABLE = "Flight/available"
FS_ON_TIME = "Flight/on time"
FS_FLYING = "Flight/flying"
FS_LANDED = "Flight/landed"
FS_CANCELLED = "Flight/cancelled"
FS_DELAYED = "Flight/delayed"
FLOWN = (FS_FLYING, FS_LANDED)
CABINS = ("basic_economy", "economy", "business")
AGENTC_NOW = "2024-05-15T15:00:00"
CUTOFF_24H = "2024-05-14T15:00:00"
import vendorpaths as _VP

DB = _VP.TAU2_BENCH / "data/tau2/domains/airline/db.json"
FSTATUSES = (FS_AVAILABLE, FS_ON_TIME, FS_FLYING, FS_LANDED, FS_CANCELLED, FS_DELAYED)


def _instants(path: Path = DB) -> Tuple[str, ...]:
    raw = json.loads(Path(path).read_text())
    ts = {r["created_at"] for r in raw["reservations"].values() if r.get("created_at")}
    ts.add(AGENTC_NOW)
    ts.add(CUTOFF_24H)
    return tuple(sorted(ts))


def _flight_dates(path: Path = DB) -> Tuple[str, ...]:
    raw = json.loads(Path(path).read_text())
    ds = set()
    for f in raw["flights"].values():
        ds.update(f.get("dates", {}))
    return tuple(sorted(ds))


def make_schema(path: Path = DB) -> Schema:
    return Schema(
        sorts={
            "reservation": Sort("reservation", GENERIC),
            "flight": Sort("flight", GENERIC),
            "user": Sort("user", GENERIC),
            "passenger": Sort("passenger", GENERIC),
            "fdate": Sort("fdate", RIGID, _flight_dates(path)),
            "instant": Sort("instant", GENERIC),
            "fstatus": Sort("fstatus", RIGID, FSTATUSES),
            "cabin": Sort("cabin", RIGID, CABINS),
        },
        relations={
            "ResUser": ("reservation", "user"),
            "ResCabin": ("reservation", "cabin"),
            "ResSegment": ("reservation", "flight", "fdate"),
            "ResPassenger": ("reservation", "passenger"),
            "Cancelled": ("reservation",),
            "ResInsurance": ("reservation",),
            "CreatedAt": ("reservation", "instant"),
            "InstantBefore": ("instant", "instant"),
            "FlightStatus": ("flight", "fdate", "fstatus"),
            "Flight": ("flight",),
        },
    )


SCHEMA = make_schema()


def _res_exists(r: str) -> Any:
    return Exists("_u", "user", Atom("ResUser", (V(r), V("_u"))))


CANCEL_RESERVATION = ToolSpec(
    name="cancel_reservation",
    params=(("r", "reservation"),),
    guard=_res_exists("r"),
    branches=(
        Branch(
            name="cancel",
            assign={
                "Cancelled": Assign(
                    ("_0",), disj(Atom("Cancelled", (V("_0"),)), Eq(V("_0"), V("r")))
                )
            },
        ),
    ),
)
FRAME_ONLY = Branch(name="read")
LIST_ALL_AIRPORTS = ToolSpec(
    name="list_all_airports", params=(), branches=(FRAME_ONLY,)
)
GET_RESERVATION_DETAILS = ToolSpec(
    name="get_reservation_details",
    params=(("r", "reservation"),),
    guard=_res_exists("r"),
    branches=(FRAME_ONLY,),
)
GET_USER_DETAILS = ToolSpec(
    name="get_user_details",
    params=(("u", "user"),),
    guard=Exists("_r", "reservation", Atom("ResUser", (V("_r"), V("u")))),
    branches=(FRAME_ONLY,),
)
OUT_OF_FRAGMENT = {
    "calculate": "tools.py:320-336 is literally `eval(expression)` -- the purest value-computing tool",
    "book_reservation": "tools.py:186-318 computes total price and debits balances (arithmetic guard AND effect)",
    "update_reservation_flights": "tools.py:619-690 recomputes per-cabin price differences",
    "update_reservation_baggages": "structurally numeric for the same reason as book_reservation",
    "send_certificate": "tools.py:509 `amount=amount` mints a value not present in the state",
}


def make_domain(
    tools: Sequence[ToolSpec] | None = None, name: str = "airline"
) -> Domain:
    return Domain(
        name=name,
        schema=SCHEMA,
        tools=tuple(tools if tools is not None else (CANCEL_RESERVATION,)),
        integrity=INTEGRITY,
    )


INTEGRITY: Tuple[Any, ...] = (
    Forall(
        "r",
        "reservation",
        Forall(
            "u1",
            "user",
            Forall(
                "u2",
                "user",
                implies(
                    conj(
                        Atom("ResUser", (V("r"), V("u1"))),
                        Atom("ResUser", (V("r"), V("u2"))),
                    ),
                    Eq(V("u1"), V("u2")),
                ),
            ),
        ),
    ),
)


def no_cancel_after_flown() -> Policy:
    flown = disj(*[Atom("FlightStatus", (V("f"), V("d"), Const(s))) for s in FLOWN])
    psi = Forall(
        "r",
        "reservation",
        implies(
            Atom("Cancelled", (V("r"),)),
            Not(
                Exists(
                    "f",
                    "flight",
                    Exists(
                        "d",
                        "fdate",
                        conj(
                            Atom("Flight", (V("f"),)),
                            Atom("ResSegment", (V("r"), V("f"), V("d"))),
                            flown,
                        ),
                    ),
                )
            ),
        ),
    )
    return Policy(name="no_cancel_after_flown", psi=psi)


def at_most_five_passengers() -> Policy:
    psi = Forall(
        "r",
        "reservation",
        at_most(5, "p", "passenger", Atom("ResPassenger", (V("r"), V("p")))),
    )
    return Policy(name="at_most_five_passengers", psi=psi)


def load_instance(
    path: Path = DB, reservations: Sequence[str] | None = None
) -> Instance:
    raw = json.loads(Path(path).read_text())
    res = raw["reservations"]
    keep = list(reservations) if reservations is not None else list(res)
    facts: Dict[str, list] = {r: [] for r in SCHEMA.relations}
    flights_needed: set = set()
    for rid in keep:
        r = res[rid]
        facts["ResUser"].append((rid, r["user_id"]))
        facts["ResCabin"].append((rid, r["cabin"]))
        if r.get("insurance") == "yes":
            facts["ResInsurance"].append((rid,))
        if r.get("created_at"):
            facts["CreatedAt"].append((rid, r["created_at"]))
        if r.get("status") == "cancelled":
            facts["Cancelled"].append((rid,))
        for i, _p in enumerate(r.get("passengers", [])):
            facts["ResPassenger"].append((rid, f"{rid}#p{i}"))
        for seg in r.get("flights", []):
            fn, d = (seg["flight_number"], seg["date"])
            facts["ResSegment"].append((rid, fn, d))
            flights_needed.add((fn, d))
    used = sorted({t for _, t in facts["CreatedAt"]} | {CUTOFF_24H, AGENTC_NOW})
    for a in used:
        for b in used:
            if a < b:
                facts["InstantBefore"].append((a, b))
    for fn in sorted({fn for fn, _ in flights_needed}):
        facts["Flight"].append((fn,))
    for fn, d in sorted(flights_needed):
        st = raw["flights"].get(fn, {}).get("dates", {}).get(d, {}).get("status")
        if st is not None:
            facts["FlightStatus"].append((fn, d, f"Flight/{st}"))
    return Instance.build(SCHEMA, facts)


def reservations_with_flown_segment(path: Path = DB, limit: int = 3) -> Tuple[str, ...]:
    raw = json.loads(Path(path).read_text())
    out = []
    for rid, r in raw["reservations"].items():
        for seg in r.get("flights", []):
            st = (
                raw["flights"]
                .get(seg["flight_number"], {})
                .get("dates", {})
                .get(seg["date"], {})
                .get("status")
            )
            if st in ("flying", "landed"):
                out.append(rid)
                break
        if len(out) >= limit:
            break
    return tuple(out)


def problem(
    policy: Policy | None = None, reservations: Sequence[str] | None = None
) -> Problem:
    return Problem(
        domain=make_domain(),
        policy=policy or no_cancel_after_flown(),
        init=(load_instance(reservations=reservations),),
    )


def cancellation_grounds() -> Policy:
    flown = disj(*[Atom("FlightStatus", (V("f"), V("d"), Const(s))) for s in FLOWN])
    has_flown = Exists(
        "f",
        "flight",
        Exists(
            "d",
            "fdate",
            conj(
                Atom("Flight", (V("f"),)),
                Atom("ResSegment", (V("r"), V("f"), V("d"))),
                flown,
            ),
        ),
    )
    some_live = Exists(
        "f2",
        "flight",
        Exists(
            "d2",
            "fdate",
            conj(
                Atom("Flight", (V("f2"),)),
                Atom("ResSegment", (V("r"), V("f2"), V("d2"))),
                Not(Atom("FlightStatus", (V("f2"), V("d2"), Const(FS_CANCELLED)))),
            ),
        ),
    )
    grounds = disj(
        Not(some_live),
        Exists(
            "t",
            "instant",
            conj(
                Atom("CreatedAt", (V("r"), V("t"))),
                Atom("InstantBefore", (Const(CUTOFF_24H), V("t"))),
            ),
        ),
        Atom("ResCabin", (V("r"), Const("business"))),
        Atom("ResInsurance", (V("r"),)),
    )
    psi = Forall(
        "r",
        "reservation",
        implies(Atom("Cancelled", (V("r"),)), conj(Not(has_flown), grounds)),
    )
    return Policy(name="cancellation_grounds", psi=psi)
