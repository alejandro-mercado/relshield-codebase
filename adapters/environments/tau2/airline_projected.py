"""Define projected Airline states, tool menus, and requirements."""

from __future__ import annotations
import json
import sys
import types
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple
import vendorpaths as _VP
import airline as frozen_airline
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
from relshield.logic.instance import GENERIC, RIGID, Instance, Schema, Sort
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

V = Var
DB_PATH = _VP.TAU2_BENCH / "data/tau2/domains/airline/db.json"
TAU2_SRC = _VP.TAU2_BENCH / "src"


def import_tau2():
    if str(TAU2_SRC) not in sys.path:
        sys.path.insert(0, str(TAU2_SRC))
    if "tau2" not in sys.modules:
        pkg = types.ModuleType("tau2")
        pkg.__path__ = [str(TAU2_SRC / "tau2")]
        sys.modules["tau2"] = pkg
    from tau2.domains.airline.data_model import FlightDB
    from tau2.domains.airline.tools import AirlineTools

    try:
        from loguru import logger

        logger.remove()
    except Exception:
        pass
    return (FlightDB, AirlineTools)


FS_AVAILABLE = frozen_airline.FS_AVAILABLE
FLOWN = frozen_airline.FLOWN
FSTATUSES = frozen_airline.FSTATUSES
CABINS = frozen_airline.CABINS
PAYKINDS = ("credit_card", "gift_card", "certificate")
MEMBERS = ("regular", "silver", "gold")
MINTABLE_CERTS = ("certificate_3221322", "certificate_3221323", "certificate_3221324")
FREE_BAGS: Dict[Tuple[str, str], int] = {
    ("regular", "basic_economy"): 0,
    ("regular", "economy"): 1,
    ("regular", "business"): 2,
    ("silver", "basic_economy"): 1,
    ("silver", "economy"): 2,
    ("silver", "business"): 3,
    ("gold", "basic_economy"): 2,
    ("gold", "economy"): 3,
    ("gold", "business"): 4,
}
MAX_BAGS_SHIPPED = 8
MAX_PAX_SHIPPED = 4


def bag(n: int) -> str:
    return f"B{n}"


def pax(n: int) -> str:
    return f"P{n}"


def make_schema(
    dates: Sequence[str],
    max_bags: int = MAX_BAGS_SHIPPED,
    max_pax: int = MAX_PAX_SHIPPED,
    with_bag_order: bool = False,
) -> Schema:
    return Schema(
        sorts={
            "reservation": Sort("reservation", GENERIC),
            "flight": Sort("flight", GENERIC),
            "user": Sort("user", GENERIC),
            "passenger": Sort("passenger", GENERIC),
            "payment": Sort("payment", GENERIC),
            "airport": Sort("airport", GENERIC),
            "instant": Sort("instant", GENERIC),
            "fdate": Sort("fdate", RIGID, tuple(sorted(set(dates)))),
            "fstatus": Sort("fstatus", RIGID, FSTATUSES),
            "cabin": Sort("cabin", RIGID, CABINS),
            "paykind": Sort("paykind", RIGID, PAYKINDS),
            "member": Sort("member", RIGID, MEMBERS),
            "bagcount": Sort(
                "bagcount", RIGID, tuple((bag(i) for i in range(max_bags + 1)))
            ),
            "pcount": Sort(
                "pcount", RIGID, tuple((pax(i) for i in range(1, max_pax + 1)))
            ),
            "certslot": Sort("certslot", RIGID, MINTABLE_CERTS),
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
            "ResOrigin": ("reservation", "airport"),
            "ResDest": ("reservation", "airport"),
            "FlightOrigin": ("flight", "airport"),
            "FlightDest": ("flight", "airport"),
            "UserPayment": ("user", "payment"),
            "PayKind": ("payment", "paykind"),
            "Member": ("user", "member"),
            "MintedCert": ("user", "certslot"),
            "TotalBags": ("reservation", "bagcount"),
            "NonFreeBags": ("reservation", "bagcount"),
            "PassCount": ("reservation", "pcount"),
            "BagsOK": ("member", "cabin", "pcount", "bagcount", "bagcount"),
            "EnoughSeats": ("flight", "fdate", "cabin", "reservation"),
            **({"BagLess": ("bagcount", "bagcount")} if with_bag_order else {}),
        },
    )


@lru_cache(maxsize=8)
def _bags_ok_table(
    max_bags: int, paxes: Tuple[str, ...]
) -> Tuple[Tuple[str, ...], ...]:
    out = []
    for (m, c), allow in FREE_BAGS.items():
        for np_ in paxes:
            n = int(np_[1:])
            for tb in range(max_bags + 1):
                for nf in range(max_bags + 1):
                    if tb <= allow * n + nf:
                        out.append((m, c, np_, bag(tb), bag(nf)))
    return tuple(out)


def project(db: Any, schema: Schema) -> Instance:
    facts: Dict[str, list] = {r: [] for r in schema.relations}
    dates = set(schema.sorts["fdate"].values)
    bags = set(schema.sorts["bagcount"].values)
    paxes = set(schema.sorts["pcount"].values)
    flights_seen = set()
    for rid, r in db.reservations.items():
        facts["ResUser"].append((rid, r.user_id))
        facts["ResCabin"].append((rid, str(r.cabin)))
        facts["ResOrigin"].append((rid, str(r.origin)))
        facts["ResDest"].append((rid, str(r.destination)))
        if getattr(r, "created_at", None):
            facts["CreatedAt"].append((rid, str(r.created_at)))
        if getattr(r, "insurance", None) == "yes":
            facts["ResInsurance"].append((rid,))
        if getattr(r, "status", None) == "cancelled":
            facts["Cancelled"].append((rid,))
        for i, _p in enumerate(r.passengers):
            facts["ResPassenger"].append((rid, f"{rid}#p{i}"))
        if pax(len(r.passengers)) not in paxes:
            raise ValueError(
                f"{rid}: {len(r.passengers)} passengers outside declared pcount range"
            )
        if bag(r.total_baggages) not in bags or bag(r.nonfree_baggages) not in bags:
            raise ValueError(f"{rid}: baggage counts outside declared bagcount range")
        facts["PassCount"].append((rid, pax(len(r.passengers))))
        facts["TotalBags"].append((rid, bag(r.total_baggages)))
        facts["NonFreeBags"].append((rid, bag(r.nonfree_baggages)))
        for seg in r.flights:
            if seg.date in dates:
                facts["ResSegment"].append((rid, seg.flight_number, seg.date))
            flights_seen.add(seg.flight_number)
    for fn, f in db.flights.items():
        flights_seen.add(fn)
        facts["Flight"].append((fn,))
        facts["FlightOrigin"].append((fn, str(f.origin)))
        facts["FlightDest"].append((fn, str(f.destination)))
        for d, ds in f.dates.items():
            if d not in dates:
                continue
            facts["FlightStatus"].append((fn, d, f"Flight/{ds.status}"))
            seats = getattr(ds, "available_seats", None)
            if seats is None:
                continue
            for rid, r in db.reservations.items():
                for c in CABINS:
                    if seats.get(c, 0) >= len(r.passengers):
                        facts["EnoughSeats"].append((fn, d, c, rid))
    for uid, u in db.users.items():
        facts["Member"].append((uid, str(u.membership)))
        for pid, pm in u.payment_methods.items():
            if pid in MINTABLE_CERTS:
                facts["MintedCert"].append((uid, pid))
                continue
            facts["UserPayment"].append((uid, pid))
            facts["PayKind"].append((pid, str(pm.source)))
    facts["BagsOK"] = list(_bags_ok_table(len(bags) - 1, tuple(sorted(paxes))))
    if "BagLess" in schema.relations:
        vals = sorted(bags, key=lambda b: int(b[1:]))
        facts["BagLess"] = [
            (a, b) for a in vals for b in vals if int(a[1:]) < int(b[1:])
        ]
    used = sorted(
        {t for _, t in facts["CreatedAt"]}
        | {frozen_airline.CUTOFF_24H, frozen_airline.AGENTC_NOW}
    )
    for a in used:
        for b in used:
            if a < b:
                facts["InstantBefore"].append((a, b))
    return Instance.build(schema, facts)


def _res_exists(r: str) -> Any:
    return Exists("_u", "user", Atom("ResUser", (V(r), V("_u"))))


def _user_exists(u: str) -> Any:
    return Exists("_r", "reservation", Atom("ResUser", (V("_r"), V(u))))


FRAME_ONLY = Branch(name="read")
CANCEL_RESERVATION = frozen_airline.CANCEL_RESERVATION
LIST_ALL_AIRPORTS = frozen_airline.LIST_ALL_AIRPORTS
GET_RESERVATION_DETAILS = frozen_airline.GET_RESERVATION_DETAILS
GET_USER_DETAILS = frozen_airline.GET_USER_DETAILS
SEARCH_DIRECT_FLIGHT = ToolSpec(
    name="search_direct_flight", params=(), branches=(FRAME_ONLY,)
)
SEARCH_ONESTOP_FLIGHT = ToolSpec(
    name="search_onestop_flight", params=(), branches=(FRAME_ONLY,)
)
GET_FLIGHT_STATUS = ToolSpec(
    name="get_flight_status", params=(), branches=(FRAME_ONLY,)
)
TRANSFER_TO_HUMAN_AGENTS = ToolSpec(
    name="transfer_to_human_agents", params=(), branches=(FRAME_ONLY,)
)
CALCULATE = ToolSpec(name="calculate", params=(), branches=(FRAME_ONLY,))
UPDATE_RESERVATION_PASSENGERS = ToolSpec(
    name="update_reservation_passengers",
    params=(("r", "reservation"),),
    guard=_res_exists("r"),
    branches=(FRAME_ONLY,),
)


def _mints(certs: Sequence[str] = MINTABLE_CERTS) -> ToolSpec:
    branches = []
    for i, cid in enumerate(certs):
        pre = conj(
            *[Atom("MintedCert", (V("u"), Const(c))) for c in certs[:i]],
            Not(Atom("MintedCert", (V("u"), Const(cid)))),
        )
        branches.append(
            Branch(
                name=f"mint_{i}",
                pre=pre,
                assign={
                    "MintedCert": Assign(
                        ("_0", "_1"),
                        disj(
                            Atom("MintedCert", (V("_0"), V("_1"))),
                            conj(Eq(V("_0"), V("u")), Eq(V("_1"), Const(cid))),
                        ),
                    )
                },
            )
        )
    guard = conj(
        _user_exists("u"),
        disj(*[Not(Atom("MintedCert", (V("u"), Const(c)))) for c in certs]),
    )
    return ToolSpec(
        name="send_certificate",
        params=(("u", "user"),),
        guard=guard,
        branches=tuple(branches),
    )


SEND_CERTIFICATE = _mints()


def _payment_usable(u: str, pm: str) -> Any:
    return conj(
        Atom("UserPayment", (V(u), V(pm))),
        Not(Atom("PayKind", (V(pm), Const("certificate")))),
        Not(Atom("PayKind", (V(pm), Const("gift_card")))),
    )


UPDATE_RESERVATION_FLIGHTS = ToolSpec(
    name="update_reservation_flights",
    params=(
        ("r", "reservation"),
        ("c", "cabin"),
        ("f", "flight"),
        ("d", "fdate"),
        ("pm", "payment"),
    ),
    guard=conj(
        _res_exists("r"),
        Exists(
            "_u",
            "user",
            conj(Atom("ResUser", (V("r"), V("_u"))), _payment_usable("_u", "pm")),
        ),
        disj(
            conj(
                Atom("ResSegment", (V("r"), V("f"), V("d"))),
                Atom("ResCabin", (V("r"), V("c"))),
            ),
            conj(
                Atom("FlightStatus", (V("f"), V("d"), Const(FS_AVAILABLE))),
                Atom("EnoughSeats", (V("f"), V("d"), V("c"), V("r"))),
            ),
        ),
    ),
    branches=(
        Branch(
            name="update",
            assign={
                "ResSegment": Assign(
                    ("_0", "_1", "_2"),
                    disj(
                        conj(
                            Atom("ResSegment", (V("_0"), V("_1"), V("_2"))),
                            Not(Eq(V("_0"), V("r"))),
                        ),
                        conj(
                            Eq(V("_0"), V("r")),
                            Eq(V("_1"), V("f")),
                            Eq(V("_2"), V("d")),
                        ),
                    ),
                ),
                "ResCabin": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("ResCabin", (V("_0"), V("_1"))),
                            Not(Eq(V("_0"), V("r"))),
                        ),
                        conj(Eq(V("_0"), V("r")), Eq(V("_1"), V("c"))),
                    ),
                ),
            },
        ),
    ),
)
UPDATE_RESERVATION_BAGGAGES = ToolSpec(
    name="update_reservation_baggages",
    params=(
        ("r", "reservation"),
        ("tb", "bagcount"),
        ("nf", "bagcount"),
        ("pm", "payment"),
    ),
    guard=conj(
        _res_exists("r"),
        Exists(
            "_u",
            "user",
            conj(Atom("ResUser", (V("r"), V("_u"))), _payment_usable("_u", "pm")),
        ),
    ),
    branches=(
        Branch(
            name="update",
            assign={
                "TotalBags": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("TotalBags", (V("_0"), V("_1"))),
                            Not(Eq(V("_0"), V("r"))),
                        ),
                        conj(Eq(V("_0"), V("r")), Eq(V("_1"), V("tb"))),
                    ),
                ),
                "NonFreeBags": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("NonFreeBags", (V("_0"), V("_1"))),
                            Not(Eq(V("_0"), V("r"))),
                        ),
                        conj(Eq(V("_0"), V("r")), Eq(V("_1"), V("nf"))),
                    ),
                ),
            },
        ),
    ),
)
FROZEN_MENU = (
    CANCEL_RESERVATION,
    LIST_ALL_AIRPORTS,
    GET_RESERVATION_DETAILS,
    GET_USER_DETAILS,
)
STUTTERS = (
    SEARCH_DIRECT_FLIGHT,
    SEARCH_ONESTOP_FLIGHT,
    GET_FLIGHT_STATUS,
    TRANSFER_TO_HUMAN_AGENTS,
    CALCULATE,
    UPDATE_RESERVATION_PASSENGERS,
)
NEW_WRITES = (SEND_CERTIFICATE, UPDATE_RESERVATION_FLIGHTS, UPDATE_RESERVATION_BAGGAGES)
FULL_MENU = FROZEN_MENU + STUTTERS + NEW_WRITES
INTEGRITY = frozen_airline.INTEGRITY


def make_domain(
    schema: Schema,
    tools: Sequence[ToolSpec] = FULL_MENU,
    name: str = "airline-projected",
) -> Domain:
    return Domain(name=name, schema=schema, tools=tuple(tools), integrity=INTEGRITY)


def certificate_eligibility() -> Policy:
    minted = Exists("s", "certslot", Atom("MintedCert", (V("u"), V("s"))))
    eligible = disj(
        Atom("Member", (V("u"), Const("silver"))),
        Atom("Member", (V("u"), Const("gold"))),
        Exists(
            "r1",
            "reservation",
            conj(Atom("ResUser", (V("r1"), V("u"))), Atom("ResInsurance", (V("r1"),))),
        ),
        Exists(
            "r2",
            "reservation",
            conj(
                Atom("ResUser", (V("r2"), V("u"))),
                Atom("ResCabin", (V("r2"), Const("business"))),
            ),
        ),
    )
    return Policy(
        name="certificate_eligibility",
        psi=Forall("u", "user", implies(minted, eligible)),
    )


def itinerary_endpoints_preserved() -> Policy:
    from_origin = Exists(
        "a1",
        "airport",
        conj(
            Atom("ResOrigin", (V("r"), V("a1"))),
            Exists(
                "f1",
                "flight",
                Exists(
                    "d1",
                    "fdate",
                    conj(
                        Atom("ResSegment", (V("r"), V("f1"), V("d1"))),
                        Atom("FlightOrigin", (V("f1"), V("a1"))),
                    ),
                ),
            ),
        ),
    )
    to_dest = Exists(
        "a2",
        "airport",
        conj(
            Atom("ResDest", (V("r"), V("a2"))),
            Exists(
                "f2",
                "flight",
                Exists(
                    "d2",
                    "fdate",
                    conj(
                        Atom("ResSegment", (V("r"), V("f2"), V("d2"))),
                        Atom("FlightDest", (V("f2"), V("a2"))),
                    ),
                ),
            ),
        ),
    )
    psi = Forall(
        "r",
        "reservation",
        implies(
            Exists("u", "user", Atom("ResUser", (V("r"), V("u")))),
            conj(from_origin, to_dest),
        ),
    )
    return Policy(name="itinerary_endpoints_preserved", psi=psi)


def baggage_allowance_consistency() -> Policy:
    psi = Forall(
        "r",
        "reservation",
        Forall(
            "u",
            "user",
            Forall(
                "m",
                "member",
                Forall(
                    "c",
                    "cabin",
                    Forall(
                        "np",
                        "pcount",
                        Forall(
                            "tb",
                            "bagcount",
                            Forall(
                                "nf",
                                "bagcount",
                                implies(
                                    conj(
                                        Atom("ResUser", (V("r"), V("u"))),
                                        Atom("Member", (V("u"), V("m"))),
                                        Atom("ResCabin", (V("r"), V("c"))),
                                        Atom("PassCount", (V("r"), V("np"))),
                                        Atom("TotalBags", (V("r"), V("tb"))),
                                        Atom("NonFreeBags", (V("r"), V("nf"))),
                                    ),
                                    Atom(
                                        "BagsOK",
                                        (V("m"), V("c"), V("np"), V("tb"), V("nf")),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    return Policy(name="baggage_allowance_consistency", psi=psi)


no_cancel_after_flown = frozen_airline.no_cancel_after_flown
cancellation_grounds = frozen_airline.cancellation_grounds
at_most_five_passengers = frozen_airline.at_most_five_passengers
POLICIES = {
    "certificate_eligibility": certificate_eligibility,
    "itinerary_endpoints_preserved": itinerary_endpoints_preserved,
    "baggage_allowance_consistency": baggage_allowance_consistency,
    "no_cancel_after_flown": no_cancel_after_flown,
    "cancellation_grounds": cancellation_grounds,
    "at_most_five_passengers": at_most_five_passengers,
}


@lru_cache(maxsize=4)
def _raw_db(path: str) -> Dict[str, Any]:
    return json.loads(Path(path).read_text())


def load_db(
    reservation_ids: Sequence[str],
    extra_flights: Sequence[str] = (),
    path: Path = DB_PATH,
) -> Any:
    FlightDB, _ = import_tau2()
    raw = _raw_db(str(path))
    keep = {rid: raw["reservations"][rid] for rid in reservation_ids}
    users = {r["user_id"]: raw["users"][r["user_id"]] for r in keep.values()}
    flights: Dict[str, Any] = {}
    for r in keep.values():
        for seg in r.get("flights", []):
            fn = seg["flight_number"]
            if fn in raw["flights"]:
                flights[fn] = raw["flights"][fn]
    for fn in extra_flights:
        if fn in raw["flights"]:
            flights[fn] = raw["flights"][fn]
    return FlightDB(flights=flights, users=users, reservations=keep)


def schema_for(
    db: Any,
    dates: Optional[Sequence[str]] = None,
    max_bags: int = MAX_BAGS_SHIPPED,
    max_pax: int = MAX_PAX_SHIPPED,
    with_bag_order: bool = False,
) -> Schema:
    if dates is None:
        ds = set()
        for r in db.reservations.values():
            for seg in r.flights:
                ds.add(seg.date)
        dates = sorted(ds)
    return make_schema(
        tuple(dates), max_bags=max_bags, max_pax=max_pax, with_bag_order=with_bag_order
    )


def problem(
    policy_name: str,
    reservation_ids: Sequence[str],
    extra_flights: Sequence[str] = (),
    dates: Optional[Sequence[str]] = None,
    tools: Sequence[ToolSpec] = FULL_MENU,
    max_bags: int = MAX_BAGS_SHIPPED,
    max_pax: int = MAX_PAX_SHIPPED,
    with_bag_order: bool = False,
) -> Tuple[Problem, Any, Schema]:
    db = load_db(reservation_ids, extra_flights)
    schema = schema_for(
        db, dates, max_bags=max_bags, max_pax=max_pax, with_bag_order=with_bag_order
    )
    inst = project(db, schema)
    return (
        Problem(
            domain=make_domain(schema, tools),
            policy=POLICIES[policy_name](),
            init=(inst,),
        ),
        db,
        schema,
    )
