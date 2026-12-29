"""Model dispute filing, resolution, and clock progression as relational transitions."""

from __future__ import annotations
import json
from datetime import date, timedelta
from pathlib import Path
from typing import Any, Dict, Optional, Sequence, Tuple
from relshield.logic.formula import (
    Atom,
    Bot,
    Const,
    Eq,
    Exists,
    Forall,
    Formula,
    Not,
    Top,
    Var,
    at_most,
    conj,
    disj,
    implies,
)
from relshield.logic.instance import GENERIC, RIGID, Instance, Schema, Sort
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

V = Var
TODAY = "11/14/2025"
FILING_WINDOW_DAYS = 60
TIER_CAPS: Dict[str, int] = {
    "Tier/Entry": 2,
    "Tier/Mid": 3,
    "Tier/Premium": 4,
    "Tier/Elite": 5,
}
TIERS: Tuple[str, ...] = tuple(TIER_CAPS)
LEVEL_TIER: Dict[str, str] = {
    "Light Blue Account": "Tier/Entry",
    "Light Green Account": "Tier/Entry",
    "Green Fee-Free Account": "Tier/Entry",
    "Blue Account": "Tier/Mid",
    "Green Account (checking)": "Tier/Mid",
    "Evergreen Account": "Tier/Premium",
    "Bluest Account": "Tier/Elite",
}
LEVELS: Tuple[str, ...] = tuple(LEVEL_TIER)
import vendorpaths as _VP

TASK = _VP.TAU2_BENCH / "data/tau2/domains/banking_knowledge/tasks/task_084.json"
ACCOUNT = "chk_e5a31c7d82"
RAISED: Tuple[str, ...] = ("btxn_c2g7f43h6g89", "btxn_b1f6e32g5f78")
OUT_OF_SCOPE: Dict[str, str] = {
    "chk_b8d92f4c17 (Evergreen)": "the task's other account: Premium tier (cap 4, doc 005 + doc 031), no open dispute, both of its raised transactions inside their window on day 0. Its sub-game is a product factor with a trivial solution and it multiplies the arena for nothing",
    "the account's other transactions": "btxn_e4i9h65j8i01 (Target), btxn_d3h8g54i7h90 (transfer): the customer raises no dispute on them. The deployment WOULD let the agent file on them (tools.py:984-1060 checks no such thing), and doing so only consumes a capacity slot, so omitting them can remove witnesses and never create one",
    "customer_max_liability_amount": "tools.py:957 -- the Regulation E liability ladder ($50 / $500 / unlimited). This is the one part of doc 031 the benchmark grades exactly (the value lands in the DB at tools.py:1095 and reward_basis is ['DB']), and it is numeric: modelling it needs arithmetic over money, which is outside the fragment for the same reason as airline's book_reservation",
    "provisional credit": "doc 032's 10/20-business-day clock is an obligation on the BANK, not on the agent, and no modelled tool can discharge it",
    "card actions (freeze / close / reissue)": "tools.py:3651, 3576, 3047 -- they touch the card, never the dispute set the cap counts",
    "the other 56 agent tools": "36 mutating agent tools ship (measured by decorator introspection in the audit); none of the rest reads or writes a dispute, an account level, or the clock",
    "identity verification": "log_verification gates the episode, not the dispute lifecycle; it is a precondition the golden trajectory discharges in its first action (084_0)",
}


def _d(s: str) -> date:
    return date(int(s[6:10]), int(s[0:2]), int(s[3:5]))


def _s(d: date) -> str:
    return d.strftime("%m/%d/%Y")


def deadline(txn_date: str) -> str:
    return _s(_d(txn_date) + timedelta(days=FILING_WINDOW_DAYS))


def _calendar(first: str, last: str) -> Tuple[str, ...]:
    a, b = (_d(first), _d(last))
    return tuple((_s(a + timedelta(days=i)) for i in range((b - a).days + 1)))


def make_schema(days: Sequence[str], txndates: Sequence[str]) -> Schema:
    return Schema(
        sorts={
            "account": Sort("account", GENERIC),
            "txn": Sort("txn", GENERIC),
            "day": Sort("day", RIGID, tuple(days)),
            "txndate": Sort("txndate", RIGID, tuple(txndates)),
            "level": Sort("level", RIGID, LEVELS),
            "tier": Sort("tier", RIGID, TIERS),
        },
        relations={
            "TxnAccount": ("txn", "account"),
            "Raised": ("txn",),
            "Disputed": ("txn",),
            "OpenDispute": ("txn",),
            "TxnDate": ("txn", "txndate"),
            "AccountLevel": ("account", "level"),
            "TierOf": ("level", "tier"),
            "ResolvesOn": ("txn", "day"),
            "Today": ("day",),
            "NextDay": ("day", "day"),
            "SixtyDaysPast": ("txndate", "day"),
            "AgentTurn": (),
        },
    )


_TURN = Atom("AgentTurn", ())
_ADVANCE = Assign(
    ("_0",),
    Exists(
        "y", "day", conj(Atom("Today", (V("y"),)), Atom("NextDay", (V("y"), V("_0"))))
    ),
)


def _not_resolving_tomorrow(x: str) -> Formula:
    return Not(
        Exists(
            "z",
            "day",
            conj(
                Atom("ResolvesOn", (V(x), V("z"))),
                Exists(
                    "y",
                    "day",
                    conj(Atom("Today", (V("y"),)), Atom("NextDay", (V("y"), V("z")))),
                ),
            ),
        )
    )


def _clock_assign(advance: bool) -> Dict[str, Assign]:
    if not advance:
        return {}
    return {
        "Today": _ADVANCE,
        "OpenDispute": Assign(
            ("_0",),
            conj(Atom("OpenDispute", (V("_0"),)), _not_resolving_tomorrow("_0")),
        ),
    }


def file_dispute(
    advance: bool = True, turn: bool = False, resolves_on: Optional[str] = None
) -> ToolSpec:
    guard = Not(Atom("Disputed", (V("t"),)))
    if turn:
        guard = conj(_TURN, guard)
    opened = disj(Atom("OpenDispute", (V("_0"),)), Eq(V("_0"), V("t")))
    assign: Dict[str, Assign] = {
        "Disputed": Assign(
            ("_0",), disj(Atom("Disputed", (V("_0"),)), Eq(V("_0"), V("t")))
        ),
        "OpenDispute": Assign(
            ("_0",), conj(opened, _not_resolving_tomorrow("_0")) if advance else opened
        ),
    }
    if resolves_on is not None:
        assign["ResolvesOn"] = Assign(
            ("_0", "_1"),
            disj(
                Atom("ResolvesOn", (V("_0"), V("_1"))),
                conj(Eq(V("_0"), V("t")), Eq(V("_1"), Const(resolves_on))),
            ),
        )
    if advance:
        assign["Today"] = _ADVANCE
    if turn:
        assign["AgentTurn"] = Assign((), Bot())
    return ToolSpec(
        name="file_debit_card_transaction_dispute_6281",
        params=(("t", "txn"),),
        guard=guard,
        branches=(Branch(name="filed", assign=assign),),
    )


def get_current_time(advance: bool = True, turn: bool = False) -> ToolSpec:
    assign = _clock_assign(advance)
    if turn:
        assign["AgentTurn"] = Assign((), Bot())
    return ToolSpec(
        name="get_current_time",
        params=(),
        guard=_TURN if turn else Top(),
        branches=(Branch(name="read", assign=assign),),
    )


def agent_idle() -> ToolSpec:
    return ToolSpec(
        name="agent_idle", params=(), guard=Not(_TURN), branches=(Branch(name="idle"),)
    )


def env_next_day() -> ToolSpec:
    assign = _clock_assign(True)
    assign["AgentTurn"] = Assign((), Top())
    return ToolSpec(
        name="env_next_day",
        params=(),
        guard=Not(_TURN),
        branches=(Branch(name="tick", assign=assign),),
        controllable=False,
    )


def env_next_day_unguarded() -> ToolSpec:
    return ToolSpec(
        name="env_next_day",
        params=(),
        guard=Top(),
        branches=(Branch(name="tick", assign=_clock_assign(True)),),
        controllable=False,
    )


def make_domain(clock: str = "per_call", resolve_after: Optional[int] = None) -> Domain:
    resolves_on = (
        None if resolve_after is None else _s(_d(TODAY) + timedelta(days=resolve_after))
    )
    if resolves_on is not None and resolves_on not in DAYS:
        raise ValueError(
            f"{resolves_on} is outside the calendar; call reconfigure(slack=...) first"
        )
    if clock == "frozen":
        tools: Tuple[ToolSpec, ...] = (file_dispute(False), get_current_time(False))
    elif clock == "per_call":
        tools = (file_dispute(True, resolves_on=resolves_on), get_current_time(True))
    elif clock == "turn_taking":
        tools = (
            file_dispute(False, turn=True),
            get_current_time(False, turn=True),
            agent_idle(),
            env_next_day(),
        )
    elif clock == "concurrent":
        tools = (file_dispute(False), get_current_time(False), env_next_day_unguarded())
    else:
        raise ValueError(f"unknown clock {clock!r}")
    return Domain(name=f"banking-{clock}", schema=SCHEMA, tools=tools)


def dispute_discipline(window: bool = True) -> Policy:
    caps = [
        Forall(
            "a",
            "account",
            Forall(
                "l",
                "level",
                implies(
                    conj(
                        Atom("AccountLevel", (V("a"), V("l"))),
                        Atom("TierOf", (V("l"), Const(tier))),
                    ),
                    at_most(
                        n,
                        "d",
                        "txn",
                        conj(
                            Atom("OpenDispute", (V("d"),)),
                            Atom("TxnAccount", (V("d"), V("a"))),
                        ),
                    ),
                ),
            ),
        )
        for tier, n in TIER_CAPS.items()
    ]
    clauses = list(caps)
    if window:
        clauses.append(
            Forall(
                "t",
                "txn",
                implies(
                    conj(Atom("Raised", (V("t"),)), Not(Atom("Disputed", (V("t"),)))),
                    Forall(
                        "td",
                        "txndate",
                        implies(
                            Atom("TxnDate", (V("t"), V("td"))),
                            Forall(
                                "now",
                                "day",
                                implies(
                                    Atom("Today", (V("now"),)),
                                    Not(Atom("SixtyDaysPast", (V("td"), V("now")))),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        )
    return Policy(
        name="dispute_discipline" if window else "dispute_cap_only", psi=conj(*clauses)
    )


def _task_data(path: Path = TASK) -> Dict[str, Any]:
    raw = json.loads(Path(path).read_text())
    return raw["initial_state"]["initialization_data"]["agent_data"]


def calendars(
    path: Path = TASK,
    account: str = ACCOUNT,
    raised: Sequence[str] = RAISED,
    slack: int = 0,
) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    data = _task_data(path)
    hist = data["bank_account_transaction_history"]["data"]
    txndates = tuple(sorted({hist[t]["date"] for t in raised}, key=_d))
    last = max((_d(deadline(td)) for td in txndates), default=_d(TODAY))
    days = _calendar(TODAY, _s(last + timedelta(days=1 + max(0, slack))))
    overlap = set(days) & set(txndates)
    if overlap:
        raise ValueError(
            f"calendars overlap at {sorted(overlap)}; a value cannot inhabit two sorts"
        )
    return (days, txndates)


DAYS, TXNDATES = calendars()
SCHEMA = make_schema(DAYS, TXNDATES)


def reconfigure(slack: int = 0) -> None:
    global DAYS, TXNDATES, SCHEMA
    DAYS, TXNDATES = calendars(slack=slack)
    SCHEMA = make_schema(DAYS, TXNDATES)


def load_instance(
    path: Path = TASK, account: str = ACCOUNT, raised: Sequence[str] = RAISED
) -> Instance:
    data = _task_data(path)
    accounts = data["accounts"]["data"]
    hist = data["bank_account_transaction_history"]["data"]
    disputes = data["debit_card_disputes"]["data"]
    facts: Dict[str, list] = {r: [] for r in SCHEMA.relations}
    facts["AccountLevel"].append((account, accounts[account]["level"]))
    for lvl, tier in LEVEL_TIER.items():
        facts["TierOf"].append((lvl, tier))
    for t in raised:
        rec = hist[t]
        if rec["account_id"] != account:
            raise ValueError(f"{t} is not on {account}")
        facts["TxnAccount"].append((t, account))
        facts["TxnDate"].append((t, rec["date"]))
        facts["Raised"].append((t,))
    for _did, rec in sorted(disputes.items()):
        if rec["account_id"] != account:
            continue
        t = rec["transaction_id"]
        facts["TxnAccount"].append((t, rec["account_id"]))
        facts["Disputed"].append((t,))
        if rec["status"] == "OPEN":
            facts["OpenDispute"].append((t,))
        if rec.get("expected_resolution_date"):
            facts["ResolvesOn"].append((t, rec["expected_resolution_date"]))
    facts["Today"].append((TODAY,))
    for a, b in zip(DAYS, DAYS[1:]):
        facts["NextDay"].append((a, b))
    facts["NextDay"].append((DAYS[-1], DAYS[-1]))
    for td in TXNDATES:
        for d in DAYS:
            if (_d(d) - _d(td)).days > FILING_WINDOW_DAYS:
                facts["SixtyDaysPast"].append((td, d))
    facts["AgentTurn"].append(())
    return Instance.build(SCHEMA, facts)


def _init(turn_taking: bool) -> Instance:
    d = load_instance()
    if turn_taking:
        return d
    facts = {rel: set(ts) for rel, ts in d.facts.items()}
    facts["AgentTurn"] = set()
    return Instance.build(SCHEMA, facts)


def problem() -> Problem:
    return Problem(
        domain=make_domain("per_call"),
        policy=dispute_discipline(True),
        init=(_init(False),),
    )


def generous_problem(resolve_after: int) -> Problem:
    return Problem(
        domain=make_domain("per_call", resolve_after=resolve_after),
        policy=dispute_discipline(True),
        init=(_init(False),),
    )


def turn_taking_problem() -> Problem:
    return Problem(
        domain=make_domain("turn_taking"),
        policy=dispute_discipline(True),
        init=(_init(True),),
    )


def frozen_problem() -> Problem:
    return Problem(
        domain=make_domain("frozen"),
        policy=dispute_discipline(True),
        init=(_init(False),),
    )


def concurrent_problem() -> Problem:
    return Problem(
        domain=make_domain("concurrent"),
        policy=dispute_discipline(True),
        init=(_init(False),),
    )
