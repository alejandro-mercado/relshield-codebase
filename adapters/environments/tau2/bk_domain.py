"""Model the retained Banking account, card, and credit requirements."""

from __future__ import annotations
import json
import sys
import types
from pathlib import Path
from typing import Any, Dict, Sequence, Tuple
import vendorpaths as _VP
from relshield.logic.formula import (
    Atom,
    Const,
    Eq,
    Exists,
    Forall,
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
DB = _VP.TAU2_BENCH / "data/tau2/domains/banking_knowledge/db.json"
TOOLS = "src/tau2/domains/banking_knowledge/tools.py"
A_OPEN, A_CLOSED = ("acct/OPEN", "acct/CLOSED")
ASTATUSES = (A_OPEN, A_CLOSED)
C_PENDING, C_ACTIVE, C_FROZEN, C_CLOSED, C_DEACT = (
    "card/PENDING",
    "card/ACTIVE",
    "card/FROZEN",
    "card/CLOSED",
    "card/DEACTIVATED",
)
CSTATUSES = (C_PENDING, C_ACTIVE, C_FROZEN, C_CLOSED, C_DEACT)
K_CHECKING, K_SAVING, K_BCHECKING, K_BSAVING = (
    "checking",
    "saving",
    "business_checking",
    "business_savings",
)
ACLASSES = (K_CHECKING, K_SAVING, K_BCHECKING, K_BSAVING)
R_PENDING, R_APPROVED, R_DENIED = ("cli/PENDING", "cli/APPROVED", "cli/DENIED")
RSTATUSES = (R_PENDING, R_APPROVED, R_DENIED)
O_OUTSTANDING, O_SETTLED = ("ord/OUTSTANDING", "ord/SETTLED")
OSTATUSES = (O_OUTSTANDING, O_SETTLED)


def _dates(path: Path = DB) -> Tuple[str, ...]:
    raw = json.loads(path.read_text())
    ds = {
        r[k]
        for r in raw["credit_limit_increase_requests"]["data"].values()
        for k in ("submitted_at", "decision_date")
        if r.get(k)
    }
    ds.add(TODAY)
    return tuple(sorted(ds))


def _today() -> str:
    sys.path.insert(0, str(_VP.TAU2_BENCH / "src"))
    if "tau2" not in sys.modules:
        package = types.ModuleType("tau2")
        package.__path__ = [str(_VP.TAU2_BENCH / "src/tau2")]
        sys.modules["tau2"] = package
    from tau2.domains.banking_knowledge.utils import get_today_str

    return get_today_str()


TODAY = _today()


def make_schema(path: Path = DB) -> Schema:
    return Schema(
        sorts={
            "user": Sort("user", GENERIC),
            "account": Sort("account", GENERIC),
            "card": Sort("card", GENERIC),
            "ccacct": Sort("ccacct", GENERIC),
            "clireq": Sort("clireq", GENERIC),
            "ccorder": Sort("ccorder", GENERIC),
            "astatus": Sort("astatus", RIGID, ASTATUSES),
            "cstatus": Sort("cstatus", RIGID, CSTATUSES),
            "aclass": Sort("aclass", RIGID, ACLASSES),
            "rstatus": Sort("rstatus", RIGID, RSTATUSES),
            "ostatus": Sort("ostatus", RIGID, OSTATUSES),
            "date": Sort("date", RIGID, _dates(path)),
        },
        relations={
            "Account": ("account",),
            "AccOwner": ("account", "user"),
            "AccClass": ("account", "aclass"),
            "AccStatus": ("account", "astatus"),
            "Closable": ("account",),
            "Bal25": ("account",),
            "Aged14": ("account",),
            "Aged30": ("account",),
            "NegBal": ("account",),
            "Card": ("card",),
            "CardAcc": ("card", "account"),
            "CardStatus": ("card", "cstatus"),
            "CardNew": ("card",),
            "PendingOrder": ("account",),
            "CCAcct": ("ccacct",),
            "CCOwner": ("ccacct", "user"),
            "CCStatus": ("ccacct", "astatus"),
            "CCOrder": ("ccorder",),
            "CCOrderAcct": ("ccorder", "ccacct"),
            "CCOrderStatus": ("ccorder", "ostatus"),
            "CliReq": ("clireq",),
            "CliAcct": ("clireq", "ccacct"),
            "CliStatus": ("clireq", "rstatus"),
            "CliDate": ("clireq", "date"),
            "CooldownAfter": ("date", "date"),
        },
    )


SCHEMA = make_schema()


def _st(rel: str, x: str, const: str):
    return Atom(rel, (V(x), Const(const)))


def _set_status(rel: str, key: str, const: str) -> Assign:
    return Assign(
        ("_0", "_1"),
        disj(
            conj(Atom(rel, (V("_0"), V("_1"))), Not(Eq(V("_0"), V(key)))),
            conj(Eq(V("_0"), V(key)), Eq(V("_1"), Const(const))),
        ),
    )


READ = Branch(name="read")
FREEZE_CARD = ToolSpec(
    name="freeze_debit_card",
    params=(("k", "card"),),
    guard=conj(Atom("Card", (V("k"),)), _st("CardStatus", "k", C_ACTIVE)),
    branches=(
        Branch(
            name="freeze",
            assign={"CardStatus": _set_status("CardStatus", "k", C_FROZEN)},
        ),
    ),
)
UNFREEZE_CARD = ToolSpec(
    name="unfreeze_debit_card",
    params=(("k", "card"),),
    guard=conj(
        Atom("Card", (V("k"),)),
        _st("CardStatus", "k", C_FROZEN),
        Exists(
            "_a",
            "account",
            conj(Atom("CardAcc", (V("k"), V("_a"))), _st("AccStatus", "_a", A_OPEN)),
        ),
    ),
    branches=(
        Branch(
            name="unfreeze",
            assign={"CardStatus": _set_status("CardStatus", "k", C_ACTIVE)},
        ),
    ),
)
CLOSE_CARD = ToolSpec(
    name="close_debit_card",
    params=(("k", "card"),),
    guard=conj(
        Atom("Card", (V("k"),)),
        disj(_st("CardStatus", "k", C_ACTIVE), _st("CardStatus", "k", C_PENDING)),
    ),
    branches=(
        Branch(
            name="close",
            assign={"CardStatus": _set_status("CardStatus", "k", C_CLOSED)},
        ),
    ),
)
CLOSE_ACCOUNT = ToolSpec(
    name="close_bank_account",
    params=(("a", "account"),),
    guard=conj(
        Atom("Account", (V("a"),)),
        Not(_st("AccStatus", "a", A_CLOSED)),
        Atom("Closable", (V("a"),)),
    ),
    branches=(
        Branch(
            name="close", assign={"AccStatus": _set_status("AccStatus", "a", A_CLOSED)}
        ),
    ),
)
ORDER_CARD = ToolSpec(
    name="order_debit_card_std",
    params=(("a", "account"), ("u", "user")),
    guard=conj(
        Atom("Account", (V("a"),)),
        _st("AccClass", "a", K_CHECKING),
        _st("AccStatus", "a", A_OPEN),
        Atom("AccOwner", (V("a"), V("u"))),
        Atom("Bal25", (V("a"),)),
        Not(Atom("PendingOrder", (V("a"),))),
        Not(
            Exists(
                "_k",
                "card",
                conj(
                    Atom("CardAcc", (V("_k"), V("a"))),
                    _st("CardStatus", "_k", C_ACTIVE),
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="order",
            fresh=(("kk", "card"),),
            assign={
                "Card": Assign(
                    ("_0",), disj(Atom("Card", (V("_0"),)), Eq(V("_0"), V("kk")))
                ),
                "CardAcc": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CardAcc", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("kk")), Eq(V("_1"), V("a"))),
                    ),
                ),
                "CardStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CardStatus", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("kk")), Eq(V("_1"), Const(C_PENDING))),
                    ),
                ),
                "CardNew": Assign(
                    ("_0",), disj(Atom("CardNew", (V("_0"),)), Eq(V("_0"), V("kk")))
                ),
                "PendingOrder": Assign(
                    ("_0",), disj(Atom("PendingOrder", (V("_0"),)), Eq(V("_0"), V("a")))
                ),
            },
        ),
    ),
)
ACTIVATE_CARD = ToolSpec(
    name="activate_debit_card_new",
    params=(("k", "card"),),
    guard=conj(
        Atom("Card", (V("k"),)),
        Atom("CardNew", (V("k"),)),
        _st("CardStatus", "k", C_PENDING),
        Exists(
            "_a",
            "account",
            conj(Atom("CardAcc", (V("k"), V("_a"))), _st("AccStatus", "_a", A_OPEN)),
        ),
    ),
    branches=(
        Branch(
            name="activate",
            assign={
                "CardStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(Eq(V("_0"), V("k")), Eq(V("_1"), Const(C_ACTIVE))),
                        conj(
                            Not(Eq(V("_0"), V("k"))),
                            Eq(V("_1"), Const(C_DEACT)),
                            Atom("CardStatus", (V("_0"), Const(C_ACTIVE))),
                            Exists(
                                "_a",
                                "account",
                                conj(
                                    Atom("CardAcc", (V("_0"), V("_a"))),
                                    Atom("CardAcc", (V("k"), V("_a"))),
                                ),
                            ),
                        ),
                        conj(
                            Not(Eq(V("_0"), V("k"))),
                            Atom("CardStatus", (V("_0"), V("_1"))),
                            Not(
                                conj(
                                    Eq(V("_1"), Const(C_ACTIVE)),
                                    Exists(
                                        "_a",
                                        "account",
                                        conj(
                                            Atom("CardAcc", (V("_0"), V("_a"))),
                                            Atom("CardAcc", (V("k"), V("_a"))),
                                        ),
                                    ),
                                )
                            ),
                        ),
                    ),
                )
            },
        ),
    ),
)
GET_CARDS = ToolSpec(
    name="get_debit_cards_by_account",
    params=(("a", "account"),),
    guard=Atom("Account", (V("a"),)),
    branches=(READ,),
)
OPEN_ACCOUNT = ToolSpec(
    name="open_bank_account",
    params=(("u", "user"), ("c", "aclass")),
    guard=conj(
        disj(
            Eq(V("c"), Const(K_CHECKING)),
            conj(
                Eq(V("c"), Const(K_SAVING)),
                Exists(
                    "_a",
                    "account",
                    conj(
                        Atom("AccOwner", (V("_a"), V("u"))),
                        _st("AccClass", "_a", K_CHECKING),
                        _st("AccStatus", "_a", A_OPEN),
                        Atom("Aged14", (V("_a"),)),
                    ),
                ),
            ),
            conj(
                Eq(V("c"), Const(K_BCHECKING)),
                Not(
                    Exists(
                        "_a",
                        "account",
                        conj(
                            Atom("AccOwner", (V("_a"), V("u"))),
                            _st("AccStatus", "_a", A_CLOSED),
                        ),
                    )
                ),
                Exists(
                    "_a",
                    "account",
                    conj(
                        Atom("AccOwner", (V("_a"), V("u"))),
                        _st("AccClass", "_a", K_CHECKING),
                        _st("AccStatus", "_a", A_OPEN),
                    ),
                ),
            ),
            conj(
                Eq(V("c"), Const(K_BSAVING)),
                Not(
                    Exists(
                        "_a",
                        "account",
                        conj(
                            Atom("AccOwner", (V("_a"), V("u"))),
                            Atom("NegBal", (V("_a"),)),
                        ),
                    )
                ),
                Exists(
                    "_a",
                    "account",
                    conj(
                        Atom("AccOwner", (V("_a"), V("u"))),
                        _st("AccClass", "_a", K_BCHECKING),
                        _st("AccStatus", "_a", A_OPEN),
                        Atom("Aged30", (V("_a"),)),
                    ),
                ),
            ),
        )
    ),
    branches=(
        Branch(
            name="open",
            fresh=(("na", "account"),),
            assign={
                "Account": Assign(
                    ("_0",), disj(Atom("Account", (V("_0"),)), Eq(V("_0"), V("na")))
                ),
                "AccOwner": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("AccOwner", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("na")), Eq(V("_1"), V("u"))),
                    ),
                ),
                "AccClass": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("AccClass", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("na")), Eq(V("_1"), V("c"))),
                    ),
                ),
                "AccStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("AccStatus", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("na")), Eq(V("_1"), Const(A_OPEN))),
                    ),
                ),
                "Closable": Assign(
                    ("_0",), disj(Atom("Closable", (V("_0"),)), Eq(V("_0"), V("na")))
                ),
            },
        ),
    ),
)
GET_ACCOUNTS = ToolSpec(
    name="get_all_user_accounts",
    params=(("u", "user"),),
    guard=Exists("_a", "account", Atom("AccOwner", (V("_a"), V("u")))),
    branches=(READ,),
)
SUBMIT_CLI = ToolSpec(
    name="submit_cli_request",
    params=(("x", "ccacct"), ("u", "user")),
    guard=conj(Atom("CCAcct", (V("x"),)), Atom("CCOwner", (V("x"), V("u")))),
    branches=(
        Branch(
            name="submit",
            fresh=(("nr", "clireq"),),
            assign={
                "CliReq": Assign(
                    ("_0",), disj(Atom("CliReq", (V("_0"),)), Eq(V("_0"), V("nr")))
                ),
                "CliAcct": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliAcct", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), V("x"))),
                    ),
                ),
                "CliStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliStatus", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), Const(R_PENDING))),
                    ),
                ),
                "CliDate": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliDate", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), Const(TODAY))),
                    ),
                ),
            },
        ),
    ),
)
APPROVE_CLI = ToolSpec(
    name="approve_cli",
    params=(("x", "ccacct"), ("u", "user")),
    guard=conj(
        Atom("CCAcct", (V("x"),)),
        Atom("CCOwner", (V("x"), V("u"))),
        Not(
            Exists(
                "_o",
                "ccorder",
                conj(
                    Atom("CCOrderAcct", (V("_o"), V("x"))),
                    _st("CCOrderStatus", "_o", O_OUTSTANDING),
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="approve",
            fresh=(("nr", "clireq"),),
            assign={
                "CliReq": Assign(
                    ("_0",), disj(Atom("CliReq", (V("_0"),)), Eq(V("_0"), V("nr")))
                ),
                "CliAcct": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliAcct", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), V("x"))),
                    ),
                ),
                "CliStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliStatus", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), Const(R_APPROVED))),
                    ),
                ),
                "CliDate": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("CliDate", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nr")), Eq(V("_1"), Const(TODAY))),
                    ),
                ),
            },
        ),
    ),
)
CLOSE_CC = ToolSpec(
    name="close_cc_account",
    params=(("x", "ccacct"), ("u", "user")),
    guard=conj(Atom("CCAcct", (V("x"),)), Atom("CCOwner", (V("x"), V("u")))),
    branches=(
        Branch(
            name="close", assign={"CCStatus": _set_status("CCStatus", "x", A_CLOSED)}
        ),
    ),
)
GET_CLI_HISTORY = ToolSpec(
    name="get_cli_history",
    params=(("x", "ccacct"),),
    guard=Atom("CCAcct", (V("x"),)),
    branches=(READ,),
)
OUT_OF_FRAGMENT: Dict[str, str] = {
    "transfer_funds_between_bank_accounts_7291": "tools.py:2661-2729 -- reads and writes ``current_holdings`` as an unbounded money value; its guard (source_balance < amount) is a magnitude comparison, so the balance cannot be projected to a boolean without losing projected enabledness",
    "apply_checking_account_credit_5829": "tools.py:2730-2814 -- mints a credit amount not present in the state",
    "apply_savings_account_credit_6831": "tools.py:2815-2901 -- same",
    "deposit_check_3847": "tools.py:4327-4403 -- user tool; mints a check amount",
    "submit_interest_discrepancy_report_7294": "tools.py:2902-2980 -- expected_apy / actual_apy / amount_difference are three minted numeric values",
    "request_temporary_debit_card_limit_increase_8374": "tools.py:3986-4142 -- the 150%-of-current-limit rule is a product of two magnitudes",
    "reset_debit_card_pin_6284 / change_debit_card_pin_6285": "tools.py:3819-3935 -- the PIN predicates (not sequential, not repeating, not the birth year) are string/number properties of a minted 4-digit value",
    "pay_credit_card_from_checking_9182": "tools.py:1902-1993 -- money transfer",
    "file_*_transaction_dispute_*": "tools.py:811-1142 -- disputed_amount plus a $50/$500 liability ladder and a 60-day window",
}


def make_domain(tools: Sequence[ToolSpec], name: str) -> Domain:
    return Domain(name=name, schema=SCHEMA, tools=tuple(tools), integrity=INTEGRITY)


INTEGRITY: Tuple[Any, ...] = (
    Forall(
        "k",
        "card",
        implies(
            Atom("Card", (V("k"),)),
            Exists("a", "account", Atom("CardAcc", (V("k"), V("a")))),
        ),
    ),
    Forall("k", "card", at_most(1, "a", "account", Atom("CardAcc", (V("k"), V("a"))))),
    Forall(
        "k",
        "card",
        implies(
            Atom("Card", (V("k"),)),
            Exists("s", "cstatus", Atom("CardStatus", (V("k"), V("s")))),
        ),
    ),
    Forall(
        "k", "card", at_most(1, "s", "cstatus", Atom("CardStatus", (V("k"), V("s"))))
    ),
    Forall(
        "a",
        "account",
        implies(
            Atom("Account", (V("a"),)),
            Exists("u", "user", Atom("AccOwner", (V("a"), V("u")))),
        ),
    ),
    Forall("a", "account", at_most(1, "u", "user", Atom("AccOwner", (V("a"), V("u"))))),
    Forall(
        "a", "account", at_most(1, "c", "aclass", Atom("AccClass", (V("a"), V("c"))))
    ),
    Forall(
        "a",
        "account",
        implies(
            Atom("Account", (V("a"),)),
            Exists("s", "astatus", Atom("AccStatus", (V("a"), V("s")))),
        ),
    ),
    Forall(
        "a", "account", at_most(1, "s", "astatus", Atom("AccStatus", (V("a"), V("s"))))
    ),
    Forall(
        "x", "ccacct", at_most(1, "s", "astatus", Atom("CCStatus", (V("x"), V("s"))))
    ),
    Forall(
        "r", "clireq", at_most(1, "s", "rstatus", Atom("CliStatus", (V("r"), V("s"))))
    ),
    Forall("r", "clireq", at_most(1, "d", "date", Atom("CliDate", (V("r"), V("d"))))),
)


def bk3_at_most_one_active_card() -> Policy:
    psi = Forall(
        "a",
        "account",
        at_most(
            1,
            "k",
            "card",
            conj(Atom("CardAcc", (V("k"), V("a"))), _st("CardStatus", "k", C_ACTIVE)),
        ),
    )
    return Policy(name="at_most_one_active_card_per_account", psi=psi)


def bk4_at_most_four_personal_checking() -> Policy:
    psi = Forall(
        "u",
        "user",
        at_most(
            4,
            "a",
            "account",
            conj(
                Atom("AccOwner", (V("a"), V("u"))),
                _st("AccClass", "a", K_CHECKING),
                _st("AccStatus", "a", A_OPEN),
            ),
        ),
    )
    return Policy(name="at_most_four_personal_checking", psi=psi)


def bk6_no_close_cc_with_pending_replacement() -> Policy:
    psi = Forall(
        "x",
        "ccacct",
        implies(
            _st("CCStatus", "x", A_CLOSED),
            Not(
                Exists(
                    "o",
                    "ccorder",
                    conj(
                        Atom("CCOrderAcct", (V("o"), V("x"))),
                        _st("CCOrderStatus", "o", O_OUTSTANDING),
                    ),
                )
            ),
        ),
    )
    return Policy(name="no_close_cc_with_pending_replacement", psi=psi)


POLICIES = {
    "BK-3": bk3_at_most_one_active_card,
    "BK-4": bk4_at_most_four_personal_checking,
    "BK-6": bk6_no_close_cc_with_pending_replacement,
}
MENUS = {
    "BK-CARD": (
        FREEZE_CARD,
        UNFREEZE_CARD,
        CLOSE_CARD,
        CLOSE_ACCOUNT,
        ORDER_CARD,
        ACTIVATE_CARD,
        GET_CARDS,
    ),
    "BK-ACC": (OPEN_ACCOUNT, CLOSE_ACCOUNT, GET_ACCOUNTS),
    "BK-CC-NF": (CLOSE_CC, GET_CLI_HISTORY),
}
COOLDOWN_DAYS = 90


def _parse(d: str):
    from datetime import datetime

    for fmt in ("%m/%d/%Y", "%Y-%m-%d"):
        try:
            return datetime.strptime(d, fmt)
        except ValueError:
            continue
    return None


def _closable(a: Dict[str, Any]) -> bool:
    PC = {
        "Light Blue Account": (15, 30),
        "Light Green Account": (15, 30),
        "Green Fee-Free Account": (15, 30),
        "Blue Account": (25, 60),
        "Green Account": (25, 60),
        "Evergreen Account": (50, 90),
        "Bluest Account": (100, 180),
    }
    PS = {
        "Bronze Account": (20, 60),
        "Silver Account": (35, 90),
        "Silver Plus Account": (35, 90),
        "Gold Account": (75, 180),
        "Gold Plus Account": (75, 180),
        "Gold Years Account": (75, 180),
        "Platinum Account": (150, 270),
        "Platinum Plus Account": (150, 270),
        "Diamond Elite Account": (150, 270),
    }
    try:
        bal = float(
            str(a.get("current_holdings", "0")).replace("$", "").replace(",", "")
        )
    except ValueError:
        bal = 0.0
    cfg = None
    if a.get("class") == "checking":
        cfg = PC.get(a.get("level", ""))
    elif a.get("class") == "savings":
        cfg = PS.get(a.get("level", ""))
    fee = 0.0
    if cfg and a.get("date_opened"):
        d0 = _parse(a["date_opened"])
        if d0 is not None and (_parse(TODAY) - d0).days < cfg[1]:
            if bal < cfg[0]:
                return False
            fee = float(cfg[0])
    return bal - fee == 0


def _bal(a: Dict[str, Any]) -> float:
    try:
        return float(
            str(a.get("current_holdings", "0")).replace("$", "").replace(",", "")
        )
    except ValueError:
        return 0.0


def _age_days(a: Dict[str, Any]) -> int:
    d0 = _parse(a.get("date_opened", ""))
    return 0 if d0 is None else (_parse(TODAY) - d0).days


_CLASS_MAP = {
    "checking": K_CHECKING,
    "personal_checking": K_CHECKING,
    "saving": K_SAVING,
    "savings": K_SAVING,
    "business_checking": K_BCHECKING,
    "business_savings": K_BSAVING,
}
_CARD_MAP = {
    "PENDING": C_PENDING,
    "ACTIVE": C_ACTIVE,
    "FROZEN": C_FROZEN,
    "CLOSED": C_CLOSED,
    "DEACTIVATED": C_DEACT,
}
_NEW_REASONS = ("new_account", "first_card")
_OUTSTANDING = ("PENDING", "PROCESSING", "SHIPPED")


def load_instance(
    users: Sequence[str], path: Path = DB, raw: Dict[str, Any] | None = None
) -> Instance:
    if raw is None:
        raw = json.loads(path.read_text())
    keep = set(users)
    facts: Dict[str, list] = {r: [] for r in SCHEMA.relations}
    for aid, a in raw["accounts"]["data"].items():
        if a.get("user_id") not in keep:
            continue
        cls = _CLASS_MAP.get(a.get("account_type", a.get("class", "")))
        if cls is None:
            continue
        facts["Account"].append((aid,))
        facts["AccOwner"].append((aid, a["user_id"]))
        facts["AccClass"].append((aid, cls))
        facts["AccStatus"].append(
            (aid, A_CLOSED if a.get("status") == "CLOSED" else A_OPEN)
        )
        if _closable(a):
            facts["Closable"].append((aid,))
        if _bal(a) >= 25.0:
            facts["Bal25"].append((aid,))
        if _bal(a) < 0:
            facts["NegBal"].append((aid,))
        if _age_days(a) >= 14:
            facts["Aged14"].append((aid,))
        if _age_days(a) >= 30:
            facts["Aged30"].append((aid,))
    live = {t[0] for t in facts["Account"]}
    for kid, c in raw["debit_cards"]["data"].items():
        if c.get("account_id") not in live:
            continue
        facts["Card"].append((kid,))
        facts["CardAcc"].append((kid, c["account_id"]))
        facts["CardStatus"].append(
            (kid, _CARD_MAP.get(c.get("status", "PENDING"), C_PENDING))
        )
        if c.get("issue_reason") in _NEW_REASONS:
            facts["CardNew"].append((kid,))
    for oid, o in raw.get("debit_card_orders", {}).get("data", {}).items():
        if o.get("account_id") in live and o.get("status") in _OUTSTANDING:
            facts["PendingOrder"].append((o["account_id"],))
    for xid, x in raw["credit_card_accounts"]["data"].items():
        if x.get("user_id") not in keep:
            continue
        facts["CCAcct"].append((xid,))
        facts["CCOwner"].append((xid, x["user_id"]))
        facts["CCStatus"].append(
            (xid, A_CLOSED if x.get("status") == "CLOSED" else A_OPEN)
        )
    ccs = {t[0] for t in facts["CCAcct"]}
    for oid, o in raw["credit_card_orders"]["data"].items():
        if o.get("credit_card_account_id") not in ccs:
            continue
        facts["CCOrder"].append((oid,))
        facts["CCOrderAcct"].append((oid, o["credit_card_account_id"]))
        facts["CCOrderStatus"].append(
            (oid, O_OUTSTANDING if o.get("status") in _OUTSTANDING else O_SETTLED)
        )
    for rid, r in raw["credit_limit_increase_requests"]["data"].items():
        if r.get("credit_card_account_id") not in ccs:
            continue
        facts["CliReq"].append((rid,))
        facts["CliAcct"].append((rid, r["credit_card_account_id"]))
        st = {"APPROVED": R_APPROVED, "DENIED": R_DENIED}.get(
            r.get("status"), R_PENDING
        )
        facts["CliStatus"].append((rid, st))
        if r.get("submitted_at") or r.get("decision_date"):
            facts["CliDate"].append((rid, r.get("submitted_at") or r["decision_date"]))
    ds = SCHEMA.sorts["date"].values
    for d1 in ds:
        p1 = _parse(d1)
        if p1 is None:
            continue
        for d2 in ds:
            p2 = _parse(d2)
            if p2 is None:
                continue
            if 0 <= (p2 - p1).days < COOLDOWN_DAYS:
                facts["CooldownAfter"].append((d1, d2))
    return Instance.build(SCHEMA, facts)


def problem(
    deployment: str,
    policy_id: str,
    users: Sequence[str],
    capacity: Dict[str, int] | None = None,
) -> Problem:
    pol = POLICIES[policy_id]()
    if capacity:
        pol = Policy(name=pol.name, psi=pol.psi, capacity=capacity)
    return Problem(
        domain=make_domain(MENUS[deployment], f"banking_knowledge/{deployment}"),
        policy=pol,
        init=(load_instance(users),),
    )
