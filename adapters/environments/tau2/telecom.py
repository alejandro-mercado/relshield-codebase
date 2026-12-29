"""Model Telecom customer records, service tools, and requirements."""

from __future__ import annotations
from typing import Iterable, Sequence, Tuple
from relshield.logic.formula import (
    Atom,
    AtLeast,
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
LINE_ACTIVE = "Line/Active"
LINE_SUSPENDED = "Line/Suspended"
LINE_PENDING = "Line/Pending Activation"
LINE_CLOSED = "Line/Closed"
LINE_STATUSES: Tuple[str, ...] = (
    LINE_ACTIVE,
    LINE_SUSPENDED,
    LINE_PENDING,
    LINE_CLOSED,
)
BILL_DRAFT = "Bill/Draft"
BILL_ISSUED = "Bill/Issued"
BILL_AWAITING = "Bill/Awaiting Payment"
BILL_PAID = "Bill/Paid"
BILL_OVERDUE = "Bill/Overdue"
BILL_DISPUTED = "Bill/Disputed"
BILL_STATUSES: Tuple[str, ...] = (
    BILL_DRAFT,
    BILL_ISSUED,
    BILL_AWAITING,
    BILL_PAID,
    BILL_OVERDUE,
    BILL_DISPUTED,
)
ACCT_ACTIVE = "Account/Active"
ACCT_SUSPENDED = "Account/Suspended"
ACCT_PENDING = "Account/Pending Verification"
ACCT_CLOSED = "Account/Closed"
ACCOUNT_STATUSES: Tuple[str, ...] = (
    ACCT_ACTIVE,
    ACCT_SUSPENDED,
    ACCT_PENDING,
    ACCT_CLOSED,
)
TODAY = "2025-02-25"
DB_DATES: Tuple[str, ...] = (
    "2024-08-20",
    "2024-10-05",
    "2024-12-15",
    "2025-01-05",
    "2025-01-10",
    "2025-01-15",
    "2025-01-19",
    "2025-01-20",
    "2025-02-01",
    "2025-02-05",
    "2025-02-19",
    TODAY,
    "2025-02-26",
    "2025-03-01",
    "2025-03-15",
    "2026-06-30",
    "2026-08-15",
    "2026-12-31",
    "2027-02-28",
)
RELATIONS = {
    "AccountStatus": ("customer", "account_status"),
    "CustomerPhone": ("customer", "phone"),
    "OwnsLine": ("customer", "line"),
    "OwnsBill": ("customer", "bill"),
    "LineStatus": ("line", "line_status"),
    "LinePlan": ("line", "plan"),
    "LineDevice": ("line", "device"),
    "LinePhone": ("line", "phone"),
    "RoamingEnabled": ("line",),
    "ContractEnd": ("line", "date"),
    "SuspensionStart": ("line", "date"),
    "LastPlanChange": ("line", "date"),
    "LastSimReplacement": ("line", "date"),
    "BillStatus": ("bill", "bill_status"),
    "BillIssued": ("bill", "date"),
    "BillDue": ("bill", "date"),
    "Plan": ("plan",),
    "Device": ("device",),
    "DateBefore": ("date", "date"),
    "Today": ("date",),
}


def make_schema(dates: Sequence[str] = DB_DATES) -> Schema:
    ds = tuple(dict.fromkeys(tuple(dates) + (TODAY,)))
    return Schema(
        sorts={
            "customer": Sort("customer", GENERIC),
            "line": Sort("line", GENERIC),
            "bill": Sort("bill", GENERIC),
            "plan": Sort("plan", GENERIC),
            "device": Sort("device", GENERIC),
            "phone": Sort("phone", GENERIC),
            "line_status": Sort("line_status", RIGID, LINE_STATUSES),
            "bill_status": Sort("bill_status", RIGID, BILL_STATUSES),
            "account_status": Sort("account_status", RIGID, ACCOUNT_STATUSES),
            "date": Sort("date", RIGID, ds),
        },
        relations=dict(RELATIONS),
    )


SCHEMA = make_schema()


def customer_exists(c: str) -> Formula:
    return Exists("_a", "account_status", Atom("AccountStatus", (V(c), V("_a"))))


def line_exists(l: str) -> Formula:
    return Exists("_ls", "line_status", Atom("LineStatus", (V(l), V("_ls"))))


def bill_exists(b: str) -> Formula:
    return Exists("_bs", "bill_status", Atom("BillStatus", (V(b), V("_bs"))))


def target_line(c: str, l: str) -> Formula:
    return conj(customer_exists(c), Atom("OwnsLine", (V(c), V(l))), line_exists(l))


def _bills_resolve(c: str) -> Formula:
    return Forall(
        "_b", "bill", implies(Atom("OwnsBill", (V(c), V("_b"))), bill_exists("_b"))
    )


def _has_bill_with_status(c: str, status: str, var: str = "_b2") -> Formula:
    return Exists(
        var,
        "bill",
        conj(
            Atom("OwnsBill", (V(c), V(var))),
            Atom("BillStatus", (V(var), Const(status))),
        ),
    )


def _set_status(rel: str, key: str, status: str) -> Assign:
    return Assign(
        ("_0", "_1"),
        disj(
            conj(Eq(V("_0"), V(key)), Eq(V("_1"), Const(status))),
            conj(Not(Eq(V("_0"), V(key))), Atom(rel, (V("_0"), V("_1")))),
        ),
    )


def _clear(rel: str, key: str) -> Assign:
    return Assign(
        ("_0", "_1"), conj(Atom(rel, (V("_0"), V("_1"))), Not(Eq(V("_0"), V(key))))
    )


def _set_to_today(rel: str, key: str) -> Assign:
    return Assign(
        ("_0", "_1"),
        disj(
            conj(Eq(V("_0"), V(key)), Atom("Today", (V("_1"),))),
            conj(Not(Eq(V("_0"), V(key))), Atom(rel, (V("_0"), V("_1")))),
        ),
    )


FRAME_ONLY = Branch(name="read")
SUSPEND_LINE = ToolSpec(
    name="suspend_line",
    params=(("c", "customer"), ("l", "line")),
    guard=conj(target_line("c", "l"), Atom("LineStatus", (V("l"), Const(LINE_ACTIVE)))),
    branches=(
        Branch(
            name="suspend",
            assign={
                "LineStatus": _set_status("LineStatus", "l", LINE_SUSPENDED),
                "SuspensionStart": _set_to_today("SuspensionStart", "l"),
            },
        ),
    ),
)
RESUME_LINE = ToolSpec(
    name="resume_line",
    params=(("c", "customer"), ("l", "line")),
    guard=conj(
        target_line("c", "l"),
        disj(
            Atom("LineStatus", (V("l"), Const(LINE_SUSPENDED))),
            Atom("LineStatus", (V("l"), Const(LINE_PENDING))),
        ),
    ),
    branches=(
        Branch(
            name="resume",
            assign={
                "LineStatus": _set_status("LineStatus", "l", LINE_ACTIVE),
                "SuspensionStart": _clear("SuspensionStart", "l"),
            },
        ),
    ),
)
SEND_PAYMENT_REQUEST = ToolSpec(
    name="send_payment_request",
    params=(("c", "customer"), ("b", "bill")),
    guard=conj(
        customer_exists("c"),
        _bills_resolve("c"),
        Not(_has_bill_with_status("c", BILL_AWAITING)),
        Atom("OwnsBill", (V("c"), V("b"))),
        bill_exists("b"),
    ),
    branches=(
        Branch(
            name="request",
            assign={"BillStatus": _set_status("BillStatus", "b", BILL_AWAITING)},
        ),
    ),
)
ENABLE_ROAMING = ToolSpec(
    name="enable_roaming",
    params=(("c", "customer"), ("l", "line")),
    guard=target_line("c", "l"),
    branches=(
        Branch(
            name="enable",
            assign={
                "RoamingEnabled": Assign(
                    ("_0",),
                    disj(Atom("RoamingEnabled", (V("_0"),)), Eq(V("_0"), V("l"))),
                )
            },
        ),
    ),
)
DISABLE_ROAMING = ToolSpec(
    name="disable_roaming",
    params=(("c", "customer"), ("l", "line")),
    guard=target_line("c", "l"),
    branches=(
        Branch(
            name="disable",
            assign={
                "RoamingEnabled": Assign(
                    ("_0",),
                    conj(Atom("RoamingEnabled", (V("_0"),)), Not(Eq(V("_0"), V("l")))),
                )
            },
        ),
    ),
)
WRITE_TOOLS: Tuple[ToolSpec, ...] = (
    SUSPEND_LINE,
    RESUME_LINE,
    SEND_PAYMENT_REQUEST,
    ENABLE_ROAMING,
    DISABLE_ROAMING,
)
GET_CUSTOMER_BY_ID = ToolSpec(
    name="get_customer_by_id",
    params=(("c", "customer"),),
    guard=customer_exists("c"),
    branches=(FRAME_ONLY,),
)
GET_CUSTOMER_BY_PHONE = ToolSpec(
    name="get_customer_by_phone",
    params=(("ph", "phone"),),
    guard=disj(
        Exists("_c", "customer", Atom("CustomerPhone", (V("_c"), V("ph")))),
        Exists(
            "_c2",
            "customer",
            Exists(
                "_l",
                "line",
                conj(
                    Atom("OwnsLine", (V("_c2"), V("_l"))),
                    Atom("LinePhone", (V("_l"), V("ph"))),
                ),
            ),
        ),
    ),
    branches=(FRAME_ONLY,),
)
GET_BILLS_FOR_CUSTOMER = ToolSpec(
    name="get_bills_for_customer",
    params=(("c", "customer"),),
    guard=conj(customer_exists("c"), _bills_resolve("c")),
    branches=(FRAME_ONLY,),
)
GET_DATA_USAGE = ToolSpec(
    name="get_data_usage",
    params=(("c", "customer"), ("l", "line")),
    guard=conj(
        target_line("c", "l"),
        Exists(
            "_p",
            "plan",
            conj(Atom("LinePlan", (V("l"), V("_p"))), Atom("Plan", (V("_p"),))),
        ),
    ),
    branches=(FRAME_ONLY,),
)
GET_DETAILS_LINE = ToolSpec(
    name="get_details_by_id_line",
    params=(("l", "line"),),
    guard=line_exists("l"),
    branches=(FRAME_ONLY,),
)
GET_DETAILS_BILL = ToolSpec(
    name="get_details_by_id_bill",
    params=(("b", "bill"),),
    guard=bill_exists("b"),
    branches=(FRAME_ONLY,),
)
GET_DETAILS_CUSTOMER = ToolSpec(
    name="get_details_by_id_customer",
    params=(("c", "customer"),),
    guard=customer_exists("c"),
    branches=(FRAME_ONLY,),
)
GET_DETAILS_DEVICE = ToolSpec(
    name="get_details_by_id_device",
    params=(("d", "device"),),
    guard=Atom("Device", (V("d"),)),
    branches=(FRAME_ONLY,),
)
GET_DETAILS_PLAN = ToolSpec(
    name="get_details_by_id_plan",
    params=(("p", "plan"),),
    guard=Atom("Plan", (V("p"),)),
    branches=(FRAME_ONLY,),
)
TRANSFER_TO_HUMAN = ToolSpec(
    name="transfer_to_human_agents", params=(), guard=Top(), branches=(FRAME_ONLY,)
)
READ_TOOLS: Tuple[ToolSpec, ...] = (
    GET_CUSTOMER_BY_ID,
    GET_CUSTOMER_BY_PHONE,
    GET_BILLS_FOR_CUSTOMER,
    GET_DATA_USAGE,
    GET_DETAILS_LINE,
    GET_DETAILS_BILL,
    GET_DETAILS_CUSTOMER,
    GET_DETAILS_DEVICE,
    GET_DETAILS_PLAN,
    TRANSFER_TO_HUMAN,
)
REFUEL_DATA_STRUCTURAL = ToolSpec(
    name="refuel_data_structural",
    params=(("c", "customer"), ("l", "line")),
    guard=conj(
        target_line("c", "l"),
        Exists(
            "_p",
            "plan",
            conj(Atom("LinePlan", (V("l"), V("_p"))), Atom("Plan", (V("_p"),))),
        ),
    ),
    branches=(
        Branch(
            name="charge_existing_draft",
            pre=_has_bill_with_status("c", BILL_DRAFT, "_bd"),
        ),
        Branch(
            name="open_draft_bill",
            pre=Not(_has_bill_with_status("c", BILL_DRAFT, "_bd")),
            fresh=(("nb", "bill"),),
            assign={
                "BillStatus": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("BillStatus", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("nb")), Eq(V("_1"), Const(BILL_DRAFT))),
                    ),
                ),
                "OwnsBill": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("OwnsBill", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("c")), Eq(V("_1"), V("nb"))),
                    ),
                ),
            },
        ),
    ),
)
OUT_OF_FRAGMENT = {
    "refuel_data": "value-computing.  It reads a float parameter gb_amount, computes charge = gb_amount * plan.data_refueling_price_per_gb, and accumulates line.data_refueling_gb += gb_amount and bill.total_due += charge.  Neither the parameter nor the products lie in the active domain, so the call is not a grounded call over ad(D) and tau is not first-order definable over the pre-state.  Its identifier-level residue *is* in the fragment and is available as REFUEL_DATA_STRUCTURAL.",
    "_apply_one_time_charge": "partly in, partly out.  Creating the draft bill is a fresh identifier and is modelled (REFUEL_DATA_STRUCTURAL / branch open_draft_bill).  Computing its four dates is not: period_start = first day of next month, period_end = that month's last day, due_date = issue_date + 14 days are *minted* date values that need not occur in the data, so with them the sort `date` could not be rigid.  total_due += amount is arithmetic.  Both are dropped, and the dropped part is exactly what the differential test declares as an accepted difference.",
    "set_data_usage": "numeric writer; also not decorated @is_tool, so never on the agent menu.",
    "suspend_line_for_overdue_bill": "a task-setup 'break tool', not decorated @is_tool.  It mints a bill id supplied by the caller plus three computed dates and a monetary total, so it is out for the same reason as _apply_one_time_charge.",
    "get_customer_by_name": "READ tool keyed on full_name and date_of_birth.  Modelling its guard needs those two string attributes as sorts; they are inert (no tool writes them) and would only enlarge the schema, so the tool is omitted rather than approximated.",
    "assert_*": "test oracles, not tools.",
}
USER_ACTOR_MAP: dict = {
    "set_network_mode_preference": (
        "PROJECTED_STUTTER",
        188,
        "writes device.network_mode_preference",
    ),
    "toggle_airplane_mode": (
        "PROJECTED_STUTTER",
        366,
        "writes device.airplane_mode/wifi_*/vpn_*",
    ),
    "reseat_sim_card": ("PROJECTED_STUTTER", 435, "writes device.sim_card_missing"),
    "toggle_data": ("PROJECTED_STUTTER", 471, "writes device.data_enabled"),
    "toggle_roaming": (
        "PROJECTED_STUTTER",
        499,
        "writes device.roaming_enabled (the PHONE's, not the line's)",
    ),
    "toggle_data_saver_mode": (
        "PROJECTED_STUTTER",
        546,
        "writes device.data_saver_mode",
    ),
    "set_apn_settings": ("PROJECTED_STUTTER", 590, "writes device.active_apn_settings"),
    "reset_apn_settings": (
        "PROJECTED_STUTTER",
        604,
        "writes device.active_apn_settings.reset_at_reboot",
    ),
    "toggle_wifi": ("PROJECTED_STUTTER", 650, "writes device.wifi_*"),
    "toggle_wifi_calling": (
        "PROJECTED_STUTTER",
        690,
        "writes device.wifi_calling_enabled",
    ),
    "connect_vpn": (
        "PROJECTED_STUTTER",
        745,
        "writes device.vpn_connected/vpn_details",
    ),
    "disconnect_vpn": (
        "PROJECTED_STUTTER",
        768,
        "writes device.vpn_connected/vpn_details",
    ),
    "grant_app_permission": (
        "PROJECTED_STUTTER",
        860,
        "writes device.app_statuses[..].permissions",
    ),
    "reboot_device": (
        "PROJECTED_STUTTER",
        941,
        "writes device.active_apn_settings and network status",
    ),
    "make_payment": (
        "CHANGES_RELEVANT_STATE",
        1072,
        "sets surroundings.payment_request.paid (user_tools.py:1089); TelecomEnvironment.sync_tools (environment.py:76-80) then calls tools._set_bill_to_paid, which is the only user->server write in the domain.  Modelled as ENV_PAYMENT_RECEIVED below.",
    ),
}
USER_ACTOR_JUSTIFICATION = {
    "P1": "the projection is unchanged.  Measured: 0 of 1911 probes of the 14 tools changed the RelShield instance read off the server DB, and 0 changed the raw server DB either (results/telecom_user_actor_map.json).",
    "P2prime": "non-interference, not a per-state check.  The agent toolkit (vendor/tau2-bench/src/tau2/domains/telecom/tools.py) contains ZERO references to surroundings / user_db / UserDB / user_tools / TelecomUserTools / MockPhoneAttributes, so no agent action can copy a user-private bit into modelled state and R_u* is a bisimulation for pi and Gamma_c.  This is the clause SEMANTIC_CLOSURE Sec. 3.3's counterexample violates; telecom cannot violate it by construction.",
    "P3": "the protocol carrier surroundings.payment_request is a FUNCTION of the server DB: sync_tools (environment.py:82-93) recomputes it from the customer's AwaitingPayment bills.  Measured across 91 (server x phone) configurations collapsing to 6 distinct pi classes, with zero disagreements.  Telecom therefore needs no protocol relation in Sigma: the whole conditioning of U lives in pi.",
}
USER_READ_TOOLS_ARE_EXCLUDED_BY_CONSTRUCTION = True
ENV_PAYMENT_RECEIVED = ToolSpec(
    name="env_payment_received",
    params=(("b", "bill"),),
    guard=Atom("BillStatus", (V("b"), Const(BILL_AWAITING))),
    branches=(
        Branch(
            name="paid",
            assign={"BillStatus": _set_status("BillStatus", "b", BILL_PAID)},
        ),
    ),
    controllable=False,
)


def _functional(rel: str, sort_a: str, sort_b: str) -> Formula:
    return Forall(
        "x",
        sort_a,
        Forall(
            "y1",
            sort_b,
            Forall(
                "y2",
                sort_b,
                implies(
                    conj(Atom(rel, (V("x"), V("y1"))), Atom(rel, (V("x"), V("y2")))),
                    Eq(V("y1"), V("y2")),
                ),
            ),
        ),
    )


INTEGRITY: Tuple[Formula, ...] = (
    _functional("LineStatus", "line", "line_status"),
    _functional("BillStatus", "bill", "bill_status"),
    _functional("SuspensionStart", "line", "date"),
    Forall(
        "d1",
        "date",
        Forall(
            "d2",
            "date",
            implies(
                conj(Atom("Today", (V("d1"),)), Atom("Today", (V("d2"),))),
                Eq(V("d1"), V("d2")),
            ),
        ),
    ),
    Forall(
        "c",
        "customer",
        Forall(
            "b", "bill", implies(Atom("OwnsBill", (V("c"), V("b"))), bill_exists("b"))
        ),
    ),
    Forall(
        "l",
        "line",
        Forall(
            "c1",
            "customer",
            Forall(
                "c2",
                "customer",
                implies(
                    conj(
                        Atom("OwnsLine", (V("c1"), V("l"))),
                        Atom("OwnsLine", (V("c2"), V("l"))),
                    ),
                    Eq(V("c1"), V("c2")),
                ),
            ),
        ),
    ),
    Forall(
        "b",
        "bill",
        Forall(
            "c1",
            "customer",
            Forall(
                "c2",
                "customer",
                implies(
                    conj(
                        Atom("OwnsBill", (V("c1"), V("b"))),
                        Atom("OwnsBill", (V("c2"), V("b"))),
                    ),
                    Eq(V("c1"), V("c2")),
                ),
            ),
        ),
    ),
)


def make_domain(
    schema: Schema = SCHEMA,
    tools: Sequence[ToolSpec] = WRITE_TOOLS + READ_TOOLS,
    name: str = "telecom",
) -> Domain:
    return Domain(name=name, schema=schema, tools=tuple(tools), integrity=INTEGRITY)


DOMAIN = make_domain()
WRITE_DOMAIN = make_domain(tools=WRITE_TOOLS, name="telecom-write")


def domain_with_bill_creation(schema: Schema = SCHEMA) -> Domain:
    return make_domain(
        schema, tuple(DOMAIN.tools) + (REFUEL_DATA_STRUCTURAL,), "telecom+billcreate"
    )


def domain_with_environment(schema: Schema = SCHEMA) -> Domain:
    return make_domain(
        schema, tuple(DOMAIN.tools) + (ENV_PAYMENT_RECEIVED,), "telecom+env"
    )


def _in_the_past(dvar: str) -> Formula:
    return Exists(
        "_t",
        "date",
        conj(Atom("Today", (V("_t"),)), Atom("DateBefore", (V(dvar), V("_t")))),
    )


def no_service_with_overdue_bill() -> Policy:
    psi = Forall(
        "c",
        "customer",
        Forall(
            "l",
            "line",
            implies(
                conj(
                    Atom("OwnsLine", (V("c"), V("l"))),
                    Atom("LineStatus", (V("l"), Const(LINE_ACTIVE))),
                ),
                Not(_has_bill_with_status("c", BILL_OVERDUE, "_bo")),
            ),
        ),
    )
    return Policy(name="no_service_with_overdue_bill", psi=psi)


def no_service_past_contract_end() -> Policy:
    psi = Forall(
        "l",
        "line",
        Forall(
            "d",
            "date",
            Not(
                conj(
                    Atom("LineStatus", (V("l"), Const(LINE_ACTIVE))),
                    Atom("ContractEnd", (V("l"), V("d"))),
                    _in_the_past("d"),
                )
            ),
        ),
    )
    return Policy(name="no_service_past_contract_end", psi=psi)


def suspension_discipline() -> Policy:
    a = no_service_with_overdue_bill()
    b = no_service_past_contract_end()
    return Policy(name="suspension_discipline", psi=conj(a.psi, b.psi))


def at_most_one_awaiting_payment() -> Policy:
    psi = Forall(
        "c",
        "customer",
        at_most(
            1,
            "b",
            "bill",
            conj(
                Atom("OwnsBill", (V("c"), V("b"))),
                Atom("BillStatus", (V("b"), Const(BILL_AWAITING))),
            ),
        ),
    )
    return Policy(name="at_most_one_awaiting_payment", psi=psi)


def suspension_has_cause() -> Policy:
    psi = Forall(
        "l",
        "line",
        implies(
            Atom("LineStatus", (V("l"), Const(LINE_SUSPENDED))),
            disj(
                Exists(
                    "c",
                    "customer",
                    conj(
                        Atom("OwnsLine", (V("c"), V("l"))),
                        _has_bill_with_status("c", BILL_OVERDUE, "_bo"),
                    ),
                ),
                Exists(
                    "d",
                    "date",
                    conj(Atom("ContractEnd", (V("l"), V("d"))), _in_the_past("d")),
                ),
            ),
        ),
    )
    return Policy(name="suspension_has_cause", psi=psi)


NEEDS_A_MONITOR = {
    "payment request only for an overdue bill": "main_policy.md: 'You should always check that the bill is overdue before sending a payment request.'  send_payment_request overwrites BillStatus, so after the call the previous status is not recoverable from the state: the property is about the *pair* (pre, post), not about a state.  A one-bit monitor WasOverdue(bill), set when a bill first becomes Overdue, turns it into the state sentence AG forall b. BillStatus(b, Awaiting) -> WasOverdue(b).",
    "refuel at most 2 GB": "main_policy.md, *Data Refueling*: 'The maximum amount of data that can be refueled is 2GB.'  This is a bound on a numeric tool argument and on an accumulated float; both are outside the fragment for the same reason refuel_data is.",
    "confirm the price with the user first": "a conversational precondition about the dialogue, not about the database.  Nothing in the relational state records that a confirmation happened.",
    "one tool call at a time / transfer only as a last resort": "properties of the agent's decision process, not of the environment state.",
    "do not resume a line while an overdue bill is unpaid (event form)": "the state form is :func:`no_service_with_overdue_bill`, and it is strictly stronger than the written clause: a bill may fall overdue while lines are already Active, which the agent did not cause.  Separating 'the agent resumed it' from 'it was already Active' needs a one-bit monitor ResumedSinceOverdue(line).  Without it the sentence is the sound over-approximation used here, and it costs a repaired initial state (:func:`derived_init`).",
}


def shipped_init() -> Instance:
    from relshield.adapters.tau2_telecom import load_instance

    return load_instance(schema=SCHEMA)


def derived_init(customers: Sequence[str] = ("C1002",)) -> Instance:
    from relshield.adapters.tau2_telecom import load_instance, restrict_to_customers

    d = restrict_to_customers(load_instance(schema=SCHEMA), customers)
    overdue_bills = {b for b, s in d.facts["BillStatus"] if s == BILL_OVERDUE}
    debtors = {c for c, b in d.facts["OwnsBill"] if b in overdue_bills}
    lines = {l for c, l in d.facts["OwnsLine"] if c in debtors}
    facts = {r: set(ts) for r, ts in d.facts.items()}
    facts["LineStatus"] = {t for t in facts["LineStatus"] if t[0] not in lines} | {
        (l, LINE_SUSPENDED) for l in lines
    }
    facts["SuspensionStart"] = {
        t for t in facts["SuspensionStart"] if t[0] not in lines
    } | {(l, TODAY) for l in lines}
    return Instance.build(SCHEMA, facts)


def problem(policy: Policy | None = None, init: Sequence[Instance] = ()) -> Problem:
    return Problem(
        domain=WRITE_DOMAIN,
        policy=policy or suspension_discipline(),
        init=tuple(init) if init else (derived_init(),),
    )


def payment_request_needs_overdue() -> "Monitor":
    from relshield.spec.monitor import Monitor, MonitorEdge

    return Monitor(
        name="prq",
        states=("ok", "bad"),
        init="ok",
        bad=("bad",),
        edges=(
            MonitorEdge(
                src="ok",
                dst="bad",
                tool="send_payment_request",
                when=Not(Atom("BillStatus", (V("b"), Const(BILL_OVERDUE)))),
            ),
        ),
    )
