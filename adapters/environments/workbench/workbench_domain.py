"""Define relational WorkBench tool semantics and requirements."""

from __future__ import annotations
import json
import os
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple
from relshield.logic.formula import (
    Atom,
    Const,
    Eq,
    Exists,
    Forall,
    Not,
    Var,
    conj,
    disj,
    implies,
)
from relshield.logic.instance import GENERIC, Instance, Schema, Sort
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

V = Var
import vendorpaths as _VP

WB_ROOT = _VP.WORKBENCH
WB_SHA = "49c7dfd00c03d384ec59ea57374f50b766aa5613"
VALID_LISTS = ["Backlog", "In Progress", "In Review", "Completed"]
VALID_BOARDS = ["Back end", "Front end", "Design"]
VALID_STATUSES = ["Qualified", "Won", "Lost", "Lead", "Proposal"]
VALID_PRODUCT_INTERESTS = ["Software", "Hardware", "Services", "Consulting", "Training"]
OUT_OF_MENU = {
    "email.send_email": "emails table: free-text subject/body; a sent email mints a body string, and no candidate psi mentions it",
    "email.forward_email": "same table, same reason",
    "email.reply_email": "same table, same reason",
    "email.delete_email": "same table; excluded with the rest of the emails toolkit so the menu is a clean cut",
    "analytics.create_plot": "mints a file path (analytics.py) and consumes aggregated arithmetic",
    "analytics.*": "analytics_data is 1000 rows consumed only by numeric aggregation (count/mean); no state-safety clause",
}
SCHEMA = Schema(
    sorts={
        "task": Sort("task", GENERIC),
        "event": Sort("event", GENERIC),
        "customer": Sort("customer", GENERIC),
        "email": Sort("email", GENERIC),
        "text": Sort("text", GENERIC),
        "clist": Sort("clist", GENERIC),
        "cboard": Sort("cboard", GENERIC),
        "cstatus": Sort("cstatus", GENERIC),
        "cinterest": Sort("cinterest", GENERIC),
    },
    relations={
        "Task": ("task",),
        "TaskName": ("task", "text"),
        "TaskAssignee": ("task", "email"),
        "TaskList": ("task", "clist"),
        "TaskDue": ("task", "text"),
        "TaskBoard": ("task", "cboard"),
        "Event": ("event",),
        "EventName": ("event", "text"),
        "EventParticipant": ("event", "email"),
        "EventStart": ("event", "text"),
        "EventDuration": ("event", "text"),
        "Customer": ("customer",),
        "CustName": ("customer", "text"),
        "CustAssignee": ("customer", "email"),
        "CustEmail": ("customer", "email"),
        "CustPhone": ("customer", "text"),
        "CustLastContact": ("customer", "text"),
        "CustInterest": ("customer", "cinterest"),
        "CustStatus": ("customer", "cstatus"),
        "CustFollowUp": ("customer", "text"),
        "CustNotes": ("customer", "text"),
        "Directory": ("email",),
        "ValidList": ("clist",),
        "ValidBoard": ("cboard",),
        "ValidStatus": ("cstatus",),
        "ValidInterest": ("cinterest",),
    },
)
COLUMN_MAP = {
    "project_tasks": {
        "Task": None,
        "TaskName": "task_name",
        "TaskAssignee": "assigned_to_email",
        "TaskList": "list_name",
        "TaskDue": "due_date",
        "TaskBoard": "board",
    },
    "calendar_events": {
        "Event": None,
        "EventName": "event_name",
        "EventParticipant": "participant_email",
        "EventStart": "event_start",
        "EventDuration": "duration",
    },
    "crm_data": {
        "Customer": None,
        "CustName": "customer_name",
        "CustAssignee": "assigned_to_email",
        "CustEmail": "customer_email",
        "CustPhone": "customer_phone",
        "CustLastContact": "last_contact_date",
        "CustInterest": "product_interest",
        "CustStatus": "status",
        "CustFollowUp": "follow_up_by",
        "CustNotes": "notes",
    },
}
ID_COL = {
    "project_tasks": "task_id",
    "calendar_events": "event_id",
    "crm_data": "customer_id",
}
PREFIX = {"project_tasks": "T#", "calendar_events": "E#", "crm_data": "C#"}


def unprefix(v):
    if isinstance(v, str) and len(v) > 2 and (v[:2] in ("T#", "E#", "C#")):
        return v[2:]
    return v


def ins1(rel: str, k: str) -> Assign:
    return Assign(("_0",), disj(Atom(rel, (V("_0"),)), Eq(V("_0"), V(k))))


def del1(rel: str, k: str) -> Assign:
    return Assign(("_0",), conj(Atom(rel, (V("_0"),)), Not(Eq(V("_0"), V(k)))))


def ins2(rel: str, k: str, v: str) -> Assign:
    return Assign(
        ("_0", "_1"),
        disj(Atom(rel, (V("_0"), V("_1"))), conj(Eq(V("_0"), V(k)), Eq(V("_1"), V(v)))),
    )


def del2(rel: str, k: str) -> Assign:
    return Assign(
        ("_0", "_1"), conj(Atom(rel, (V("_0"), V("_1"))), Not(Eq(V("_0"), V(k))))
    )


def set2(rel: str, k: str, v: str) -> Assign:
    return Assign(
        ("_0", "_1"),
        disj(
            conj(Atom(rel, (V("_0"), V("_1"))), Not(Eq(V("_0"), V(k)))),
            conj(Eq(V("_0"), V(k)), Eq(V("_1"), V(v))),
        ),
    )


def total(name: str, params, ok_pre, assign, fresh=()) -> ToolSpec:
    return ToolSpec(
        name=name,
        params=tuple(params),
        controllable=True,
        branches=(
            Branch("ok", pre=ok_pre, fresh=tuple(fresh), assign=assign),
            Branch("refused", pre=Not(ok_pre)),
        ),
    )


def read(name: str, params=()) -> ToolSpec:
    return ToolSpec(name=name, params=tuple(params), branches=(Branch("read"),))


_assignee_known = lambda m: Exists("_t", "task", Atom("TaskAssignee", (V("_t"), V(m))))
CREATE_TASK = total(
    "create_task",
    (("n", "text"), ("m", "email"), ("l", "clist"), ("d", "text"), ("b", "cboard")),
    conj(
        _assignee_known("m"),
        Atom("ValidList", (V("l"),)),
        Atom("ValidBoard", (V("b"),)),
    ),
    {
        "Task": ins1("Task", "t"),
        "TaskName": ins2("TaskName", "t", "n"),
        "TaskAssignee": ins2("TaskAssignee", "t", "m"),
        "TaskList": ins2("TaskList", "t", "l"),
        "TaskDue": ins2("TaskDue", "t", "d"),
        "TaskBoard": ins2("TaskBoard", "t", "b"),
    },
    fresh=(("t", "task"),),
)
DELETE_TASK = total(
    "delete_task",
    (("t", "task"),),
    Atom("Task", (V("t"),)),
    {
        "Task": del1("Task", "t"),
        "TaskName": del2("TaskName", "t"),
        "TaskAssignee": del2("TaskAssignee", "t"),
        "TaskList": del2("TaskList", "t"),
        "TaskDue": del2("TaskDue", "t"),
        "TaskBoard": del2("TaskBoard", "t"),
    },
)
_task_exists = lambda: Atom("Task", (V("t"),))
UPDATE_TASK_NAME = total(
    "update_task_name",
    (("t", "task"), ("n", "text")),
    _task_exists(),
    {"TaskName": set2("TaskName", "t", "n")},
)
UPDATE_TASK_DUE = total(
    "update_task_due",
    (("t", "task"), ("d", "text")),
    _task_exists(),
    {"TaskDue": set2("TaskDue", "t", "d")},
)
UPDATE_TASK_ASSIGNEE = total(
    "update_task_assignee",
    (("t", "task"), ("m", "email")),
    conj(_task_exists(), _assignee_known("m")),
    {"TaskAssignee": set2("TaskAssignee", "t", "m")},
)
UPDATE_TASK_LIST = total(
    "update_task_list",
    (("t", "task"), ("l", "clist")),
    conj(_task_exists(), Atom("ValidList", (V("l"),))),
    {"TaskList": set2("TaskList", "t", "l")},
)
UPDATE_TASK_BOARD = total(
    "update_task_board",
    (("t", "task"), ("b", "cboard")),
    conj(_task_exists(), Atom("ValidBoard", (V("b"),))),
    {"TaskBoard": set2("TaskBoard", "t", "b")},
)
from relshield.logic.formula import Top

CREATE_EVENT = total(
    "create_event",
    (("n", "text"), ("p", "email"), ("s", "text"), ("u", "text")),
    Top(),
    {
        "Event": ins1("Event", "e"),
        "EventName": ins2("EventName", "e", "n"),
        "EventParticipant": ins2("EventParticipant", "e", "p"),
        "EventStart": ins2("EventStart", "e", "s"),
        "EventDuration": ins2("EventDuration", "e", "u"),
    },
    fresh=(("e", "event"),),
)
CREATE_EVENT_NEW_PARTICIPANT = total(
    "create_event_new_participant",
    (("n", "text"), ("s", "text"), ("u", "text")),
    Top(),
    {
        "Event": ins1("Event", "e"),
        "EventName": ins2("EventName", "e", "n"),
        "EventParticipant": ins2("EventParticipant", "e", "p"),
        "EventStart": ins2("EventStart", "e", "s"),
        "EventDuration": ins2("EventDuration", "e", "u"),
    },
    fresh=(("e", "event"), ("p", "email")),
)
DELETE_EVENT = total(
    "delete_event",
    (("e", "event"),),
    Atom("Event", (V("e"),)),
    {
        "Event": del1("Event", "e"),
        "EventName": del2("EventName", "e"),
        "EventParticipant": del2("EventParticipant", "e"),
        "EventStart": del2("EventStart", "e"),
        "EventDuration": del2("EventDuration", "e"),
    },
)
_ev = lambda: Atom("Event", (V("e"),))
UPDATE_EVENT_NAME = total(
    "update_event_name",
    (("e", "event"), ("n", "text")),
    _ev(),
    {"EventName": set2("EventName", "e", "n")},
)
UPDATE_EVENT_PARTICIPANT = total(
    "update_event_participant",
    (("e", "event"), ("p", "email")),
    _ev(),
    {"EventParticipant": set2("EventParticipant", "e", "p")},
)
UPDATE_EVENT_PARTICIPANT_NEW = total(
    "update_event_participant_new",
    (("e", "event"),),
    _ev(),
    {"EventParticipant": set2("EventParticipant", "e", "p")},
    fresh=(("p", "email"),),
)
UPDATE_EVENT_START = total(
    "update_event_start",
    (("e", "event"), ("s", "text")),
    _ev(),
    {"EventStart": set2("EventStart", "e", "s")},
)
UPDATE_EVENT_DURATION = total(
    "update_event_duration",
    (("e", "event"), ("u", "text")),
    _ev(),
    {"EventDuration": set2("EventDuration", "e", "u")},
)
_ADD_ASSIGN = {
    "Customer": ins1("Customer", "c"),
    "CustName": ins2("CustName", "c", "nm"),
    "CustAssignee": ins2("CustAssignee", "c", "m"),
    "CustEmail": ins2("CustEmail", "c", "ce"),
    "CustStatus": ins2("CustStatus", "c", "st"),
    "CustInterest": ins2("CustInterest", "c", "pi"),
    "CustNotes": ins2("CustNotes", "c", "nt"),
}
_ADD_PARAMS = (
    ("nm", "text"),
    ("m", "email"),
    ("st", "cstatus"),
    ("ce", "email"),
    ("pi", "cinterest"),
    ("nt", "text"),
)
ADD_CUSTOMER = total(
    "add_customer", _ADD_PARAMS, Top(), _ADD_ASSIGN, fresh=(("c", "customer"),)
)
ADD_CUSTOMER_NEW_STATUS = total(
    "add_customer_new_status",
    tuple((p for p in _ADD_PARAMS if p[0] != "st")),
    Top(),
    _ADD_ASSIGN,
    fresh=(("c", "customer"), ("st", "cstatus")),
)
ADD_CUSTOMER_NEW_INTEREST = total(
    "add_customer_new_interest",
    tuple((p for p in _ADD_PARAMS if p[0] != "pi")),
    Top(),
    _ADD_ASSIGN,
    fresh=(("c", "customer"), ("pi", "cinterest")),
)
ADD_CUSTOMER_NEW_ASSIGNEE = total(
    "add_customer_new_assignee",
    tuple((p for p in _ADD_PARAMS if p[0] != "m")),
    Top(),
    _ADD_ASSIGN,
    fresh=(("c", "customer"), ("m", "email")),
)
DELETE_CUSTOMER = total(
    "delete_customer",
    (("c", "customer"),),
    Atom("Customer", (V("c"),)),
    {
        r: del1(r, "c") if r == "Customer" else del2(r, "c")
        for r in (
            "Customer",
            "CustName",
            "CustAssignee",
            "CustEmail",
            "CustPhone",
            "CustLastContact",
            "CustInterest",
            "CustStatus",
            "CustFollowUp",
            "CustNotes",
        )
    },
)
_cu = lambda: Atom("Customer", (V("c"),))
UPDATE_CUST_NAME = total(
    "update_customer_name",
    (("c", "customer"), ("v", "text")),
    _cu(),
    {"CustName": set2("CustName", "c", "v")},
)
UPDATE_CUST_ASSIGNEE = total(
    "update_customer_assignee",
    (("c", "customer"), ("v", "email")),
    _cu(),
    {"CustAssignee": set2("CustAssignee", "c", "v")},
)
UPDATE_CUST_ASSIGNEE_NEW = total(
    "update_customer_assignee_new",
    (("c", "customer"),),
    _cu(),
    {"CustAssignee": set2("CustAssignee", "c", "v")},
    fresh=(("v", "email"),),
)
UPDATE_CUST_EMAIL = total(
    "update_customer_email",
    (("c", "customer"), ("v", "email")),
    _cu(),
    {"CustEmail": set2("CustEmail", "c", "v")},
)
UPDATE_CUST_PHONE = total(
    "update_customer_phone",
    (("c", "customer"), ("v", "text")),
    _cu(),
    {"CustPhone": set2("CustPhone", "c", "v")},
)
UPDATE_CUST_LASTCONTACT = total(
    "update_customer_last_contact_date",
    (("c", "customer"), ("v", "text")),
    _cu(),
    {"CustLastContact": set2("CustLastContact", "c", "v")},
)
UPDATE_CUST_FOLLOWUP = total(
    "update_customer_follow_up_by",
    (("c", "customer"), ("v", "text")),
    _cu(),
    {"CustFollowUp": set2("CustFollowUp", "c", "v")},
)
UPDATE_CUST_NOTES = total(
    "update_customer_notes",
    (("c", "customer"), ("v", "text")),
    _cu(),
    {"CustNotes": set2("CustNotes", "c", "v")},
)
UPDATE_CUST_STATUS = total(
    "update_customer_status",
    (("c", "customer"), ("v", "cstatus")),
    conj(_cu(), Atom("ValidStatus", (V("v"),))),
    {"CustStatus": set2("CustStatus", "c", "v")},
)
UPDATE_CUST_INTEREST = total(
    "update_customer_product_interest",
    (("c", "customer"), ("v", "cinterest")),
    conj(_cu(), Atom("ValidInterest", (V("v"),))),
    {"CustInterest": set2("CustInterest", "c", "v")},
)
READ_TOOLS = (
    read("search_tasks"),
    read("get_task_information_by_id", (("t", "task"),)),
    read("search_events"),
    read("get_event_information_by_id", (("e", "event"),)),
    read("search_customers"),
    read("find_email_address"),
)
TASK_WRITES = (
    CREATE_TASK,
    DELETE_TASK,
    UPDATE_TASK_NAME,
    UPDATE_TASK_ASSIGNEE,
    UPDATE_TASK_LIST,
    UPDATE_TASK_DUE,
    UPDATE_TASK_BOARD,
)
CAL_WRITES = (
    CREATE_EVENT,
    CREATE_EVENT_NEW_PARTICIPANT,
    DELETE_EVENT,
    UPDATE_EVENT_NAME,
    UPDATE_EVENT_PARTICIPANT,
    UPDATE_EVENT_PARTICIPANT_NEW,
    UPDATE_EVENT_START,
    UPDATE_EVENT_DURATION,
)
CRM_WRITES = (
    ADD_CUSTOMER,
    ADD_CUSTOMER_NEW_STATUS,
    ADD_CUSTOMER_NEW_INTEREST,
    ADD_CUSTOMER_NEW_ASSIGNEE,
    DELETE_CUSTOMER,
    UPDATE_CUST_NAME,
    UPDATE_CUST_ASSIGNEE,
    UPDATE_CUST_ASSIGNEE_NEW,
    UPDATE_CUST_EMAIL,
    UPDATE_CUST_PHONE,
    UPDATE_CUST_LASTCONTACT,
    UPDATE_CUST_FOLLOWUP,
    UPDATE_CUST_NOTES,
    UPDATE_CUST_STATUS,
    UPDATE_CUST_INTEREST,
)
ALL_WRITES = TASK_WRITES + CAL_WRITES + CRM_WRITES


def make_domain(
    tools: Sequence[ToolSpec] | None = None, name: str = "workbench"
) -> Domain:
    return Domain(
        name=name,
        schema=SCHEMA,
        tools=tuple(tools if tools is not None else ALL_WRITES + READ_TOOLS),
    )


DOMAIN = make_domain()


def _isna(x: Any) -> bool:
    return (
        x is None
        or (isinstance(x, float) and x != x)
        or (isinstance(x, str) and x == "nan")
    )


def instance_from_state(
    state, keep: Mapping[str, Sequence[str]] | None = None
) -> Instance:
    facts: Dict[str, List[Tuple]] = {r: [] for r in SCHEMA.relations}
    for table, cols in COLUMN_MAP.items():
        df = getattr(state, table)
        idc = ID_COL[table]
        allow = None if keep is None else set(keep.get(table, ()))
        for row in df.to_dict(orient="records"):
            rid = PREFIX[table] + str(row[idc])
            if allow is not None and rid not in allow and (str(row[idc]) not in allow):
                continue
            for rel, col in cols.items():
                if col is None:
                    facts[rel].append((rid,))
                elif not _isna(row.get(col)):
                    facts[rel].append((rid, row[col]))
    for e in state.directory_emails["email_address"].tolist():
        facts["Directory"].append((e,))
    for v in VALID_LISTS:
        facts["ValidList"].append((v,))
    for v in VALID_BOARDS:
        facts["ValidBoard"].append((v,))
    for v in VALID_STATUSES:
        facts["ValidStatus"].append((v,))
    for v in VALID_PRODUCT_INTERESTS:
        facts["ValidInterest"].append((v,))
    return Instance.build(SCHEMA, facts)


def _fk_in_directory(rel: str, keysort: str, name: str) -> Policy:
    psi = Forall(
        "x",
        keysort,
        Forall(
            "m",
            "email",
            implies(Atom(rel, (V("x"), V("m"))), Atom("Directory", (V("m"),))),
        ),
    )
    return Policy(name=name, psi=psi)


def _in_catalogue(rel: str, keysort: str, valsort: str, cat: str, name: str) -> Policy:
    psi = Forall(
        "x",
        keysort,
        Forall(
            "v", valsort, implies(Atom(rel, (V("x"), V("v"))), Atom(cat, (V("v"),)))
        ),
    )
    return Policy(name=name, psi=psi)


def wb1() -> Policy:
    return _fk_in_directory(
        "EventParticipant", "event", "WB1_event_participant_in_directory"
    )


def wb2() -> Policy:
    return _fk_in_directory("CustAssignee", "customer", "WB2_crm_assignee_in_directory")


def wb3() -> Policy:
    psi = Forall(
        "c1",
        "customer",
        Forall(
            "c2",
            "customer",
            Forall(
                "m",
                "email",
                implies(
                    conj(
                        Atom("CustEmail", (V("c1"), V("m"))),
                        Atom("CustEmail", (V("c2"), V("m"))),
                    ),
                    Eq(V("c1"), V("c2")),
                ),
            ),
        ),
    )
    return Policy(name="WB3_customer_email_unique", psi=psi)


def wb4() -> Policy:
    return _fk_in_directory("TaskAssignee", "task", "WB4_task_assignee_in_directory")


def wb5() -> Policy:
    return _in_catalogue(
        "CustStatus", "customer", "cstatus", "ValidStatus", "WB5_status_in_catalogue"
    )


def wb6() -> Policy:
    return _in_catalogue(
        "CustInterest",
        "customer",
        "cinterest",
        "ValidInterest",
        "WB6_product_interest_in_catalogue",
    )


def wb7() -> Policy:
    return _in_catalogue(
        "TaskList", "task", "clist", "ValidList", "WB7_list_in_catalogue"
    )


def wb8() -> Policy:
    return _in_catalogue(
        "TaskBoard", "task", "cboard", "ValidBoard", "WB8_board_in_catalogue"
    )


PSI_FAMILY = (wb1, wb2, wb3, wb4, wb5, wb6, wb7, wb8)
PSI_PROVENANCE = {
    "WB1_event_participant_in_directory": "P1+P3",
    "WB2_crm_assignee_in_directory": "P1+P3",
    "WB3_customer_email_unique": "P3",
    "WB4_task_assignee_in_directory": "P1",
    "WB5_status_in_catalogue": "P1+P3",
    "WB6_product_interest_in_catalogue": "P1+P3",
    "WB7_list_in_catalogue": "P1+P3",
    "WB8_board_in_catalogue": "P1+P3",
}
PM_READS = (READ_TOOLS[0], READ_TOOLS[1], READ_TOOLS[5])
CAL_READS = (READ_TOOLS[2], READ_TOOLS[3], READ_TOOLS[5])
CRM_READS = (READ_TOOLS[4], READ_TOOLS[5])
PM_DOMAIN = make_domain(TASK_WRITES + PM_READS, name="workbench-pm")
CAL_DOMAIN = make_domain(CAL_WRITES + CAL_READS, name="workbench-cal")
CRM_DOMAIN = make_domain(CRM_WRITES + CRM_READS, name="workbench-crm")
PSI_HOME = {
    "WB1_event_participant_in_directory": "workbench-cal",
    "WB2_crm_assignee_in_directory": "workbench-crm",
    "WB3_customer_email_unique": "workbench-crm",
    "WB4_task_assignee_in_directory": "workbench-pm",
    "WB5_status_in_catalogue": "workbench-crm",
    "WB6_product_interest_in_catalogue": "workbench-crm",
    "WB7_list_in_catalogue": "workbench-pm",
    "WB8_board_in_catalogue": "workbench-pm",
}
