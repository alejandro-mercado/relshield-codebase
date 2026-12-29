"""Load the WorkBench data and native toolkit functions."""

from __future__ import annotations
import os
import sys
from pathlib import Path
import vendorpaths as _VP

WB_ROOT = _VP.require(_VP.WORKBENCH, "the WorkBench checkout")
os.chdir(WB_ROOT)
sys.path.insert(0, str(WB_ROOT))
from src.tools import calendar as wb_cal
from src.tools import company_directory as wb_dir
from src.tools import customer_relationship_manager as wb_crm
from src.tools import project_management as wb_pm
from src.tools.state import ToolState

NEW_EMAIL = "newcomer@external.test"
NEW_STATUS = "Bananas"
NEW_INTEREST = "Zebras"
_state_holder = {}


def _st():
    return _state_holder["s"]


def _patch(state):
    import src.tools.state as wbstate

    _state_holder["s"] = state
    wbstate.get_state = _st
    wb_cal.get_state = _st
    wb_crm.get_state = _st
    wb_pm.get_state = _st
    wb_dir.get_state = _st


def fresh_state() -> ToolState:
    return ToolState.from_csv_files()


def _ok_id(r):
    return isinstance(r, str) and len(r) == 8 and r.isdigit()


def _ok_msg(word):
    return lambda r: isinstance(r, str) and r.endswith(f"{word} successfully.")


INVOKE = {
    "create_task": (
        lambda a, fx=None: wb_pm.create_task(a[0], a[1], a[2], a[3], a[4]),
        _ok_id,
    ),
    "delete_task": (lambda a, fx=None: wb_pm.delete_task(a[0]), _ok_msg("deleted")),
    "update_task_name": (
        lambda a, fx=None: wb_pm.update_task(a[0], "task_name", a[1]),
        _ok_msg("updated"),
    ),
    "update_task_assignee": (
        lambda a, fx=None: wb_pm.update_task(a[0], "assigned_to_email", a[1]),
        _ok_msg("updated"),
    ),
    "update_task_list": (
        lambda a, fx=None: wb_pm.update_task(a[0], "list_name", a[1]),
        _ok_msg("updated"),
    ),
    "update_task_due": (
        lambda a, fx=None: wb_pm.update_task(a[0], "due_date", a[1]),
        _ok_msg("updated"),
    ),
    "update_task_board": (
        lambda a, fx=None: wb_pm.update_task(a[0], "board", a[1]),
        _ok_msg("updated"),
    ),
    "create_event": (
        lambda a, fx=None: wb_cal.create_event(a[0], a[1], a[2], a[3]),
        _ok_id,
    ),
    "create_event_new_participant": (
        lambda a, fx: wb_cal.create_event(a[0], fx["email"], a[1], a[2]),
        _ok_id,
    ),
    "delete_event": (lambda a, fx=None: wb_cal.delete_event(a[0]), _ok_msg("deleted")),
    "update_event_name": (
        lambda a, fx=None: wb_cal.update_event(a[0], "event_name", a[1]),
        _ok_msg("updated"),
    ),
    "update_event_participant": (
        lambda a, fx=None: wb_cal.update_event(a[0], "participant_email", a[1]),
        _ok_msg("updated"),
    ),
    "update_event_participant_new": (
        lambda a, fx: wb_cal.update_event(a[0], "participant_email", fx["email"]),
        _ok_msg("updated"),
    ),
    "update_event_start": (
        lambda a, fx=None: wb_cal.update_event(a[0], "event_start", a[1]),
        _ok_msg("updated"),
    ),
    "update_event_duration": (
        lambda a, fx=None: wb_cal.update_event(a[0], "duration", a[1]),
        _ok_msg("updated"),
    ),
    "add_customer": (
        lambda a, fx=None: wb_crm.add_customer(
            a[0], a[1], a[2], a[3], None, None, a[4], a[5], None
        ),
        _ok_id,
    ),
    "add_customer_new_status": (
        lambda a, fx: wb_crm.add_customer(
            a[0], a[1], fx["cstatus"], a[2], None, None, a[3], a[4], None
        ),
        _ok_id,
    ),
    "add_customer_new_interest": (
        lambda a, fx: wb_crm.add_customer(
            a[0], a[1], a[2], a[3], None, None, fx["cinterest"], a[4], None
        ),
        _ok_id,
    ),
    "add_customer_new_assignee": (
        lambda a, fx: wb_crm.add_customer(
            a[0], fx["email"], a[1], a[2], None, None, a[3], a[4], None
        ),
        _ok_id,
    ),
    "delete_customer": (
        lambda a, fx=None: wb_crm.delete_customer(a[0]),
        _ok_msg("deleted"),
    ),
    "update_customer_name": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "customer_name", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_assignee": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "assigned_to_email", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_assignee_new": (
        lambda a, fx: wb_crm.update_customer(a[0], "assigned_to_email", fx["email"]),
        _ok_msg("updated"),
    ),
    "update_customer_email": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "customer_email", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_phone": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "customer_phone", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_last_contact_date": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "last_contact_date", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_follow_up_by": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "follow_up_by", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_notes": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "notes", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_status": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "status", a[1]),
        _ok_msg("updated"),
    ),
    "update_customer_product_interest": (
        lambda a, fx=None: wb_crm.update_customer(a[0], "product_interest", a[1]),
        _ok_msg("updated"),
    ),
    "search_tasks": (lambda a, fx=None: wb_pm.search_tasks(), lambda r: True),
    "get_task_information_by_id": (
        lambda a, fx=None: wb_pm.get_task_information_by_id(a[0], "task_name"),
        lambda r: True,
    ),
    "search_events": (lambda a, fx=None: wb_cal.search_events(), lambda r: True),
    "get_event_information_by_id": (
        lambda a, fx=None: wb_cal.get_event_information_by_id(a[0], "event_name"),
        lambda r: True,
    ),
    "search_customers": (
        lambda a, fx=None: wb_crm.search_customers(customer_name="a"),
        lambda r: True,
    ),
    "find_email_address": (
        lambda a, fx=None: wb_dir.find_email_address("a"),
        lambda r: True,
    ),
}
