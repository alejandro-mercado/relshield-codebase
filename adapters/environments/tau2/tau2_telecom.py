"""Load and project Telecom benchmark records into relational instances."""

from __future__ import annotations
import datetime as _dt
import sys
import tomllib
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple
from ..logic.instance import Instance, Schema
import telecom as _tel
import vendorpaths as _VP

DEFAULT_DB_PATH = _VP.TAU2_BENCH / "data" / "tau2" / "domains" / "telecom" / "db.toml"
LINE_STATUS = {
    "Active": _tel.LINE_ACTIVE,
    "Suspended": _tel.LINE_SUSPENDED,
    "Pending Activation": _tel.LINE_PENDING,
    "Closed": _tel.LINE_CLOSED,
}
BILL_STATUS = {
    "Draft": _tel.BILL_DRAFT,
    "Issued": _tel.BILL_ISSUED,
    "Awaiting Payment": _tel.BILL_AWAITING,
    "Paid": _tel.BILL_PAID,
    "Overdue": _tel.BILL_OVERDUE,
    "Disputed": _tel.BILL_DISPUTED,
}
ACCOUNT_STATUS = {
    "Active": _tel.ACCT_ACTIVE,
    "Suspended": _tel.ACCT_SUSPENDED,
    "Pending Verification": _tel.ACCT_PENDING,
    "Closed": _tel.ACCT_CLOSED,
}
LINE_DATE_COLUMNS = {
    "contract_end_date": "ContractEnd",
    "suspension_start_date": "SuspensionStart",
    "last_plan_change_date": "LastPlanChange",
    "last_sim_replacement_date": "LastSimReplacement",
}
BILL_DATE_COLUMNS = {"issue_date": "BillIssued", "due_date": "BillDue"}


def _date(v: Any) -> Optional[str]:
    if v is None:
        return None
    if isinstance(v, _dt.datetime):
        return v.date().isoformat()
    if isinstance(v, _dt.date):
        return v.isoformat()
    s = str(v)
    return s[:10] if len(s) >= 10 else s


def _enum(v: Any) -> str:
    return getattr(v, "value", v)


def as_mapping(db: Any) -> Dict[str, List[Dict[str, Any]]]:
    if hasattr(db, "model_dump"):
        raw = db.model_dump(mode="json")
    else:
        raw = dict(db)
    return {
        t: list(raw.get(t, []) or [])
        for t in ("plans", "customers", "lines", "bills", "devices")
    }


def collect_dates(dbm: Mapping[str, Sequence[Mapping[str, Any]]]) -> Tuple[str, ...]:
    out: Set[str] = {_tel.TODAY}
    for ln in dbm.get("lines", ()):
        for col in LINE_DATE_COLUMNS:
            d = _date(ln.get(col))
            if d:
                out.add(d)
    for b in dbm.get("bills", ()):
        for col in BILL_DATE_COLUMNS:
            d = _date(b.get(col))
            if d:
                out.add(d)
    return tuple(sorted(out))


def schema_for(db: Any) -> Schema:
    return _tel.make_schema(collect_dates(as_mapping(db)))


def instance_from_mapping(
    dbm: Mapping[str, Sequence[Mapping[str, Any]]], schema: Optional[Schema] = None
) -> Instance:
    schema = schema or _tel.make_schema(collect_dates(dbm))
    dates = tuple(schema.sorts["date"].values)
    facts: Dict[str, List[Tuple[Any, ...]]] = {r: [] for r in schema.relations}
    for p in dbm.get("plans", ()):
        facts["Plan"].append((p["plan_id"],))
    for d in dbm.get("devices", ()):
        facts["Device"].append((d["device_id"],))
    for ln in dbm.get("lines", ()):
        lid = ln["line_id"]
        facts["LineStatus"].append((lid, LINE_STATUS[_enum(ln["status"])]))
        facts["LinePlan"].append((lid, ln["plan_id"]))
        facts["LinePhone"].append((lid, ln["phone_number"]))
        if ln.get("device_id"):
            facts["LineDevice"].append((lid, ln["device_id"]))
        if ln.get("roaming_enabled"):
            facts["RoamingEnabled"].append((lid,))
        for col, rel in LINE_DATE_COLUMNS.items():
            v = _date(ln.get(col))
            if v:
                facts[rel].append((lid, v))
    for b in dbm.get("bills", ()):
        bid = b["bill_id"]
        facts["BillStatus"].append((bid, BILL_STATUS[_enum(b["status"])]))
        for col, rel in BILL_DATE_COLUMNS.items():
            v = _date(b.get(col))
            if v:
                facts[rel].append((bid, v))
    for c in dbm.get("customers", ()):
        cid = c["customer_id"]
        facts["AccountStatus"].append((cid, ACCOUNT_STATUS[_enum(c["account_status"])]))
        facts["CustomerPhone"].append((cid, c["phone_number"]))
        for lid in c.get("line_ids", ()) or ():
            facts["OwnsLine"].append((cid, lid))
        for bid in c.get("bill_ids", ()) or ():
            facts["OwnsBill"].append((cid, bid))
    facts["Today"].append((_tel.TODAY,))
    facts["DateBefore"] = [(a, b) for a in dates for b in dates if a < b]
    return Instance.build(schema, facts)


def instance_from_db(db: Any, schema: Optional[Schema] = None) -> Instance:
    return instance_from_mapping(as_mapping(db), schema)


def instance_from_toml(
    path: Path | str = DEFAULT_DB_PATH, schema: Optional[Schema] = None
) -> Instance:
    with open(path, "rb") as fh:
        raw = tomllib.load(fh)
    return instance_from_mapping(as_mapping(raw), schema)


def load_instance(
    path: Path | str = DEFAULT_DB_PATH, schema: Optional[Schema] = None
) -> Instance:
    return instance_from_toml(path, schema or _tel.SCHEMA)


def restrict_to_customers(inst: Instance, customers: Iterable[Any]) -> Instance:
    keep_c = set(customers)
    keep_l = {l for c, l in inst.facts["OwnsLine"] if c in keep_c}
    keep_b = {b for c, b in inst.facts["OwnsBill"] if c in keep_c}
    keep_p = {p for l, p in inst.facts["LinePlan"] if l in keep_l}
    keep_d = {d for l, d in inst.facts["LineDevice"] if l in keep_l}
    keep = {
        "customer": keep_c,
        "line": keep_l,
        "bill": keep_b,
        "plan": keep_p,
        "device": keep_d,
    }
    out: Dict[str, List[Tuple[Any, ...]]] = {}
    for rel, sig in inst.schema.relations.items():
        rows = []
        for t in inst.facts[rel]:
            if all((v in keep[s] for v, s in zip(t, sig) if s in keep)):
                rows.append(t)
        out[rel] = rows
    return Instance.build(inst.schema, out)
