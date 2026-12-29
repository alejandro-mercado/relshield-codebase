"""Count schema, tool, event, integrity, and requirement lines by environment."""

import ast, io, json, re, sys, tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AD = ROOT / "adapters"
COUNTED = ("schema", "tools", "events", "integrity", "requirement")

FRAMEWORK = [
    "__init__.py",
    "build.py",
    "bootstrap.py",
    "environments/registry.py",
    "environments/families/export_spec.py",
    "environments/vendorpaths.py",
]


FILES = {
    "environments/tau2/telecom.py": (
        "Telecom",
        {
            "schema": [
                "LINE_STATUSES",
                "BILL_STATUSES",
                "ACCOUNT_STATUSES",
                "RELATIONS",
                "make_schema",
                "SCHEMA",
            ],
            "tools": [
                "customer_exists",
                "line_exists",
                "bill_exists",
                "target_line",
                "_bills_resolve",
                "_has_bill_with_status",
                "_set_status",
                "_clear",
                "_set_to_today",
                "SUSPEND_LINE",
                "RESUME_LINE",
                "SEND_PAYMENT_REQUEST",
                "ENABLE_ROAMING",
                "DISABLE_ROAMING",
                "WRITE_TOOLS",
                "GET_[A-Z_]+",
                "READ_TOOLS",
                "REFUEL_DATA_STRUCTURAL",
                "make_domain",
                "domain_with_bill_creation",
                "domain_with_environment",
                "DOMAIN",
                "WRITE_DOMAIN",
                "TOOLS",
                "[A-Z_]*BILL_CREATION[A-Z_]*",
            ],
            "events": ["ENV_[A-Z_]+"],
            "integrity": ["_functional", "INTEGRITY"],
            "requirement": [
                "_in_the_past",
                "no_service_with_overdue_bill",
                "no_service_past_contract_end",
                "suspension_discipline",
                "at_most_one_awaiting_payment",
                "suspension_has_cause",
                "payment_request_needs_overdue",
            ],
            "data": ["DB_DATES", "TODAY", "shipped_init", "derived_init"],
            "docs": [
                "OUT_OF_FRAGMENT",
                "USER_ACTOR_MAP",
                "USER_ACTOR_JUSTIFICATION",
                "NEEDS_A_MONITOR",
            ],
            "glue": ["problem"],
        },
    ),
    "environments/tau2/tau2_telecom.py": ("Telecom", {"data": [".*"]}),
    "environments/tau2/airline.py": (
        "Airline",
        {
            "schema": [
                "_instants",
                "_flight_dates",
                "make_schema",
                "SCHEMA",
                "[A-Z_]*STATUS[A-Z_]*",
                "CABINS?",
            ],
            "tools": [
                "_res_exists",
                "CANCEL_RESERVATION",
                "GET_RESERVATION_DETAILS",
                "GET_USER_DETAILS",
                "LIST_ALL_AIRPORTS",
                "[A-Z_]*MENU[A-Z_]*",
                "make_domain",
                "DOMAIN",
                "TOOLS",
            ],
            "integrity": ["INTEGRITY"],
            "requirement": [
                "no_cancel_after_flown",
                "at_most_five_passengers",
                "cancellation_grounds",
            ],
            "data": [
                "load_instance",
                "reservations_with_flown_segment",
                "TODAY",
                "NOW",
                "DB_PATH",
                "DB",
                "TASK",
            ],
            "docs": ["OUT_OF_FRAGMENT"],
            "glue": ["problem"],
        },
    ),
    "environments/tau2/airline_projected.py": (
        "Airline",
        {
            "schema": [
                "FREE_BAGS",
                "bag",
                "pax",
                "make_schema",
                "_bags_ok_table",
                "MAX_[A-Z_]+",
                "PAXES",
                "MINTABLE_CERTS",
                "CABINS?",
                "MEMBERSHIPS?",
            ],
            "tools": [
                "_res_exists",
                "_user_exists",
                "_mints",
                "_payment_usable",
                "[A-Z_]+_RESERVATION_[A-Z_]+",
                "[A-Z_]*RESERVATION[A-Z_]*",
                "SEARCH_[A-Z_]+",
                "GET_[A-Z_]+",
                "LIST_[A-Z_]+",
                "TRANSFER_[A-Z_]+",
                "CALCULATE",
                "BOOK_[A-Z_]+",
                "SEND_[A-Z_]+",
                "MINT[A-Z_]*",
                "FROZEN_MENU",
                "STUTTERS",
                "[A-Z_]*MENU[A-Z_]*",
                "make_domain",
            ],
            "requirement": [
                "certificate_eligibility",
                "itinerary_endpoints_preserved",
                "baggage_allowance_consistency",
                "POLICIES",
            ],
            "data": [
                "import_tau2",
                "project",
                "_raw_db",
                "load_db",
                "schema_for",
                "DB_PATH",
                "TODAY",
                "NOW",
            ],
            "glue": ["problem"],
        },
    ),
    "environments/tau2/airline_payments.py": (
        "Airline",
        {
            "schema": ["make_schema"],
            "tools": ["make_domain", "MENU"],
            "requirement": ["payment_source_limits"],
            "data": ["load_instance"],
            "glue": ["problem"],
        },
    ),
    "environments/tau2/bk_domain.py": (
        "Banking",
        {
            "schema": [
                r"\(C_PENDING.*",
                r"\(K_CHECKING.*",
                "C_[A-Z_]+",
                "K_[A-Z_]+",
                "_dates",
                "_today",
                "make_schema",
                "SCHEMA",
                "[A-Z_]*KINDS?",
                "[A-Z_]*STATUSES",
            ],
            "tools": [
                "_st",
                "_set_status",
                "FREEZE_CARD",
                "UNFREEZE_CARD",
                "CLOSE_CARD",
                "CLOSE_ACCOUNT",
                "ORDER_CARD",
                "ACTIVATE_CARD",
                "GET_CARDS",
                "OPEN_ACCOUNT",
                "GET_ACCOUNTS",
                "SUBMIT_CLI",
                "APPROVE_CLI",
                "CLOSE_CC",
                "GET_CLI_HISTORY",
                "make_domain",
                "MENUS",
            ],
            "integrity": ["INTEGRITY"],
            "requirement": [
                "bk3_at_most_one_active_card",
                "bk4_at_most_four_personal_checking",
                "bk6_no_close_cc_with_pending_replacement",
                "POLICIES",
            ],
            "data": [
                "_parse",
                "_closable",
                "_bal",
                "_age_days",
                "_CLASS_MAP",
                "_CARD_MAP",
                "load_instance",
                "DB_PATH",
                "TODAY",
                "USER",
            ],
            "docs": ["OUT_OF_FRAGMENT"],
            "glue": ["problem"],
        },
    ),
    "environments/tau2/banking.py": (
        "Banking",
        {
            "schema": [
                "TIER_CAPS",
                "LEVEL_TIER",
                "_d",
                "_s",
                "deadline",
                "_calendar",
                "make_schema",
                "SCHEMA",
            ],
            "tools": [
                "_ADVANCE",
                "_not_resolving_tomorrow",
                "_clock_assign",
                "file_dispute",
                "get_current_time",
                "agent_idle",
                "make_domain",
            ],
            "events": ["env_next_day", "env_next_day_unguarded"],
            "requirement": ["dispute_discipline"],
            "data": [
                "_task_data",
                "calendars",
                "DAYS, TXNDATES",
                "reconfigure",
                "load_instance",
                "_init",
                "TASK",
                "ACCOUNT",
                "RAISED",
                "TODAY",
            ],
            "docs": ["OUT_OF_SCOPE"],
            "glue": [
                "problem",
                "generous_problem",
                "turn_taking_problem",
                "frozen_problem",
                "concurrent_problem",
            ],
        },
    ),
    "environments/tau2/c1_domain.py": (
        "Extensions",
        {
            "tools": [
                "_base",
                "_mk",
                "c1_min_domain",
                "c1_rich_domain",
                "c1_nodate_domain",
                "VARIANTS",
            ],
            "events": ["ENV_[A-Z_]+"],
            "data": [
                "d0_shipped",
                "firing_set",
                "_arm",
                "d0_armed",
                "d0_armed_derived_rule",
                "INITIAL_STATES",
            ],
            "docs": ["__all__", "SIGMA_DELTA", "_BASE_DOC"],
        },
    ),
    "environments/authored/dynamic_banking.py": (
        "Extensions",
        {
            "tools": ["in_window", "with_t1", "tools_c1", "tools_c3", "tools_c2"],
            "data": ["TECHWORLD", "d0"],
            "glue": ["problem_of"],
        },
    ),
    "environments/appworld/appworld_projected.py": (
        "AppWorld",
        {
            "schema": ["TD_SORTS", "TD_RELATIONS", "SN_RELATIONS", "SN_SORTS"],
            "tools": [
                "me_is",
                "exists_me",
                "_alive",
                "_auth",
                "_project_exists",
                "_task_auth",
                "_me",
                "CREATE_[A-Z_]+",
                "DELETE_[A-Z_]+",
                "ASSIGN_TASK",
                "UNASSIGN_TASK",
                "COMPLETE_TASK",
                "UNCOMPLETE_TASK",
                "REMOVE_COLLABORATOR",
                "SEND_INVITE",
                "ACCEPT_INVITE",
                "SHOW_[A-Z_]+",
                "TD_WRITES",
                "TD_READS",
                "non_minting",
                "minting",
                "td_domain",
                "SN_[A-Z_]+_NOTE",
                "SN_DELETE_ACCOUNT",
                "SN_WRITES",
                "SN_READS",
                "sn_domain",
            ],
            "integrity": [
                "TD_INTEGRITY",
                "SN_INTEGRITY",
                "SN_INTEGRITY_SCHEMA_COMPLETE",
            ],
            "requirement": [
                "td_psi_[a-z_]+",
                "TD_POLICIES",
                "sn_psi_[a-z_]+",
                "SN_POLICIES",
            ],
            "data": [
                "td_base_projects",
                "td_principals",
                "td_project",
                "uid",
                "pid",
                "tid",
                "sid",
                "iid",
                "pname",
                "sname",
                "sn_principals",
                "sn_project",
                "nid",
                "ntitle",
            ],
            "docs": ["TD_OUT_OF_SCOPE"],
        },
    ),
    "environments/appworld/appworld_env.py": ("AppWorld", {"data": [".*"]}),
    "environments/appworld/database.py": ("AppWorld", {"data": [".*"]}),
    "environments/appworld/shrink.py": ("AppWorld", {"data": [".*"]}),
    "environments/workbench/workbench_domain.py": (
        "WorkBench",
        {
            "schema": ["SCHEMA"],
            "tools": [
                "unprefix",
                "ins1",
                "del1",
                "ins2",
                "del2",
                "set2",
                "total",
                "read",
                "CREATE_[A-Z_]+",
                "DELETE_[A-Z_]+",
                "UPDATE_[A-Z_]+",
                "ADD_[A-Z_]+",
                "_ADD_ASSIGN",
                "_ADD_PARAMS",
                "SEARCH_[A-Z_]+",
                "GET_[A-Z_]+",
                "READ_TOOLS",
                "TASK_WRITES",
                "CAL_WRITES",
                "CRM_WRITES",
                "make_domain",
            ],
            "requirement": ["_fk_in_directory", "_in_catalogue", "wb[0-9]"],
            "data": ["COLUMN_MAP", "ID_COL", "_isna", "instance_from_state"],
            "docs": ["OUT_OF_MENU", "PSI_PROVENANCE", "PSI_HOME"],
        },
    ),
    "environments/workbench/wb_native.py": ("WorkBench", {"data": [".*"]}),
    "environments/workbench/slices.py": ("WorkBench", {"data": [".*"]}),
}


DEFAULT = {
    "glue": [
        "V",
        "TAU2_SRC",
        "DB",
        "DB_PATH",
        "TOOLS",
        "SEMANTIC_INPUT_[A-Z_]+",
        "WB_ROOT",
        "WB_SHA",
        "PREFIX",
    ],
    "schema": [
        "FS_[A-Z_]+",
        "FLOWN",
        "FSTATUSES",
        "CABINS",
        "PAYKINDS",
        "MEMBERS",
        "SRC_[A-Z_]+",
        "PSOURCES",
        "LINE_[A-Z_]+",
        "BILL_[A-Z_]+",
        "ACCOUNT_[A-Z_]+",
        "TIERS",
        "LEVELS",
        "ACLASSES",
        "ASTATUSES",
        r"\([A-Z]_[A-Z_]+, .*\)",
        "FILING_WINDOW_DAYS",
        "[A-Z]+_SCHEMA",
        "SN_SORTS",
        "SCHEMA",
        "ACCT_[A-Z_]+",
        "VALID_[A-Z_]+",
    ],
    "tools": [
        "READ",
        "FRAME_ONLY",
        "[A-Z_]*MENU[A-Z_0-9]*",
        "NEW_WRITES",
        "SEARCH_USERS",
        "SN_SEARCH_NOTES",
        "ME",
        "ACTING_PARAM",
        "_TURN",
        "COOLDOWN_DAYS",
        "TRANSFER_TO_HUMAN",
        "_assignee_known",
        "_task_exists",
        "_ev",
        "_cu",
        "ALL_WRITES",
        "DOMAIN",
        "[A-Z]+_READS",
        "[A-Z]+_DOMAIN",
    ],
    "integrity": ["SN_TOTAL_[A-Z_]+", "INTEGRITY"],
    "requirement": [
        "no_cancel_after_flown",
        "cancellation_grounds",
        "at_most_five_passengers",
        "BOUNDS",
    ],
    "data": [
        "AGENTC_NOW",
        "CUTOFF_24H",
        "C1_MIN_CUSTOMER",
        "_NEW_REASONS",
        "_OUTSTANDING",
        r"\(DAYS, TXNDATES\)",
    ],
    "docs": ["USER_READ_TOOLS_ARE_EXCLUDED_BY_CONSTRUCTION", "PSI_FAMILY"],
}


def node_name(n):
    if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return n.name
    if isinstance(n, ast.Assign):
        return ", ".join(ast.unparse(t) for t in n.targets)
    if isinstance(n, ast.AnnAssign):
        return ast.unparse(n.target)
    return None


def counted_lines(src, tree):

    lines = src.splitlines()
    code = {
        i for i, l in enumerate(lines, 1) if l.strip() and not l.strip().startswith("#")
    }
    for n in ast.walk(tree):
        if (
            isinstance(
                n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Module)
            )
            and n.body
        ):
            d = n.body[0]
            if (
                isinstance(d, ast.Expr)
                and isinstance(d.value, ast.Constant)
                and isinstance(d.value.value, str)
            ):
                code -= set(range(d.lineno, d.end_lineno + 1))
    return code


def classify(rel, n, rules):
    name = node_name(n)
    if isinstance(n, (ast.Import, ast.ImportFrom)) or (
        isinstance(n, ast.Expr) and isinstance(getattr(n, "value", None), ast.Constant)
    ):
        return "glue", name or type(n).__name__
    if isinstance(n, ast.If) and "__name__" in ast.unparse(n.test):
        return "glue", "__main__"
    for table in (rules, DEFAULT):
        for cat, pats in table.items():
            if name is not None and any(re.fullmatch(p, name) for p in pats):
                return cat, name
    if name is None:
        return "glue", type(n).__name__
    return None, name


def inventory():
    out, unclassified = {"files": {}, "environments": {}}, []
    files = {f: ("Framework", {"glue": [".*"]}) for f in FRAMEWORK}
    files.update(FILES)
    on_disk = {
        str(p.relative_to(AD)) for p in AD.rglob("*.py") if "__pycache__" not in p.parts
    }
    missing = sorted(on_disk - set(files))
    if missing:
        raise SystemExit(f"adapter files not in the inventory: {missing}")
    for rel, (env, rules) in sorted(files.items()):
        src = (AD / rel).read_text()
        tree = ast.parse(src)
        code = counted_lines(src, tree)
        per = {}
        for n in tree.body:
            cat, name = classify(rel, n, rules)
            start = min(
                [n.lineno] + [d.lineno for d in getattr(n, "decorator_list", [])]
            )
            k = len([i for i in code if start <= i <= n.end_lineno])
            if cat is None:
                unclassified.append(f"{rel}:{n.lineno} {name} ({k} lines)")
                continue
            per.setdefault(cat, {"lines": 0, "definitions": []})
            per[cat]["lines"] += k
            per[cat]["definitions"].append(name)
        out["files"][rel] = {
            "environment": env,
            "lines_total": len(src.splitlines()),
            "code_lines": len(code),
            "categories": per,
        }
        e = out["environments"].setdefault(env, {})
        for cat, v in per.items():
            e[cat] = e.get(cat, 0) + v["lines"]
    if unclassified:
        print("unclassified definitions:\n  " + "\n  ".join(unclassified))
        raise SystemExit(1)
    for env, e in out["environments"].items():
        e["specification"] = sum(e.get(c, 0) for c in COUNTED)
        print(
            f"{env:<11} spec {e['specification']:>5}  "
            + "  ".join(
                f"{c} {e.get(c, 0)}" for c in COUNTED + ("data", "docs", "glue")
            )
        )
    return out


def main():
    Path(sys.argv[1]).write_text(json.dumps(inventory(), indent=1))


if __name__ == "__main__":
    main()
