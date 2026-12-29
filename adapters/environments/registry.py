"""Construct the retained Telecom, Airline, and Banking configurations."""

from __future__ import annotations
from pathlib import Path
from typing import Callable, Dict, Optional, Tuple
import vendorpaths as _VP


def _configs() -> Dict[str, Tuple[str, Callable[[], object]]]:
    import airline
    import airline_payments
    import banking
    import telecom

    AIRLINE_IDS = tuple(airline.reservations_with_flown_segment(limit=2)) + (
        "4WQ150",
        "VAAOXJ",
    )
    AIRLINE_MENU = (
        airline.CANCEL_RESERVATION,
        airline.LIST_ALL_AIRPORTS,
        airline.GET_RESERVATION_DETAILS,
        airline.GET_USER_DETAILS,
    )

    def airline_menu_problem():
        from relshield.spec.domain import Problem

        return Problem(
            domain=airline.make_domain(tools=AIRLINE_MENU, name="airline-menu"),
            policy=airline.no_cancel_after_flown(),
            init=(airline.load_instance(reservations=AIRLINE_IDS),),
        )

    return {
        "telecom-full/no_service_past_contract_end": (
            "telecom",
            lambda: _tele_full(telecom, telecom.no_service_past_contract_end()),
        ),
        "telecom-full/no_service_with_overdue_bill": (
            "telecom",
            lambda: _tele_full(telecom, telecom.no_service_with_overdue_bill()),
        ),
        "telecom-full/suspension_discipline": (
            "telecom",
            lambda: _tele_full(telecom, telecom.suspension_discipline()),
        ),
        "telecom-full/at_most_one_awaiting_payment": (
            "telecom",
            lambda: _tele_full(telecom, telecom.at_most_one_awaiting_payment()),
        ),
        "telecom-env/no_service_with_overdue_bill": (
            "telecom",
            lambda: _tele_env(telecom, telecom.no_service_with_overdue_bill()),
        ),
        "airline_pay/payment_source_limits": (
            "airline_payments",
            lambda: airline_payments.problem(),
        ),
        "banking/dispute_discipline": ("banking", lambda: banking.problem()),
        "banking/turn_taking": ("banking", lambda: banking.turn_taking_problem()),
        "banking/frozen": ("banking", lambda: banking.frozen_problem()),
        "L73/airline-menu/at_most_five_passengers": (
            "airline",
            lambda: _airline_menu(
                airline, AIRLINE_MENU, AIRLINE_IDS, airline.at_most_five_passengers()
            ),
        ),
        "L141/airline-menu/no_cancel_after_flown": (
            "airline",
            lambda: _airline_menu(
                airline, AIRLINE_MENU, AIRLINE_IDS, airline.no_cancel_after_flown()
            ),
        ),
        "L141G/airline-menu/cancellation_grounds": (
            "airline",
            lambda: _airline_menu(
                airline, AIRLINE_MENU, AIRLINE_IDS, airline.cancellation_grounds()
            ),
        ),
        "L78/airline-pay-menu/payment_source_limits": (
            "airline_payments",
            lambda: _airpay_menu(airline_payments, AIRLINE_IDS),
        ),
        "dcb084/C1_frozen": ("dcb084", lambda: _dcb("C1_frozen", "tools_c1")),
        "dcb084/C2_tick_controllable": (
            "dcb084",
            lambda: _dcb("C2_tick_controllable", "tools_c2"),
        ),
        "dcb084/C3_bounded_uncontrollable": (
            "dcb084",
            lambda: _dcb("C3_bounded_uncontrollable", "tools_c3"),
        ),
        "telecom-full/suspension_has_cause": (
            "telecom",
            lambda: _tele_full(telecom, telecom.suspension_has_cause()),
        ),
        "telecom-env/suspension_discipline": (
            "telecom",
            lambda: _tele_env(telecom, telecom.suspension_discipline()),
        ),
    }


def _airline_menu(airline, tools, reservations, policy, name="airline-menu"):
    from relshield.spec.domain import Problem

    return Problem(
        domain=airline.make_domain(tools=tools, name=name),
        policy=policy,
        init=(airline.load_instance(reservations=reservations),),
    )


def _airpay_menu(airline_payments, reservations):
    from relshield.spec.domain import Problem

    return Problem(
        domain=airline_payments.make_domain(
            airline_payments.MENU, name="airline-pay-menu"
        ),
        policy=airline_payments.payment_source_limits(),
        init=(airline_payments.load_instance(reservations=reservations),),
    )


def _dcb(name, tools_fn):
    import dynamic_banking as P

    return P.problem_of(name, getattr(P, tools_fn)(), True)


def _tele_full(telecom, policy):
    from relshield.spec.domain import Problem

    return Problem(domain=telecom.DOMAIN, policy=policy, init=(telecom.derived_init(),))


def _tele_env(telecom, policy):
    from relshield.spec.domain import Problem

    return Problem(
        domain=telecom.domain_with_environment(),
        policy=policy,
        init=(telecom.derived_init(),),
    )


_CONFIG_CACHE: Optional[Dict[str, Tuple[str, Callable[[], object]]]] = None


def configs() -> Dict[str, Tuple[str, Callable[[], object]]]:
    global _CONFIG_CACHE
    if _CONFIG_CACHE is None:
        _CONFIG_CACHE = _configs()
    return _CONFIG_CACHE


def build(config_id: str):
    return configs()[config_id][1]()
