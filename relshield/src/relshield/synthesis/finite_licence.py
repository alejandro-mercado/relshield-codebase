"""Check the hypotheses needed to lift a finite game solution to a relational shield."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, Mapping, Optional, Sequence
from ..logic.instance import GENERIC, Value
from ..spec.domain import Problem
from .renaming import BY_CONSTRUCTION, REFUSED, RenamingLicence, renaming_licence

STATIC_PRECONDITIONS_ONLY = "STATIC_PRECONDITIONS_ONLY"


@dataclass(frozen=True)
class FiniteLicence:
    boundedness_proved: bool = False
    bounds: Mapping[str, int] = field(default_factory=dict)
    fresh: Mapping[str, int] = field(default_factory=dict)
    carrier_width: Mapping[str, int] = field(default_factory=dict)
    width_required: Mapping[str, int] = field(default_factory=dict)
    width_condition_ok: bool = False
    renaming_condition: str = REFUSED
    renaming_checks: Mapping[str, str] = field(default_factory=dict)
    renaming_ok: bool = False
    renaming: Optional[RenamingLicence] = None
    arena_overflow: bool = False
    coverage_present: bool = False
    reason: str = ""

    @property
    def pre_ok(self) -> bool:
        return bool(
            self.boundedness_proved
            and self.width_condition_ok
            and self.renaming_ok
            and (not self.arena_overflow)
        )

    @property
    def ok(self) -> bool:
        return bool(self.pre_ok and self.coverage_present)

    def failures(self, *, pre: bool = False) -> Sequence[str]:
        out = []
        if pre and self.pre_ok:
            return ()
        if not self.boundedness_proved:
            out.append("no boundedness certificate")
        if not self.width_condition_ok:
            out.append("the finite carrier is not provably wide enough")
        if not self.renaming_ok:
            failed = self.renaming.failures() if self.renaming is not None else ()
            out.append(
                "the renaming condition is REFUSED"
                + (f" ({', '.join(failed)} failed)" if failed else "")
            )
        if self.arena_overflow:
            out.append("the arena overflowed its state budget")
        if not self.coverage_present and (not pre):
            out.append("no covered scope could be built")
        return tuple(out)

    def line(self, *, pre: bool = False) -> str:
        if self.pre_ok if pre else self.ok:
            return (
                f"finite licence {('ADMITTED (pre-arena)' if pre else 'GRANTED')}: boundedness proved, carrier width {dict(sorted(self.carrier_width.items()))} >= {dict(sorted(self.width_required.items()))}"
                + ("" if pre else ", quotient built, covered scope present")
                + f"; renaming {self.renaming_condition}"
            )
        return (
            "finite licence REFUSED: "
            + "; ".join(self.failures(pre=pre))
            + (f" ({self.reason})" if self.reason else "")
        )


def width_requirement(problem: Problem, bounds: Mapping[str, int]) -> Dict[str, int]:
    fresh = problem.domain.max_fresh()
    return {
        name: bounds.get(name, 0) + fresh.get(name, 0)
        for name, sort in problem.domain.schema.sorts.items()
        if sort.kind == GENERIC
    }


def check_width(
    problem: Problem,
    bounds: Mapping[str, int],
    pool: Optional[Mapping[str, Sequence[Value]]],
) -> tuple:
    required = width_requirement(problem, bounds)
    width = {name: len(list((pool or {}).get(name, ()))) for name in required}
    ok = all((width[name] >= required[name] for name in required))
    return (ok, width, required)


def finite_licence(
    problem: Problem,
    boundedness,
    pool: Optional[Mapping[str, Sequence[Value]]],
    *,
    arena_overflow: bool = False,
    coverage_present: bool = False,
    reason: str = "",
    game=None,
    coverage=None,
) -> FiniteLicence:
    proved = bool(boundedness is not None and boundedness.proved)
    bounds = dict(boundedness.bounds) if boundedness is not None and proved else {}
    ok_w, width, required = check_width(problem, bounds, pool)
    ren = renaming_licence(problem, pool=pool, game=game, coverage=coverage)
    return FiniteLicence(
        boundedness_proved=proved,
        bounds=bounds,
        fresh=dict(problem.domain.max_fresh()),
        carrier_width=width,
        width_required=required,
        width_condition_ok=bool(proved and ok_w),
        renaming_condition=ren.condition,
        renaming_checks=dict(ren.checks),
        renaming_ok=ren.ok,
        renaming=ren,
        arena_overflow=arena_overflow,
        coverage_present=coverage_present,
        reason=reason,
    )
