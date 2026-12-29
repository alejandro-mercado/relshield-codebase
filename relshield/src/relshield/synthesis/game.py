"""Construct and solve finite safety games."""

from __future__ import annotations
from dataclasses import dataclass, field
from time import monotonic as _now
from typing import Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple
from ..logic.evaluate import EvalDomain, holds
from ..logic.instance import GENERIC, Instance, Value, canonical_form, rename
from ..semantics.concrete import Call, FreshSupply, Semantics
from ..spec.domain import Problem


class ArenaOverflow(RuntimeError):
    pass


@dataclass
class Arena:
    states: List[Instance]
    index: Dict[Tuple, int]
    safe: List[bool]
    calls: List[List[Call]]
    succ: List[List[List[int]]]
    expanded: List[bool]
    overflow: bool = False
    detail: str = ""
    ctrl: List[List[bool]] = field(default_factory=list)

    def is_controllable(self, i: int, j: int) -> bool:
        if not self.ctrl:
            return True
        row = self.ctrl[i]
        return row[j] if j < len(row) else True

    def n_uncontrollable_calls(self) -> int:
        return sum((1 for row in self.ctrl for c in row if not c))

    def size(self) -> int:
        return len(self.states)

    def edges(self) -> int:
        return sum((len(r) for row in self.succ for r in row))

    def n_good(self) -> int:
        return sum((1 for s in self.safe if s))

    def n_first_bad(self) -> int:
        return sum((1 for s in self.safe if not s))


class ArenaBuilder:

    def __init__(
        self,
        problem: Problem,
        fresh_pool: Optional[Mapping[str, Sequence[Value]]] = None,
        quotient: bool = True,
        max_states: int = 20000,
        deadline: Optional[float] = None,
    ) -> None:
        self.problem = problem
        self.sem = Semantics(
            problem.domain, FreshSupply(fresh_pool, problem.rigid_set())
        )
        self.quotient = quotient
        self.max_states = max_states
        self.deadline = deadline
        self.rigid = problem.rigid_set()
        missing = problem.named_constants() - self.rigid
        if missing:
            raise ValueError(
                f"{sorted(map(repr, missing))} are named by the specification but are not in the rigid set C; canonicalisation would permute them"
            )

    def _repr_of(self, d: Instance) -> Tuple[Tuple, Instance]:
        if not self.quotient:
            return (d.key(), d)
        key, m = canonical_form(d, self.rigid)
        return (key, rename(d, m))

    def build(self) -> Arena:
        psi = self.problem.policy.psi
        states: List[Instance] = []
        index: Dict[Tuple, int] = {}
        safe: List[bool] = []
        calls: List[List[Call]] = []
        succ: List[List[List[int]]] = []
        expanded: List[bool] = []
        ctrl: List[List[bool]] = []
        overflow = False

        def add(d: Instance) -> Tuple[int, bool]:
            key, repr_inst = self._repr_of(d)
            if key in index:
                return (index[key], False)
            i = len(states)
            index[key] = i
            states.append(repr_inst)


            from ..query import rangeplan as _rp
            from ..query.index import FactIndex as _FI

            safe.append(_rp.holds(repr_inst, psi, {}, EvalDomain(repr_inst), _FI(repr_inst), _rp.Stats()))
            calls.append([])
            succ.append([])
            ctrl.append([])
            expanded.append(False)
            return (i, True)

        frontier: List[int] = []
        for d in self.problem.init:
            i, isnew = add(d)
            if isnew:
                frontier.append(i)
        while frontier and (not overflow):
            i = frontier.pop()
            d = states[i]
            if not safe[i]:
                continue
            cs = self.sem.enabled(d)
            calls[i] = cs
            ctrl[i] = [self.sem.domain.tool(c.tool).controllable for c in cs]
            rows: List[List[int]] = []
            if self.deadline is not None and _now() > self.deadline:
                overflow = True
                expanded[i] = False
                break
            for a in cs:


                if self.deadline is not None and _now() > self.deadline:
                    overflow = True
                    break
                row: List[int] = []
                for s in self.sem.successors(d, a):
                    if len(states) >= self.max_states:
                        overflow = True
                        break
                    j, isnew = add(s)
                    if isnew:
                        frontier.append(j)
                    row.append(j)
                rows.append(row)
                if overflow:
                    break
            succ[i] = rows
            expanded[i] = not overflow
        return Arena(
            states,
            index,
            safe,
            calls,
            succ,
            expanded,
            overflow,
            detail=f"{len(states)} states, quotient={self.quotient}",
            ctrl=ctrl,
        )


def _controllable_menu_empty(arena: Arena, i: int) -> bool:
    return not any((arena.is_controllable(i, j) for j in range(len(arena.succ[i]))))


def solve(arena: Arena) -> Tuple[List[bool], List[List[bool]]]:
    _check_uncontrollable_rows(arena)
    n = arena.size()
    win = [bool(s) for s in arena.safe]
    if arena.overflow:
        for i in range(n):
            if win[i] and (not arena.expanded[i]):
                win[i] = False
    no_ctrl = [_controllable_menu_empty(arena, i) for i in range(n)]
    plain = arena.n_uncontrollable_calls() == 0
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if not win[i]:
                continue
            rows = arena.succ[i]
            if plain:
                ok = no_ctrl[i] or any(
                    (row and all((win[j] for j in row)) for row in rows)
                )
            else:
                good = [bool(row) and all((win[j] for j in row)) for row in rows]
                ok = (
                    no_ctrl[i]
                    or any(
                        (g for j, g in enumerate(good) if arena.is_controllable(i, j))
                    )
                ) and all(
                    (g for j, g in enumerate(good) if not arena.is_controllable(i, j))
                )
            if not ok:
                win[i] = False
                changed = True
    if plain:
        wcall = [
            [bool(row) and all((win[j] for j in row)) for row in arena.succ[i]]
            for i in range(n)
        ]
    else:
        wcall = [
            [
                arena.is_controllable(i, j) and bool(row) and all((win[k] for k in row))
                for j, row in enumerate(arena.succ[i])
            ]
            for i in range(n)
        ]
    return (win, wcall)


def _check_uncontrollable_rows(arena: Arena) -> None:
    if not arena.ctrl or arena.overflow:
        return
    for i, rows in enumerate(arena.succ):
        if not arena.safe[i] or not arena.expanded[i]:
            continue
        for j, row in enumerate(rows):
            if not arena.is_controllable(i, j) and (not row):
                raise ValueError(
                    f"uncontrollable call {arena.calls[i][j]} is enabled at arena state {i} but has no successor; tau(D,u) = {{}} for an enabled environment transition violates the plant definition and would be read as vacuously safe"
                )


@dataclass
class GameShield:
    arena: Arena
    win: List[bool]
    wcall: List[List[bool]]
    rigid: FrozenSet[Value]
    quotient: bool

    def _locate(self, d: Instance) -> Tuple[Optional[int], Mapping[Value, Value]]:
        if not self.quotient:
            return (self.arena.index.get(d.key()), {})
        key, m = canonical_form(d, self.rigid)
        return (self.arena.index.get(key), m)

    def is_winning(self, d: Instance) -> Optional[bool]:
        i, _ = self._locate(d)
        return None if i is None else self.win[i]

    def permitted(self, d: Instance) -> Optional[List[Call]]:
        i, m = self._locate(d)
        if i is None:
            return None
        inv = {v: k for k, v in m.items()}
        return [
            c.rename(inv) for c, ok in zip(self.arena.calls[i], self.wcall[i]) if ok
        ]


def derive_fresh_pool(
    problem: Problem, b_good: Mapping[str, int]
) -> Dict[str, List[Value]]:
    C = problem.rigid_set()
    pool: Dict[str, List[Value]] = {}
    for name, sort in problem.domain.schema.sorts.items():
        if sort.kind != GENERIC:
            continue
        need = b_good.get(name, 0) + problem.domain.max_fresh().get(name, 0)
        vals: List[Value] = []
        i = 0
        while len(vals) < max(need, 1):
            v = f"@{name}{i}"
            if v not in C:
                vals.append(v)
            i += 1
        pool[name] = vals
    return pool


def synthesize_game(
    problem: Problem,
    fresh_pool: Optional[Mapping[str, Sequence[Value]]] = None,
    quotient: bool = True,
    max_states: int = 20000,
    allow_overflow: bool = False,
    deadline: Optional[float] = None,
) -> GameShield:
    if allow_overflow and problem.domain.has_uncontrollable:
        raise ValueError(
            "allow_overflow=True is refused for a domain with uncontrollable tools: a truncated UNCONTROLLABLE row makes a state look MORE winning, not less, so the usual 'sound but possibly non-maximal' reading of an under-explored arena does not hold"
        )
    arena = ArenaBuilder(problem, fresh_pool, quotient, max_states, deadline).build()
    if arena.overflow and (not allow_overflow):
        raise ArenaOverflow(
            f"arena exceeded {max_states} states"
            + ("" if deadline is None else " or its declared wall-clock budget")
            + "; refusing to emit an under-explored (sound but possibly non-maximal) shield"
        )
    win, wcall = solve(arena)
    return GameShield(arena, win, wcall, problem.rigid_set(), quotient)
