"""Provide coverage operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass
from typing import FrozenSet, Tuple
from ..logic.instance import Instance, Value, canonical_form


@dataclass(frozen=True)
class CanonicalCoverage:
    keys: FrozenSet[Tuple]
    rigid: FrozenSet[Value]
    quotient: bool
    detail: str = ""

    def covers(self, inst: Instance) -> bool:
        if not self.quotient:
            return inst.key() in self.keys
        key, _ = canonical_form(inst, self.rigid)
        return key in self.keys

    def __len__(self) -> int:
        return len(self.keys)


def covered_scope_of(game) -> CanonicalCoverage:
    ar = game.arena
    keys = frozenset(
        (
            d.key() if not game.quotient else canonical_form(d, game.rigid)[0]
            for i, d in enumerate(ar.states)
            if ar.safe[i] and ar.expanded[i]
        )
    )
    return CanonicalCoverage(
        keys,
        game.rigid,
        game.quotient,
        f"{len(keys)} good, expanded states of the certified quotient ({ar.size()} table states, {ar.n_first_bad()} first-bad)",
    )
