"""Provide index operations for relational shield synthesis."""

from __future__ import annotations
from typing import Dict, FrozenSet, Iterable, List, Mapping, Sequence, Set, Tuple
from ..logic.instance import Instance, Value

Key = Tuple[Tuple[int, ...], Tuple[Value, ...]]


class FactIndex:
    __slots__ = ("_facts", "_idx", "_builds", "_hits")

    def __init__(self, inst: Instance) -> None:
        self._facts: Dict[str, Set[Tuple[Value, ...]]] = {
            rel: set(tuples) for rel, tuples in inst.facts.items()
        }
        self._idx: Dict[
            Tuple[str, Tuple[int, ...]],
            Dict[Tuple[Value, ...], List[Tuple[Value, ...]]],
        ] = {}
        self._builds = 0
        self._hits = 0

    @property
    def builds(self) -> int:
        return self._builds

    @property
    def hits(self) -> int:
        return self._hits

    def size(self, rel: str) -> int:
        return len(self._facts.get(rel, ()))

    def tuples(self, rel: str) -> Iterable[Tuple[Value, ...]]:
        return self._facts.get(rel, ())

    def matching(
        self, rel: str, positions: Sequence[int], values: Sequence[Value]
    ) -> List[Tuple[Value, ...]]:
        self._hits += 1
        if not positions:
            return list(self._facts.get(rel, ()))
        pos = tuple(positions)
        table = self._idx.get((rel, pos))
        if table is None:
            table = {}
            for t in self._facts.get(rel, ()):
                table.setdefault(tuple((t[i] for i in pos)), []).append(t)
            self._idx[rel, pos] = table
            self._builds += 1
        return table.get(tuple(values), [])

    def contains(self, rel: str, tup: Tuple[Value, ...]) -> bool:
        return tup in self._facts.get(rel, ())

    def apply_delta(
        self,
        added: Mapping[str, Iterable[Tuple[Value, ...]]] = (),
        removed: Mapping[str, Iterable[Tuple[Value, ...]]] = (),
    ) -> None:
        touched: Set[str] = set()
        for rel, tuples in dict(removed or {}).items():
            s = self._facts.setdefault(rel, set())
            for t in tuples:
                if t in s:
                    s.discard(t)
                    touched.add(rel)
        for rel, tuples in dict(added or {}).items():
            s = self._facts.setdefault(rel, set())
            for t in tuples:
                if t not in s:
                    s.add(t)
                    touched.add(rel)
        for key in [k for k in self._idx if k[0] in touched]:
            del self._idx[key]

    def snapshot(self, schema) -> Instance:
        return Instance.build(
            schema, {rel: list(ts) for rel, ts in self._facts.items()}
        )
