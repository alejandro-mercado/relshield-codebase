"""Represent relational schemas, sorts, and concrete database instances."""

from __future__ import annotations
import itertools
from dataclasses import dataclass, field
from typing import (
    Dict,
    FrozenSet,
    Iterable,
    Iterator,
    Mapping,
    Optional,
    Sequence,
    Set,
    Tuple,
)

GENERIC = "generic"
RIGID = "rigid"
Value = object
Tuple_ = Tuple[Value, ...]


@dataclass(frozen=True)
class Sort:
    name: str
    kind: str
    values: Tuple[Value, ...] = ()

    def __post_init__(self) -> None:
        if self.kind not in (GENERIC, RIGID):
            raise ValueError(f"sort {self.name}: kind must be 'generic' or 'rigid'")
        if self.kind == GENERIC and self.values:
            raise ValueError(f"sort {self.name}: generic sorts must not declare values")
        if self.kind == RIGID and (not self.values):
            raise ValueError(
                f"sort {self.name}: rigid sorts must declare a finite value set"
            )


@dataclass(frozen=True)
class Schema:
    sorts: Mapping[str, Sort]
    relations: Mapping[str, Tuple[str, ...]]

    def __post_init__(self) -> None:
        for rel, sig in self.relations.items():
            for s in sig:
                if s not in self.sorts:
                    raise ValueError(f"relation {rel}: unknown sort {s}")

    @property
    def rigid_values(self) -> FrozenSet[Value]:
        out: Set[Value] = set()
        for s in self.sorts.values():
            if s.kind == RIGID:
                out.update(s.values)
        return frozenset(out)

    def sort_of_rigid(self, v: Value) -> Optional[str]:
        for s in self.sorts.values():
            if s.kind == RIGID and v in s.values:
                return s.name
        return None

    def arity(self, rel: str) -> int:
        return len(self.relations[rel])


@dataclass(frozen=True)
class Instance:
    schema: Schema
    facts: Mapping[str, FrozenSet[Tuple_]]

    @staticmethod
    def build(schema: Schema, facts: Mapping[str, Iterable[Tuple_]]) -> "Instance":
        norm = {
            rel: frozenset((tuple(t) for t in facts.get(rel, ())))
            for rel in schema.relations
        }
        inst = Instance(schema, norm)
        inst.check_well_sorted()
        return inst

    def with_facts(self, facts: Mapping[str, Iterable[Tuple_]]) -> "Instance":
        return Instance.build(self.schema, facts)

    def holds(self, rel: str, args: Tuple_) -> bool:
        return args in self.facts[rel]

    def active_domain(self) -> Dict[str, FrozenSet[Value]]:
        out: Dict[str, Set[Value]] = {s: set() for s in self.schema.sorts}
        for rel, sig in self.schema.relations.items():
            for t in self.facts[rel]:
                for v, s in zip(t, sig):
                    out[s].add(v)
        return {k: frozenset(v) for k, v in out.items()}

    def adom_all(self) -> FrozenSet[Value]:
        ad = self.active_domain()
        return frozenset().union(*ad.values()) if ad else frozenset()

    def non_rigid_size(self) -> Dict[str, int]:
        rig = self.schema.rigid_values
        return {s: len(vs - rig) for s, vs in self.active_domain().items()}

    def check_well_sorted(self) -> None:
        ad = self.active_domain()
        for s, vs in ad.items():
            sort = self.schema.sorts[s]
            if sort.kind == RIGID:
                bad = vs - set(sort.values)
                if bad:
                    raise ValueError(
                        f"instance uses undeclared rigid values {bad} of sort {s}"
                    )
        seen: Dict[Value, str] = {}
        for s, vs in ad.items():
            for v in vs:
                if v in seen and seen[v] != s:
                    raise ValueError(f"value {v!r} used at sorts {seen[v]} and {s}")
                seen[v] = s

    def sort_of(self, v: Value) -> Optional[str]:
        for s, vs in self.active_domain().items():
            if v in vs:
                return s
        return self.schema.sort_of_rigid(v)

    def key(self) -> Tuple:
        return tuple(
            sorted(
                ((rel, tuple(sorted(map(repr, ts)))) for rel, ts in self.facts.items())
            )
        )

    def __hash__(self) -> int:
        return hash(self.key())

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Instance) and self.facts == other.facts

    def __repr__(self) -> str:
        parts = []
        for rel in sorted(self.facts):
            for t in sorted(self.facts[rel], key=repr):
                parts.append(f"{rel}({','.join(map(str, t))})")
        return "{" + ", ".join(parts) + "}"

    def num_facts(self) -> int:
        return sum((len(v) for v in self.facts.values()))


def rename(inst: Instance, mapping: Mapping[Value, Value]) -> Instance:
    return Instance.build(
        inst.schema,
        {
            rel: {tuple((mapping.get(v, v) for v in t)) for t in ts}
            for rel, ts in inst.facts.items()
        },
    )


def canonical_form(
    inst: Instance, extra_rigid: Iterable[Value] = ()
) -> Tuple[Tuple, Dict[Value, Value]]:
    rigid = set(inst.schema.rigid_values) | set(extra_rigid)
    ad = inst.active_domain()
    movable = {s: sorted(vs - rigid, key=repr) for s, vs in ad.items()}
    best_key = None
    best_map: Dict[Value, Value] = {}
    sorts = [s for s in sorted(movable) if movable[s]]
    ranges = [itertools.permutations(range(len(movable[s]))) for s in sorts]
    for combo in itertools.product(*ranges) if sorts else [()]:
        m: Dict[Value, Value] = {}
        for s, perm in zip(sorts, combo):
            for v, i in zip(movable[s], perm):
                m[v] = (s, i)
        k = rename(inst, m).key()
        if best_key is None or k < best_key:
            best_key, best_map = (k, m)
    return (best_key if best_key is not None else inst.key(), best_map)


def invariant_hash(inst: Instance, extra_rigid: Iterable[Value] = ()) -> Tuple:
    rigid = set(inst.schema.rigid_values) | set(extra_rigid)
    ad = inst.active_domain()
    colour: Dict[Value, object] = {}
    for s, vs in ad.items():
        for v in vs:
            colour[v] = (s, v) if v in rigid else (s,)
    for _ in range(3):
        nxt: Dict[Value, object] = {}
        for v in colour:
            sig = []
            for rel in sorted(inst.facts):
                for pos in range(inst.schema.arity(rel)):
                    ctx = sorted(
                        (
                            tuple((colour[u] if u in colour else u for u in t))
                            for t in inst.facts[rel]
                            if len(t) > pos and t[pos] == v
                        ),
                        key=repr,
                    )
                    if ctx:
                        sig.append((rel, pos, tuple(map(repr, ctx))))
            nxt[v] = (colour[v], tuple(sig))
        colour = nxt
    multiset = tuple(sorted((repr(c) for c in colour.values())))
    shape = tuple(sorted(((rel, len(ts)) for rel, ts in inst.facts.items())))
    return (shape, multiset)


def isomorphic(a: Instance, b: Instance, extra_rigid: Iterable[Value] = ()) -> bool:
    if invariant_hash(a, extra_rigid) != invariant_hash(b, extra_rigid):
        return False
    return canonical_form(a, extra_rigid)[0] == canonical_form(b, extra_rigid)[0]
