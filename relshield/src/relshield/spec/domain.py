"""Define tools, requirements, and synthesis problems."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, Iterable, Mapping, Optional, Sequence, Tuple
from ..logic.formula import (
    Atom,
    Const,
    Formula,
    Top,
    Var,
    constants_of,
    free_vars,
    relations_of,
)
from ..logic.instance import GENERIC, RIGID, Instance, Schema, Value


@dataclass(frozen=True)
class Assign:
    params: Tuple[str, ...]
    body: Formula

    @staticmethod
    def frame(rel: str, arity: int) -> "Assign":
        ps = tuple((f"_{i}" for i in range(arity)))
        return Assign(ps, Atom(rel, tuple((Var(p) for p in ps))))


@dataclass(frozen=True)
class Branch:
    name: str
    pre: Formula = field(default_factory=Top)
    fresh: Tuple[Tuple[str, str], ...] = ()
    choose: Tuple[Tuple[str, str], ...] = ()
    choose_cond: Formula = field(default_factory=Top)
    assign: Mapping[str, Assign] = field(default_factory=dict)

    def resolved_assign(self, schema: Schema) -> Dict[str, Assign]:
        out: Dict[str, Assign] = {}
        for rel, sig in schema.relations.items():
            out[rel] = self.assign.get(rel) or Assign.frame(rel, len(sig))
        return out


@dataclass(frozen=True)
class ToolSpec:
    name: str
    params: Tuple[Tuple[str, str], ...]
    guard: Formula = field(default_factory=Top)
    branches: Tuple[Branch, ...] = ()
    controllable: bool = True

    def __post_init__(self) -> None:
        if not self.branches:
            raise ValueError(f"tool {self.name}: needs at least one effect branch")
        pnames = {p for p, _ in self.params}
        extra = free_vars(self.guard) - pnames
        if extra:
            raise ValueError(
                f"tool {self.name}: guard has free variables {sorted(extra)}"
            )

    @property
    def arity(self) -> int:
        return len(self.params)


ADAPTER_AUTHORED = "ADAPTER_AUTHORED"
COMPILER_DERIVED = "COMPILER_DERIVED"


@dataclass(frozen=True)
class Domain:
    name: str
    schema: Schema
    tools: Tuple[ToolSpec, ...]
    integrity: Tuple[Formula, ...] = ()
    integrity_provenance: Tuple[str, ...] = ()

    def integrity_items(self) -> Tuple[Tuple[Formula, str], ...]:
        prov = tuple(self.integrity_provenance)
        return tuple(
            (
                (ic, prov[i] if i < len(prov) and prov[i] else ADAPTER_AUTHORED)
                for i, ic in enumerate(self.integrity)
            )
        )

    def integrity_of(self, provenance: str) -> Tuple[Formula, ...]:
        return tuple((ic for ic, p in self.integrity_items() if p == provenance))

    def with_integrity(
        self, integrity: Sequence[Formula], provenance: Sequence[str] = ()
    ) -> "Domain":
        ics = tuple(integrity)
        prov = (
            tuple(provenance) if provenance else tuple((ADAPTER_AUTHORED for _ in ics))
        )
        if len(prov) != len(ics):
            raise ValueError(
                f"integrity/provenance length mismatch: {len(ics)} constraints, {len(prov)} labels"
            )
        return Domain(
            name=self.name,
            schema=self.schema,
            tools=self.tools,
            integrity=ics,
            integrity_provenance=prov,
        )

    def tool(self, name: str) -> ToolSpec:
        for t in self.tools:
            if t.name == name:
                return t
        raise KeyError(name)

    @property
    def controllable_tools(self) -> Tuple[ToolSpec, ...]:
        return tuple((t for t in self.tools if t.controllable))

    @property
    def uncontrollable_tools(self) -> Tuple[ToolSpec, ...]:
        return tuple((t for t in self.tools if not t.controllable))

    @property
    def has_uncontrollable(self) -> bool:
        return any((not t.controllable for t in self.tools))

    def max_fresh(self) -> Dict[str, int]:
        out: Dict[str, int] = {s: 0 for s in self.schema.sorts}
        for t in self.tools:
            for b in t.branches:
                per: Dict[str, int] = {}
                for _, s in b.fresh:
                    per[s] = per.get(s, 0) + 1
                for s, n in per.items():
                    out[s] = max(out[s], n)
        return out

    def creates_values_of_rigid_sort(self) -> Tuple[str, ...]:
        bad = []
        for t in self.tools:
            for b in t.branches:
                for _, s in b.fresh:
                    if self.schema.sorts[s].kind == RIGID:
                        bad.append(
                            f"{t.name}/{b.name}: creates a fresh value of rigid sort {s}"
                        )
        return tuple(bad)


@dataclass(frozen=True)
class Policy:
    name: str
    psi: Formula
    capacity: Mapping[str, int] = field(default_factory=dict)

    def constants(self) -> FrozenSet[Value]:
        return constants_of(self.psi)


@dataclass(frozen=True)
class Problem:
    domain: Domain
    policy: Policy
    init: Tuple[Instance, ...]
    rigid_from_init: bool = True

    def rigid_set(self) -> FrozenSet[Value]:
        C = set(self.domain.schema.rigid_values)
        C |= set(self.policy.constants())
        for ic in self.domain.integrity:
            C |= set(constants_of(ic))
        for t in self.domain.tools:
            C |= set(constants_of(t.guard))
            for b in t.branches:
                C |= set(constants_of(b.pre)) | set(constants_of(b.choose_cond))
                for a in b.assign.values():
                    C |= set(constants_of(a.body))
        if self.rigid_from_init:
            for d in self.init:
                C |= set(d.adom_all())
        return frozenset(C)

    def named_constants(self) -> FrozenSet[Value]:
        named = set(self.policy.constants())
        for ic in self.domain.integrity:
            named |= set(constants_of(ic))
        for t in self.domain.tools:
            named |= set(constants_of(t.guard))
            for b in t.branches:
                named |= set(constants_of(b.pre)) | set(constants_of(b.choose_cond))
                for a in b.assign.values():
                    named |= set(constants_of(a.body))
        return frozenset(named - set(self.domain.schema.rigid_values))
