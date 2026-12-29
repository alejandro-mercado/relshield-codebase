"""Provide lowering operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple
from ..logic.formula import And, Formula, size
from ..logic.instance import Instance, Value, canonical_form
from ..logic.simplify import alpha_key, simplify
from ..spec.domain import Domain, Problem
from .coverage import CanonicalCoverage
from .normalize import DEFAULT_BUDGET, Budget

BY_CONSTRUCTION = "BY_CONSTRUCTION"
CERTIFIED = "CERTIFIED"
REFUTED = "REFUTED"
UNCERTIFIED = "UNCERTIFIED"
DEPLOYS = frozenset({BY_CONSTRUCTION, CERTIFIED})


@dataclass(frozen=True)
class Certificate:
    level: str
    scope: str
    horizon: Optional[int]
    W_proof: Optional[Formula]
    detail: str = ""
    population_size: int = 0
    population_good: int = 0
    boundedness_proved: bool = False

    @property
    def is_global(self) -> bool:
        return self.scope == "global"

    @property
    def is_deployment_relative(self) -> bool:
        return self.scope in ("certified-finite", "safety-prefix")

    @property
    def W_proof_size(self) -> Optional[int]:
        return size(self.W_proof) if self.W_proof is not None else None


ArenaCoverage = CanonicalCoverage


@dataclass(frozen=True)
class Rewrite:
    name: str
    provenance: str
    applied: bool
    detail: str
    effect: str = ""

    @property
    def state(self) -> str:
        if self.applied:
            return "APPLIED"
        if self.provenance == BY_CONSTRUCTION:
            return "NOT-APPLICABLE"
        if self.provenance == CERTIFIED:
            return "NOT-SELECTED"
        return "RETAINED-OLD"

    def line(self) -> str:
        out = f"{self.name}: {self.provenance} -> {self.state}; {self.detail}"
        return out + (f" [{self.effect}]" if self.effect else "")


@dataclass(frozen=True)
class CandidateCost:
    name: str
    w_size: int
    deployed_total: Optional[int] = None
    deployed_max: Optional[int] = None
    per_tool: Optional[Dict[str, int]] = None
    measured: bool = False
    detail: str = ""

    def line(self) -> str:
        if not self.measured:
            return f"{self.name}: |W'|={self.w_size} deployed=not measured" + (
                f" ({self.detail})" if self.detail else ""
            )
        return (
            f"{self.name}: |W'|={self.w_size} sum_a|G_a|={self.deployed_total} max_a|G_a|={self.deployed_max}"
            + (f" ({self.detail})" if self.detail else "")
        )


def emit_deployed_guards(
    domain: Domain,
    X: Formula,
    budget: Optional[Budget] = None,
    identity_fast_path: bool = True,
    compact_adom: bool = True,
) -> Dict[str, Formula]:
    from .normalize import normalize_guard
    from .wp import guard_formula

    b = DEFAULT_BUDGET if budget is None else budget
    out: Dict[str, Formula] = {}
    for t in domain.controllable_tools:
        g = guard_formula(domain, t, X, identity_fast_path=identity_fast_path)
        out[t.name] = normalize_guard(domain, t, g, b, compact_adom=compact_adom).final
    return out


def deployed_cost(
    domain: Domain, name: str, X: Formula, budget: Optional[Budget] = None
) -> Tuple[CandidateCost, Dict[str, Formula]]:
    guards = emit_deployed_guards(domain, X, budget)
    sizes = {k: size(v) for k, v in guards.items()}
    return (
        CandidateCost(
            name=name,
            w_size=size(X),
            deployed_total=sum(sizes.values()),
            deployed_max=max(sizes.values(), default=0),
            per_tool=sizes,
            measured=True,
        ),
        guards,
    )


@dataclass(frozen=True)
class Deployment:
    W_deploy: Formula
    representation: str
    provenance: str
    scope: str
    identity_fast_path: bool = True
    coverage: Optional[ArenaCoverage] = None
    rewrites: Tuple[Rewrite, ...] = ()
    candidates: Tuple[CandidateCost, ...] = ()
    emitted_guards: Optional[Dict[str, Formula]] = field(default=None, compare=False)
    guard_source: str = ""

    @property
    def W_deploy_size(self) -> int:
        return size(self.W_deploy)

    @property
    def rewritten(self) -> bool:
        return self.representation != "certified-iterate"

    def rewrite(self, name: str) -> Optional[Rewrite]:
        for r in self.rewrites:
            if r.name == name:
                return r
        return None

    def uncertified(self) -> Tuple[Rewrite, ...]:
        return tuple((r for r in self.rewrites if r.provenance == UNCERTIFIED))

    def refuted(self) -> Tuple[Rewrite, ...]:
        return tuple((r for r in self.rewrites if r.provenance == REFUTED))


def agrees_on_population(
    domain: Domain, x: Formula, y: Formula, instances: Sequence[Instance]
) -> Tuple[bool, str, Optional[Instance]]:
    from ..logic.evaluate import holds
    from .wp import eval_domain_for_wp

    if not instances:
        return (
            False,
            "empty population: refusing a vacuous equality (no evidence, not agreement)",
            None,
        )
    both = And((x, y))
    for d in instances:
        dom = eval_domain_for_wp(domain, d, (), both)
        if holds(d, x, {}, dom) != holds(d, y, {}, dom):
            return (False, f"representations differ at {d}", d)
    return (
        True,
        f"representations agree on all {len(instances)} certified instances",
        None,
    )


def _psi_verdict(
    problem: Problem,
    cert: Certificate,
    psi: Formula,
    W_proof: Formula,
    population: Sequence[Instance],
    good: Sequence[bool],
    rigid: FrozenSet[Value],
    quotient: bool,
    smt_timeout_ms: int,
    effect: str,
) -> Tuple[Rewrite, Optional[ArenaCoverage]]:
    in_scope_ok, in_scope_detail, witness = (
        False,
        "no certified population available",
        None,
    )
    if population:
        in_scope_ok, in_scope_detail, witness = agrees_on_population(
            problem.domain, psi, W_proof, population
        )
        if witness is not None:
            return (
                Rewrite(
                    "collapse-substitution",
                    REFUTED,
                    False,
                    f"counterexample INSIDE the certificate's scope: {in_scope_detail}",
                    effect=effect,
                ),
                None,
            )
    if cert.horizon != 1:
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                f"k* = {cert.horizon} != 1: the certified W is X_k*, which is in general strictly smaller than Q_psi, so psi is not a representation of it; in-scope equality does not license this and no global justification exists ({in_scope_detail})",
                effect=effect,
            ),
            None,
        )
    if cert.is_global:
        from . import smt

        r = smt.implies_valid(problem.domain.schema, psi, W_proof, smt_timeout_ms)
        if r.proved:
            return (
                Rewrite(
                    "collapse-substitution",
                    CERTIFIED,
                    True,
                    "psi |= W_proof PROVED over every structure, and W_proof |= psi holds by construction, so the two denote the same set globally",
                    effect=effect,
                ),
                None,
            )
        if r.status == "COUNTEREXAMPLE":
            return (
                Rewrite(
                    "collapse-substitution",
                    REFUTED,
                    False,
                    "psi |= W_proof has a countermodel, and the certificate's scope is global, so the counterexample is inside it",
                    effect=effect,
                ),
                None,
            )
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                f"psi |= W_proof came back {r.status} ({r.detail}); this candidate's correctness rests on that query, so anything but PROVED means retain",
                effect=effect,
            ),
            None,
        )
    if not cert.boundedness_proved:
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                "arena-relative certificate without a boundedness certificate: the abstraction theorem does not lift the in-scope equality off the arena",
                effect=effect,
            ),
            None,
        )
    if not in_scope_ok:
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                f"no exhaustive in-scope equality: {in_scope_detail}",
                effect=effect,
            ),
            None,
        )
    if len(good) != len(population):
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                f"the caller supplied {len(good)} good-state flags for {len(population)} certified instances, so the covered region cannot be determined",
                effect=effect,
            ),
            None,
        )
    covered = [d for d, g in zip(population, good) if g]
    keys = frozenset(
        (d.key() if not quotient else canonical_form(d, rigid)[0] for d in covered)
    )
    if not keys:
        return (
            Rewrite(
                "collapse-substitution",
                UNCERTIFIED,
                False,
                "the certified population contains no good state, so there is nowhere the rewrite could be deployed",
                effect=effect,
            ),
            None,
        )
    coverage = ArenaCoverage(
        keys,
        rigid,
        quotient,
        f"{len(keys)} good states of the certified arena ({cert.population_size} states checked, {cert.population_good} good)",
    )
    return (
        Rewrite(
            "collapse-substitution",
            CERTIFIED,
            True,
            f"exhaustive equality on the exact certified quotient ({in_scope_detail}), the boundedness certificate that lifts it, and a coverage test that confines it: outside the {len(keys)} covered states the shield answers from W_proof, the representation it used before this rewrite existed",
            effect=effect,
        ),
        coverage,
    )


@dataclass(frozen=True)
class GuardLowering:
    representation: str
    provenance: str
    scope: str
    guards: Optional[Dict[str, Formula]] = field(default=None, compare=False)
    detail: str = ""
    requires_coverage: bool = False

    @property
    def lowered(self) -> bool:
        return self.representation == "psi"

    def line(self) -> str:
        return (
            f"guard-lowering: {self.provenance} -> {self.representation}; {self.detail}"
        )


def lower_guards(
    problem: Problem,
    cert: Certificate,
    verdict,
    budget: Optional[Budget] = None,
    *,
    coverage: Optional[CanonicalCoverage] = None,
) -> GuardLowering:
    from .one_step import PROVED, REFUTED

    retained = "the exact representation is retained UNCHANGED"
    if verdict.on_scope == REFUTED:
        return GuardLowering(
            "certified-iterate",
            REFUTED,
            cert.scope,
            detail=f"one_step_equiv_on_scope=REFUTED with {len(verdict.separators)} validated separating decision(s); {retained}",
        )
    if verdict.on_scope != PROVED:
        return GuardLowering(
            "certified-iterate",
            UNCERTIFIED,
            cert.scope,
            detail=f"one_step_equiv_on_scope={verdict.on_scope}; only PROVED licenses the substitution, so {retained}",
        )
    if verdict.on_winning == PROVED and verdict.on_scope != PROVED:
        return GuardLowering(
            "certified-iterate",
            UNCERTIFIED,
            cert.scope,
            detail=f"one_step_equiv_on_winning alone never licenses simplification; {retained}",
        )
    if not cert.is_global:
        if not cert.boundedness_proved:
            return GuardLowering(
                "certified-iterate",
                UNCERTIFIED,
                cert.scope,
                detail=f"one_step_equiv_on_scope=PROVED on a finite scope, but there is no boundedness certificate, so the abstraction theorem does not lift the in-scope equality off the arena; {retained}",
            )
        if coverage is None:
            return GuardLowering(
                "certified-iterate",
                UNCERTIFIED,
                cert.scope,
                detail=f"one_step_equiv_on_scope=PROVED on a finite scope, but the caller supplied no coverage object, so there is no fail-closed boundary for a guard-only lowering; {retained}",
            )
        psi = simplify(problem.policy.psi)
        return GuardLowering(
            "psi",
            CERTIFIED,
            cert.scope,
            guards=emit_deployed_guards(problem.domain, psi, budget),
            requires_coverage=True,
            detail=f"one_step_equiv_on_scope=PROVED on the certified finite scope, exhaustively, and the boundedness certificate lifts it: Pre_a and WP_a(psi) is the same function as the exact menu at every one of the {len(coverage)} covered states.  The installing object MUST check covered(D) and fail closed outside it -- requires_coverage records that obligation.  W_deploy is NOT changed: is_winning still answers from the exact object.",
        )
    psi = simplify(problem.policy.psi)
    return GuardLowering(
        "psi",
        CERTIFIED,
        cert.scope,
        guards=emit_deployed_guards(problem.domain, psi, budget),
        detail="one_step_equiv_on_scope=PROVED at GLOBAL scope: Pre_a and WP_a(psi) is provably the same function as Pre_a and WP_a(phi_W) for every controllable tool, so the runtime answers identically at every instance, winning or not.  W_deploy is NOT changed: is_winning still evaluates the certified region.",
    )


def choose_deployment(
    problem: Problem,
    cert: Certificate,
    population: Sequence[Instance] = (),
    good: Sequence[bool] = (),
    rigid: FrozenSet[Value] = frozenset(),
    quotient: bool = True,
    smt_timeout_ms: int = 30000,
    budget: Optional[Budget] = None,
) -> Deployment:
    W_proof = cert.W_proof
    assert W_proof is not None, "choose_deployment requires a certified W"
    rewrites: List[Rewrite] = []
    from .wp import identity_branches_of

    idt = identity_branches_of(problem.domain)
    rewrites.append(
        Rewrite(
            "identity-transition-fast-path",
            BY_CONSTRUCTION,
            bool(idt),
            "tau(D,a) = {D} for a frame-only branch with no fresh and no chosen values, so WP_b(X) = (pre_b -> X); no active-domain substitution is emitted for it",
            effect=(
                "no identity branch in this domain"
                if not idt
                else "identity branches: " + ", ".join((f"{t}/{b}" for t, b in idt))
            ),
        )
    )
    psi = simplify(problem.policy.psi)
    effect = f"|W_proof| = {size(W_proof)} -> |psi| = {size(psi)}"
    if alpha_key(W_proof) == alpha_key(psi):
        rewrites.append(
            Rewrite(
                "collapse-substitution",
                BY_CONSTRUCTION,
                True,
                "W_proof is already alpha-identical to simplify(normalise(psi)); the substitution is a syntactic identity and needs no equivalence query, and the proof's own object is kept so that the emitted formula is byte-identical to the pre-lowering compiler's",
                effect="no-op (0 nodes)",
            )
        )
        same = "alpha-identical to the other candidate, so the two deployed totals are equal by construction and are not measured"
        return Deployment(
            W_proof,
            "certified-iterate",
            BY_CONSTRUCTION,
            cert.scope,
            rewrites=tuple(rewrites),
            candidates=(
                CandidateCost("certified-iterate", size(W_proof), detail=same),
                CandidateCost("psi", size(psi), detail=same),
            ),
        )
    verdict, coverage = _psi_verdict(
        problem,
        cert,
        psi,
        W_proof,
        population,
        good,
        rigid,
        quotient,
        smt_timeout_ms,
        effect,
    )
    rewrites.append(verdict)
    if verdict.provenance not in DEPLOYS:
        return Deployment(
            W_proof,
            "certified-iterate",
            BY_CONSTRUCTION,
            cert.scope,
            rewrites=tuple(rewrites),
            candidates=(
                CandidateCost(
                    "certified-iterate",
                    size(W_proof),
                    detail="the only admissible candidate; no selection was needed",
                ),
                CandidateCost(
                    "psi",
                    size(psi),
                    detail=f"NOT admissible ({verdict.provenance}); never priced, because an inadmissible candidate cannot be selected however cheap it is",
                ),
            ),
        )
    rows: List[CandidateCost] = []
    built: List[Tuple[str, Dict[str, Formula]]] = []
    for name, X in (("certified-iterate", W_proof), ("psi", psi)):
        row, guards = deployed_cost(problem.domain, name, X, budget)
        rows.append(row)
        built.append((name, guards))
    totals = {r.name: r.deployed_total or 0 for r in rows}
    winner = (
        "psi" if totals["psi"] < totals["certified-iterate"] else "certified-iterate"
    )
    guards = [g for n, g in built if n == winner][0]
    cmp = f"deployed totals: certified-iterate {totals['certified-iterate']} vs psi {totals['psi']}; |W_proof| = {size(W_proof)} vs |psi| = {size(psi)}"
    if winner == "psi":
        rewrites[-1] = Rewrite(
            verdict.name,
            verdict.provenance,
            True,
            verdict.detail + " -- and it is also the cheaper DEPLOYMENT: " + cmp,
            effect=verdict.effect,
        )
        return Deployment(
            psi,
            "psi",
            verdict.provenance,
            cert.scope,
            coverage=coverage,
            rewrites=tuple(rewrites),
            candidates=tuple(rows),
            emitted_guards=guards,
        )
    rewrites[-1] = Rewrite(
        verdict.name,
        verdict.provenance,
        False,
        verdict.detail
        + " -- ADMISSIBLE BUT NOT SELECTED: it is the more expensive deployment. "
        + cmp,
        effect=verdict.effect,
    )
    return Deployment(
        W_proof,
        "certified-iterate",
        BY_CONSTRUCTION,
        cert.scope,
        rewrites=tuple(rewrites),
        candidates=tuple(rows),
        emitted_guards=guards,
    )
