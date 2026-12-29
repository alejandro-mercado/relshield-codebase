"""Test planned eval."""

import json, os, random, sys, unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [
    str(ROOT / "experiments/runtime"),
    str(ROOT / "experiments/scaling"),
    str(ROOT / "relshield/src"),
]
import planned_eval as P
from relshield.logic.evaluate import EvalDomain, holds as reference_holds
from relshield.logic.formula import Adom, And, Atom, Const, Exists, Forall, Not, Or, Var
from relshield.logic.instance import GENERIC, RIGID, Instance, Schema, Sort
from relshield.query import rangeplan
from relshield.query.index import FactIndex
from relshield.runtime.shield import SymbolicShield

SCHEMA = Schema(
    sorts={
        "customer": Sort("customer", GENERIC),
        "line": Sort("line", GENERIC),
        "bill": Sort("bill", GENERIC),
        "status": Sort("status", RIGID, ("Active", "Suspended")),
    },
    relations={
        "OwnsLine": ("customer", "line"),
        "LineStatus": ("line", "status"),
        "Flag": ("line",),
        "BillOf": ("bill", "customer"),
        "Overdue": ("bill",),
    },
)
c, l, b = Var("c"), Var("l"), Var("b")
OWNS, ACTIVE, FLAG = (
    Atom("OwnsLine", (c, l)),
    Atom("LineStatus", (l, Const("Active"))),
    Atom("Flag", (l,)),
)
BILL_OF, OVERDUE = Atom("BillOf", (b, c)), Atom("Overdue", (b,))
AD_L, AD_C, AD_B = Adom("line", l), Adom("customer", c), Adom("bill", b)
NO_ACTIVE_LINE = Forall("l", "line", Or((Not(AD_L), Not(And((OWNS, ACTIVE))))))
NO_SERVICE_WITH_OVERDUE = Forall(
    "b", "bill", Or((Not(AD_B), Not(And((BILL_OF, OVERDUE))), NO_ACTIVE_LINE))
)
FORMULAS = {
    "negated_conjunction": Forall(
        "l", "line", Or((Not(AD_L), Not(And((OWNS, ACTIVE))), FLAG))
    ),
    "several_negations": Forall(
        "l", "line", Or((Not(AD_L), Not(OWNS), Not(ACTIVE), FLAG))
    ),
    "selective_first": Forall("l", "line", Or((Not(OWNS), Not(AD_L), FLAG))),
    "adom_only": Forall("l", "line", Or((Not(AD_L), FLAG))),
    "no_negation": Forall(
        "l", "line", Or((FLAG, Atom("LineStatus", (l, Const("Suspended")))))
    ),
    "negated_existential": Forall(
        "l",
        "line",
        Or((Not(AD_L), Not(Exists("c", "customer", And((OWNS, FLAG)))), ACTIVE)),
    ),
    "nested": NO_SERVICE_WITH_OVERDUE,
    "nested_closed": Forall("c", "customer", Or((Not(AD_C), NO_SERVICE_WITH_OVERDUE))),
    "nested_existential_body": Forall(
        "c",
        "customer",
        Or(
            (
                Not(AD_C),
                Forall(
                    "l",
                    "line",
                    Or(
                        (
                            Not(AD_L),
                            Not(OWNS),
                            Exists("b", "bill", And((BILL_OF, Not(OVERDUE)))),
                        )
                    ),
                ),
            )
        ),
    ),
}


def inst(**facts):
    return Instance.build(SCHEMA, {r: facts.get(r, ()) for r in SCHEMA.relations})


VIOLATING = inst(
    OwnsLine=[("C1", "L1"), ("C1", "L2"), ("C2", "L3")],
    LineStatus=[("L1", "Active"), ("L2", "Active"), ("L3", "Suspended")],
    Flag=[("L1",)],
    BillOf=[("B1", "C1"), ("B2", "C2")],
    Overdue=[("B1",)],
)
VIOLATING_LAST = inst(
    OwnsLine=[("C1", "L1"), ("C1", "L9")],
    LineStatus=[("L1", "Active"), ("L9", "Active")],
    Flag=[("L1",)],
    BillOf=[("B1", "C1")],
    Overdue=[("B1",)],
)
SATISFYING = inst(
    OwnsLine=[("C1", "L1"), ("C2", "L2")],
    LineStatus=[("L1", "Active"), ("L2", "Active")],
    Flag=[("L1",), ("L2",)],
    BillOf=[("B1", "C1")],
)
EMPTY = inst()
NONMATCHING = inst(
    OwnsLine=[("C2", "L3")],
    LineStatus=[("L3", "Active")],
    BillOf=[("B2", "C2")],
    Overdue=[("B2",)],
    Flag=[],
)
CHOSEN = {
    "violating": VIOLATING,
    "violating_last": VIOLATING_LAST,
    "satisfying": SATISFYING,
    "empty": EMPTY,
    "nonmatching": NONMATCHING,
}


def bindings(d):
    return [{"c": v} for v in sorted(d.active_domain().get("customer", ()))] + [
        {"c": "C1"},
        {"c": "C_outside"},
    ]


def three(d, f, env):
    dom = EvalDomain(d)
    return (
        reference_holds(d, f, env, dom),
        rangeplan.holds(d, f, env, dom, FactIndex(d)),
        P.holds(d, f, env, dom, FactIndex(d)),
    )


class Faithful(unittest.TestCase):
    def test_same_code_objects(self):
        self.assertIs(P._holds_planned.__code__, rangeplan._holds.__code__)
        self.assertIs(P.holds.__code__, rangeplan.holds.__code__)
        self.assertIs(P.is_permitted.__code__, SymbolicShield.is_permitted.__code__)
        self.assertIs(P.is_winning.__code__, SymbolicShield.is_winning.__code__)

    def test_only_the_antecedent_differs(self):
        frozen = vars(rangeplan)
        diff = {
            k
            for k in set(frozen) | set(P.NAMESPACE)
            if frozen.get(k, None) is not P.NAMESPACE.get(k, None)
        }
        self.assertEqual(diff, {"_implication_antecedent", "_holds", "holds"})
        from relshield.runtime import shield as S

        diff = {
            k
            for k in set(vars(S)) | set(P.SHIELD_NAMESPACE)
            if vars(S).get(k) is not P.SHIELD_NAMESPACE.get(k)
        }
        self.assertEqual(diff, {"rangeplan"})

    def test_frozen_untouched(self):
        self.assertEqual(
            rangeplan._implication_antecedent.__module__, "relshield.query.rangeplan"
        )
        self.assertIs(
            rangeplan._holds.__globals__["_implication_antecedent"],
            rangeplan._implication_antecedent,
        )
        f = Or((Not(AD_L), Not(OWNS), FLAG))
        self.assertIs(rangeplan._implication_antecedent(f), AD_L)
        self.assertEqual(P._implication_antecedent_all(f), And((AD_L, OWNS)))


class ChosenCases(unittest.TestCase):
    def test_against_reference(self):
        for iname, d in CHOSEN.items():
            for fname, f in FORMULAS.items():
                for env in bindings(d):
                    with self.subTest(instance=iname, formula=fname, env=env):
                        ref, frozen, planned = three(d, f, env)
                        self.assertEqual(planned, ref)
                        self.assertEqual(frozen, ref)

    def test_violations_found(self):
        for d in (VIOLATING, VIOLATING_LAST):
            for fname in (
                "negated_conjunction",
                "several_negations",
                "selective_first",
                "nested",
            ):
                with self.subTest(formula=fname):
                    self.assertFalse(three(d, FORMULAS[fname], {"c": "C1"})[2])
        self.assertFalse(three(VIOLATING, FORMULAS["nested_closed"], {})[2])
        self.assertTrue(three(SATISFYING, FORMULAS["nested_closed"], {})[2])
        self.assertTrue(
            three(NONMATCHING, FORMULAS["negated_conjunction"], {"c": "C1"})[2]
        )
        self.assertTrue(three(EMPTY, FORMULAS["nested_closed"], {})[2])


class RebindingCase(unittest.TestCase):

    SHADOWED_FIRST = Forall(
        "l",
        "line",
        Or((Not(Exists("c", "customer", And((OWNS, FLAG)))), Not(AD_L), ACTIVE)),
    )
    D = inst(OwnsLine=[("C2", "L4")], Flag=[("L4",)], BillOf=[("B1", "C1")])

    def test_later_disjuncts_not_searched(self):
        ref, frozen, planned = three(
            self.D, FORMULAS["negated_existential"], {"c": "C1"}
        )
        self.assertEqual((frozen, planned), (ref, ref))

    def test_first_disjunct_is_the_frozen_behaviour(self):

        ref, frozen, planned = three(self.D, self.SHADOWED_FIRST, {"c": "C1"})
        self.assertFalse(ref)
        self.assertEqual(planned, frozen)


def rebinds(f):

    from relshield.logic.formula import AtLeast, free_vars

    stack = [(f, frozenset(free_vars(f)))]
    while stack:
        g, bound = stack.pop()
        if isinstance(g, (Exists, Forall, AtLeast)):
            if g.var in bound:
                return True
            stack.append((g.body, bound | {g.var}))
        elif isinstance(g, Not):
            stack.append((g.sub, bound))
        elif isinstance(g, (And, Or)):
            stack.extend((s, bound) for s in g.subs)
    return False


class RandomCases(unittest.TestCase):
    def test_random_instances(self):
        rng = random.Random(95)
        C, L, B = ["C1", "C2", "C3"], ["L1", "L2", "L3", "L4"], ["B1", "B2", "B3"]
        n = 0
        for _ in range(300):
            pick = lambda xs: [x for x in xs if rng.random() < 0.4]
            d = inst(
                OwnsLine=pick([(x, y) for x in C for y in L]),
                LineStatus=[(y, rng.choice(("Active", "Suspended"))) for y in pick(L)],
                Flag=[(y,) for y in pick(L)],
                BillOf=pick([(x, y) for x in B for y in C]),
                Overdue=[(x,) for x in pick(B)],
            )
            for fname, f in FORMULAS.items():
                for env in bindings(d):
                    ref, frozen, planned = three(d, f, env)
                    self.assertEqual(
                        (planned, frozen), (ref, ref), (fname, env, d.facts)
                    )
                    n += 1
        self.assertGreater(n, 5000)


def saved_shields():
    import pickle

    base = Path(os.environ.get("RELSHIELD_SHIELD_DIR", "/nonexistent"))
    out = {}
    for cfg in base.glob("*/configuration.json") if base.exists() else ():
        cid = json.loads(cfg.read_text())["id"]
        if (
            cid in ("c1min/C1MIN_A_armed", "c1min/C1MIN_B_armed")
            and (cfg.parent / "shield.pkl").exists()
        ):
            out[cid[-7]] = pickle.loads((cfg.parent / "shield.pkl").read_bytes())
    return out


class SavedShields(unittest.TestCase):
    def test_guards_rebind_no_variable(self):
        shields = saved_shields()
        if not shields:
            self.skipTest(
                "set RELSHIELD_SHIELD_DIR to a run directory with the c1min shields"
            )
        import scaling as S

        for arm, shield in sorted(shields.items()):
            _, guards, _ = shield._representation(S.problem(arm, 1).init[0])
            for name, g in sorted(guards.items()):
                with self.subTest(arm=arm, guard=name):
                    self.assertFalse(rebinds(g))
            self.assertFalse(rebinds(shield.W))

    def test_every_enabled_call(self):
        shields = saved_shields()
        if not shields:
            self.skipTest(
                "set RELSHIELD_SHIELD_DIR to a run directory with the c1min shields"
            )
        import scaling as S
        from relshield.semantics.concrete import Semantics

        for arm, shield in sorted(shields.items()):
            for k in (1, 2, 4):
                prob = S.problem(arm, k)
                d = prob.init[0]
                calls = Semantics(prob.domain).enabled_controllable(d)
                with self.subTest(arm=arm, k=k):
                    self.assertEqual(P.is_winning(shield, d), shield.is_winning(d))
                    frozen = [shield.is_permitted(d, x) for x in calls]
                    self.assertEqual(
                        [P.is_permitted(shield, d, x) for x in calls], frozen
                    )
                    self.assertIn(True, frozen)
                    self.assertIn(False, frozen)
                if k == 1:
                    object.__setattr__(shield, "backend", "reference")
                    try:
                        reference = [shield.is_permitted(d, x) for x in calls]
                    finally:
                        object.__setattr__(shield, "backend", "relational")
                    self.assertEqual(reference, frozen)


if __name__ == "__main__":
    unittest.main()
