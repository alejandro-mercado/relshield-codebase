"""Evaluate shield formulas using selective quantified-variable candidates."""

import types

from relshield.logic.formula import And, Atom, Not, Or
from relshield.query import rangeplan as _frozen
from relshield.runtime import shield as _shield_mod

VERSION = "Selective candidates from antecedent atoms and negated disjuncts"


def _top_level_atoms(g):
    out, stack = [], [g]
    while stack:
        h = stack.pop()
        if isinstance(h, And):
            stack.extend(reversed(h.subs))
        elif isinstance(h, Atom):
            out.append(h)
    return out


def _implication_antecedent_all(f):

    if isinstance(f, Or) and len(f.subs) >= 2:
        negs = [s.sub for s in f.subs if isinstance(s, Not)]
        if not negs:
            return None
        extra = tuple(a for g in negs[1:] for a in _top_level_atoms(g))
        return And((negs[0],) + extra) if extra else negs[0]
    return None


def _clone(fn, ns):
    return types.FunctionType(
        fn.__code__, ns, fn.__name__, fn.__defaults__, fn.__closure__
    )


NAMESPACE = dict(vars(_frozen))
NAMESPACE["_implication_antecedent"] = _implication_antecedent_all
_holds_planned = NAMESPACE["_holds"] = _clone(_frozen._holds, NAMESPACE)
holds = NAMESPACE["holds"] = _clone(_frozen.holds, NAMESPACE)

SHIELD_NAMESPACE = dict(vars(_shield_mod))
SHIELD_NAMESPACE["rangeplan"] = types.SimpleNamespace(**NAMESPACE)
is_permitted = _clone(_shield_mod.SymbolicShield.is_permitted, SHIELD_NAMESPACE)
is_winning = _clone(_shield_mod.SymbolicShield.is_winning, SHIELD_NAMESPACE)
