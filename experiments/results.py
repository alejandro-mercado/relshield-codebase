"""Load populations, synthesis evidence, and shield classifications."""

from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((ROOT / name).read_text())


POP = read("experiments/populations.json")
CONFIG = {r["id"]: r for r in read("experiments/configs.json")["rows"]}
SYN = {r["id"]: r for r in read("records/runs/paper/synthesis.json")}
CLASSES = read("records/runs/paper/classes.json")
DOMAINS = ("Telecom", "Airline", "Banking", "AppWorld", "WorkBench")
DOMAIN = read("experiments/domains.json")


def domain(cid):
    return DOMAIN[cid]


def route(cid):
    r = SYN[cid]
    if not r["exact_interface_certified"]:
        return "NC"
    return "symbolic" if r["synthesis_route"] == "GLOBAL_SYMBOLIC" else "finite"


def behavior(cid):
    return CLASSES[cid]["class"] if route(cid) != "NC" else "NC"


def counts(ids):
    from collections import Counter

    return dict(Counter(route(i) for i in ids)), dict(Counter(behavior(i) for i in ids))
