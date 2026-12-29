"""Measure relational schemas, tool interfaces, and declared initial states."""

import json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "relshield/src"), str(ROOT), str(ROOT / "experiments")]


def main():
    from adapters import build
    from ablate import ablate

    configs = {
        c["id"]: c
        for c in json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
    }
    pop = json.loads((ROOT / "experiments/populations.json").read_text())
    out = {}
    for cid in sorted(pop["main"]) + sorted(pop["extensions"]):
        p = build(configs[cid])
        pa = ablate(p)[0]
        out[cid] = {
            "relations": len(p.domain.schema.relations),
            "agent_tools": sum(t.controllable for t in p.domain.tools),
            "agent_tools_ablated": sum(t.controllable for t in pa.domain.tools),
            "env_events": sum(not t.controllable for t in p.domain.tools),
            "integrity": len(p.domain.integrity),
            "psi_id": configs[cid]["psi_id"],
            "initial_states": len(p.init),
            "facts": (
                max(sum(len(v) for v in s.facts.values()) for s in p.init)
                if p.init
                else 0
            ),
        }
        print(cid, out[cid], flush=True)
    Path(sys.argv[1]).write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
