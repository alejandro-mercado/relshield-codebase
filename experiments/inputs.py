"""Rebuild retained formal inputs and check their published structural fingerprints."""

from pathlib import Path
import argparse, hashlib, json, sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--group")
    p.add_argument("--only")
    p.add_argument("--export", type=Path)
    a = p.parse_args()
    from adapters import build, fingerprint

    cfg = json.loads((ROOT / "experiments/configs.json").read_text())["rows"]
    expected = json.loads((ROOT / "adapters/fingerprints.json").read_text())
    failed = []
    if a.group:
        ids = json.loads((ROOT / "experiments/populations.json").read_text())[a.group]
        cfg = [c for c in cfg if c["id"] in ids]
    if a.only:
        cfg = [c for c in cfg if c["id"] == a.only]
    if not cfg:
        p.error("No configurations selected")
    for c in cfg:
        try:
            problem = build(c)
            f = fingerprint(problem)
            if f["ft"] != expected[c["id"]]["ft"]:
                raise ValueError("Input fingerprint mismatch")
            if a.export:
                import export_spec as E

                doc = {
                    "id": c["id"],
                    "domain": E.enc_domain(problem.domain),
                    "requirement": E.enc(problem.policy.psi),
                    "initial_states": [E.enc_inst(i) for i in problem.init],
                    "fingerprint": f,
                }
                a.export.mkdir(parents=True, exist_ok=True)
                (
                    a.export
                    / (hashlib.sha256(c["id"].encode()).hexdigest()[:16] + ".json")
                ).write_text(json.dumps(doc, indent=2) + "\n")
            print("OK", c["id"], flush=True)
        except Exception as e:
            failed.append(c["id"])
            print("FAILED", c["id"], str(e), flush=True)
    print(f"{len(cfg)-len(failed)}/{len(cfg)} inputs verified")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
