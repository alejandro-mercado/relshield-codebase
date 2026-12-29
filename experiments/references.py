"""Implement references for RelShield."""

from pathlib import Path
import collections, gzip, json

ROOT = Path(__file__).resolve().parents[1]


def load():
    data = json.loads(
        gzip.decompress((ROOT / "records/reference_decisions.json.gz").read_bytes())
    )
    refs = collections.defaultdict(list)
    for r in data["rows"]:
        refs[r["config_id"]].append(
            dict(r, facts=data["states"][r["config_id"]][r["state_sha"]])
        )
    return refs
