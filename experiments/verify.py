"""Verify archive integrity, experimental evidence, and table regeneration."""

from pathlib import Path
import argparse, collections, contextlib, gzip, hashlib, io, json, tempfile
import results as R

ROOT = R.ROOT


def verify(manifest=True):
    import synthesis_results as S
    import manuscript_floats as M
    import spec_effort
    import tables

    assert {k: len(v) for k, v in R.POP.items()} == {"main": 41, "extensions": 9}
    assert set(R.CONFIG) == set(R.SYN) == set(sum(R.POP.values(), []))
    expected = [
        ({"symbolic": 38, "finite": 2, "NC": 1}, {"none": 16, "one-step": 24, "NC": 1}),
        (
            {"symbolic": 6, "finite": 3},
            {"none": 1, "one-step": 2, "beyond": 5, "unenforceable": 1},
        ),
        (
            {"symbolic": 20, "finite": 19, "NC": 2},
            {"none": 16, "one-step": 17, "beyond": 1, "unenforceable": 5, "NC": 2},
        ),
        ({"symbolic": 4, "finite": 5}, {"none": 1, "beyond": 6, "unenforceable": 2}),
    ]
    B, A, ABP, ABA = S.scenarios()
    for (scenario, pop), want in zip(
        [(B, "main"), (B, "extensions"), (A, "main"), (A, "extensions")], expected
    ):
        assert (
            tuple(
                dict(collections.Counter(scenario[i][k] for i in R.POP[pop]))
                for k in ("route", "class")
            )
            == want
        )
    for approaches, pop, want in [
        (ABP, "main", (38, 29)),
        (ABA, "main", (20, 29)),
        (ABP, "extensions", (6, 8)),
        (ABA, "extensions", (4, 8)),
    ]:
        assert (
            tuple(
                sum(approaches[i][k][0] == "solved" for i in R.POP[pop])
                for k in ("sym", "fin")
            )
            == want
        )
    for path in (ROOT / "records/scaling/dispute_obligation").glob("*.json"):
        data = json.loads(path.read_text())
        assert data["sizes"] == [1, 2, 3, 4, 5]
        assert [row["k"] for row in data["rows"]] == data["sizes"]
        assert all(row["certified"] for row in data["rows"])
    fingerprints = R.read("adapters/fingerprints.json")
    for i, r in R.SYN.items():
        assert r["input_fingerprint"] == fingerprints[i]["ft"], i
    scores = R.read("records/llm_scores.json")
    gens = [
        json.loads(l)
        for l in gzip.decompress((ROOT / "records/generations.jsonl.gz").read_bytes())
        .decode()
        .splitlines()
    ]
    pop = R.read("experiments/llm_population.json")
    eligible = set(pop["main"] + pop["extensions"])
    assert (
        len(pop["main"]) == 40
        and len(pop["extensions"]) == 7
        and len(gens) == len(scores) == 470
    )
    assert set(pop["main"]) == {i for i in R.POP["main"] if R.route(i) != "NC"}
    key = lambda x: (x["config_id"], x["model"], x["condition"], x["replicate"])
    assert len({key(g) for g in gens}) == 470 and {key(g) for g in gens} == {
        key(g) for g in scores
    }
    assert {g["config_id"] for g in gens} == eligible
    assert {g["study"] for g in gens} == {"reliability"} and {
        g["condition"] for g in gens
    } == {"F-tau"}
    assert set(
        collections.Counter((g["config_id"], g["model"]) for g in gens).values()
    ) == {5}
    prompts = R.read("records/prompts.json")
    assert len(prompts) == 47
    sha = {p["config_id"]: p["sha256"] for p in prompts}
    assert set(sha) == eligible
    for p in prompts:
        data = gzip.decompress((ROOT / p["file"]).read_bytes())
        assert (
            len(data) == p["bytes"] and hashlib.sha256(data).hexdigest() == p["sha256"]
        )
    assert all(g["prompt_sha256"] == sha[g["config_id"]] for g in gens)
    from references import load

    refs = load()
    abi = R.read("records/CALL_ABI.json")["rows"]
    cert = R.read("records/reference_certificates.json")
    assert set(refs) == set(abi) == set(cert) == eligible
    labels = {}
    for cid, rows in refs.items():
        assert (
            cert[cid]["exact_interface_certified"]
            and cert[cid]["input_fingerprint"] == fingerprints[cid]["ft"]
        )
        for r in rows:
            assert r["label"] in (0, 1) and (r["direction"] == "must_allow") == bool(
                r["label"]
            )
            assert r["tool"] in abi[cid]["controllable_tools"] and len(
                r["args"]
            ) == len(abi[cid]["controllable_tools"][r["tool"]])
            k = (cid, r["state_sha"], r["tool"], json.dumps(r["args"], sort_keys=True))
            assert labels.setdefault(k, r["label"]) == r["label"]
    assert all(s["n_decisions"] == len(refs[s["config_id"]]) for s in scores)
    for model, want in [
        ("luna", ["92.0", "72.5", "7.5", "0.0"]),
        ("deepseek", ["87.5", "67.5", "11.0", "0.0"]),
    ]:
        assert tables.metrics(scores, pop["main"], model) == want
    del refs
    with contextlib.redirect_stdout(io.StringIO()):
        inventory = spec_effort.inventory()
    assert inventory == R.read("records/spec_effort.json")
    with tempfile.TemporaryDirectory() as d:
        generated = M.generate(Path(d))
        supplied = ROOT / "tables"
        assert {p.name for p in generated.glob("*.tex")} == {
            p.name for p in supplied.glob("*.tex")
        }
        for p in supplied.glob("*.tex"):
            assert p.read_bytes() == (generated / p.name).read_bytes(), p.name
    if manifest:
        hashes = R.read("MANIFEST.json")["sha256"]
        files = {
            str(p.relative_to(ROOT))
            for p in ROOT.rglob("*")
            if p.is_file()
            and p.name != "MANIFEST.json"
            and not any(
                x.startswith(".")
                or x.endswith(".egg-info")
                or x in ("output", "__pycache__", "build", "dist")
                for x in p.relative_to(ROOT).parts
            )
            and not str(p.relative_to(ROOT)).startswith(
                ("vendor/tau2-bench/", "vendor/WorkBench/", "vendor/appworld/")
            )
        }
        assert files == set(hashes), files ^ set(hashes)
        for name, h in hashes.items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == h, name
    print(
        "Verified: 41 census configurations, 9 extensions, 50 state-preserving-call ablations, 470 LLM programs, and 14 table files."
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--skip-manifest", action="store_true")
    a = p.parse_args()
    verify(not a.skip_manifest)


if __name__ == "__main__":
    main()
