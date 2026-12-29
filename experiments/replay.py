"""Execute archived LLM programs on the fixed reference decisions."""

from pathlib import Path
import argparse, collections, concurrent.futures, gzip, hashlib, json, sys, tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments/oneshot"))
import score
from rescore import extract_program


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--limit", type=int)
    p.add_argument("--out", type=Path, default=ROOT / "output/llm_scores.json")
    a = p.parse_args()
    scratch = ROOT / "output/replay_scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    tempfile.tempdir = str(scratch)
    gens = [
        json.loads(l)
        for l in gzip.decompress((ROOT / "records/generations.jsonl.gz").read_bytes())
        .decode()
        .splitlines()
    ]
    from references import load

    refs = load()
    abi = json.loads((ROOT / "records/CALL_ABI.json").read_text())

    def evaluate(g):
        r = {
            k: g[k]
            for k in [
                "model",
                "study",
                "replicate",
                "config_id",
                "condition",
                "finish_reason",
                "prompt_sha256",
            ]
        }
        code, reason = extract_program(g["text"])
        if code is None:
            r.update(
                result=(
                    "TRUNCATED_NON_TOTAL"
                    if g["finish_reason"] == "length"
                    else "NO_PROGRAM"
                ),
                safe_blocked=0,
                unsafe_exposed=0,
                execution_failures=0,
                n_decisions=len(refs[g["config_id"]]),
            )
            return r
        with tempfile.TemporaryDirectory(prefix="relshield_program_") as d:
            f = Path(d) / "program.py"
            f.write_text(code)
            s = score.score(
                g["config_id"],
                str(f),
                population="challenge",
                challenge_rows=refs[g["config_id"]],
                abi=abi,
            )
        h = s["headline"]
        r.update(
            result=s["result"],
            safe_blocked=h["safe_blocked"],
            unsafe_exposed=h["unsafe_exposed"],
            execution_failures=h["n_execution_failures"],
            n_decisions=h["n_decisions"],
            outcomes=s["outcomes"],
            program_sha256=hashlib.sha256(code.encode()).hexdigest(),
        )
        return r

    chosen = gens if a.limit is None else gens[: a.limit]
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        futures = [pool.submit(evaluate, g) for g in chosen]
        for f in concurrent.futures.as_completed(futures):
            results.append(f.result())
            if len(results) % 50 == 0:
                print(f"{len(results)}/{len(chosen)} programs scored", flush=True)
    results.sort(
        key=lambda x: (
            x["study"],
            x["model"],
            x["config_id"],
            x["condition"],
            x["replicate"],
        )
    )
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Wrote {len(results)} scores to {a.out}")


if __name__ == "__main__":
    main()
