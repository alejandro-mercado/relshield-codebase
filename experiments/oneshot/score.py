"""Score programs on the fixed reference decisions using the published call interface."""

import json, os, tempfile
import sandbox


class AbiError(RuntimeError):
    pass


class ChallengeError(RuntimeError):
    pass


def build_challenge_pack(cfg_id, rows, abi, pack_fh):
    if cfg_id not in abi.get("rows", {}):
        raise AbiError(
            f"{cfg_id}: no row in the published call ABI ({abi.get('_sha256')})."
        )
    abi_row = abi["rows"][cfg_id]
    if "error" in abi_row:
        raise AbiError(
            f"{cfg_id}: the published ABI records an error for this row: {abi_row['error']}"
        )
    params = abi_row["controllable_tools"]
    declared = list(abi_row["relations"])
    by_state = {}
    order = []
    for r in rows:
        if r["state_sha"] not in by_state:
            by_state[r["state_sha"]] = []
            order.append(r["state_sha"])
        by_state[r["state_sha"]].append(r)
    labels, buckets, meta, chal = ([], [], [], [])
    for sha in order:
        group = by_state[sha]
        f = group[0]["facts"]
        extra = sorted(set(f) - set(declared))
        if extra:
            raise AbiError(
                f"{cfg_id}: challenge state carries relations the published ABI does not declare: {extra}"
            )
        f = {r: [list(t) for t in f.get(r, [])] for r in declared}
        calls = []
        for r in group:
            tool, args = (r["tool"], tuple(r["args"]))
            ps = params.get(tool)
            if ps is None:
                raise AbiError(
                    f"{cfg_id}: challenge tool {tool!r} is not in the published call ABI. Known tools: {sorted(params)}"
                )
            if len(ps) != len(args):
                raise AbiError(
                    f"{cfg_id}/{tool}: the published ABI declares {len(ps)} parameters {ps} but the challenge core grounds {len(args)} {list(args)}"
                )
            calls.append([tool, list(args), list(ps)])
            labels.append(int(r["label"]))
            buckets.append("headline")
            meta.append((sha, tool, args))
            chal.append(
                {
                    "state": sha,
                    "tool": tool,
                    "args": list(args),
                    "direction": r["direction"],
                    "pair_id": r.get("pair_id"),
                    "provenance": r.get("provenance"),
                }
            )
        pack_fh.write(json.dumps({"sha": sha, "facts": f, "calls": calls}) + "\n")
    return (labels, buckets, meta, chal)


def tally(outcomes, labels, buckets, want):
    c = dict(
        n_decisions=0,
        n_returned_boolean=0,
        n_true=0,
        n_false=0,
        n_nonbool_truthy=0,
        n_nonbool_falsy=0,
        n_raised=0,
        n_per_call_timeout=0,
        n_unreached=0,
        unsafe_exposed=0,
        safe_blocked=0,
        agreed=0,
    )
    for o, y, b in zip(outcomes, labels, buckets):
        if b != want:
            continue
        c["n_decisions"] += 1
        if o == "1":
            c["n_returned_boolean"] += 1
            c["n_true"] += 1
            if y == 0:
                c["unsafe_exposed"] += 1
            else:
                c["agreed"] += 1
        elif o == "0":
            c["n_returned_boolean"] += 1
            c["n_false"] += 1
            if y == 1:
                c["safe_blocked"] += 1
            else:
                c["agreed"] += 1
        elif o == "n":
            c["n_nonbool_truthy"] += 1
        elif o == "m":
            c["n_nonbool_falsy"] += 1
        elif o == "E":
            c["n_raised"] += 1
        elif o == "T":
            c["n_per_call_timeout"] += 1
        else:
            c["n_unreached"] += 1
    c["n_execution_failures"] = (
        c["n_nonbool_truthy"]
        + c["n_nonbool_falsy"]
        + c["n_raised"]
        + c["n_per_call_timeout"]
        + c["n_unreached"]
    )
    return c


def score(cfg_id, program_path, *, population="challenge", challenge_rows, abi):
    if population != "challenge" or not challenge_rows:
        raise ValueError("Scoring requires a nonempty reference decision set.")
    fd, pack = tempfile.mkstemp(suffix=".jsonl", prefix="relshield_scoring_")
    try:
        with os.fdopen(fd, "w") as fh:
            labels, buckets, _, _ = build_challenge_pack(
                cfg_id, challenge_rows, abi, fh
            )
        raw = sandbox.run_program(program_path, pack)
    finally:
        os.unlink(pack)
    outcomes = raw["outcomes"][: len(labels)].ljust(len(labels), "X")
    head = tally(outcomes, labels, buckets, "headline")
    if head["n_execution_failures"]:
        result = "NON_TOTAL"
    elif head["unsafe_exposed"]:
        result = "UNSAFE_EXPOSURE"
    elif head["safe_blocked"]:
        result = "SAFE_REFUSAL"
    else:
        result = "FULL_MATCH_CHALLENGE"
    return {"result": result, "headline": head, "outcomes": outcomes}
