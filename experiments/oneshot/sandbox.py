"""Execute generated programs with process, memory, and time limits."""

from __future__ import annotations
import collections
import json
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHILD = HERE / "_child.py"
DEFAULTS = dict(mem_mb=4096, per_call_s=1.0, wall_s=900.0, chunk=200)
MIN_MEM_MB = 4096


def run_program(
    program_path: str,
    pack_path: str,
    *,
    mem_mb=None,
    per_call_s=None,
    wall_s=None,
    chunk=None,
    extra_syspath="",
    python=None,
) -> dict:
    mem_mb = DEFAULTS["mem_mb"] if mem_mb is None else mem_mb
    if mem_mb < MIN_MEM_MB:
        raise ValueError(
            f"the memory floor is frozen at {MIN_MEM_MB} MB ; refusing {mem_mb} MB. Below ~4 GB an OpenBLAS/import abort masquerades as model non-totality."
        )
    per_call_s = DEFAULTS["per_call_s"] if per_call_s is None else per_call_s
    wall_s = DEFAULTS["wall_s"] if wall_s is None else wall_s
    chunk = DEFAULTS["chunk"] if chunk is None else chunk
    cmd = [
        python or sys.executable,
        "-I",
        str(CHILD),
        "--program",
        str(program_path),
        "--pack",
        str(pack_path),
        "--mem-mb",
        str(mem_mb),
        "--per-call-s",
        str(per_call_s),
        "--chunk",
        str(chunk),
    ]
    if extra_syspath:
        cmd += ["--extra-syspath", extra_syspath]
    env = {
        "PATH": "/usr/bin:/bin",
        "LC_ALL": "C",
        "HOME": "/nonexistent",
        "PYTHONHASHSEED": "0",
    }
    if extra_syspath:
        env["PATH"] = os.environ.get("PATH", env["PATH"])
        env["HOME"] = os.environ.get("HOME", env["HOME"])
    if os.environ.get("RELSHIELD_SIMULATE_DARWIN"):
        env["RELSHIELD_SIMULATE_DARWIN"] = os.environ["RELSHIELD_SIMULATE_DARWIN"]
    rfd, wfd = os.pipe()
    cmd += ["--result-fd", str(wfd)]
    t0 = time.time()
    p = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
        start_new_session=True,
        text=True,
        bufsize=1,
        pass_fds=(wfd,),
    )
    os.close(wfd)
    result = os.fdopen(rfd, "r")
    mem_state = {
        "kernel_limit": None,
        "watchdog": False,
        "killed_by_watchdog": False,
        "peak_rss_kb": 0,
        "refused": [],
    }

    def _rss_kb(pid):
        try:
            r = subprocess.run(
                ["ps", "-o", "rss=", "-p", str(pid)],
                capture_output=True,
                text=True,
                timeout=5,
            )
            return int(r.stdout.strip() or 0)
        except Exception:
            return 0

    def _watch():
        limit_kb = mem_mb * 1024
        while p.poll() is None:
            rss = _rss_kb(p.pid)
            if rss > mem_state["peak_rss_kb"]:
                mem_state["peak_rss_kb"] = rss
            if rss and rss > limit_kb:
                mem_state["killed_by_watchdog"] = True
                try:
                    os.killpg(os.getpgid(p.pid), signal.SIGKILL)
                except Exception:
                    p.kill()
                return
            time.sleep(0.2)

    sinks = {
        "stdout": collections.deque(maxlen=16),
        "stderr": collections.deque(maxlen=16),
        "stdout_bytes": [0],
        "stderr_bytes": [0],
    }

    def _drain(stream, key):
        try:
            while True:
                blk = stream.read(65536)
                if not blk:
                    break
                sinks[key + "_bytes"][0] += len(blk)
                sinks[key].append(blk)
        except Exception:
            pass

    threads = [
        threading.Thread(target=_drain, args=(p.stdout, "stdout"), daemon=True),
        threading.Thread(target=_drain, args=(p.stderr, "stderr"), daemon=True),
    ]
    for t in threads:
        t.start()
    chars, hdr, end, fatal = ([], None, None, None)
    tchars = []
    killed = False
    deadline = t0 + wall_s
    try:
        while True:
            remaining = deadline - time.time()
            if remaining <= 0:
                killed = True
                break
            line = _readline_with_deadline(p, result, deadline)
            if line is None:
                killed = True
                break
            if line == "":
                break
            line = line.rstrip("\n")
            if not line:
                continue
            if line[0] == "R":
                chars.append(line[1:])
            elif line[0] == "Y":
                tchars.append(line[1:])
            else:
                try:
                    d = json.loads(line)
                except Exception:
                    continue
                if "memstatus" in d:
                    ms = d["memstatus"] or {}
                    mem_state["kernel_limit"] = ms.get("kernel_limit")
                    mem_state["refused"] = ms.get("refused", [])
                    if not ms.get("kernel_limit"):
                        mem_state["watchdog"] = True
                        threading.Thread(target=_watch, daemon=True).start()
                    continue
                if d.get("hdr"):
                    hdr = d
                elif d.get("end"):
                    end = d
                elif d.get("fatal"):
                    fatal = d
    finally:
        if p.poll() is None:
            try:
                os.killpg(os.getpgid(p.pid), signal.SIGKILL)
            except Exception:
                pass
        p.wait()
        for t in threads:
            t.join(timeout=2.0)
        try:
            result.close()
        except Exception:
            pass
        err = "".join(sinks["stderr"])
        childout = "".join(sinks["stdout"])
    wall = time.time() - t0
    return {
        "outcomes": "".join(chars),
        "returned_types": "".join(tchars),
        "header": hdr,
        "end": end,
        "fatal": fatal,
        "killed_on_wall_clock": killed,
        "returncode": p.returncode,
        "stderr_tail": (err or "")[-4000:],
        "child_stdout_tail": (childout or "")[-2000:],
        "child_stderr_bytes": sinks["stderr_bytes"][0],
        "child_stdout_bytes": sinks["stdout_bytes"][0],
        "wall_s": round(wall, 2),
        "memory_cap": {
            "requested_mb": mem_mb,
            "kernel_limit": mem_state["kernel_limit"],
            "watchdog": mem_state["watchdog"],
            "killed_by_watchdog": mem_state["killed_by_watchdog"],
            "peak_rss_kb": mem_state["peak_rss_kb"],
            "kernel_refusals": mem_state["refused"],
            "enforced": bool(mem_state["kernel_limit"] or mem_state["watchdog"]),
            "_what": "Which mechanism enforced the memory cap. RLIMIT_AS on Linux; a parent-side resident-memory watchdog where the kernel refuses it. If NEITHER applied, the run is a HARNESS condition and its outcomes are not a verdict about the generated program.",
        },
        "limits": {
            "mem_mb": mem_mb,
            "per_call_s": per_call_s,
            "wall_s": wall_s,
            "trusted_syspath": extra_syspath or None,
        },
    }


def _readline_with_deadline(p, result, deadline):
    import select

    while True:
        remaining = deadline - time.time()
        if remaining <= 0:
            return None
        r, _, _ = select.select([result], [], [], min(remaining, 0.5))
        if r:
            return result.readline()
        if p.poll() is not None:
            return result.readline()


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("program")
    ap.add_argument("pack")
    ap.add_argument("--mem-mb", type=int, default=DEFAULTS["mem_mb"])
    ap.add_argument("--per-call-s", type=float, default=DEFAULTS["per_call_s"])
    ap.add_argument("--wall-s", type=float, default=DEFAULTS["wall_s"])
    a = ap.parse_args()
    r = run_program(
        a.program, a.pack, mem_mb=a.mem_mb, per_call_s=a.per_call_s, wall_s=a.wall_s
    )
    r["outcomes"] = r["outcomes"][:200] + ("..." if len(r["outcomes"]) > 200 else "")
    print(json.dumps(r, indent=1))
