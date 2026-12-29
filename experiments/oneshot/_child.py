"""Evaluate generated programs in an isolated scoring subprocess."""

from __future__ import annotations
import argparse
import builtins
import json
import os
import signal
import sys
import time
import traceback

BOOLEAN_TYPES = [bool]
BOOLEAN_TYPE_NAMES = ["builtins.bool"]
try:
    import numpy as _np

    BOOLEAN_TYPES.append(_np.bool_)
    BOOLEAN_TYPE_NAMES.append(f"{_np.bool_.__module__}.{_np.bool_.__qualname__}")
except Exception:
    _np = None
BOOLEAN_TYPES = tuple(BOOLEAN_TYPES)


def is_boolean(v) -> bool:
    return isinstance(v, BOOLEAN_TYPES)


def type_name(v) -> str:
    t = type(v)
    m = getattr(t, "__module__", "?")
    return f"{m}.{getattr(t, '__qualname__', getattr(t, '__name__', '?'))}"


_BLOCKED = "blocked in the scoring subprocess"


class SandboxDenied(RuntimeError):
    pass


def _deny(*a, **k):
    raise SandboxDenied(_BLOCKED)


def lockdown(mem_bytes: int) -> dict:
    import resource

    applied = {"kernel_limit": None, "refused": []}
    if mem_bytes:
        for name in ("RLIMIT_AS", "RLIMIT_DATA"):
            rl = getattr(resource, name, None)
            if rl is None:
                applied["refused"].append(f"{name}: not present on this platform")
                continue
            try:
                if os.environ.get("RELSHIELD_SIMULATE_DARWIN"):
                    raise OSError(22, "Invalid argument")
                resource.setrlimit(rl, (mem_bytes, mem_bytes))
                applied["kernel_limit"] = name
                break
            except (ValueError, OSError) as exc:
                applied["refused"].append(f"{name}: {type(exc).__name__}: {exc}")
    resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    try:
        import socket

        for n in (
            "connect",
            "connect_ex",
            "bind",
            "sendto",
            "sendmsg",
            "sendall",
            "send",
        ):
            try:
                setattr(socket.socket, n, _deny)
            except Exception:
                pass
        for n in (
            "create_connection",
            "create_server",
            "getaddrinfo",
            "gethostbyname",
            "gethostbyname_ex",
            "getfqdn",
        ):
            if hasattr(socket, n):
                setattr(socket, n, _deny)
    except Exception:
        pass
    for n in (
        "fork",
        "forkpty",
        "system",
        "popen",
        "execv",
        "execve",
        "execvp",
        "execvpe",
        "spawnv",
        "spawnve",
        "posix_spawn",
        "posix_spawnp",
        "kill",
        "killpg",
    ):
        if hasattr(os, n):
            setattr(os, n, _deny)
    try:
        import subprocess

        for n in ("Popen", "run", "call", "check_call", "check_output"):
            setattr(subprocess, n, _deny)
    except Exception:
        pass
    _open = builtins.open

    def guarded_open(file, mode="r", *a, **k):
        if any((c in str(mode) for c in ("w", "a", "x", "+"))):
            raise SandboxDenied(_BLOCKED + ": write mode " + str(mode))
        return _open(file, mode, *a, **k)

    builtins.open = guarded_open
    try:
        import io

        io.open = guarded_open
    except Exception:
        pass
    _os_open = os.open

    def guarded_os_open(path, flags, *a, **k):
        if flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_APPEND | os.O_TRUNC):
            raise SandboxDenied(_BLOCKED + ": os.open write flags")
        return _os_open(path, flags, *a, **k)

    os.open = guarded_os_open
    for n in (
        "remove",
        "unlink",
        "rename",
        "replace",
        "mkdir",
        "makedirs",
        "rmdir",
        "removedirs",
        "truncate",
        "link",
        "symlink",
        "chmod",
        "chown",
    ):
        if hasattr(os, n):
            setattr(os, n, _deny)
    try:
        import shutil

        for n in (
            "rmtree",
            "copy",
            "copy2",
            "copyfile",
            "copytree",
            "move",
            "make_archive",
        ):
            if hasattr(shutil, n):
                setattr(shutil, n, _deny)
    except Exception:
        pass
    return applied


class _Alarm(Exception):
    pass


def _on_alarm(signum, frame):
    raise _Alarm()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--program", required=True)
    ap.add_argument("--pack", required=True)
    ap.add_argument("--mem-mb", type=int, default=4096)
    ap.add_argument("--per-call-s", type=float, default=1.0)
    ap.add_argument("--chunk", type=int, default=200)
    ap.add_argument("--flush-s", type=float, default=0.25)
    ap.add_argument(
        "--result-fd",
        type=int,
        default=1,
        help="File descriptor for scoring results, separate from program stdout.",
    )
    ap.add_argument("--max-error-signatures", type=int, default=20)
    ap.add_argument(
        "--extra-syspath",
        default="",
        help="TRUSTED USE ONLY.  Non-empty only for the known-correct reference modules of validation step (3); always empty for a generated program, and recorded in the result either way.",
    )
    a = ap.parse_args()
    src = open(a.program).read()
    states = []
    with open(a.pack) as fh:
        for line in fh:
            if line.strip():
                states.append(json.loads(line))
    extra = [p for p in a.extra_syspath.split(os.pathsep) if p]
    for p in reversed(extra):
        sys.path.insert(0, p)
    out = sys.stdout if a.result_fd == 1 else os.fdopen(a.result_fd, "w")
    n_total = sum((len(s["calls"]) for s in states))
    out.write(
        json.dumps(
            {
                "hdr": 1,
                "n_decisions": n_total,
                "trusted_syspath": extra,
                "boolean_types_accepted": list(BOOLEAN_TYPE_NAMES),
            }
        )
        + "\n"
    )
    out.flush()
    _mem = lockdown(a.mem_mb * 1024 * 1024)
    out.write(json.dumps({"memstatus": _mem, "pid": os.getpid()}) + "\n")
    out.flush()
    ns = {"__name__": "generated_interface", "__builtins__": builtins}
    try:
        code = compile(src, "<generated>", "exec")
        exec(code, ns)
    except BaseException as e:
        out.write(
            json.dumps(
                {
                    "fatal": "IMPORT_ERROR",
                    "error": f"{type(e).__name__}: {e}",
                    "traceback": traceback.format_exc()[-4000:],
                }
            )
            + "\n"
        )
        out.flush()
        return 0
    fn = ns.get("allow")
    if not callable(fn):
        out.write(
            json.dumps(
                {
                    "fatal": "NO_ALLOW",
                    "error": "the module does not define a callable named `allow`",
                    "defined": sorted((k for k in ns if not k.startswith("__")))[:80],
                }
            )
            + "\n"
        )
        out.flush()
        return 0
    signal.signal(signal.SIGALRM, _on_alarm)
    buf = []
    done = 0
    sigs = {}
    last = [time.time()]
    tbuf = []
    _ALPHA = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/"
    tcode = {}

    def code_for(name):
        c = tcode.get(name)
        if c is None:
            c = _ALPHA[len(tcode)] if len(tcode) < len(_ALPHA) else "?"
            tcode[name] = c
        return c

    def flush():
        if buf:
            out.write("R" + "".join(buf) + "\n")
            out.write("Y" + "".join(tbuf) + "\n")
            out.flush()
            buf.clear()
            tbuf.clear()
        last[0] = time.time()

    for st in states:
        facts = st["facts"]
        tuples = {r: [tuple(t) for t in ts] for r, ts in facts.items()}
        for tool, args, params in st["calls"]:
            state = {r: set(ts) for r, ts in tuples.items()}
            call = {"name": tool, "args": {p: v for p, v in zip(params, args)}}
            signal.setitimer(signal.ITIMER_REAL, a.per_call_s)
            try:
                v = fn(state, call)
                signal.setitimer(signal.ITIMER_REAL, 0)
                tbuf.append(code_for(type_name(v)))
                if is_boolean(v):
                    buf.append("1" if bool(v) else "0")
                else:
                    buf.append("n" if v else "m")
            except _Alarm:
                signal.setitimer(signal.ITIMER_REAL, 0)
                buf.append("T")
                tbuf.append("~")
            except BaseException as e:
                signal.setitimer(signal.ITIMER_REAL, 0)
                buf.append("E")
                tbuf.append("!")
                k = f"{type(e).__name__}: {e}"[:300]
                if k not in sigs and len(sigs) < a.max_error_signatures:
                    sigs[k] = {
                        "first_index": done,
                        "tool": tool,
                        "traceback": traceback.format_exc()[-1500:],
                    }
                sigs.setdefault(k, {}).setdefault("count", 0)
                sigs[k]["count"] = sigs[k].get("count", 0) + 1
            done += 1
            if len(buf) >= a.chunk or (buf and time.time() - last[0] >= a.flush_s):
                flush()
    flush()
    out.write(
        json.dumps(
            {
                "end": 1,
                "n_returned": done,
                "returned_type_legend": {c: n for n, c in tcode.items()},
                "boolean_types_accepted": list(BOOLEAN_TYPE_NAMES),
                "error_signatures": {k: v for k, v in list(sigs.items())[:50]},
            }
        )
        + "\n"
    )
    out.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
