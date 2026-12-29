"""Extract a parseable allow(state, call) program from a recorded completion."""

import ast, re


def extract_program(text: str):
    if not text or not text.strip():
        return (None, "empty completion")
    blocks = re.findall("```(?:python|py)?\\s*\\n(.*?)```", text, re.S)
    cands = []
    if blocks:
        cands.append(max(blocks, key=len))
        cands += [b for b in blocks if b is not cands[0]]
    cands.append(text)
    lines = text.splitlines(keepends=True)
    for i, ln in enumerate(lines):
        if re.match("(import |from |def |class |@|#!)", ln):
            if any(
                (
                    re.match("\\s*[A-Za-z_][A-Za-z0-9_]*\\s*(:[^=]*)?=", l)
                    or re.match("\\s*(import |from |def |class |@)", l)
                    for l in "".join(lines[:i]).splitlines()
                )
            ):
                continue
            cands.append("".join(lines[i:]))
    why = []
    for c in cands:
        try:
            tree = ast.parse(c)
        except SyntaxError as e:
            why.append(f"syntax error: {e.msg}")
            continue
        if any(
            (
                isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                and n.name == "allow"
                for n in tree.body
            )
        ):
            return (c, None)
        why.append("parses but defines no top-level allow()")
    return (None, "; ".join(dict.fromkeys(why))[:200])
