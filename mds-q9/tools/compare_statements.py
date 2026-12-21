#!/usr/bin/env python3
"""Text checks of the statement file of the project mds-q9.

Checks, for the project folder (the parent of this script's folder):

1. Every definition block of Challenge.lean (the paragraphs between `namespace MdsQ9` and the
   docstring of the first theorem) occurs word for word in MdsQ9/Defs.lean, and Defs.lean has no
   further `def`.
2. The 11 planar squares (`planarSquares` in Challenge.lean) are 11 lists of 81 numbers 0..8;
   written as 11 lines of 81 digits (each line ended by a newline) their SHA-256 is PLANAR_SHA,
   and the docstring of `planarSquares` names this SHA.
3. Every theorem of Solution.lean has the same statement text as in Challenge.lean; Solution.lean
   has exactly the theorems of Challenge.lean that are not pending, in the same order.
4. comparator.json names exactly the theorems of Challenge.lean, in order; the pending theorems
   (tools/pending-theorems.json) are among them and are not in Solution.lean.
5. Challenge.lean imports only Mathlib.
6. Additional.lean has exactly the theorems in ADDITIONAL, in order; none of them is in
   Challenge.lean or comparator.json, and Additional.lean imports neither Challenge nor Solution.
7. The statements of the radius theorems (RADIUS) of Additional.lean name exactly the check
   matrices of CODES in tools/gen_radius.py (from which the tables and certificates are
   generated) and the radius m - 1.

--self-test runs the same checks on altered copies held in memory and fails unless every
alteration is detected (negative control). Exit code 0 only if every check passes.
"""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

PLANAR_SHA = "a3e486f53793dc64b211919fcbfab81aee9a81d9288523142ffe499ef35161f6"
ADDITIONAL = ("Additional.lean", [
    "no_code_eleven_t2", "no_code_eleven_t3", "no_code_eleven_t8", "no_code_sphere",
    "radius_n10k6", "radius_n10k5_01", "radius_n10k5_02", "radius_n10k4", "radius_n10k3",
])
RADIUS = {"radius_n10k6": "n10k6-01", "radius_n10k5_01": "n10k5-01",
          "radius_n10k5_02": "n10k5-02", "radius_n10k4": "n10k4-01", "radius_n10k3": "n10k3-01"}
FILES = ["Challenge.lean", "Solution.lean", "Additional.lean", "MdsQ9/Defs.lean",
         "comparator.json", "tools/pending-theorems.json", "tools/gen_radius.py"]


def radius_statement(H):
    m = len(H)
    rows = ",\n       ".join("[" + ", ".join(map(str, r)) + "]" for r in H)
    return (f"  ∀ x : Fin 10 → Fin 9, ∃ c ∈ linCode\n      [{rows}]\n"
            f"      {m}, hammingDist x c ≤ {m - 1}")


def gen_codes(text):
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and [t.id for t in node.targets] == ["CODES"]:
            return {cid: H for _, cid, H in ast.literal_eval(node.value)}
    return {}


def theorems(text):
    """Map theorem name -> statement text (between `theorem name :` and the final `:=`)."""
    out = {}
    for m in re.finditer(r"^theorem (\S+) :\n(.*?) :=(?: by\n  sorry|\n  \S+)\n", text,
                         re.S | re.M):
        out[m.group(1)] = m.group(2)
    return out


def def_blocks(text):
    start = text.index("namespace MdsQ9\n") + len("namespace MdsQ9\n")
    first_thm = text.index("\ntheorem ", start)
    stop = text.rindex("\n/-- ", start, first_thm)
    body = text[start:stop]
    return [p.strip("\n") for p in body.split("\n\n") if p.strip()]


def planar_text(text):
    m = re.search(r"^def planarSquares : List \(List ℕ\) := \[\n(.*?)\]\]\n", text, re.S | re.M)
    if m is None:
        return None, "planarSquares not found"
    squares = re.findall(r"\[([^\[\]]*)", m.group(1) + "]")
    rows = []
    for sq in squares:
        nums = [int(x) for x in re.findall(r"\d+", sq)]
        if len(nums) != 81 or any(x > 8 for x in nums):
            return None, f"a square has {len(nums)} entries or an entry > 8"
        rows.append("".join(map(str, nums)))
    if len(rows) != 11:
        return None, f"{len(rows)} squares, expected 11"
    return "".join(r + "\n" for r in rows), None


def check(files):
    errors = []
    ctext, stext, defs = files["Challenge.lean"], files["Solution.lean"], files["MdsQ9/Defs.lean"]
    imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", ctext, re.M)
    if imports != ["Mathlib"]:
        errors.append(f"Challenge.lean: imports {imports}, expected only Mathlib")
    blocks = def_blocks(ctext)
    for block in blocks:
        if block not in defs:
            errors.append("Challenge.lean: definition block not word for word in Defs.lean: "
                          f"{block.splitlines()[-1][:70]!r}")
    cdefs = re.findall(r"^def (\S+)", "\n".join(blocks), re.M)
    ddefs = re.findall(r"^def (\S+)", defs, re.M)
    if cdefs != ddefs:
        errors.append(f"Defs.lean: definitions {ddefs} differ from Challenge.lean: {cdefs}")
    ptext, perr = planar_text(ctext)
    if perr:
        errors.append("Challenge.lean: " + perr)
    else:
        sha = hashlib.sha256(ptext.encode()).hexdigest()
        if sha != PLANAR_SHA:
            errors.append(f"Challenge.lean: planar squares have SHA-256 {sha}, expected {PLANAR_SHA}")
    if f"`{PLANAR_SHA}`" not in ctext:
        errors.append("Challenge.lean: the docstring of planarSquares does not name PLANAR_SHA")
    pending = json.loads(files["tools/pending-theorems.json"])["pending"]
    cthms, sthms = theorems(ctext), theorems(stext)
    names = json.loads(files["comparator.json"])["theorem_names"]
    if names != ["MdsQ9." + n for n in cthms]:
        errors.append(f"comparator.json: theorem_names {names} differ from Challenge.lean")
    for p in pending:
        if p not in names:
            errors.append(f"pending-theorems.json: {p} not in comparator.json")
    proved = [n for n in cthms if "MdsQ9." + n not in pending]
    if list(sthms) != proved:
        errors.append(f"Solution.lean: theorems {list(sthms)} differ from the proved theorems "
                      f"of Challenge.lean: {proved}")
    for name, stmt in cthms.items():
        if name in sthms and sthms[name] != stmt:
            errors.append(f"Solution.lean: statement of {name} differs from Challenge.lean")
    afile, anames = ADDITIONAL
    athms = theorems(files[afile])
    if list(athms) != anames:
        errors.append(f"{afile}: theorems {list(athms)} differ from {anames}")
    for imp in re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", files[afile], re.M):
        if imp in ("Challenge", "Solution"):
            errors.append(f"{afile}: imports {imp}")
    for name in athms:
        if name in cthms:
            errors.append(f"{afile}: theorem {name} also in Challenge.lean")
        if "MdsQ9." + name in names:
            errors.append(f"comparator.json: names {name} of {afile}")
    codes = gen_codes(files["tools/gen_radius.py"])
    for name, cid in RADIUS.items():
        if cid not in codes:
            errors.append(f"gen_radius.py: CODES has no {cid}")
        elif athms.get(name) != radius_statement(codes[cid]):
            errors.append(f"{afile}: statement of {name} is not the radius statement of {cid}")
    return errors


def self_test(files):
    alterations = [
        ("Challenge.lean", "2 ≤ k → 3 ≤ n - k + 1 →", "2 ≤ k → 2 ≤ n - k + 1 →"),
        ("Challenge.lean", "IsCode C 81 5 →", "IsCode C 81 4 →"),
        ("Challenge.lean", "    8, 1, 4, 6, 2, 7, 3, 5, 0,", "    8, 1, 4, 6, 2, 7, 3, 0, 5,"),
        ("Challenge.lean", "n ≤ 10", "n ≤ 11"),
        ("Challenge.lean", "4 ≤ t → t ≤ 7 →", "4 ≤ t → t ≤ 8 →"),
        ("Solution.lean", "(12 - t)", "(11 - t)"),
        ("comparator.json", '"MdsQ9.mds_q9",\n', ""),
        ("tools/pending-theorems.json", '"MdsQ9.mds_q9"', '"MdsQ9.mds_q9_of_length_eleven"'),
        ("Additional.lean", "theorem no_code_sphere :", "theorem no_code_sphere' :"),
        ("Additional.lean", "public import Mathlib\n", "public import Mathlib\npublic import Solution\n"),
        ("MdsQ9/Defs.lean", "D = C.image fun w j => π j (w (σ j))", "D = C.image fun w j => π j (w j)"),
        ("Challenge.lean", "p < 11 ∧ CodeEquiv", "p < 12 ∧ CodeEquiv"),
        ("Additional.lean", "       [2, 5, 1, 0, 0, 0, 0, 0, 1, 0],",
         "       [2, 5, 2, 0, 0, 0, 0, 0, 1, 0],"),
        ("Additional.lean", "hammingDist x c ≤ 3", "hammingDist x c ≤ 4"),
        ("tools/gen_radius.py", "[8, 3, 1, 5, 7, 0, 0, 0, 0, 1]]),", "[8, 3, 1, 5, 7, 0, 0, 0, 0, 2]]),"),
    ]
    ok = True
    for fname, old, new in alterations:
        altered = dict(files)
        if old not in altered[fname]:
            print(f"SELF-TEST SETUP FAIL: {old!r} not in {fname}")
            ok = False
            continue
        altered[fname] = altered[fname].replace(old, new, 1)
        errs = check(altered)
        print(f"self-test {fname}: {old!r} -> {new!r}: {'detected' if errs else 'NOT DETECTED'}")
        ok = ok and bool(errs)
    return ok


def main(argv):
    root = Path(__file__).resolve().parent.parent
    files = {n: (root / n).read_text(encoding="utf-8") for n in FILES}
    if "--self-test" in argv:
        ok = self_test(files)
        print("self-test: " + ("OK, every alteration detected" if ok else "FAIL"))
        return 0 if ok else 1
    errors = check(files)
    for e in errors:
        print("FAIL " + e)
    print("compare_statements: " + ("OK" if not errors else f"{len(errors)} error(s)"))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
