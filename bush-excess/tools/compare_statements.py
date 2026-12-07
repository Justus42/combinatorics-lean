#!/usr/bin/env python3
"""Text comparison of the statement files against their sources.

Checks, for the project folder given as argument (default: the folder of this script's parent):

1. Every definition block of Challenge.lean (docstring, `def`, `section`, `variable`, `end`
   lines) occurs word for word in BushExcess/Defs.lean.
2. The type of every theorem of the statement file equals, up to whitespace, the body of the
   source proposition in Can464/ (the copied statement files of Justus42/open-conjecture-targets,
   ziele/can-464/lean/Can464), or in the directory given with --source. The theorems listed in
   NO_SOURCE have no such proposition (added after the copy); every other theorem must be in MAP.
3. Every theorem of Solution.lean has the same statement text as in the statement file, and the
   two files have the same theorems, in the same order.
4. comparator.json names exactly the theorems of the statement file, in order.
5. The statement file imports only Mathlib.
6. Additional.lean (theorems formalized in this repository, but not included in the registered
   claim set) has exactly the theorems in ADDITIONAL, in order; none of them is in the statement
   file or in comparator.json, and Additional.lean imports neither Challenge nor Solution.
   Its theorems with a source proposition are compared as in 2.

--self-test runs the same checks on altered copies held in memory and fails unless every
alteration is detected (negative control).
Exit code 0 only if every check passes.
"""
import json
import re
import sys
from pathlib import Path

# (statement file, theorem, source file, source proposition)
MAP = [
    ("Challenge.lean", "parity_lemma", "K3CouplingChallenge.lean", "ParityLemma"),
    ("Challenge.lean", "coupling_bound", "K3CouplingChallenge.lean", "CouplingBound"),
    ("Challenge.lean", "theoremA_finite", "K4RestChallenge.lean", "K4FinBound81"),
    ("Challenge.lean", "theoremA_limit", "K4RestChallenge.lean", "K4LimitBound"),
    ("Challenge.lean", "corollaryB", "K4RestChallenge.lean", "K4Corollary"),
    ("Challenge.lean", "theoremD", "DSmallFurediSaneChallenge.lean", "SatzDUnconditional"),
    ("Additional.lean", "triples_lemma", "DSmallChallenge.lean", "TriplesLemma"),
    ("Additional.lean", "theoremD_no_plane", "DSmallFurediSaneChallenge.lean",
     "SatzDNoPlaneUnconditional"),
]
# Theorems without a source proposition in can-464.
NO_SOURCE = [("Additional.lean", "triples_parity_bound")]
PAIRS = [("Challenge.lean", "Solution.lean", "comparator.json")]
# Formalized in this repository, but not included in the registered claim set (not compared by
# Palomar's comparator).
ADDITIONAL = ("Additional.lean", ["triples_lemma", "triples_parity_bound", "theoremD_no_plane"])


def norm(text):
    return " ".join(text.split())


def source_body(text, name):
    m = re.search(r"^def " + re.escape(name) + r" : Prop :=\n(.*?)(?=\n\n|\nend )", text,
                  re.S | re.M)
    return None if m is None else m.group(1)


def theorems(text):
    """Map theorem name -> statement text (between `theorem name :` and the final `:=`)."""
    out = {}
    for m in re.finditer(r"^theorem (\S+) :\n(.*?) :=(?: by\n  sorry|\n  \S+)\n", text,
                         re.S | re.M):
        out[m.group(1)] = m.group(2)
    return out


def def_blocks(text):
    """Definition blocks: paragraphs (separated by blank lines) that contain a `def` or are
    `section`/`variable`/`end` lines, between `universe u v` and the first theorem."""
    start = text.index("universe u v\n") + len("universe u v\n")
    first_thm = text.index("\ntheorem ", start)
    stop = text.rindex("\n/-- ", start, first_thm)
    body = text[start:stop]
    return [p.strip("\n") for p in body.split("\n\n") if p.strip()]


def check(files, source):
    errors = []
    defs = files["BushExcess/Defs.lean"]
    for chal, sol, comp in PAIRS:
        ctext = files[chal]
        imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", ctext, re.M)
        if imports != ["Mathlib"]:
            errors.append(f"{chal}: imports {imports}, expected only Mathlib")
        for block in def_blocks(ctext):
            if block not in defs:
                errors.append(f"{chal}: definition block not word for word in Defs.lean: "
                              f"{block.splitlines()[-1][:70]!r}")
        cthms = theorems(ctext)
        sthms = theorems(files[sol])
        if list(cthms) != list(sthms):
            errors.append(f"{sol}: theorems {list(sthms)} differ from {chal}: {list(cthms)}")
        for name, stmt in cthms.items():
            if name in sthms and sthms[name] != stmt:
                errors.append(f"{sol}: statement of {name} differs from {chal}")
        names = json.loads(files[comp])["theorem_names"]
        if names != ["BushExcess." + n for n in cthms]:
            errors.append(f"{comp}: theorem_names {names} differ from {chal}")
    afile, anames = ADDITIONAL
    athms = theorems(files[afile])
    if list(athms) != anames:
        errors.append(f"{afile}: theorems {list(athms)} differ from {anames}")
    aimports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", files[afile], re.M)
    for imp in aimports:
        if imp in ("Challenge", "Solution"):
            errors.append(f"{afile}: imports {imp}")
    for chal, _, comp in PAIRS:
        names = json.loads(files[comp])["theorem_names"]
        for name in athms:
            if name in theorems(files[chal]):
                errors.append(f"{afile}: theorem {name} also in {chal}")
            if "BushExcess." + name in names:
                errors.append(f"{comp}: names {name} of {afile}")
    known = {(c, n) for c, n, _, _ in MAP} | set(NO_SOURCE)
    for chal in [c for c, _, _ in PAIRS] + [afile]:
        for name in theorems(files[chal]):
            if (chal, name) not in known:
                errors.append(f"{chal}: theorem {name} neither in MAP nor in NO_SOURCE")
    for chal, name in NO_SOURCE:
        if name not in theorems(files[chal]):
            errors.append(f"{chal}: theorem {name} (NO_SOURCE) missing")
        else:
            print(f"ok  {chal}:{name}  (no can-464 source)")
    for chal, name, sfile, sname in MAP:
        cthms = theorems(files[chal])
        if name not in cthms:
            errors.append(f"{chal}: theorem {name} missing")
            continue
        body = source_body(source[sfile], sname)
        if body is None:
            errors.append(f"{sfile}: def {sname} not found")
        elif norm(cthms[name]) != norm(body):
            errors.append(f"{chal}: {name} differs from {sfile}: {sname}")
        else:
            print(f"ok  {chal}:{name}  ==  {sfile}:{sname}")
    return errors


def load(root, source_dir):
    names = ["BushExcess/Defs.lean"] + [x for p in PAIRS for x in p] + [ADDITIONAL[0]]
    files = {n: (root / n).read_text(encoding="utf-8") for n in names}
    source = {s: (source_dir / s).read_text(encoding="utf-8") for _, _, s, _ in MAP}
    return files, source


def self_test(files, source):
    alterations = [
        ("Challenge.lean", "81 ≤ q → Odd q →", "80 ≤ q → Odd q →"),
        ("Additional.lean", "q ^ 3 + 2 * q ≤ N", "q ^ 3 + q ≤ N"),
        ("Additional.lean", "tripleL q ≤ transversalTriples B X", "tripleL q < transversalTriples B X"),
        ("Challenge.lean", "∀ c : T, A i c = u c", "∀ c : T, A i c ≠ u c"),
        ("Challenge.lean", "def tripleL (q : ℕ) : ℕ := (q + 3) / 4", "def tripleL (q : ℕ) : ℕ := (q + 2) / 4"),
        ("Solution.lean", "Odd q → 3 ≤ q → IsCoveringArray", "3 ≤ q → IsCoveringArray"),
        ("comparator.json", '"BushExcess.corollaryB"', '"BushExcess.corollaryC"'),
        ("comparator.json", '"BushExcess.theoremD"\n',
         '"BushExcess.theoremD",\n    "BushExcess.triples_parity_bound"\n'),
        ("Additional.lean", "theorem triples_parity_bound :", "theorem triples_parity_bound' :"),
        ("Additional.lean", "public import Mathlib\n", "public import Mathlib\npublic import Challenge\n"),
        ("comparator.json", '"BushExcess.corollaryB",\n    "BushExcess.theoremD"',
         '"BushExcess.theoremD",\n    "BushExcess.corollaryB"'),
        ("Challenge.lean", "((blockDegree B x : ℤ) - ((q : ℤ) + 1))", "((blockDegree B x : ℤ) - (q : ℤ))"),
    ]
    ok = True
    for fname, old, new in alterations:
        altered = dict(files)
        if old not in altered[fname]:
            print(f"SELF-TEST SETUP FAIL: {old!r} not in {fname}")
            ok = False
            continue
        altered[fname] = altered[fname].replace(old, new, 1)
        errs = check(altered, source)
        print(f"self-test {fname}: {old!r} -> {new!r}: "
              f"{'detected' if errs else 'NOT DETECTED'}")
        ok = ok and bool(errs)
    return ok


def main(argv):
    root = Path(__file__).resolve().parent.parent
    source_dir = root / "Can464"
    args = list(argv)
    if "--source" in args:
        i = args.index("--source")
        source_dir = Path(args[i + 1])
        del args[i:i + 2]
    files, source = load(root, source_dir)
    if "--self-test" in args:
        ok = self_test(files, source)
        print("self-test: " + ("OK, every alteration detected" if ok else "FAIL"))
        return 0 if ok else 1
    errors = check(files, source)
    for e in errors:
        print("FAIL " + e)
    print("compare_statements: " + ("OK" if not errors else f"{len(errors)} error(s)"))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
