#!/usr/bin/env python3
"""Text checks of the statement file of the project diagonal-excess.

Checks, for the project folder (the parent of this script's folder):

1. Every definition block of Challenge.lean (the paragraphs between `namespace DiagonalExcess`
   and the docstring of the first theorem: `universe` and `def` blocks) occurs word for word in
   DiagonalExcess/Defs.lean, and Defs.lean declares nothing further (no other `def`, `structure`,
   `abbrev`, `class`, `inductive`, `instance`, `theorem` or `lemma`).
2. Every theorem of Solution.lean has the same statement text as in Challenge.lean; Solution.lean
   has exactly the theorems of Challenge.lean that are not pending, in the same order, and no
   `sorry`.
3. comparator.json names exactly the theorems of Challenge.lean, in order; the pending theorems
   (tools/pending-theorems.json) are among them and are not in Solution.lean.
4. Challenge.lean imports only Mathlib.
5. The statements of Challenge.lean are the fixed texts of CHALLENGE (D1 to D5 of the build plan),
   so a change of a statement needs a change of this script as well.
6. Additional.lean has exactly the theorems of ADDITIONAL, in order, with the fixed statements
   below (comparison cells from the exact form of B2); none of them is in Challenge.lean or
   comparator.json, and Additional.lean imports neither Challenge nor Solution.
7. The definitions `IsCoveringArray`, `lhsB2`, `dB2` of Defs.lean have the same text as in the
   copied Can464/Challenge.lean (the Lean binding `Iff.rfl`/`rfl` is in DiagonalExcess/Main.lean).

--self-test runs the same checks on altered copies held in memory and fails unless every
alteration is detected (negative control). Exit code 0 only if every check passes.
"""
import json
import re
import sys
from pathlib import Path

NS = "DiagonalExcess"
ADDITIONAL = {
    'ca_4_6_4_ge_278':
        '  ∀ (N : ℕ) (A : Fin N → Fin 6 → Fin 4), IsCoveringArray N 4 6 4 A → 278 ≤ N',
    'ca_5_7_4_ge_1128':
        '  ∀ (N : ℕ) (A : Fin N → Fin 7 → Fin 4), IsCoveringArray N 5 7 4 A → 1128 ≤ N',
    'ca_5_7_5_ge_3295':
        '  ∀ (N : ℕ) (A : Fin N → Fin 7 → Fin 5), IsCoveringArray N 5 7 5 A → 3295 ≤ N',
    'ca_6_8_6_ge_48501':
        '  ∀ (N : ℕ) (A : Fin N → Fin 8 → Fin 6), IsCoveringArray N 6 8 6 A → 48501 ≤ N',
}
CHALLENGE = {
    'b2_bound':
        '  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,\n'
        '    IsCoveringArray N t (t + 2) q A →\n'
        '      q ^ t ≤ N ∧ dB2 t q ≤ (q : ℤ) * lhsB2 t q ((N : ℤ) - (q : ℤ) ^ t)',
    'lhsB2_strictMonoOn':
        '  ∀ (t q : ℕ), 2 ≤ q → q ≤ t → StrictMonoOn (lhsB2 t q) (Set.Ici 0)',
    'excess_ge_fB2':
        '  ∀ (t q N : ℕ), 2 ≤ q → q ≤ t → ∀ A : Fin N → Fin (t + 2) → Fin q,\n'
        '    IsCoveringArray N t (t + 2) q A → fB2 q t ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t',
    'fB2_le_max':
        '  ∀ (q t : ℕ), 2 ≤ q → q ≤ t → fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1)',
    'fB2_at_max':
        '  ∀ (q : ℕ), 2 ≤ q →\n'
        '    fB2 q (2 * q - 2) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1) ∧\n'
        '      fB2 q (2 * q - 1) = ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1)',
    'lower_bound':
        '  ∀ (q r t N : ℕ), 2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →\n'
        '    ∀ A : Fin N → Fin (t + r) → Fin q, IsCoveringArray N t (t + r) q A →\n'
        '      (q : ℤ) ^ t * ((q : ℤ) - 1) ≤ (2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t)',
    'excess_ge_middle':
        '  ∀ (q t N : ℕ), 3 ≤ q → q ≤ t → t ≤ 2 * q - 2 → ∀ A : Fin N → Fin (t + 2) → Fin q,\n'
        '    IsCoveringArray N t (t + 2) q A →\n'
        '      ((t : ℚ) - q + 1) / (3 * (q : ℚ) ^ 2) ≤ ((N : ℚ) - (q : ℚ) ^ t) / (q : ℚ) ^ t',
    'upper_bound':
        '  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →\n'
        '    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧\n'
        '      N * s ^ ((t + 2 * r - 1) * (t + r))\n'
        '          + q ^ (t + r) * ∏ j : Fin (t + r), (s ^ (t + 2 * r - 1) - s ^ (j : ℕ))\n'
        '        ≤ q ^ (t + r) * s ^ ((t + 2 * r - 1) * (t + r))',
    'upper_bound_explicit':
        '  ∀ (K : Type u) [Field K] [Fintype K] (s q t r : ℕ), Fintype.card K = s → q = s + 1 → 1 ≤ r →\n'
        '    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧\n'
        '      (N : ℚ) - (q : ℚ) ^ t ≤\n'
        '        (q : ℚ) ^ t * ((1 + 1 / (s : ℚ)) ^ r * ((s : ℚ) / ((s : ℚ) - 1)) - 1)',
}
DECL_RE = (r"^(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive|instance|theorem|lemma)"
           r"\s+(\S+)")
FILES = ["Challenge.lean", "Solution.lean", "Additional.lean", "DiagonalExcess/Defs.lean",
         "comparator.json", "tools/pending-theorems.json", "Can464/Challenge.lean"]


def theorems(text):
    """Map theorem name -> statement text (between `theorem name :` and the final `:=`)."""
    out = {}
    for m in re.finditer(r"^theorem (\S+) :\n(.*?) :=(?: by\n  sorry|\n  \S+)\n", text,
                         re.S | re.M):
        out[m.group(1)] = m.group(2)
    return out


def def_blocks(text):
    start = text.index(f"namespace {NS}\n") + len(f"namespace {NS}\n")
    first_thm = text.index("\ntheorem ", start)
    stop = text.rindex("\n/-- ", start, first_thm)
    body = text[start:stop]
    return [p.strip("\n") for p in body.split("\n\n") if p.strip()]


def imports(text):
    return re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", text, re.M)


def check(files):
    errors = []
    ctext, stext, defs = files["Challenge.lean"], files["Solution.lean"], files["DiagonalExcess/Defs.lean"]
    if imports(ctext) != ["Mathlib"]:
        errors.append(f"Challenge.lean: imports {imports(ctext)}, expected only Mathlib")
    blocks = def_blocks(ctext)
    for block in blocks:
        if block not in defs:
            errors.append("Challenge.lean: definition block not word for word in Defs.lean: "
                          f"{block.splitlines()[-1][:70]!r}")
    cdefs = re.findall(DECL_RE, "\n".join(blocks), re.M)
    ddefs = re.findall(DECL_RE, defs, re.M)
    if cdefs != ddefs:
        errors.append(f"Defs.lean: definitions {ddefs} differ from Challenge.lean: {cdefs}")
    pending = json.loads(files["tools/pending-theorems.json"])["pending"]
    cthms, sthms = theorems(ctext), theorems(stext)
    if not cthms:
        errors.append("Challenge.lean: no theorem found")
    if list(cthms) != list(CHALLENGE):
        errors.append(f"Challenge.lean: theorems {list(cthms)} differ from {list(CHALLENGE)}")
    for name, stmt in CHALLENGE.items():
        if cthms.get(name) != stmt:
            errors.append(f"Challenge.lean: statement of {name} is not the fixed text")
    names = json.loads(files["comparator.json"])["theorem_names"]
    if names != [f"{NS}." + n for n in cthms]:
        errors.append(f"comparator.json: theorem_names {names} differ from Challenge.lean")
    for p in pending:
        if p not in names:
            errors.append(f"pending-theorems.json: {p} not in comparator.json")
    proved = [n for n in cthms if f"{NS}." + n not in pending]
    if list(sthms) != proved:
        errors.append(f"Solution.lean: theorems {list(sthms)} differ from the proved theorems "
                      f"of Challenge.lean: {proved}")
    if re.search(r"\bsorry\b", stext):
        errors.append("Solution.lean: contains sorry")
    for name, stmt in cthms.items():
        if name in sthms and sthms[name] != stmt:
            errors.append(f"Solution.lean: statement of {name} differs from Challenge.lean")
    athms = theorems(files["Additional.lean"])
    if list(athms) != list(ADDITIONAL):
        errors.append(f"Additional.lean: theorems {list(athms)} differ from {list(ADDITIONAL)}")
    for name, stmt in ADDITIONAL.items():
        if athms.get(name) != stmt:
            errors.append(f"Additional.lean: statement of {name} is not the fixed text")
        if name in cthms or f"{NS}." + name in names:
            errors.append(f"Additional.lean: theorem {name} also in Challenge.lean or comparator.json")
    for imp in imports(files["Additional.lean"]):
        if imp in ("Challenge", "Solution"):
            errors.append(f"Additional.lean: imports {imp}")
    for name in ("IsCoveringArray", "lhsB2", "dB2"):
        block = next((b for b in blocks if re.search(rf"^def {name} ", b, re.M)), None)
        if block is None:
            errors.append(f"Challenge.lean: no definition {name}")
            continue
        code = block[block.index(f"def {name} "):]
        if code not in files["Can464/Challenge.lean"]:
            errors.append(f"Can464/Challenge.lean: definition {name} differs from Challenge.lean")
    return errors


def self_test(files):
    alterations = [
        ("Challenge.lean", "q ^ t ≤ N ∧ dB2 t q ≤", "q ^ t < N ∧ dB2 t q ≤"),
        ("Challenge.lean", "StrictMonoOn (lhsB2 t q) (Set.Ici 0)", "MonotoneOn (lhsB2 t q) (Set.Ici 0)"),
        ("Challenge.lean", "IsCoveringArray N t (t + 2) q A → fB2 q t ≤",
         "IsCoveringArray N t (t + 2) q A → fB2 q (t + 1) ≤"),
        ("Challenge.lean", "fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 1)",
         "fB2 q t ≤ ((q : ℚ) - 1) / (2 * (q : ℚ) ^ 2 - q + 2)"),
        ("Challenge.lean", "fB2 q (2 * q - 1) =", "fB2 q (2 * q) ="),
        ("Challenge.lean", "2 ≤ q → 2 ≤ r → 2 * q - 2 ≤ t →", "2 ≤ q → 2 ≤ r → 2 * q - 3 ≤ t →"),
        ("Challenge.lean", "(2 * (q : ℤ) ^ 2 - q + 1) * ((N : ℤ) - (q : ℤ) ^ t)",
         "(2 * (q : ℤ) ^ 2 - 2 * q + 1) * ((N : ℤ) - (q : ℤ) ^ t)"),
        ("Challenge.lean", "3 ≤ q → q ≤ t → t ≤ 2 * q - 2 →", "3 ≤ q → q ≤ t → t ≤ 2 * q - 1 →"),
        ("Challenge.lean", "/ (3 * (q : ℚ) ^ 2) ≤", "/ (2 * (q : ℚ) ^ 2) ≤"),
        ("Challenge.lean", "Fintype.card K = s → q = s + 1 → 1 ≤ r →\n    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧\n      N * s",
         "Fintype.card K = s → q = s + 2 → 1 ≤ r →\n    ∃ (N : ℕ) (A : Fin N → Fin (t + r) → Fin q), IsCoveringArray N t (t + r) q A ∧\n      N * s"),
        ("Challenge.lean", "(s ^ (t + 2 * r - 1) - s ^ (j : ℕ))", "(s ^ (t + 2 * r) - s ^ (j : ℕ))"),
        ("Challenge.lean", "((1 + 1 / (s : ℚ)) ^ r *", "((1 + 1 / (s : ℚ)) ^ (r - 1) *"),
        ("Challenge.lean", "∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c",
         "∀ u : T → Fin q, ∃ i : Fin N, ∃ c : T, A i c = u c"),
        ("Challenge.lean", "(t : ℤ) * x + ((q : ℤ) * J - n * s) * y - J * r * (s - r)",
         "(t : ℤ) * x + ((q : ℤ) * J - n * s) * y - J * r * (s + r)"),
        ("Challenge.lean", "(q : ℤ) ^ t * ((q : ℤ) - 1) * (((t : ℤ) + 1) - (q : ℤ))",
         "(q : ℤ) ^ t * ((q : ℤ) - 1) * (((t : ℤ) + 2) - (q : ℤ))"),
        ("Challenge.lean", "((q : ℚ) - 1) * ((t : ℚ) + 1 - q) / ((q : ℚ) * ((t + 1).choose 2 : ℕ)",
         "((q : ℚ) - 1) * ((t : ℚ) + 2 - q) / ((q : ℚ) * ((t + 1).choose 2 : ℕ)"),
        ("DiagonalExcess/Defs.lean", "T.card = t →", "T.card ≤ t →"),
        ("DiagonalExcess/Defs.lean", "let r : ℤ := y % s", "let r : ℤ := y % q"),
        ("DiagonalExcess/Defs.lean", "end DiagonalExcess", "def extra : ℕ := 0\n\nend DiagonalExcess"),
        ("Can464/Challenge.lean", "let J : ℤ := ((t + 1).choose 2 : ℕ)", "let J : ℤ := ((t + 2).choose 2 : ℕ)"),
        ("Challenge.lean", "public import Mathlib\n", "public import Mathlib\npublic import Solution\n"),
        ("comparator.json", '"DiagonalExcess.b2_bound",', '"DiagonalExcess.b2_bounds",'),
        ("tools/pending-theorems.json", '"pending": []', '"pending": ["DiagonalExcess.b2_bound"]'),
        ("Solution.lean", "  excess_ge_middle_proof\n", "  sorry\n"),
        ("Solution.lean", "theorem fB2_at_max :", "theorem fB2_at_max' :"),
        ("Solution.lean", "/ (3 * (q : ℚ) ^ 2) ≤", "/ (4 * (q : ℚ) ^ 2) ≤"),
        ("Additional.lean", "→ 3295 ≤ N", "→ 3296 ≤ N"),
        ("Additional.lean", "IsCoveringArray N 6 8 6 A", "IsCoveringArray N 5 8 6 A"),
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
        print(f"self-test {fname}: {old[:60]!r} -> {new[:60]!r}: {'detected' if errs else 'NOT DETECTED'}")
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
