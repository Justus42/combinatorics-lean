#!/usr/bin/env python3
"""Text checks of the statement file of the project laguerre-arcs.

Checks, for the project folder (the parent of this script's folder):

1. Every definition block of Challenge.lean (the paragraphs between `namespace LaguerreArcs` and
   the docstring of the first theorem: `universe`, `def` and `structure` blocks) occurs word for
   word in LaguerreArcs/Defs.lean, and Defs.lean declares nothing further (no other `def`,
   `structure`, `abbrev`, `class`, `inductive`, `instance`, `theorem` or `lemma`).
2. Every theorem of Solution.lean has the same statement text as in Challenge.lean; Solution.lean
   has exactly the theorems of Challenge.lean that are not pending, in the same order, and no
   `sorry`.
3. comparator.json names exactly the theorems of Challenge.lean, in order; the pending theorems
   (tools/pending-theorems.json) are among them and are not in Solution.lean.
4. Challenge.lean imports only Mathlib.
5. The statements of Challenge.lean are the fixed texts of CHALLENGE (Satz K, its two
   corollaries, Satz K for axiomatic Laguerre planes and the MDS-code form), so a change of a
   statement needs a change of this script as well.
6. Additional.lean has exactly the theorems of ADDITIONAL, in order, with the fixed statements
   below (the sanity checks for q = 3 and q = 7 and for the axiomatic definition); none of them is
   in Challenge.lean or comparator.json, and Additional.lean imports neither Challenge nor
   Solution.

--self-test runs the same checks on altered copies held in memory and fails unless every
alteration is detected (negative control). Exit code 0 only if every check passes.
"""
import json
import re
import sys
from pathlib import Path

NS = "LaguerreArcs"
SUM4 = "(Finset.univ.filter fun w : Fin 4 → Fin 3 => ∑ j, w j = 0)"
SUM5 = "(Finset.univ.filter fun w : Fin 5 → Fin 3 => ∑ j, w j = 0)"
RS3 = ("((Finset.univ : Finset (Fin 3 → ZMod 7)).image fun c (j : Fin 8) =>\n"
       "    (ZMod.finEquiv 7).symm\n"
       "      (if j = 7 then c 2 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2))")
RS4 = ("((Finset.univ : Finset (Fin 4 → ZMod 7)).image fun c (j : Fin 8) =>\n"
       "    (ZMod.finEquiv 7).symm\n"
       "      (if j = 7 then c 3 else c 0 + c 1 * ((j : ℕ) : ZMod 7) + c 2 * ((j : ℕ) : ZMod 7) ^ 2 +\n"
       "        c 3 * ((j : ℕ) : ZMod 7) ^ 3))")
ADDITIONAL = {
    "sanity_three": f"  IsOA 3 {SUM4} ∧\n    IsArc {SUM4} ![1, 0, 0, 0]",
    "sanity_oa_four_three": f"  IsOA 4 {SUM5}",
    "sanity_seven_laguerre": f"  IsOA 3 {RS3}",
    "sanity_seven_oa_four": f"  IsOA 4 {RS4}",
    "sanity_three_laguerrePlane":
        "  ∃ L : LaguerrePlane (Fin 4 × Fin 3), L.IsFiniteOfOrder 3 ∧ ∃ A, L.IsArc 4 A",
    "sanity_seven_laguerrePlane": "  ∃ L : LaguerrePlane (Fin 8 × Fin 7), L.IsFiniteOfOrder 7",
}
CHALLENGE = {
    "no_arc": "  ∀ (q : ℕ), Odd q → ∀ (L : Finset (Fin (q + 1) → Fin q)), IsOA 3 L →\n"
              "    ∀ K : Fin (q + 1) → Fin q, IsArc L K → q ≤ 5",
    "no_oa_four": "  ∀ (q : ℕ), Odd q → 7 ≤ q → ∀ C : Finset (Fin (q + 2) → Fin q), ¬ IsOA 4 C",
    "oa_length_le": "  ∀ (q t n : ℕ), Odd q → 7 ≤ q → 4 ≤ t → ∀ C : Finset (Fin n → Fin q), IsOA t C →\n"
                    "    n ≤ q + t - 3",
    "no_arc_laguerrePlane":
        "  ∀ (Point : Type u) (L : LaguerrePlane Point) (q : ℕ), L.IsFiniteOfOrder q → Odd q →\n"
        "    ∀ A : Set Point, L.IsArc (q + 1) A → q ≤ 5",
    "no_mds_code":
        "  ∀ (q : ℕ), Odd q → 7 ≤ q → ¬ ∃ C : Finset (Fin (q + 2) → Fin q), C.card = q ^ 4 ∧\n"
        "    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q - 1 ≤ hammingDist u v",
}
DECL_RE = (r"^(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive|instance|theorem|lemma)"
           r"\s+(\S+)")
FILES = ["Challenge.lean", "Solution.lean", "Additional.lean", "LaguerreArcs/Defs.lean",
         "comparator.json", "tools/pending-theorems.json"]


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
    ctext, stext, defs = files["Challenge.lean"], files["Solution.lean"], files["LaguerreArcs/Defs.lean"]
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
    return errors


def self_test(files):
    alterations = [
        ("Challenge.lean", "Odd q → ∀ (L", "Even q → ∀ (L"),
        ("Challenge.lean", "IsArc L K → q ≤ 5", "IsArc L K → q ≤ 6"),
        ("Challenge.lean", "Odd q → 7 ≤ q → ∀ C", "Odd q → 9 ≤ q → ∀ C"),
        ("Challenge.lean", "¬ IsOA 4 C", "¬ IsOA 5 C"),
        ("Challenge.lean", "n ≤ q + t - 3", "n ≤ q + t - 2"),
        ("Challenge.lean", "∀ w ∈ L, (Finset.univ.filter fun j => w j = K j).card ≤ 3",
         "∀ w ∈ L, (Finset.univ.filter fun j => w j = K j).card ≤ 4"),
        ("LaguerreArcs/Defs.lean", "∃! w, w ∈ C ∧ ∀ j ∈ S, w j = a j",
         "∃ w, w ∈ C ∧ ∀ j ∈ S, w j = a j"),
        ("LaguerreArcs/Defs.lean", "end LaguerreArcs", "def extra : ℕ := 0\n\nend LaguerreArcs"),
        ("Challenge.lean", "public import Mathlib\n", "public import Mathlib\npublic import Solution\n"),
        ("comparator.json", '"LaguerreArcs.no_arc",', '"LaguerreArcs.no_arcs",'),
        ("tools/pending-theorems.json", '"pending": []', '"pending": ["LaguerreArcs.no_arc"]'),
        ("Solution.lean", "  satz_k\n", "  sorry\n"),
        ("Solution.lean", "theorem oa_length_le :", "theorem oa_length_le' :"),
        ("Additional.lean", "![1, 0, 0, 0]", "![1, 1, 0, 0]"),
        ("Additional.lean", "IsOA 4 (Finset.univ.filter fun w : Fin 5", "IsOA 3 (Finset.univ.filter fun w : Fin 5"),
        # Satz K for axiomatic Laguerre planes and the MDS form
        ("Challenge.lean", "L.IsArc (q + 1) A → q ≤ 5", "L.IsArc (q + 2) A → q ≤ 5"),
        ("Challenge.lean", "L.IsFiniteOfOrder q → Odd q →", "L.IsFiniteOfOrder q → q ≠ 0 →"),
        ("Challenge.lean", "C.card = q ^ 4 ∧", "C.card = q ^ 3 ∧"),
        ("Challenge.lean", "q - 1 ≤ hammingDist u v", "q - 2 ≤ hammingDist u v"),
        ("Challenge.lean", "(L.generator p).encard = q", "(L.generator p).encard = q + 1"),
        ("Challenge.lean", "universe u\n", "universe u v\n"),
        ("LaguerreArcs/Defs.lean", "∃! c, c ∈ circles ∧ p₁ ∈ c ∧ p₂ ∈ c ∧ p₃ ∈ c",
         "∃ c, c ∈ circles ∧ p₁ ∈ c ∧ p₂ ∈ c ∧ p₃ ∈ c"),
        ("LaguerreArcs/Defs.lean", "r ∈ d ∧ c ∩ d = {p}", "r ∈ d ∧ c ∩ d ⊆ {p}"),
        ("LaguerreArcs/Defs.lean", "∃! r, Par p r ∧ r ∈ c", "∃ r, Par p r ∧ r ∈ c"),
        ("LaguerreArcs/Defs.lean", "3 ≤ c.encard ∧ ∃ p, p ∉ c", "2 ≤ c.encard ∧ ∃ p, p ∉ c"),
        ("LaguerreArcs/Defs.lean", "(c ∩ A).encard ≤ 3", "(c ∩ A).encard ≤ 4"),
        ("LaguerreArcs/Defs.lean", "A.Pairwise (fun p r => ¬ L.Par p r)", "A.Pairwise (fun p r => p ≠ r)"),
        ("LaguerreArcs/Defs.lean", "end LaguerreArcs",
         "structure Extra where\n  x : ℕ\n\nend LaguerreArcs"),
        ("comparator.json", '"LaguerreArcs.no_mds_code"', '"LaguerreArcs.no_mds_codes"'),
        ("Solution.lean", "  no_mds_code_proof\n", "  sorry\n"),
        ("Solution.lean", "C.card = q ^ 4 ∧", "C.card = q ^ 5 ∧"),
        ("Additional.lean", "IsOA 4 ((Finset.univ : Finset (Fin 4 → ZMod 7))",
         "IsOA 3 ((Finset.univ : Finset (Fin 4 → ZMod 7))"),
        ("Additional.lean", "c 3 * ((j : ℕ) : ZMod 7) ^ 3", "c 3 * ((j : ℕ) : ZMod 7) ^ 4"),
        ("Additional.lean", "L.IsFiniteOfOrder 3 ∧ ∃ A, L.IsArc 4 A",
         "L.IsFiniteOfOrder 3 ∧ ∃ A, L.IsArc 3 A"),
        ("Additional.lean", "L.IsFiniteOfOrder 7 :=", "L.IsFiniteOfOrder 8 :="),
    ]
    if "theorem no_arc :" in files["Solution.lean"]:
        alterations.append(("Solution.lean", "IsArc L K → q ≤ 5", "IsArc L K → q ≤ 6"))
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
