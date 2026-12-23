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
8. The statements of the chain theorems (CHAIN) of Additional.lean are the fixed texts below
   (hypothesis B7 with the representatives `Chain.rep7`); MdsQ9/Chain/Reps7.lean defines `rep7`
   as REP7_DEF from the 11 lists `rep7W00 … rep7W10`, and these are the word lists of the 11
   representatives in certs/k4.json (whose sha256 the CI checks against certs/MANIFEST.json; the
   exporter checked them against the data set). Likewise for step K5 (hypothesis B6 with
   `Chain.rep6`, MdsQ9/Chain/Reps6.lean: `rep6` from `rep6W00 … rep6W14` and `rep3` from `rep3W`,
   the representatives `n08k2-01 … 15` and the code `n09k3-01` of certs/k5.json), and for step
   K6.1 (hypothesis B5 with `Chain.rep5`, MdsQ9/Chain/Reps5.lean: `rep5` from `rep5W00 … rep5W55`
   and `rep3_6` from `rep3_6W0 … rep3_6W4`, the representatives `n07k2-01 … 56` and the codes
   `n08k3-01 … 05` of certs/k6a.json), and for step K6.2 (MdsQ9/Chain/Reps46.lean: `rep4_6`
   from `rep4_6W0 … rep4_6W2`, each the concatenation of its blocks, the codes `n09k4-01 … 03` of
   certs/k6b.json, whose codes `n08k3` must be those of certs/k6a.json). For step K7 (hypothesis
   H7 with `Chain.rep3_5`, MdsQ9/Chain/Reps35.lean: `rep3_5` from the list literals
   `rep3_5W0 … rep3_5W5`, the codes `n07k3-01 … 06` of certs/k7a.json), and the codes of the
   conclusions `rep4_5` (MdsQ9/Chain/Reps45.lean, `n08k4-01 … 06` of certs/k7a.json and
   certs/k7b.json) and `rep5_5` (MdsQ9/Chain/Reps55.lean, `n09k5-01 … 03` of certs/k7b.json and
   certs/k7n.json): their blocks are packed numbers (`unpackL 32 k P`, `P` a hex literal or
   `jn` of hex chunks of 2^14 bits, MdsQ9/Chain/Forced.lean), decoded here.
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

sys.set_int_max_str_digits(0)  # the certificates of t = 7 hold numbers with > 4300 digits
from pathlib import Path

PLANAR_SHA = "a3e486f53793dc64b211919fcbfab81aee9a81d9288523142ffe499ef35161f6"
ADDITIONAL = ("Additional.lean", [
    "no_code_eleven_t2", "no_code_eleven_t3", "no_code_eleven_t8", "no_code_sphere",
    "radius_n10k6", "radius_n10k5_01", "radius_n10k5_02", "radius_n10k4", "radius_n10k3",
    "isCode_rep7", "radius_t3_of_B7", "no_code_eleven_t4_of_B7",
    "isCode_rep6", "equiv_t3_of_B6", "radius_t4_of_B6", "no_code_eleven_t5_of_B6",
    "isCode_rep5", "equiv_t3_6_of_B5", "equiv_t4_6_of_B5", "radius_t5_6_of_B5",
    "no_code_eleven_t6_of_B5",
    "isCode_rep3_5", "equiv_t4_5_of_H7", "equiv_t5_5_of_H7", "radius_t6_5_of_H7",
    "no_code_eleven_t7_of_H7",
])
RADIUS = {"radius_n10k6": "n10k6-01", "radius_n10k5_01": "n10k5-01",
          "radius_n10k5_02": "n10k5-02", "radius_n10k4": "n10k4-01", "radius_n10k3": "n10k3-01"}
B7 = "(∀ X : Finset (Fin 9 → Fin 9), IsCode X 81 8 → ∃ p < 11, CodeEquiv X (Chain.rep7 p))"
CHAIN = {
    "isCode_rep7": "  ∀ p < 11, IsCode (Chain.rep7 p) 81 8",
    "radius_t3_of_B7": f"  {B7} →\n    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 3) 8 →\n"
                       "      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 6",
    "no_code_eleven_t4_of_B7": f"  {B7} →\n    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 4) 8",
}
B6 = "(∀ X : Finset (Fin 8 → Fin 9), IsCode X 81 7 → ∃ p < 15, CodeEquiv X (Chain.rep6 p))"
CHAIN.update({
    "isCode_rep6": "  ∀ p < 15, IsCode (Chain.rep6 p) 81 7",
    "equiv_t3_of_B6": f"  {B6} →\n    ∀ Y : Finset (Fin 9 → Fin 9), IsCode Y (9 ^ 3) 7 → CodeEquiv Y Chain.rep3",
    "radius_t4_of_B6": f"  {B6} →\n    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 4) 7 →\n"
                       "      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 5",
    "no_code_eleven_t5_of_B6": f"  {B6} →\n    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 5) 7",
})
B5 = "(∀ X : Finset (Fin 7 → Fin 9), IsCode X 81 6 → ∃ p < 56, CodeEquiv X (Chain.rep5 p))"
CHAIN.update({
    "isCode_rep5": "  ∀ p < 56, IsCode (Chain.rep5 p) 81 6",
    "equiv_t3_6_of_B5": f"  {B5} →\n    ∀ Y : Finset (Fin 8 → Fin 9), IsCode Y (9 ^ 3) 6 → "
                        "∃ q < 5, CodeEquiv Y (Chain.rep3_6 q)",
    "equiv_t4_6_of_B5": f"  {B5} →\n    ∀ Z : Finset (Fin 9 → Fin 9), IsCode Z (9 ^ 4) 6 → "
                        "∃ r < 3, CodeEquiv Z (Chain.rep4_6 r)",
    "radius_t5_6_of_B5": f"  {B5} →\n    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 5) 6 →\n"
                         "      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 4",
    "no_code_eleven_t6_of_B5": f"  {B5} →\n    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 6) 6",
})
H7 = "(∀ X : Finset (Fin 7 → Fin 9), IsCode X (9 ^ 3) 5 → ∃ p < 6, CodeEquiv X (Chain.rep3_5 p))"
CHAIN.update({
    "isCode_rep3_5": "  ∀ p < 6, IsCode (Chain.rep3_5 p) 729 5",
    "equiv_t4_5_of_H7": f"  {H7} →\n    ∀ Y : Finset (Fin 8 → Fin 9), IsCode Y (9 ^ 4) 5 → "
                        "∃ q < 6, CodeEquiv Y (Chain.rep4_5 q)",
    "equiv_t5_5_of_H7": f"  {H7} →\n    ∀ Z : Finset (Fin 9 → Fin 9), IsCode Z (9 ^ 5) 5 → "
                        "∃ r < 3, CodeEquiv Z (Chain.rep5_5 r)",
    "radius_t6_5_of_H7": f"  {H7} →\n    ∀ Y : Finset (Fin 10 → Fin 9), IsCode Y (9 ^ 6) 5 →\n"
                         "      ∀ u : Fin 10 → Fin 9, ∃ y ∈ Y, hammingDist u y ≤ 3",
    "no_code_eleven_t7_of_H7": f"  {H7} →\n    ∀ C : Finset (Fin 11 → Fin 9), ¬ IsCode C (9 ^ 7) 5",
})
REP3_5_DEF = "def rep3_5 (r : ℕ) : Finset (Fin 7 → Fin 9) := ofList 7 (rep3_5L.getD r [])"
REP4_5_DEF = "def rep4_5 (r : ℕ) : Finset (Fin 8 → Fin 9) := ofList 8 (rep4_5L.getD r [])"
REP5_5_DEF = "def rep5_5 (r : ℕ) : Finset (Fin 9 → Fin 9) := ofList 9 (rep5_5L.getD r [])"
REP5_DEF = "def rep5 (p : ℕ) : Finset (Fin 7 → Fin 9) := ofList 7 (rep5L.getD p [])"
REP3_6_DEF = "def rep3_6 (q : ℕ) : Finset (Fin 8 → Fin 9) := ofList 8 (rep3_6L.getD q [])"
REP4_6_DEF = "def rep4_6 (r : ℕ) : Finset (Fin 9 → Fin 9) := ofList 9 (rep4_6L.getD r [])"
REP6_DEF = "def rep6 (p : ℕ) : Finset (Fin 8 → Fin 9) := ofList 8 (rep6L.getD p [])"
REP3_DEF = "def rep3 : Finset (Fin 9 → Fin 9) := ofList 9 rep3W"
REP7_DEF = "def rep7 (p : ℕ) : Finset (Fin 9 → Fin 9) := ofList 9 (rep7L.getD p [])"
FILES = ["Challenge.lean", "Solution.lean", "Additional.lean", "MdsQ9/Defs.lean",
         "comparator.json", "tools/pending-theorems.json", "tools/gen_radius.py",
         "MdsQ9/Chain/Reps7.lean", "certs/k4.json", "MdsQ9/Chain/Reps6.lean", "certs/k5.json",
         "MdsQ9/Chain/Reps5.lean", "certs/k6a.json", "MdsQ9/Chain/Reps46.lean", "certs/k6b.json",
         "MdsQ9/Chain/Reps35.lean", "MdsQ9/Chain/Reps45.lean", "MdsQ9/Chain/Reps55.lean",
         "certs/k7a.json", "certs/k7b.json", "certs/k7n.json"]


def packed_num(text):
    """The value of a number literal of a packed list: a hex literal or `(jn [c0, c1, …])`."""
    text = text.strip()
    if re.fullmatch(r"0x[0-9a-f]+", text):
        return int(text, 16)
    m = re.fullmatch(r"\(jn \[(0x[0-9a-f]+(?:,\s*0x[0-9a-f]+)*)\]\)", text, re.S)
    if m is None:
        return None
    return sum(int(c, 16) << (16384 * i) for i, c in enumerate(re.split(r",\s*", m.group(1))))


def packed_words(text, name, nblocks):
    """The words of `name`: the join of the blocks `name_0 … name_<nblocks-1>` (in this order,
    with `++` and parentheses only), each `unpackL 32 k P`; None if the text is not of this form."""
    m = re.search(rf"^def {name} : List ℕ :=\n  ([^\n]*)$", text, re.M)
    if m is None or re.sub(r"[()]", "", m.group(1)).split(" ++ ") != [f"{name}_{b}" for b in range(nblocks)]:
        return None
    words = []
    for b in range(nblocks):
        mb = re.search(rf"^def {name}_{b} : List ℕ :=\n  unpackL 32 (\d+) (.*?)\n\n", text, re.M | re.S)
        if mb is None:
            return None
        k, P = int(mb.group(1)), packed_num(mb.group(2))
        if P is None or P >> (32 * k) != 0:
            return None
        words += [(P >> (32 * i)) & 0xFFFFFFFF for i in range(k)]
    return words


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
    for name, stmt in CHAIN.items():
        if athms.get(name) != stmt:
            errors.append(f"{afile}: statement of {name} is not the fixed text")
    reps_lean = files["MdsQ9/Chain/Reps7.lean"]
    if REP7_DEF not in reps_lean:
        errors.append("Reps7.lean: rep7 is not defined as fixed")
    m = re.search(r"^def rep7L : List \(List ℕ\) := \[(.*?)\]$", reps_lean, re.M)
    if m is None or m.group(1) != ", ".join(f"rep7W{p:02d}" for p in range(11)):
        errors.append("Reps7.lean: rep7L is not [rep7W00, …, rep7W10]")
    k4 = json.loads(files["certs/k4.json"])
    for p, rep in enumerate(k4["reps"]):
        m = re.search(rf"^def rep7W{p:02d} : List ℕ := \[(.*?)\]$", reps_lean, re.M | re.S)
        words = [int(x) for x in m.group(1).replace("\n", " ").replace(",", " ").split()] if m else None
        if words != rep["words"] or rep["id"] != f"n09k2-{p + 1:02d}":
            errors.append(f"Reps7.lean: rep7W{p:02d} differs from {rep['id']} of certs/k4.json")
    reps6 = files["MdsQ9/Chain/Reps6.lean"]
    if REP6_DEF not in reps6:
        errors.append("Reps6.lean: rep6 is not defined as fixed")
    if REP3_DEF not in reps6:
        errors.append("Reps6.lean: rep3 is not defined as fixed")
    m = re.search(r"^def rep6L : List \(List ℕ\) := \[(.*?)\]$", reps6, re.M)
    if m is None or m.group(1) != ", ".join(f"rep6W{p:02d}" for p in range(15)):
        errors.append("Reps6.lean: rep6L is not [rep6W00, …, rep6W14]")
    k5 = json.loads(files["certs/k5.json"])
    named = [(f"rep6W{p:02d}", rep, f"n08k2-{p + 1:02d}") for p, rep in enumerate(k5["reps"])]
    named.append(("rep3W", k5["t3"], "n09k3-01"))
    if len(k5["reps"]) != 15:
        errors.append("certs/k5.json: not 15 representatives")
    for name, rep, rid in named:
        m = re.search(rf"^def {name} : List ℕ := \[(.*?)\]$", reps6, re.M | re.S)
        words = [int(x) for x in m.group(1).replace("\n", " ").replace(",", " ").split()] if m else None
        if words != rep["words"] or rep["id"] != rid:
            errors.append(f"Reps6.lean: {name} differs from {rep['id']} of certs/k5.json")
    reps5 = files["MdsQ9/Chain/Reps5.lean"]
    for d, what in ((REP5_DEF, "rep5"), (REP3_6_DEF, "rep3_6")):
        if d not in reps5:
            errors.append(f"Reps5.lean: {what} is not defined as fixed")
    m = re.search(r"^def rep5L : List \(List ℕ\) := \[(.*?)\]$", reps5, re.M)
    if m is None or m.group(1) != ", ".join(f"rep5W{p:02d}" for p in range(56)):
        errors.append("Reps5.lean: rep5L is not [rep5W00, …, rep5W55]")
    m = re.search(r"^def rep3_6L : List \(List ℕ\) := \[(.*?)\]$", reps5, re.M)
    if m is None or m.group(1) != ", ".join(f"rep3_6W{q}" for q in range(5)):
        errors.append("Reps5.lean: rep3_6L is not [rep3_6W0, …, rep3_6W4]")
    k6 = json.loads(files["certs/k6a.json"])
    if len(k6["reps"]) != 56 or len(k6["t3"]) != 5:
        errors.append("certs/k6a.json: not 56 representatives and 5 codes n08k3")
    named = [(f"rep5W{p:02d}", rep, f"n07k2-{p + 1:02d}") for p, rep in enumerate(k6["reps"])]
    named += [(f"rep3_6W{q}", rep, f"n08k3-{q + 1:02d}") for q, rep in enumerate(k6["t3"])]
    for name, rep, rid in named:
        m = re.search(rf"^def {name} : List ℕ := \[(.*?)\]$", reps5, re.M | re.S)
        words = [int(x) for x in m.group(1).replace("\n", " ").replace(",", " ").split()] if m else None
        if words != rep["words"] or rep["id"] != rid:
            errors.append(f"Reps5.lean: {name} differs from {rep['id']} of certs/k6a.json")
    reps46 = files["MdsQ9/Chain/Reps46.lean"]
    if REP4_6_DEF not in reps46:
        errors.append("Reps46.lean: rep4_6 is not defined as fixed")
    m = re.search(r"^def rep4_6L : List \(List ℕ\) := \[(.*?)\]$", reps46, re.M)
    if m is None or m.group(1) != ", ".join(f"rep4_6W{r}" for r in range(3)):
        errors.append("Reps46.lean: rep4_6L is not [rep4_6W0, rep4_6W1, rep4_6W2]")
    k6b = json.loads(files["certs/k6b.json"])
    if len(k6b["t4"]) != 3 or [c["words"] for c in k6b["t3"]] != [c["words"] for c in k6["t3"]]:
        errors.append("certs/k6b.json: not 3 codes n09k4, or its codes n08k3 differ from k6a")
    for r, rep in enumerate(k6b["t4"]):
        m = re.search(rf"^def rep4_6W{r} : List ℕ := ((?:rep4_6W{r}\d+(?: \+\+ )?)+)$", reps46, re.M)
        words = []
        if m is None:
            words = None
        else:
            for blk in m.group(1).split(" ++ "):
                mb = re.search(rf"^def {blk} : List ℕ := \[(.*?)\]$", reps46, re.M | re.S)
                if mb is None:
                    words = None
                    break
                words += [int(x) for x in mb.group(1).replace("\n", " ").replace(",", " ").split()]
        if words != rep["words"] or rep["id"] != f"n09k4-{r + 1:02d}":
            errors.append(f"Reps46.lean: rep4_6W{r} differs from {rep['id']} of certs/k6b.json")
    reps35 = files["MdsQ9/Chain/Reps35.lean"]
    k7a, k7b, k7n = (json.loads(files[f"certs/{x}.json"]) for x in ("k7a", "k7b", "k7n"))
    if REP3_5_DEF not in reps35:
        errors.append("Reps35.lean: rep3_5 is not defined as fixed")
    m = re.search(r"^def rep3_5L : List \(List ℕ\) := \[(.*?)\]$", reps35, re.M)
    if m is None or m.group(1) != ", ".join(f"rep3_5W{q}" for q in range(6)):
        errors.append("Reps35.lean: rep3_5L is not [rep3_5W0, …, rep3_5W5]")
    if len(k7a["lo"]) != 6:
        errors.append("certs/k7a.json: not 6 codes n07k3")
    for q, rep in enumerate(k7a["lo"]):
        m = re.search(rf"^def rep3_5W{q} : List ℕ := \[(.*?)\]$", reps35, re.M | re.S)
        words = [int(x) for x in m.group(1).replace("\n", " ").replace(",", " ").split()] if m else None
        if words != rep["words"] or rep["id"] != f"n07k3-{q + 1:02d}":
            errors.append(f"Reps35.lean: rep3_5W{q} differs from {rep['id']} of certs/k7a.json")
    for fname, name, n, codes, prefix, other in (
            ("MdsQ9/Chain/Reps45.lean", "rep4_5", 8, k7a["hi"], "n08k4", k7b["lo"]),
            ("MdsQ9/Chain/Reps55.lean", "rep5_5", 9, k7b["hi"], "n09k5", k7n["t5"])):
        text = files[fname]
        nr = len(codes)
        if (REP4_5_DEF if name == "rep4_5" else REP5_5_DEF) not in text:
            errors.append(f"{fname}: {name} is not defined as fixed")
        m = re.search(rf"^def {name}L : List \(List ℕ\) := \[(.*?)\]$", text, re.M)
        if m is None or m.group(1) != ", ".join(f"{name}W{r}" for r in range(nr)):
            errors.append(f"{fname}: {name}L is not [{name}W0, …]")
        if [c["words"] for c in codes] != [c["words"] for c in other]:
            errors.append(f"certs: the codes {prefix} differ between the steps")
        for r, rep in enumerate(codes):
            nb = (len(rep["words"]) + 1023) // 1024
            if packed_words(text, f"{name}W{r}", nb) != rep["words"] or rep["id"] != f"{prefix}-{r + 1:02d}":
                errors.append(f"{fname}: {name}W{r} differs from {rep['id']}")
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
        ("Additional.lean", "→ ∃ p < 11, CodeEquiv X (Chain.rep7 p)) →\n    ∀ C",
         "→ ∃ p < 12, CodeEquiv X (Chain.rep7 p)) →\n    ∀ C"),
        ("Additional.lean", "¬ IsCode C (9 ^ 4) 8", "¬ IsCode C (9 ^ 4) 7"),
        ("Additional.lean", "∃ y ∈ Y, hammingDist u y ≤ 6", "∃ y ∈ Y, hammingDist u y ≤ 7"),
        ("MdsQ9/Chain/Reps7.lean", "ofList 9 (rep7L.getD p [])", "ofList 9 (rep7L.getD (p + 1) [])"),
        ("MdsQ9/Chain/Reps7.lean", "def rep7W03 : List ℕ := [\n    0,", "def rep7W03 : List ℕ := [\n    1,"),
        ("Additional.lean", "→ ∃ p < 15, CodeEquiv X (Chain.rep6 p)) →\n    ∀ C",
         "→ ∃ p < 16, CodeEquiv X (Chain.rep6 p)) →\n    ∀ C"),
        ("Additional.lean", "¬ IsCode C (9 ^ 5) 7", "¬ IsCode C (9 ^ 5) 6"),
        ("Additional.lean", "IsCode Y (9 ^ 3) 7 → CodeEquiv Y Chain.rep3", "IsCode Y (9 ^ 3) 6 → CodeEquiv Y Chain.rep3"),
        ("Additional.lean", "∃ y ∈ Y, hammingDist u y ≤ 5", "∃ y ∈ Y, hammingDist u y ≤ 6"),
        ("Additional.lean", "∀ p < 15, IsCode (Chain.rep6 p) 81 7", "∀ p < 15, IsCode (Chain.rep6 p) 81 6"),
        ("MdsQ9/Chain/Reps6.lean", "ofList 8 (rep6L.getD p [])", "ofList 8 (rep6L.getD (p + 1) [])"),
        ("MdsQ9/Chain/Reps6.lean", "def rep3 : Finset (Fin 9 → Fin 9) := ofList 9 rep3W",
         "def rep3 : Finset (Fin 9 → Fin 9) := ofList 9 rep6W00"),
        ("MdsQ9/Chain/Reps6.lean", "def rep6W03 : List ℕ := [\n    0,", "def rep6W03 : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps6.lean", "def rep3W : List ℕ := [\n    0,", "def rep3W : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps6.lean", "rep6W13, rep6W14]", "rep6W14, rep6W13]"),
        ("Additional.lean", "→ ∃ p < 56, CodeEquiv X (Chain.rep5 p)) →\n    ∀ Y",
         "→ ∃ p < 55, CodeEquiv X (Chain.rep5 p)) →\n    ∀ Y"),
        ("Additional.lean", "∃ q < 5, CodeEquiv Y (Chain.rep3_6 q)", "∃ q < 6, CodeEquiv Y (Chain.rep3_6 q)"),
        ("Additional.lean", "∀ p < 56, IsCode (Chain.rep5 p) 81 6", "∀ p < 56, IsCode (Chain.rep5 p) 81 5"),
        ("MdsQ9/Chain/Reps5.lean", "ofList 7 (rep5L.getD p [])", "ofList 7 (rep5L.getD (p + 1) [])"),
        ("MdsQ9/Chain/Reps5.lean", "ofList 8 (rep3_6L.getD q [])", "ofList 8 (rep3_6L.getD 0 [])"),
        ("MdsQ9/Chain/Reps5.lean", "def rep5W03 : List ℕ := [\n    0,", "def rep5W03 : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps5.lean", "def rep3_6W2 : List ℕ := [\n    0,", "def rep3_6W2 : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps5.lean", "rep5W54, rep5W55]", "rep5W55, rep5W54]"),
        ("MdsQ9/Chain/Reps5.lean", "rep3_6W3, rep3_6W4]", "rep3_6W4, rep3_6W3]"),
        ("Additional.lean", "∃ r < 3, CodeEquiv Z (Chain.rep4_6 r)", "∃ r < 4, CodeEquiv Z (Chain.rep4_6 r)"),
        ("Additional.lean", "IsCode Z (9 ^ 4) 6 →", "IsCode Z (9 ^ 4) 5 →"),
        ("Additional.lean", "∃ y ∈ Y, hammingDist u y ≤ 4", "∃ y ∈ Y, hammingDist u y ≤ 5"),
        ("Additional.lean", "¬ IsCode C (9 ^ 6) 6", "¬ IsCode C (9 ^ 6) 5"),
        ("MdsQ9/Chain/Reps46.lean", "ofList 9 (rep4_6L.getD r [])", "ofList 9 (rep4_6L.getD 0 [])"),
        ("MdsQ9/Chain/Reps46.lean", "def rep4_6W10 : List ℕ := [\n    0,", "def rep4_6W10 : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps46.lean", "rep4_6W1, rep4_6W2]", "rep4_6W2, rep4_6W1]"),
        ("MdsQ9/Chain/Reps46.lean", " ++ rep4_6W26\n", "\n"),
        ("Additional.lean", "∃ q < 6, CodeEquiv Y (Chain.rep4_5 q)", "∃ q < 5, CodeEquiv Y (Chain.rep4_5 q)"),
        ("Additional.lean", "IsCode X (9 ^ 3) 5 → ∃ p < 6", "IsCode X (9 ^ 3) 5 → ∃ p < 5"),
        ("Additional.lean", "hammingDist u y ≤ 3", "hammingDist u y ≤ 4"),
        ("MdsQ9/Chain/Reps35.lean", "ofList 7 (rep3_5L.getD r [])", "ofList 7 (rep3_5L.getD 0 [])"),
        ("MdsQ9/Chain/Reps35.lean", "def rep3_5W2 : List ℕ := [\n    0,", "def rep3_5W2 : List ℕ := [\n    1,"),
        ("MdsQ9/Chain/Reps35.lean", "rep3_5W4, rep3_5W5]", "rep3_5W5, rep3_5W4]"),
        ("MdsQ9/Chain/Reps45.lean", "ofList 8 (rep4_5L.getD r [])", "ofList 8 (rep4_5L.getD 0 [])"),
        ("MdsQ9/Chain/Reps45.lean", " ++ rep4_5W5_6)", ")"),
        ("MdsQ9/Chain/Reps55.lean", "def rep5_5W1_3 : List ℕ :=\n  unpackL 32 1024 (jn [0x",
         "def rep5_5W1_3 : List ℕ :=\n  unpackL 32 1024 (jn [0x1"),
        ("MdsQ9/Chain/Reps55.lean", "rep5_5W1, rep5_5W2]", "rep5_5W2, rep5_5W1]"),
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
