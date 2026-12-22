#!/usr/bin/env python3
"""Generate the certificate modules of the chain (stage 3), deterministically.

Input: certs/k4.json, certs/k5.json and certs/k6a.json, exported by covering-arrays-theory/scripts/fernziel/lean_export/export.py
and imported by tools/import_certs.py (its sha256 is checked against certs/MANIFEST.json).

Step K4 (no (11, 9^4, 8)_9 code under the classification of 7-MOLS(9)) writes

  MdsQ9/Chain/Reps7.lean      the 11 representatives n09k2-01 … n09k2-11 (part of the statement
                              `no_code_t4_of_B7`, through its hypothesis);
  MdsQ9/Cert/K4/C<pp>.lean    candidate set of species p: tables for the depth-first checker of
                              MdsQ9/Chain/Cand.lean and the list of candidates;
  MdsQ9/Cert/K4/Color.lean    packed words and colors of the 648 candidates of n09k2-01, the
                              rainbow and the propagation (MdsQ9/Chain/Color.lean);
  MdsQ9/Cert/K4/Iso.lean      the isomorphism certificate n10k3-01 -> Y_g (MdsQ9/Chain/Iso.lean).

Step K5 (no (11, 9^5, 7)_9 code under the classification of 6-MOLS(9)) writes

  MdsQ9/Chain/Reps6.lean      the 15 representatives n08k2-01 … n08k2-15 (hypothesis B6 of
                              `no_code_t5_of_B6`) and the code n09k3-01 (`rep3`);
  MdsQ9/Cert/K5/C<pp>.lean    candidates of length 8 of species p (MdsQ9/Chain/CandN.lean), in
                              81 buckets;
  MdsQ9/Cert/K5/U03.lean      n08k2-04: a pattern of 3 columns hit by no candidate;
  MdsQ9/Cert/K5/U01.lean      n08k2-02: search tree of the union cover, 2 solutions
                              (MdsQ9/Chain/Cover.lean, `union_sols`);
  MdsQ9/Cert/K5/S<i>.lean     solution i: layer search tree, the 8 layers, the classes, and the
                              isomorphism n09k3-01 -> Y_g (`layers_iso`, MdsQ9/Chain/IsoN.lean);
  MdsQ9/Cert/K5/C3.lean       the 5832 candidates of length 9 of n09k3-01;
  MdsQ9/Cert/K5/L3.lean, L3s<i>.lean, I3.lean
                              K5.2: layer search tree (root, 8 subtrees), the layers, and the
                              isomorphism n10k4-01 = linCode K53.H 6 -> Y_g.

Step K6.1 (every (8, 9^3, 6)_9 code is equivalent to one of n08k3-01 … 05 under the
classification of 5-MOLS(9)) writes

  MdsQ9/Chain/Reps5.lean      the 56 representatives n07k2-01 … 56 (hypothesis B5 of
                              `equiv_t3_6_of_B5`) and the five codes n08k3-01 … 05 (`rep3_6`);
  MdsQ9/Chain/Reps5Ok.lean    the representatives are codes; card of `rep3_6 q`;
  MdsQ9/Cert/K6/C<pp>.lean    candidates of length 7 of species p, in the order of the
                              depth-first search (MdsQ9/Chain/CandS.lean);
  MdsQ9/Cert/K6/U<pp>.lean    search tree of the union cover (patterns of 3 columns missed by
                              the representative); trees with more than SPLIT6 records keep the
                              children of the root in U<pp>s<i>.lean; with no solution the
                              theorem `equiv` holds vacuously;
  MdsQ9/Cert/K6/S<pp>_<i>.lean
                              solution i: layer search tree, the 8 layers, the isomorphism
                              n08k3-<q+1> -> Y_g;
  MdsQ9/Cert/K6/E<pp>.lean    the theorem `equiv` of a species with solutions;
  MdsQ9/Cert/K6/All.lean      all 56 species.

All finite facts are proved by `decide +kernel`. Before writing, the script simulates every
checker on the data (same arithmetic as the Lean definitions).

Usage: gen_chain.py [--check]. With --check the files are compared byte for byte with the files
on disk (exit code 1 on any difference).
"""
import hashlib
import itertools
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PER_LINE = 8
sys.set_int_max_str_digits(10000000)

HEADER = """/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
"""


def dgt(e, j):
    return e // 9 ** j % 9


def agr(a, b):
    return sum(dgt(a, j) == dgt(b, j) for j in range(9))


def nums(xs, indent="    ", per=PER_LINE):
    if not xs:
        return "[]"
    lines = [indent + ", ".join(str(x) for x in xs[a:a + per]) for a in range(0, len(xs), per)]
    return "[\n" + ",\n".join(lines) + "]"


def pack(xs, bits):
    return sum(x << (bits * i) for i, x in enumerate(xs))


def load():
    man = json.loads((ROOT / "certs/MANIFEST.json").read_text())
    raw = (ROOT / "certs/k4.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == man["files"]["k4.json"]["sha256"], "k4.json sha256"
    return json.loads(raw)


# ---------------------------------------------------------------- simulation of the checkers

def sim_dfs(R, L):
    rows = [[sum(8 ** i for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)]
            for j in range(9)]
    top = sum(4 * 8 ** i for i in range(len(R)))
    root = sum(8 ** i for i in range(len(R)))
    Ls = set(L)
    leaves = []

    def rec(j, p, e, S):
        if j == 9:
            assert e in Ls
            leaves.append(e)
            return
        for v in range(9):
            S2 = S + rows[j][v]
            if S2 & top == 0:
                rec(j + 1, 9 * p, e + p * v, S2)

    rec(0, 1, 0, root)
    assert sorted(leaves) == sorted(L)
    return rows, top, root


def sim_color(PW, PG, N, rb, steps):
    slot = lambda P, B, v: (P >> (B * v)) % 2 ** B
    confl = lambda a, b: 2 <= agr(a, b) <= 8
    assert len(rb) == 8
    for a in range(8):
        assert slot(PG, 4, rb[a]) == a + 1 and rb[a] < N
        for b in range(8):
            assert a == b or confl(slot(PW, 32, rb[a]), slot(PW, 32, rb[b]))
    D = 0
    for r in rb:
        D |= 1 << r
    for v, ws in steps:
        c = slot(PG, 4, v)
        assert v < N and not (D >> v) & 1 and 1 <= c <= 8
        assert all((D >> w) & 1 and confl(slot(PW, 32, v), slot(PW, 32, w)) for w in ws)
        assert all(k == c or any(slot(PG, 4, w) == k for w in ws) for k in range(1, 9))
        D |= 1 << v
    assert D == 2 ** N - 1


def is_perm(l, n):
    return sorted(x % n for x in l[:n]) == list(range(n)) and len(l) == n


# ---------------------------------------------------------------- files

def reps_file(reps):
    defs = []
    for p, r in enumerate(reps):
        defs.append(f"""/-- `{r['id']}` (data set `data/mds_q9`, `sha256_words = {r['sha256_words']}`). -/
def rep7W{p:02d} : List ℕ := {nums(r['words'])}
""")
    names = ", ".join(f"rep7W{p:02d}" for p in range(len(reps)))
    return HEADER + f"""module

public import MdsQ9.Chain.Words

/-!
# The 11 species of 7-MOLS(9) (generated by `tools/gen_chain.py`, do not edit)

Representatives `n09k2-01 … n09k2-11` of the data set `data/mds_q9` of `covering-arrays-theory`:
codes of length 9 with 81 words and minimum distance 8, as word numbers `∑ j, 9^j w_j`
(`MdsQ9/Chain/Words.lean`), sorted. The hypothesis of `no_code_t4_of_B7` says that every such
code is equivalent to one of them. `isCode_rep7` checks that they are such codes.
-/

@[expose] public section

namespace MdsQ9.Chain

""" + "\n".join(defs) + f"""
/-- The word lists of the representatives. -/
def rep7L : List (List ℕ) := [{names}]

/-- Representative `p` of the 7-MOLS(9), `p < 11`. -/
def rep7 (p : ℕ) : Finset (Fin 9 → Fin 9) := ofList 9 (rep7L.getD p [])

end MdsQ9.Chain
"""


def cand_file(p, rep, L, rows, top, root):
    rowtxt = "[" + ",\n    ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows) + "]"
    return HEADER + f"""module

public import MdsQ9.Chain.Cand
public import MdsQ9.Chain.Reps7

/-!
# K4.1, species `{rep['id']}`: candidate set (generated by `tools/gen_chain.py`, do not edit)

All words of length 9 that agree with every word of `{rep['id']}` in at most 2 coordinates:
{len(L)} words. Checker: `MdsQ9/Chain/Cand.lean`.
-/

@[expose] public section

namespace MdsQ9.Cert.K4.C{p:02d}

open MdsQ9.Chain

/-- Tables `tabOf rep7W{p:02d} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {rowtxt}

/-- `topOf rep7W{p:02d}`. -/
def TOP : ℕ :=
  {top}

/-- `rootOf rep7W{p:02d}`. -/
def S0 : ℕ :=
  {root}

/-- The candidates. -/
def L : List ℕ := {nums(L)}

theorem len : L.length = {len(L)} := by decide +kernel

""" + "".join(f"""theorem b{v} : branch TOP L rows 1 0 S0 {v} = true := by decide +kernel

""" for v in range(9)) + f"""theorem cand : ∀ u : Fin 9 → Fin 9, (∀ a ∈ rep7W{p:02d}, 7 ≤ hammingDist u (dec 9 a)) → enc u ∈ L :=
  cand_of_dfs rep7W{p:02d} L rows TOP S0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun v hv => by interval_cases v; exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8]

end MdsQ9.Cert.K4.C{p:02d}
"""


def color_file(PW, PG, rb, steps):
    st = ",\n".join(f"    ({v}, [{', '.join(map(str, ws))}])" for v, ws in steps)
    return HEADER + f"""module

public import MdsQ9.Chain.Color
public import MdsQ9.Cert.K4.C00

/-!
# K4.1, species `n09k2-01`: coloring of the 648 candidates (generated by `tools/gen_chain.py`)

Packed words `PW` (32-bit slots: the candidates `C00.L`), packed colors `PG` (4-bit slots), the
rainbow `rb` and the propagation `steps`. Checker: `MdsQ9/Chain/Color.lean`.
-/

@[expose] public section

namespace MdsQ9.Cert.K4.Color

open MdsQ9.Chain

/-- The candidates `C00.L`, 32 bits each. -/
def PW : ℕ :=
  {PW}

/-- The certificate colors `1 … 8`, 4 bits each. -/
def PG : ℕ :=
  {PG}

/-- Eight pairwise conflicting candidates with colors `1, …, 8`. -/
def rb : List ℕ := {nums(rb)}

/-- Propagation: vertex and its 7 witnesses (earlier vertices of the 7 other colors). -/
def steps : List (ℕ × List ℕ) := [
{st}]

theorem hPW : ∀ v < 648, slotW PW 32 v = C00.L.getD v 0 := by decide +kernel

theorem hPWlt : ∀ v < 648, slotW PW 32 v < 9 ^ 9 := by decide +kernel

theorem hPG : ∀ v < 648, 1 ≤ slotW PG 4 v ∧ slotW PG 4 v < 9 := by decide +kernel

theorem hrb : rbChk PW PG 648 rb = true := by decide +kernel

theorem hcol : colChk PW PG 648 (rbBits rb) steps = true := by decide +kernel

end MdsQ9.Cert.K4.Color
"""


def iso_file(PR, sig, pi, Dl, Xl, target):
    pitxt = "[" + ",\n    ".join("[" + ", ".join(map(str, row)) + "]" for row in pi) + "]"
    return HEADER + f"""module

public import MdsQ9.Chain.Iso
public import MdsQ9.Cert.K4.Color
public import MdsQ9.Radius.K42.Tab

/-!
# K4: isomorphism `n10k3-01 → Y_g` (generated by `tools/gen_chain.py`, do not edit)

`Y_g = (rep7 0 × {{0}}) ∪ {{(c_v, g v)}}`, word `x < 81`: representative word `x` with last
symbol 0; word `81 + v`: candidate `v` with its certificate color. `Dl` lists the words of
`n10k3-01 = linCode K42.H 7` (data set `data/mds_q9`, `sha256_words = {target['sha256_words']}`),
ordered by their first three coordinates; `Xl` the index of each image. Checker:
`MdsQ9/Chain/Iso.lean`.
-/

@[expose] public section

namespace MdsQ9.Cert.K4.Iso

open MdsQ9.Chain

/-- The words of `rep7 0`, 32 bits each. -/
def PR : ℕ :=
  {PR}

/-- The word number `x` of `Y_g`. -/
def Yw (x : ℕ) : ℕ :=
  if x < 81 then slotW PR 32 x else slotW Color.PW 32 (x - 81) + 9 ^ 9 * slotW Color.PG 4 (x - 81)

/-- Column permutation: image coordinate `j` reads coordinate `sig j`. -/
def sig : List ℕ := {nums(sig, indent="", per=10).replace(chr(10), "")}

/-- Symbol permutations of the image coordinates. -/
def pi : List (List ℕ) :=
  {pitxt}

/-- The words of `n10k3-01`, word `i` has first three coordinates `i`. -/
def Dl : List ℕ := {nums(Dl)}

/-- The indices of the images in `Y_g`. -/
def Xl : List ℕ := {nums(Xl, per=16)}

theorem hsig : isPermL 9 sig = true := by decide +kernel

theorem hpi : ∀ j : Fin 10, isPermL 8 (pi.getD j []) = true := by decide +kernel

theorem hiso : isoChk sig pi Yw 0 Dl Xl = true := by decide +kernel

theorem hXl : ∀ i < 729, Xl.getD i 0 < 729 := by decide +kernel

theorem hR0 : rep7W00.length = 81 := by decide +kernel

theorem hPR : ∀ i < 81, slotW PR 32 i = rep7W00.getD i 0 := by decide +kernel

theorem hPRlt : ∀ i < 81, slotW PR 32 i < 9 ^ 9 := by decide +kernel

theorem hsys : sysShape Radius.K42.H := by unfold sysShape; decide +kernel

theorem hDlen : Dl.length = 729 := by decide +kernel

theorem hsyn : Dl.all (fun d => (List.range 7).all fun r => synAux (Radius.K42.H.getD r []) d 10 == 0) =
    true := by
  decide +kernel

theorem hlin : ∀ i < 729, dec 10 (Dl.getD i 0) ∈ linCode Radius.K42.H 7 := by
  intro i hi
  have h := List.all_eq_true.mp hsyn (Dl.getD i 0)
    (by rw [List.getD_eq_getElem _ _ (by rw [hDlen]; exact hi)]; exact List.getElem_mem _)
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact mem_linCode_of_syn h

end MdsQ9.Cert.K4.Iso
"""


# ================================================================ step K5

def load5():
    man = json.loads((ROOT / "certs/MANIFEST.json").read_text())
    raw = (ROOT / "certs/k5.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == man["files"]["k5.json"]["sha256"], "k5.json sha256"
    return json.loads(raw)


def dgtn(e, n):
    return [e // 9 ** j % 9 for j in range(n)]


def bkey(e):
    return e % 81 * 9 ** 10 + e


def buckets(L):
    Lb = [[] for _ in range(81)]
    for e in L:
        Lb[e % 81].append(e)
    while Lb and not Lb[-1]:
        Lb.pop()
    flat = [e for b in Lb for e in b]
    assert flat == L, "candidate list not in bucket order"
    return Lb


def sim_dfsN(R, L, n, s):
    """The checker dfsL of MdsQ9/Chain/CandN.lean with the leaf test bucketLeaf."""
    rows = [[sum(8 ** i for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)]
            for j in range(n)]
    top = sum(4 * 8 ** i for i in range(len(R)))
    root = sum((3 - s) * 8 ** i for i in range(len(R)))
    Ls = set(L)
    leaves = []
    nodes = [0]

    def rec(j, p, e, S):
        nodes[0] += 1
        if j == n:
            assert e in Ls
            leaves.append(e)
            return
        for v in range(9):
            S2 = S + rows[j][v]
            if S2 & top == 0:
                rec(j + 1, 9 * p, e + p * v, S2)

    rec(0, 1, 0, root)
    assert sorted(leaves) == sorted(L)
    return rows, top, root, nodes[0]


def masks_of(W, n):
    return [[sum(1 << i for i, a in enumerate(W) if dgt(a, j) == v) for v in range(9)]
            for j in range(n)]


def pat_ok(P, n, k):
    return len(P) == k and len({j for j, _ in P}) == k and all(j < n and v < 9 for j, v in P)


class EC:
    """The search-tree checker ecRun of MdsQ9/Chain/Cover.lean, on bit sets."""

    def __init__(self, W, n, Ts, okP, sols):
        self.N, self.W, self.Ts, self.okP, self.sols = len(W), W, Ts, okP, sols
        self.M = masks_of(W, n)
        self.full = (1 << self.N) - 1

    def H(self, P):
        m = self.full
        for j, v in reversed(P):
            m = self.M[j][v] & m
        return m

    def conf(self, u):
        w = self.W[u]
        c = 0
        for T in reversed(self.Ts):
            c = self.H([(j, dgt(w, j)) for j in T]) | c
        return c

    def child(self, S, A, u):
        return (S | 1 << u, A ^ (A & self.conf(u)))

    def node(self, S, A, r):
        P, us = r
        P = [tuple(p) for p in P]
        bits = 0
        for u in us:
            bits |= 1 << u
        return self.okP(P) and S & self.H(P) == 0 and A & self.H(P) == bits

    def run(self, cs, st):
        """Returns (number of steps, records consumed); asserts success."""
        pos = steps = 0
        st = list(st)
        while st:
            S, A = st.pop(0)
            steps += 1
            if A == 0 and S in self.sols:
                continue
            r = cs[pos]
            pos += 1
            assert self.node(S, A, r)
            st = [self.child(S, A, u) for u in r[1]] + st
        return steps, pos

    def split(self, records):
        """Root record and, per child, (fuel, records of its subtree)."""
        root = records[0]
        S, A = 0, self.full
        assert self.node(S, A, root)
        subs, pos = [], 1
        for u in root[1]:
            steps, used = self.run(records[pos:], [self.child(S, A, u)])
            subs.append((steps + 1, records[pos:pos + used]))
            pos += used
        assert pos == len(records)
        return root, subs


def part_ok(layers, PG, N):
    assert len(layers) == 8
    for i in range(8):
        assert layers[i] != 0 and layers[i] < 2 ** N
        for j in range(8):
            assert i == j or layers[i] & layers[j] == 0
    for v in range(N):
        g = (PG >> (4 * v)) % 16
        assert 1 <= g <= 8 and (layers[g - 1] >> v) & 1


def lean_pat(P):
    return "[" + ", ".join(f"({j}, {v})" for j, v in P) + "]"


def lean_rec(r):
    return f"({lean_pat(r[0])}, [{', '.join(map(str, r[1]))}])"


def lean_recs(rs):
    if not rs:
        return "[]"
    return "[\n" + ",\n".join("    " + lean_rec(r) for r in rs) + "]"


def lean_ll(xss, per=PER_LINE):
    return "[" + ",\n    ".join(nums(xs, indent="      ", per=per) if xs else "[]" for xs in xss) + "]"


def big_list(name, xs, doc, block=1024):
    """A long list as blocks of at most `block` entries, joined by `++`."""
    if len(xs) <= block:
        return f"/-- {doc} -/\ndef {name} : List ℕ := {nums(xs)}\n"
    out, names = [], []
    for b in range(0, len(xs), block):
        bn = f"{name}{b // block}"
        names.append(bn)
        out.append(f"/-- {doc}, block {b // block}. -/\ndef {bn} : List ℕ := {nums(xs[b:b + block])}\n")
    out.append(f"/-- {doc}. -/\ndef {name} : List ℕ := {' ++ '.join(names)}\n")
    return "\n".join(out)


def reps6_file(reps, t3):
    defs = []
    for p, r in enumerate(reps):
        defs.append(f"""/-- `{r['id']}` (data set `data/mds_q9`, `sha256_words = {r['sha256_words']}`). -/
def rep6W{p:02d} : List ℕ := {nums(r['words'])}
""")
    names = ", ".join(f"rep6W{p:02d}" for p in range(len(reps)))
    return HEADER + f"""module

public import MdsQ9.Chain.Words

/-!
# The 15 species of 6-MOLS(9) and the code `n09k3-01` (generated by `tools/gen_chain.py`)

Representatives `n08k2-01 … n08k2-15` of the data set `data/mds_q9` of `covering-arrays-theory`:
codes of length 8 with 81 words and minimum distance 7, as word numbers `∑ j, 9^j w_j`
(`MdsQ9/Chain/Words.lean`), sorted. The hypothesis B6 of `no_code_t5_of_B6` says that every such
code is equivalent to one of them; `isCode_rep6` checks that they are such codes.

`rep3W`: the words of `n09k3-01` (length 9, 729 words, minimum distance 7), sorted; K5.1 shows
under B6 that every `(9, 9³, 7)` code is equivalent to it. Do not edit.
-/

@[expose] public section

namespace MdsQ9.Chain

""" + "\n".join(defs) + f"""
/-- The word lists of the representatives. -/
def rep6L : List (List ℕ) := [{names}]

/-- Representative `p` of the 6-MOLS(9), `p < 15`. -/
def rep6 (p : ℕ) : Finset (Fin 8 → Fin 9) := ofList 8 (rep6L.getD p [])

{big_list("rep3W", t3['words'], f"`{t3['id']}` (data set `data/mds_q9`, `sha256_words = {t3['sha256_words']}`)")}
/-- The code `n09k3-01`. -/
def rep3 : Finset (Fin 9 → Fin 9) := ofList 9 rep3W

end MdsQ9.Chain
"""


def cand5_file(mod, title, R, Rname, L, n, s, rows, top, root, extra, imports, ns="MdsQ9.Cert.K5"):
    Lb = buckets(L)
    rowtxt = "[" + ",\n    ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows) + "]"
    lbtxt = "[]" if not Lb else lean_ll(Lb)
    ex = ""
    if extra:
        ex = f"""theorem nd : ascB bkey L = true := by decide +kernel

theorem lt : L.all (fun a => decide (a < 9 ^ {n})) = true := by decide +kernel

"""
    return HEADER + f"""module

public import MdsQ9.Chain.CandN
{"public import MdsQ9.Chain.Step" + chr(10) if extra else ""}{imports}

/-!
# {title} (generated by `tools/gen_chain.py`, do not edit)

All words of length {n} that agree with every word of `{Rname}` in at most {s} coordinates:
{len(L)} words, listed in 81 buckets by `e % 81`. Checker: `MdsQ9/Chain/CandN.lean`.
-/

@[expose] public section

set_option maxRecDepth 100000

namespace {ns}.{mod}

open MdsQ9.Chain

/-- Tables `tabOf {Rname} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {rowtxt}

/-- `topOf {Rname}`. -/
def TOP : ℕ :=
  {top}

/-- `rootB {3 - s} {Rname}`. -/
def S0 : ℕ :=
  {root}

/-- The candidates in buckets. -/
def Lb : List (List ℕ) :=
  {lbtxt}

/-- The candidates. -/
def L : List ℕ := Lb.flatten

theorem len : L.length = {len(L)} := by decide +kernel

{ex}""" + "".join(f"""theorem b{v} : branchL TOP (bucketLeaf Lb) rows 1 0 S0 {v} = true := by decide +kernel

""" for v in range(9)) + f"""theorem cand : ∀ u : Fin {n} → Fin 9, (∀ a ∈ {Rname}, {n - s} ≤ hammingDist u (dec {n} a)) → enc u ∈ L :=
  fun u hu => mem_flatten_of_bucketLeaf (candN {n} {s} (by norm_num) {Rname} (bucketLeaf Lb) rows TOP S0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (dfsL_of_branch (by decide) fun v hv => by
      interval_cases v; exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8]) u hu)

end {ns}.{mod}
"""


def ec_conf(full):
    return f"(fun u => confMask M {full} (slotW PW 32 u) Ts)"


def ec_sub_thm(i, f, okP, full, sols):
    conf = ec_conf(full)
    return f"""theorem s{i} : ecRun (patMask M {full}) {conf} {okP} {sols} {f} cs{i}
    [ecChild {conf} 0 {full} (root.2.getD {i} 0)] = true := by decide +kernel
"""


def ec_hsub(nsub, okP, Lname, lenname, sols, refs):
    full = f"(2 ^ {Lname}.length - 1)"
    conf = ec_conf(full)
    head = f"""/-- The subtrees below the root (form of the hypothesis `hsub` of `MdsQ9/Chain/Layers.lean`). -/
theorem hsub : ∀ i < root.2.length, ∃ (f : ℕ) (cs : List ECRec),
    ecRun (patMask M {full}) {conf} {okP} {sols} f cs
      [ecChild {conf} 0 {full} (root.2.getD i 0)] = true := by
  rw [{lenname}]
  intro i hi
"""
    if nsub == 0:
        return head + "  exact absurd hi (Nat.not_lt_zero i)\n"
    return head + f"""  rw [show root.2.length = {nsub} from rfl] at hi
  interval_cases i
  exacts [{", ".join(f"⟨_, _, {r}⟩" for r in refs)}]
"""


def ec_base_defs(PWv, M, Ts, root, okP, Lname, lenname, N, setname, setdoc, setv, n, k):
    full_l = f"(2 ^ {Lname}.length - 1)"
    return f"""/-- The vertices (words of `{Lname}`), 32 bits each. -/
def PW : ℕ :=
  {PWv}

/-- The column masks `mkMasks {n} {Lname}`. -/
def M : List (List ℕ) :=
  {lean_ll(M, per=1)}

/-- The column sets of the conflicts: all {k}-sets of the {n} columns. -/
def Ts : List (List ℕ) := [{", ".join("[" + ", ".join(map(str, T)) + "]" for T in Ts)}]

/-- {setdoc} -/
def {setname} : List ℕ := {nums(setv, per=1)}

/-- The root record. -/
def root : ECRec := {lean_rec(root)}

theorem hPW : packChk 32 PW {Lname} = true := by decide +kernel

theorem hM : M = mkMasks {n} {Lname} := maskChk_spec (N := {N}) (by decide +kernel)

theorem hTs : tsOk {n} {k} Ts = true := by decide +kernel

theorem hroot : ecNode (patMask M {full_l}) {okP} 0 {full_l} root = true := by
  rw [{lenname}]; decide +kernel
"""


def mod_head(imports, title, doc, ns):
    imp = "\n".join(f"public import {m}" for m in imports)
    return HEADER + f"""module

{imp}

/-!
# {title} (generated by `tools/gen_chain.py`, do not edit)

{doc}
-/

@[expose] public section

namespace {ns}

open MdsQ9.Chain

"""


def subs_text(subs, okP, full, sols, start=0):
    out = []
    for i, (f, rs) in enumerate(subs):
        out.append(f"""/-- Records of subtree {start + i} of the root. -/
def cs{start + i} : List ECRec := {lean_recs(rs)}

""" + ec_sub_thm(start + i, f, okP, full, sols))
    return "\n".join(out)


def iso_defs(PR, NR, sig, pi, Xl, n, Rname, Lname, lenname, Rlen, Dname):
    return f"""/-- The words of `{Rname}`, 32 bits each. -/
def PR : ℕ :=
  {PR}

/-- Column permutation: image coordinate `j` reads coordinate `sig j`. -/
def sig : List ℕ := {nums(sig, indent="", per=12).replace(chr(10), "")}

/-- Symbol permutations of the image coordinates. -/
def pi : List (List ℕ) :=
  {lean_ll(pi, per=12)}

{big_list("Xl", Xl, "The indices of the images in `Y_g` (word `x < " + str(NR) + "`: representative word, else vertex `x − " + str(NR) + "` with its color)")}
theorem hPR : packChk 32 PR {Rname} = true := by decide +kernel

theorem hRlen : {Rname}.length = {NR} := by decide +kernel

theorem hRlt : ∀ a ∈ {Rname}, a < 9 ^ {n} := by decide +kernel

theorem hsig : isPermL {n} sig = true := by decide +kernel

theorem hpi : ∀ j : Fin {n + 1}, isPermL 8 (pi.getD j []) = true := by decide +kernel

theorem hXl : Xl.all (fun x => decide (x < {Rname}.length + {Lname}.length)) = true := by
  rw [hRlen, {lenname}]; decide +kernel
"""


def hiso_thm(n, Rname, Dname):
    return f"""theorem hiso : isoL {n + 1} sig pi (ywN {n} {Rname}.length PR PW PG) {Dname} Xl = true := by
  rw [hRlen]; decide +kernel
"""


def part_defs(PG, Lname, lenname):
    return f"""/-- The colors `1..8` of the vertices, 4 bits each. -/
def PG : ℕ :=
  {PG}

theorem hpb : partBase layers {Lname}.length = true := by rw [{lenname}]; decide +kernel

theorem hpc : partCol layers PG {Lname}.length = true := by
  rw [{lenname}]; exact partCol_of_T (by decide +kernel)
"""


def subsets(n, k):
    return [list(c) for c in itertools.combinations(range(n), k)]


def sim_iso(sig, pi, Dl, Xl, Yw, n1):
    assert is_perm(sig, n1) and all(is_perm(row, 9) for row in pi)
    assert len(Dl) == len(Xl)
    for d, x in zip(Dl, Xl):
        psi = sum(9 ** j * ((pi[j][dgt(d, sig[j] % n1)]) % 9) for j in range(n1))
        assert psi == Yw[x], "iso"


def generate5():
    d = load5()
    out = {}
    reps = d["reps"]
    out["MdsQ9/Chain/Reps6.lean"] = reps6_file(reps, d["t3"])
    NS = "MdsQ9.Cert.K5"
    # ---- K5.1: candidates of the 15 representatives
    for p, rep in enumerate(reps):
        R, L = rep["words"], d["cands"][p]
        rows, top, root, nodes = sim_dfsN(R, L, 8, 2)
        print(f"K5.1 {rep['id']}: {len(L)} candidates, {nodes} nodes", file=sys.stderr)
        if p not in (1, 3):
            assert len(L) < 648
        else:
            assert len(L) == len(set(L)) and all(e < 9 ** 8 for e in L)
        out[f"MdsQ9/Cert/K5/C{p:02d}.lean"] = cand5_file(
            f"C{p:02d}", f"K5.1: candidates of `{rep['id']}`", R, f"rep6W{p:02d}", L, 8, 2,
            rows, top, root, p in (1, 3), "public import MdsQ9.Chain.Reps6")
    # ---- species 3: one admissible pattern is hit by no candidate
    sp = d["dualhall"]["species"]
    assert sp == 3
    R3, L3 = reps[sp]["words"], d["cands"][sp]
    P = [tuple(x) for x in d["dualhall"]["pattern"]]
    okP3 = lambda P, R=R3: pat_ok(P, 8, 3) and all(not all(dgt(a, j) == v for j, v in P) for a in R)
    T83 = subsets(8, 3)
    ec = EC(L3, 8, T83, okP3, [])
    root = [d["dualhall"]["pattern"], []]
    assert ec.node(0, ec.full, root)
    okL = f"(fun P => patOk 8 3 P && noHit rep6W{sp:02d} P)"
    out[f"MdsQ9/Cert/K5/U{sp:02d}.lean"] = mod_head(
        ["MdsQ9.Chain.Layers", f"MdsQ9.Cert.K5.C{sp:02d}"],
        f"K5.1: `{reps[sp]['id']}` has no extension",
        f"""The search of `union_sols` (`MdsQ9/Chain/Layers.lean`) for `rep6W{sp:02d}`: the pattern
`{lean_pat(P)}` (3 columns, missed by `rep6W{sp:02d}`) is hit by none of the candidates
`C{sp:02d}.L`, so the root has no child and no set is listed. Checker: `MdsQ9/Chain/Cover.lean`.""",
        f"{NS}.U{sp:02d}") + ec_base_defs(pack(L3, 32), ec.M, T83, root, okL, f"C{sp:02d}.L",
                                           f"C{sp:02d}.len", len(L3), "sols", "No set is listed.",
                                           [], 8, 3) + "\n" + ec_hsub(0, okL, f"C{sp:02d}.L", f"C{sp:02d}.len", "sols", []) + f"\nend {NS}.U{sp:02d}\n"
    # ---- species 1: the union cover has two solutions
    da = d["desarg"]
    sp = da["species"]
    assert sp == 1
    R1, L1 = reps[sp]["words"], d["cands"][sp]
    okP1 = lambda P, R=R1: pat_ok(P, 8, 3) and all(not all(dgt(a, j) == v for j, v in P) for a in R)
    sols = da["sols"]
    ec = EC(L1, 8, T83, okP1, set(sols))
    root, subs = ec.split(da["records"])
    print(f"K5.1 union: {len(da['records'])} records, subtrees {[len(r) for _, r in subs]}", file=sys.stderr)
    okL = f"(fun P => patOk 8 3 P && noHit rep6W{sp:02d} P)"
    full = f"(2 ^ {len(L1)} - 1)"
    out[f"MdsQ9/Cert/K5/U{sp:02d}.lean"] = mod_head(
        ["MdsQ9.Chain.Layers", f"MdsQ9.Cert.K5.C{sp:02d}"],
        f"K5.1: the union cover of `{reps[sp]['id']}`",
        f"""The search of `union_sols` (`MdsQ9/Chain/Layers.lean`) over the candidates `C{sp:02d}.L`:
every conflict-free set of candidates that hits all patterns of 3 columns missed by
`rep6W{sp:02d}` is one of the {len(sols)} listed sets `sols` (bit sets over the candidates).
Checker: `MdsQ9/Chain/Cover.lean`.""",
        f"{NS}.U{sp:02d}") + ec_base_defs(pack(L1, 32), ec.M, T83, root, okL, f"C{sp:02d}.L",
                                           f"C{sp:02d}.len", len(L1), "sols",
                                           "The listed sets.", sols, 8, 3) + "\n" + \
        subs_text(subs, okL, full, "sols") + "\n" + \
        ec_hsub(len(subs), okL, f"C{sp:02d}.L", f"C{sp:02d}.len", "sols",
                [f"s{i}" for i in range(len(subs))]) + f"\nend {NS}.U{sp:02d}\n"
    # ---- the two solutions: layers and isomorphism to n09k3-01
    t3 = d["t3"]["words"]
    assert d["t3"]["id"] == "n09k3-01" and t3 == sorted(t3)
    T82 = subsets(8, 2)
    for si, sd in enumerate(da["split"]):
        m = sols[si]
        assert sd["mask"] == m
        Lw = [e for i, e in enumerate(L1) if m >> i & 1]
        assert Lw == sd["words"] and len(Lw) == 648
        layers = sd["layers"]
        ec = EC(Lw, 8, T82, lambda P: pat_ok(P, 8, 2), set(layers))
        root, subs = ec.split(sd["records"])
        PG = pack(sd["colors"], 4)
        part_ok(layers, PG, len(Lw))
        PR, PWv = pack(R1, 32), pack(Lw, 32)
        Yw = R1 + [w + 9 ** 8 * g for w, g in zip(Lw, sd["colors"])]
        iso = sd["iso"]
        sim_iso(iso["sigma"], iso["pi"], t3, iso["index"], Yw, 9)
        okL = "(patOk 8 2)"
        full = f"(2 ^ {len(Lw)} - 1)"
        mod = f"S{si}"
        print(f"K5.1 solution {si}: {len(sd['records'])} records, subtrees {[len(r) for _, r in subs]}", file=sys.stderr)
        out[f"MdsQ9/Cert/K5/{mod}.lean"] = mod_head(
            ["MdsQ9.Chain.Layers", f"MdsQ9.Cert.K5.U{sp:02d}"],
            f"K5.1: solution {si} of the union cover, its layers and `n09k3-01`",
            f"""`Lw`: the {len(Lw)} candidates in the set `U{sp:02d}.sols[{si}]`. The search of `layers_iso`
(`MdsQ9/Chain/Layers.lean`): every conflict-free set of them that hits all patterns of 2
columns is one of the 8 sets `layers`, which partition `Lw`; `PG` the class of each vertex.
`Xl`: the isomorphism from `n09k3-01` (`rep3W`) to `Y_g = (rep6W{sp:02d} × {{0}}) ∪ {{(w_v, g v)}}`.
Checkers: `MdsQ9/Chain/Cover.lean`, `MdsQ9/Chain/IsoN.lean`.""",
            f"{NS}.{mod}") + f"""/-- The candidates in the set `U{sp:02d}.sols[{si}]`. -/
def Lw : List ℕ := {nums(Lw)}

theorem hLw : filterBits (U{sp:02d}.sols.getD {si} 0) C{sp:02d}.L = Lw := by decide +kernel

theorem len : Lw.length = {len(Lw)} := by decide +kernel

""" + ec_base_defs(PWv, ec.M, T82, root, okL, "Lw", "len", len(Lw), "layers",
                   "The 8 layers (bit sets over `Lw`).", layers, 8, 2) + "\n" + \
            subs_text(subs, okL, full, "layers") + "\n" + \
            ec_hsub(len(subs), okL, "Lw", "len", "layers", [f"s{i}" for i in range(len(subs))]) + "\n" + \
            part_defs(PG, "Lw", "len") + "\n" + \
            iso_defs(PR, 81, iso["sigma"], iso["pi"], iso["index"], 8, f"rep6W{sp:02d}", "Lw", "len", 81, "rep3W") + "\n" + \
            hiso_thm(8, f"rep6W{sp:02d}", "rep3W") + f"\nend {NS}.{mod}\n"
    # ---- K5.2: candidates of n09k3-01
    k52 = d["k52"]
    L = k52["cands"]
    rows, top, rootc, nodes = sim_dfsN(t3, L, 9, 3)
    assert len(L) == 5832 == len(set(L)) and all(e < 9 ** 9 for e in L)
    print(f"K5.2 n09k3-01: {len(L)} candidates, {nodes} nodes", file=sys.stderr)
    out["MdsQ9/Cert/K5/C3.lean"] = cand5_file(
        "C3", "K5.2: candidates of `n09k3-01`", t3, "rep3W", L, 9, 3, rows, top, rootc, True,
        "public import MdsQ9.Chain.Reps6")
    T93 = subsets(9, 3)
    layers = k52["layers"]
    ec = EC(L, 9, T93, lambda P: pat_ok(P, 9, 3), set(layers))
    root, subs = ec.split(k52["records"])
    print(f"K5.2 layers: {len(k52['records'])} records, subtrees {[len(r) for _, r in subs]}", file=sys.stderr)
    okL = "(patOk 9 3)"
    full = f"(2 ^ {len(L)} - 1)"
    out["MdsQ9/Cert/K5/L3.lean"] = mod_head(
        ["MdsQ9.Chain.Layers", "MdsQ9.Cert.K5.C3"],
        "K5.2: the layer search over the candidates of `n09k3-01`",
        f"""Base of the search of `layers_iso` (`MdsQ9/Chain/Layers.lean`) over the {len(L)} candidates
`C3.L`: patterns of 3 columns; the 8 listed `layers` partition the candidates (`PG` the class of
each vertex). The subtrees below the root are checked in `L3s0 … L3s{len(subs) - 1}`.""",
        f"{NS}.L3") + ec_base_defs(pack(L, 32), ec.M, T93, root, okL, "C3.L", "C3.len", len(L),
                                     "layers", "The 8 layers (bit sets over `C3.L`).", layers, 9, 3) + \
        "\n" + part_defs(pack(k52["colors"], 4), "C3.L", "C3.len") + f"\nend {NS}.L3\n"
    for i, sub in enumerate(subs):
        out[f"MdsQ9/Cert/K5/L3s{i}.lean"] = mod_head(
            [f"{NS}.L3"],
            f"K5.2: subtree {i} of the layer search",
            f"Records of subtree {i} below the root of `L3.root`. Checker: `MdsQ9/Chain/Cover.lean`.",
            f"{NS}.L3") + subs_text([sub], okL, full, "layers", start=i) + f"\nend {NS}.L3\n"
    t4 = d["t4"]
    assert t4["id"] == "n10k4-01"
    Dl = t4["words"]
    assert [e % 6561 for e in Dl] == list(range(6561))
    iso = k52["iso"]
    Yw = t3 + [w + 9 ** 9 * g for w, g in zip(L, k52["colors"])]
    sim_iso(iso["sigma"], iso["pi"], Dl, iso["index"], Yw, 10)
    blocks = [Dl[b:b + 1024] for b in range(0, len(Dl), 1024)]
    syn = "\n".join(f"""theorem hsyn{b} : Dl{b}.all (fun d => (List.range 6).all fun r =>
    synAux (Radius.K53.H.getD r []) d 10 == 0) = true := by
  decide +kernel
""" for b in range(len(blocks)))
    out["MdsQ9/Cert/K5/I3.lean"] = mod_head(
        [f"MdsQ9.Cert.K5.L3s{i}" for i in range(len(subs))] + ["MdsQ9.Chain.Iso", "MdsQ9.Radius.K53.Tab"],
        "K5.2: the subtrees of the layer search and the isomorphism `n10k4-01 → Y_g`",
        f"""`hsub` collects the subtrees `L3s*`. `Dl` lists the words of `n10k4-01 = linCode K53.H 6`
(data set `data/mds_q9`, `sha256_words = {t4['sha256_words']}`), word `i` has first four
coordinates `i`; `Xl` the index of each image in `Y_g = (rep3W × {{0}}) ∪ {{(c_v, g v)}}`.
Checkers: `MdsQ9/Chain/Cover.lean`, `MdsQ9/Chain/IsoN.lean`.""",
        f"{NS}.L3") + ec_hsub(len(subs), okL, "C3.L", "C3.len", "layers",
                                [f"s{i}" for i in range(len(subs))]) + "\n" + \
        big_list("Dl", Dl, "The words of `n10k4-01`, word `i` has first four coordinates `i`") + "\n" + \
        iso_defs(pack(t3, 32), 729, iso["sigma"], iso["pi"], iso["index"], 9, "rep3W", "C3.L", "C3.len", 729, "Dl") + "\n" + \
        hiso_thm(9, "rep3W", "Dl") + f"""
theorem hDlen : Dl.length = 6561 := by decide +kernel

theorem hidx : idxChk 6561 0 Dl = true := by decide +kernel

{syn}
theorem hsyn : Dl.all (fun d => (List.range 6).all fun r =>
    synAux (Radius.K53.H.getD r []) d 10 == 0) = true := by
  simp only [Dl, List.all_append, {", ".join(f"hsyn{b}" for b in range(len(blocks)))}, Bool.and_self]

theorem hsys : sysShapeM Radius.K53.H 6 := by unfold sysShapeM; decide +kernel

end {NS}.L3
"""
    return out


def sim_dfsS(R, L, n, s):
    """The checker dfsS of MdsQ9/Chain/CandS.lean: the leaves in search order are exactly L."""
    rows = [[sum(8 ** i for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)]
            for j in range(n)]
    top = sum(4 * 8 ** i for i in range(len(R)))
    root = sum((3 - s) * 8 ** i for i in range(len(R)))
    leaves = []
    nodes = [0]

    def rec(j, p, e, S):
        nodes[0] += 1
        if j == n:
            leaves.append(e)
            return
        for v in range(9):
            S2 = S + rows[j][v]
            if S2 & top == 0:
                rec(j + 1, 9 * p, e + p * v, S2)

    rec(0, 1, 0, root)
    assert leaves == L, "candidates not in search order"
    Ls = [[e for e in L if e % 9 == v] for v in range(9)]
    assert [e for b in Ls for e in b] == L
    return rows, top, root, nodes[0], Ls


def candS_file(mod, title, Rname, L, Ls, n, s, rows, top, root, imports, ns):
    rowtxt = "[" + ",\n    ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows) + "]"
    return HEADER + f"""module

public import MdsQ9.Chain.CandS
public import MdsQ9.Chain.Step
{imports}

/-!
# {title} (generated by `tools/gen_chain.py`, do not edit)

All words of length {n} that agree with every word of `{Rname}` in at most {s} coordinates:
{len(L)} words, in the order of the depth-first search, in 9 sublists by digit 0.
Checker: `MdsQ9/Chain/CandS.lean`.
-/

@[expose] public section

set_option maxRecDepth 100000

namespace {ns}.{mod}

open MdsQ9.Chain

/-- Tables `tabOf {Rname} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {rowtxt}

/-- `topOf {Rname}`. -/
def TOP : ℕ :=
  {top}

/-- `rootB {3 - s} {Rname}`. -/
def S0 : ℕ :=
  {root}

/-- The candidates with digit 0 equal to `v`, in search order. -/
def Ls : List (List ℕ) :=
  {lean_ll(Ls)}

/-- The candidates. -/
def L : List ℕ := Ls.flatten

theorem len : L.length = {len(L)} := by decide +kernel

theorem nd : ascB (skey {n}) L = true := by decide +kernel

theorem lt : L.all (fun a => decide (a < 9 ^ {n})) = true := by decide +kernel

""" + "".join(f"""theorem b{v} : branchS TOP rows S0 {v} (Ls.getD {v} []) = true := by decide +kernel

""" for v in range(9)) + f"""theorem cand : ∀ u : Fin {n} → Fin 9, (∀ a ∈ {Rname}, {n - s} ≤ hammingDist u (dec {n} a)) → enc u ∈ L :=
  candS {n} {s} (by norm_num) (by norm_num) {Rname} rows TOP S0 Ls
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun v hv => by interval_cases v; exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8]

end {ns}.{mod}
"""


# ================================================================ step K6.1

def load_step(step):
    man = json.loads((ROOT / "certs/MANIFEST.json").read_text())
    raw = (ROOT / f"certs/{step}.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == man["files"][f"{step}.json"]["sha256"], f"{step}.json sha256"
    return json.loads(raw)


def reps5_file(reps, t3):
    defs = []
    for p, r in enumerate(reps):
        defs.append(f"""/-- `{r['id']}` (data set `data/mds_q9`, `sha256_words = {r['sha256_words']}`). -/
def rep5W{p:02d} : List ℕ := {nums(r['words'])}
""")
    names = ", ".join(f"rep5W{p:02d}" for p in range(len(reps)))
    tdefs = [big_list(f"rep3_6W{q}", c["words"],
                      f"`{c['id']}` (data set `data/mds_q9`, `sha256_words = {c['sha256_words']}`)")
             for q, c in enumerate(t3)]
    tnames = ", ".join(f"rep3_6W{q}" for q in range(len(t3)))
    return HEADER + f"""module

public import MdsQ9.Chain.Words

/-!
# The 56 species of 5-MOLS(9) and the 5 codes `n08k3-01 … 05` (generated by `tools/gen_chain.py`)

Representatives `n07k2-01 … n07k2-56` of the data set `data/mds_q9` of `covering-arrays-theory`:
codes of length 7 with 81 words and minimum distance 6, as word numbers `∑ j, 9^j w_j`
(`MdsQ9/Chain/Words.lean`), sorted. The hypothesis B5 of `equiv_t3_6_of_B5` says that every such
code is equivalent to one of them; `isCode_rep5` checks that they are such codes.

`rep3_6W0 … rep3_6W4`: the words of `n08k3-01 … n08k3-05` (length 8, 729 words, minimum
distance 6), sorted; K6.1 shows under B5 that every `(8, 9³, 6)` code is equivalent to one of
them. Do not edit.
-/

@[expose] public section

namespace MdsQ9.Chain

""" + "\n".join(defs) + f"""
/-- The word lists of the representatives. -/
def rep5L : List (List ℕ) := [{names}]

/-- Representative `p` of the 5-MOLS(9), `p < 56`. -/
def rep5 (p : ℕ) : Finset (Fin 7 → Fin 9) := ofList 7 (rep5L.getD p [])

""" + "\n".join(tdefs) + f"""
/-- The word lists of the five `(8, 9³, 6)` codes. -/
def rep3_6L : List (List ℕ) := [{tnames}]

/-- The code `n08k3-0(q+1)`, `q < 5`. -/
def rep3_6 (q : ℕ) : Finset (Fin 8 → Fin 9) := ofList 8 (rep3_6L.getD q [])

end MdsQ9.Chain
"""


def reps5ok_file(np_, nt):
    pw = "\n".join(f"theorem pw5_{p:02d} : rep5W{p:02d}.Pairwise fun a b => agr 7 a b + 6 ≤ 7 := by decide +kernel"
                   for p in range(np_))
    cases = "\n".join(f"  · exact isCode_ofListN 7 6 (by norm_num) _ pw5_{p:02d}" for p in range(np_))
    cards = "\n".join(f"""theorem asc36_{q} : ascB (fun x => x) rep3_6W{q} = true := by decide +kernel

theorem lt36_{q} : rep3_6W{q}.all (fun a => decide (a < 9 ^ 8)) = true := by decide +kernel

theorem card36_{q} : (ofList 8 rep3_6W{q}).card = 729 :=
  (card_ofList_asc asc36_{q} lt36_{q}).trans (by decide +kernel)
""" for q in range(nt))
    return HEADER + f"""module

public import MdsQ9.Chain.LayersEquiv
public import MdsQ9.Chain.Reps5

/-!
# The representatives of B5 are codes (generated by `tools/gen_chain.py`, do not edit)

`isCode_rep5`: each of the {np_} lists `rep5 p` is a code of length 7 with 81 words and minimum
distance 6 (two words agree in at most one coordinate), so the hypothesis of `equiv_t3_6_of_B5`
names {np_} codes of the right kind. `card36_q`: the {nt} codes `rep3_6 q` have 729 words.
-/

@[expose] public section

namespace MdsQ9.Chain

{pw}

/-- The {np_} representatives are `(7, 81, 6)` codes. -/
theorem isCode_rep5 : ∀ p < {np_}, IsCode (rep5 p) 81 6 := by
  intro p hp
  interval_cases p
{cases}

{cards}
end MdsQ9.Chain
"""


def equiv_stmt(Rname):
    return f"""theorem equiv {{Y : Finset (Fin 8 → Fin 9)}} (hY : IsCode Y (9 ^ 3) 6) (σ : Equiv.Perm (Fin 7))
    (π : Fin 7 → Equiv.Perm (Fin 9)) (hsh : shorten (Y.image (extMap σ π)) = ofList 7 {Rname}) :
    ∃ q < 5, CodeEquiv Y (rep3_6 q) := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (2 + 1)) (7 - 2 + 1) := isCode_extMap σ π hY
"""


SPLIT6 = 1500   # union searches with more records: one module per subtree


def generate6a():
    d = load_step("k6a")
    out = {}
    reps, t3 = d["reps"], d["t3"]
    assert len(reps) == 56 and len(t3) == 5
    out["MdsQ9/Chain/Reps5.lean"] = reps5_file(reps, t3)
    out["MdsQ9/Chain/Reps5Ok.lean"] = reps5ok_file(len(reps), len(t3))
    for c in t3:
        assert c["words"] == sorted(c["words"]) and len(c["words"]) == 729
    NS = "MdsQ9.Cert.K6"
    T73, T72 = subsets(7, 3), subsets(7, 2)
    alls = []
    for p, rep in enumerate(reps):
        R, L = rep["words"], d["cands"][p]
        assert R == sorted(R)
        rows, top, rootc, nodes, Ls = sim_dfsS(R, L, 7, 2)
        assert len(L) == len(set(L)) and all(e < 9 ** 7 for e in L)
        C, U, Rn = f"C{p:02d}", f"U{p:02d}", f"rep5W{p:02d}"
        out[f"MdsQ9/Cert/K6/{C}.lean"] = candS_file(
            C, f"K6.1: candidates of `{rep['id']}`", Rn, L, Ls, 7, 2, rows, top, rootc,
            "public import MdsQ9.Chain.Reps5", NS)
        un = d["union"][p]
        sols = un["sols"]
        okP = lambda P, R=R: pat_ok(P, 7, 3) and all(not all(dgt(a, j) == v for j, v in P) for a in R)
        ec = EC(L, 7, T73, okP, set(sols))
        root, subs = ec.split(un["records"])
        print(f"K6.1 {rep['id']}: {len(L)} candidates, {nodes} dfs nodes, union {len(un['records'])} "
              f"records, {len(sols)} solutions", file=sys.stderr)
        okL = f"(fun P => patOk 7 3 P && noHit {Rn} P)"
        full = f"(2 ^ {len(L)} - 1)"
        big = len(un["records"]) > SPLIT6
        base = mod_head(
            ["MdsQ9.Chain.LayersEquiv", f"{NS}.{C}"],
            f"K6.1: the union cover of `{rep['id']}`",
            f"""The search of `union_sols` (`MdsQ9/Chain/Layers.lean`) over the candidates `{C}.L`:
every conflict-free set of candidates that hits all patterns of 3 columns missed by `{Rn}` is
one of the {len(sols)} listed sets `sols` (bit sets over the candidates).""" + (
                f" The {len(subs)} subtrees below the root are checked in `{U}s0 … {U}s{len(subs) - 1}`."
                if big else "") + " Checker: `MdsQ9/Chain/Cover.lean`.",
            f"{NS}.{U}") + ec_base_defs(pack(L, 32), ec.M, T73, root, okL, f"{C}.L", f"{C}.len", len(L),
                                         "sols", "The listed sets." if sols else "No set is listed.",
                                         sols, 7, 3)
        hsub = ec_hsub(len(subs), okL, f"{C}.L", f"{C}.len", "sols", [f"s{i}" for i in range(len(subs))])
        if big:
            out[f"MdsQ9/Cert/K6/{U}.lean"] = base + f"\nend {NS}.{U}\n"
            for i, sub in enumerate(subs):
                out[f"MdsQ9/Cert/K6/{U}s{i}.lean"] = mod_head(
                    [f"{NS}.{U}"], f"K6.1: subtree {i} of the union cover of `{rep['id']}`",
                    f"Records of subtree {i} below the root of `{U}.root`. Checker: `MdsQ9/Chain/Cover.lean`.",
                    f"{NS}.{U}") + subs_text([sub], okL, full, "sols", start=i) + f"\nend {NS}.{U}\n"
            hsub_text = hsub
        else:
            base += "\n" + subs_text(subs, okL, full, "sols") + "\n" + hsub
            hsub_text = ""
        use = f"""  obtain ⟨m, hm, hL⟩ := union_sols (by norm_num) hY2 hsh {C}.cand (nodup_of_ascB _ {C}.nd)
    (all_lt {C}.lt) {U}.hPW {U}.hM {U}.hTs {U}.hroot {U}.hsub
"""
        if not sols:
            assert not big
            out[f"MdsQ9/Cert/K6/{U}.lean"] = base + f"""
/-- K6.1 for `{rep['id']}`: no `(8, 9³, 6)` code has this shortening. -/
""" + equiv_stmt(Rn) + use + f"""  exact (List.not_mem_nil hm).elim

end {NS}.{U}
"""
            alls.append(f"{NS}.{U}")
            continue
        if not big:
            out[f"MdsQ9/Cert/K6/{U}.lean"] = base + f"\nend {NS}.{U}\n"
        # ---- the solutions: layers and isomorphism to one of the five classes
        smods, cases = [], []
        for si, sd in enumerate(un["split"]):
            m = sols[si]
            assert sd["mask"] == m
            Lw = [e for i, e in enumerate(L) if m >> i & 1]
            assert len(Lw) == 648
            layers = sd["layers"]
            ecl = EC(Lw, 7, T72, lambda P: pat_ok(P, 7, 2), set(layers))
            rootl, subsl = ecl.split(sd["records"])
            PG = pack(sd["colors"], 4)
            part_ok(layers, PG, len(Lw))
            q = sd["cls"]
            D = t3[q]["words"]
            Yw = R + [w + 9 ** 7 * g for w, g in zip(Lw, sd["colors"])]
            iso = sd["iso"]
            sim_iso(iso["sigma"], iso["pi"], D, iso["index"], Yw, 8)
            mod = f"S{p:02d}_{si}"
            smods.append(mod)
            okl = "(patOk 7 2)"
            fulll = f"(2 ^ {len(Lw)} - 1)"
            out[f"MdsQ9/Cert/K6/{mod}.lean"] = mod_head(
                ["MdsQ9.Chain.LayersEquiv", f"{NS}.{U}"],
                f"K6.1: solution {si} of the union cover of `{rep['id']}`, its layers and `{t3[q]['id']}`",
                f"""`Lw`: the {len(Lw)} candidates in the set `{U}.sols[{si}]`. The search of `layers_iso`
(`MdsQ9/Chain/Layers.lean`): every conflict-free set of them that hits all patterns of 2
columns is one of the 8 sets `layers`, which partition `Lw`; `PG` the class of each vertex.
`Xl`: the isomorphism from `{t3[q]['id']}` (`rep3_6W{q}`) to `Y_g = ({Rn} × {{0}}) ∪ {{(w_v, g v)}}`.
Checkers: `MdsQ9/Chain/Cover.lean`, `MdsQ9/Chain/IsoN.lean`.""",
                f"{NS}.{mod}") + f"""/-- The candidates in the set `{U}.sols[{si}]`. -/
def Lw : List ℕ := {nums(Lw)}

theorem hLw : filterBits ({U}.sols.getD {si} 0) {C}.L = Lw := by decide +kernel

theorem len : Lw.length = {len(Lw)} := by decide +kernel

""" + ec_base_defs(pack(Lw, 32), ecl.M, T72, rootl, okl, "Lw", "len", len(Lw), "layers",
                   "The 8 layers (bit sets over `Lw`).", layers, 7, 2) + "\n" + \
                subs_text(subsl, okl, fulll, "layers") + "\n" + \
                ec_hsub(len(subsl), okl, "Lw", "len", "layers", [f"s{i}" for i in range(len(subsl))]) + "\n" + \
                part_defs(PG, "Lw", "len") + "\n" + \
                iso_defs(pack(R, 32), 81, iso["sigma"], iso["pi"], iso["index"], 7, Rn, "Lw", "len", 81,
                         f"rep3_6W{q}") + "\n" + \
                hiso_thm(7, Rn, f"rep3_6W{q}") + f"\nend {NS}.{mod}\n"
            S = mod
            cases.append(f"""  · rw [{S}.hLw] at hL
    have hsl : {S}.Lw.Sublist {C}.L := by rw [← {S}.hLw]; exact filterBits_sublist _ _
    exact ⟨{q}, by norm_num, equiv_of_layersN (n := 7) (t := 2) (by norm_num) hY σ π hsh hL (hsl.nodup hnd)
      (fun a ha => hlt a (hsl.subset ha)) {S}.hPW {S}.hPR {S}.hRlt {S}.hM {S}.hTs {S}.hroot
      {S}.hsub {S}.hpb {S}.hpc {S}.hsig {S}.hpi {S}.hiso {S}.hXl
      (le_of_eq (hY.1.trans (card36_{q}).symm))⟩""")
        E = f"E{p:02d}"
        imports = ["MdsQ9.Chain.Reps5Ok"] + ([f"{NS}.{U}s{i}" for i in range(len(subs))] if big else []) + \
            [f"{NS}.{m}" for m in smods]
        out[f"MdsQ9/Cert/K6/{E}.lean"] = mod_head(
            imports, f"K6.1: the `(8, 9³, 6)` codes over `{rep['id']}`",
            f"""Every `(8, 9³, 6)` code whose normalized shortening is `{Rn}` is equivalent to one of
`rep3_6 q`: its prefixes are one of the {len(sols)} listed sets of `{U}` (`union_sols`), and
each set gives the code class (`equiv_of_layersN`, data in `{smods[0]} …`).""",
            f"{NS}.{U}") + (hsub_text + "\n" if big else "") + f"""/-- K6.1 for `{rep['id']}`. -/
""" + equiv_stmt(Rn) + f"""  have hnd := nodup_of_ascB _ {C}.nd
  have hlt := all_lt {C}.lt
""" + use.replace("(nodup_of_ascB _ " + C + ".nd)\n    (all_lt " + C + ".lt)", "hnd hlt") + f"""  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [← List.getD_eq_getElem _ 0 hi] at hL
  rw [show {U}.sols.length = {len(sols)} from rfl] at hi
  interval_cases i
""" + "\n".join(cases) + f"""

end {NS}.{U}
"""
        alls.append(f"{NS}.{U}")
    # ---- all species
    imports = []
    for p, rep in enumerate(reps):
        imports.append(f"{NS}.{'E' if d['union'][p]['sols'] else 'U'}{p:02d}")
    out["MdsQ9/Cert/K6/All.lean"] = mod_head(
        imports, "K6.1: all 56 species",
        "`species`: for every representative `rep5 p`, an `(8, 9³, 6)` code with this normalized "
        "shortening is\nequivalent to one of `rep3_6 q` (the theorems `equiv` of `U<pp>` and `E<pp>`).",
        f"{NS}") + f"""theorem species {{Y : Finset (Fin 8 → Fin 9)}} (hY : IsCode Y (9 ^ 3) 6) (σ : Equiv.Perm (Fin 7))
    (π : Fin 7 → Equiv.Perm (Fin 9)) (p : ℕ) (hp : p < 56)
    (hsh : shorten (Y.image (extMap σ π)) = rep5 p) : ∃ q < 5, CodeEquiv Y (rep3_6 q) := by
  interval_cases p
""" + "\n".join(f"  · exact {a}.equiv hY σ π hsh" for a in alls) + f"""

end {NS}
"""
    return out


def generate():
    d = load()
    out = {}
    reps = d["reps"]
    out["MdsQ9/Chain/Reps7.lean"] = reps_file(reps)
    for p, rep in enumerate(reps):
        R, L = rep["words"], d["cands"][p]
        rows, top, root = sim_dfs(R, L)
        print(f"K4.1 {rep['id']}: {len(L)} candidates", file=sys.stderr)
        out[f"MdsQ9/Cert/K4/C{p:02d}.lean"] = cand_file(p, rep, L, rows, top, root)
    assert d["desarg"] == 0
    L0 = d["cands"][0]
    colors = d["colors"]
    PW, PG = pack(L0, 32), pack(colors, 4)
    steps = [(v, ws) for v, _k, ws in d["prop"]]
    sim_color(PW, PG, len(L0), d["rainbow"], steps)
    out["MdsQ9/Cert/K4/Color.lean"] = color_file(PW, PG, d["rainbow"], steps)
    R0 = reps[0]["words"]
    PR = pack(R0, 32)
    sig, pi = d["iso"]["sigma"], d["iso"]["pi"]
    assert is_perm(sig, 10) and all(is_perm(row, 9) for row in pi)
    Yw = [R0[x] if x < 81 else L0[x - 81] + 9 ** 9 * colors[x - 81] for x in range(729)]
    pairs = sorted(zip(d["target"]["words"], d["iso"]["index"]), key=lambda t: t[0] % 729)
    Dl, Xl = [a for a, _ in pairs], [x for _, x in pairs]
    for i, (a, x) in enumerate(pairs):
        assert a % 729 == i
        psi = sum(9 ** j * (pi[j][dgt(a, sig[j] % 10)] % 9) for j in range(10))
        assert psi == Yw[x]
    assert d["target"]["id"] == "n10k3-01"
    out["MdsQ9/Cert/K4/Iso.lean"] = iso_file(PR, sig, pi, Dl, Xl, d["target"])
    return out


def main(argv):
    out = generate()
    out.update(generate5())
    out.update(generate6a())
    if "--check" in argv:
        bad = 0
        for rel, text in out.items():
            p = ROOT / rel
            if not p.exists() or p.read_text(encoding="utf-8") != text:
                print(f"DIFFERS {rel}")
                bad += 1
        for p in sorted((ROOT / "MdsQ9/Cert").glob("**/*.lean")):
            if str(p.relative_to(ROOT)) not in out:
                print(f"EXTRA {p.relative_to(ROOT)}")
                bad += 1
        print(f"gen_chain --check: {len(out)} files, " + ("OK" if not bad else f"{bad} differ"))
        return 1 if bad else 0
    for rel, text in out.items():
        p = ROOT / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    print(f"gen_chain: wrote {len(out)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
