#!/usr/bin/env python3
"""Generate the certificate modules of the chain (stage 3), deterministically.

Input: certs/k4.json, certs/k5.json, certs/k6a.json and certs/k6b.json, exported by covering-arrays-theory/scripts/fernziel/lean_export/export.py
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


# Generation (default) runs every simulated checker in full. `--check` (CI) skips the simulations
# whose only result is an assertion (the node checks of the cover searches and the search of the
# count step of t = 7): the output does not depend on them, and the Lean kernel checks the same.
VERIFY = True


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


# ================================================================ step K6.2 and the count

SEG6B_U = 300     # records per segment theorem of a union chain (ecTo)
SEG6B_L = 400     # records per segment theorem of a layer chain
MOD6B_U = 2400    # records per segment module of a union chain
MOD6B_L = 3000    # records per segment module of a layer tree


def ec_tree(ec, records, seg):
    """The search tree cut into segments for `ecTo` (MdsQ9/Chain/Closed.lean). A segment runs
    from a state along single children; it ends after `seg` records, at a node with no or several
    children, or before a listed leaf. Its end stack (the children of its last record) gets
    literal states `X<k>`. Returns the root record, the segments (start, records, end refs) in
    the order of the search, the states and the set of leaf refs; asserts every step."""
    root = records[0]
    assert not VERIFY or ec.node(0, ec.full, root)
    pos = 1
    segs, states, leaves = [], [], set()

    def is_leaf(x):
        return x[1] == 0 and x[0] in ec.sols

    def walk(ref, x):
        nonlocal pos
        cur = []
        while True:
            S, A = x
            r = records[pos]
            pos += 1
            assert not VERIFY or ec.node(S, A, r)
            ch = [ec.child(S, A, v) for v in r[1]]
            cur.append(r)
            if len(ch) == 1 and not is_leaf(ch[0]) and len(cur) < seg:
                x = ch[0]
                continue
            refs = []
            for y in ch:
                states.append(y)
                refs.append(len(states) - 1)
            segs.append((ref, cur, refs))
            for k, y in zip(refs, ch):
                if is_leaf(y):
                    leaves.add(k)
                else:
                    walk(k, y)
            return

    for c, u in enumerate(root[1]):
        x = ec.child(0, ec.full, u)
        assert not is_leaf(x)
        walk(("root", c), x)
    assert pos == len(records)
    return root, segs, states, leaves


def lean_state(x):
    return f"({x[0]}, {x[1]})"


def tree_defs(states):
    return "\n".join(f"/-- Search state {k}. -/\ndef X{k} : ℕ × ℕ :=\n  {lean_state(x)}\n"
                     for k, x in enumerate(states))


def ref_text(ref, conf, full):
    if isinstance(ref, tuple):
        return f"(ecChild {conf} 0 {full} (root.2.getD {ref[1]} 0))"
    return f"X{ref}"


def seg_thms_group(segs, group, H, conf, okP, full):
    out = []
    for j in group:
        ref, rs, fin = segs[j]
        out.append(f"""/-- Records of segment {j}. -/
def cs{j} : List ECRec := {lean_recs(rs)}

theorem g{j} : ecTo {H} {conf} {okP} [{", ".join(f"X{k}" for k in fin)}] cs{j}
    [{ref_text(ref, conf, full)}] = true := by
  decide +kernel
""")
    return "\n".join(out)


def local_closed(start, ext, ref):
    """`ECClosed … ref` from the theorems `cl<j>` of the segment modules (see `local_tree`)."""
    j = start[ref]
    return f"cl{j}" + "".join(f" ({local_closed(start, ext, x)})" for x in ext[j])


def tree_closed(segs, leaves, ref, pre):
    """The term `ECClosed … ref` from the segments (recursively through the end stacks)."""
    start = {r: j for j, (r, _, _) in enumerate(segs)}

    def closed(r):
        if r in leaves:
            return "ecClosed_leaf (by decide +kernel)"
        j = start[r]
        return f"ecClosed_of_ecTo {pre}g{j} ({allc(segs[j][2])})"

    def allc(fin):
        if not fin:
            return "fun _ h => absurd h List.not_mem_nil"
        return f"List.forall_mem_cons.2 ⟨{closed(fin[0])}, {allc(fin[1:])}⟩"

    return closed(ref)


def seg_groups(segs, per):
    """Segments grouped into modules: consecutive segments, at most `per` records each."""
    groups, cur, n = [], [], 0
    for j, (_, rs, _) in enumerate(segs):
        if cur and n + len(rs) > per:
            groups.append(cur)
            cur, n = [], 0
        cur.append(j)
        n += len(rs)
    if cur:
        groups.append(cur)
    return groups


def sim_dfs16(R, L, n, s):
    """The checker dfsS on the tables tab16 (MdsQ9/Chain/Cand16.lean), split by the first three
    digits (`branch3`): the leaves of branch (v, w, x) are Ls[v][9 w + x]."""
    N = len(R)
    rows = [[sum(16 ** i for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)] for j in range(n)]
    top = sum(8 * 16 ** i for i in range(N))
    root = sum((7 - s) * 16 ** i for i in range(N))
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

    Ls = []
    for v in range(9):
        Lv = []
        for w in range(9):
            for x in range(9):
                leaves.clear()
                S3 = root + rows[0][v] + rows[1][w] + rows[2][x]
                if S3 & top == 0:
                    rec(3, 729, v + 9 * w + 81 * x, S3)
                Lv.append(list(leaves))
        Ls.append(Lv)
    assert [e for Lv in Ls for b in Lv for e in b] == L, "candidates not in search order"
    return rows, top, root, nodes[0], Ls


def reps46_file(t4):
    tdefs = [big_list(f"rep4_6W{r}", c["words"],
                      f"`{c['id']}` (data set `data/mds_q9`, `sha256_words = {c['sha256_words']}`)")
             for r, c in enumerate(t4)]
    tnames = ", ".join(f"rep4_6W{r}" for r in range(len(t4)))
    return HEADER + f"""module

public import MdsQ9.Chain.Words

/-!
# The three `(9, 9⁴, 6)` codes `n09k4-01 … 03` (generated by `tools/gen_chain.py`, do not edit)

`rep4_6W0 … rep4_6W2`: the words of `n09k4-01 … n09k4-03` of the data set `data/mds_q9` of
`covering-arrays-theory` (length 9, 6561 words, minimum distance 6), as word numbers
`∑ j, 9^j w_j` (`MdsQ9/Chain/Words.lean`), sorted; K6.2 shows under B5 that every `(9, 9⁴, 6)`
code is equivalent to one of them.
-/

@[expose] public section

namespace MdsQ9.Chain

""" + "\n".join(tdefs) + f"""
/-- The word lists of the three `(9, 9⁴, 6)` codes. -/
def rep4_6L : List (List ℕ) := [{tnames}]

/-- The code `n09k4-0(r+1)`, `r < 3`. -/
def rep4_6 (r : ℕ) : Finset (Fin 9 → Fin 9) := ofList 9 (rep4_6L.getD r [])

end MdsQ9.Chain
"""


def reps46ok_file(nt):
    cards = "\n".join(f"""theorem asc46_{r} : ascB (fun x => x) rep4_6W{r} = true := by decide +kernel

theorem lt46_{r} : rep4_6W{r}.all (fun a => decide (a < 9 ^ 9)) = true := by decide +kernel

theorem card46_{r} : (ofList 9 rep4_6W{r}).card = 6561 :=
  (card_ofList_asc asc46_{r} lt46_{r}).trans (by decide +kernel)
""" for r in range(nt))
    return HEADER + f"""module

public import MdsQ9.Chain.LayersEquiv
public import MdsQ9.Chain.Reps46

/-!
# The sizes of the codes `rep4_6 r` (generated by `tools/gen_chain.py`, do not edit)

`card46_r`: the {nt} codes `rep4_6 r` have 6561 words (the lists are strictly increasing).
-/

@[expose] public section

namespace MdsQ9.Chain

{cards}
end MdsQ9.Chain
"""


def equiv6b_stmt(Rname):
    return f"""theorem equiv {{Y : Finset (Fin 9 → Fin 9)}} (hY : IsCode Y (9 ^ 4) 6) (σ : Equiv.Perm (Fin 8))
    (π : Fin 8 → Equiv.Perm (Fin 9)) (hsh : shorten (Y.image (extMap σ π)) = ofList 8 {Rname}) :
    ∃ r < 3, CodeEquiv Y (rep4_6 r) := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (3 + 1)) (8 - 3 + 1) := isCode_extMap σ π hY
"""


def hconf_thm(n, k, Lname, lenname):
    return f"""theorem hconf : ∀ u < {Lname}.length, ∀ v < {Lname}.length,
    agr {n} ({Lname}.getD u 0) ({Lname}.getD v 0) < {k} →
      (confMask M (2 ^ {Lname}.length - 1) (slotW PW 32 u) Ts).testBit v = false := by
  rw [hM]; exact hconf_confMask hPW hTs
"""


def candS_split(C, title, Rname, L, Ls, n, s, rows, top, root, ns, parts=3):
    """As `candS_file`, with the 9 branch theorems in `parts` modules `<C>b<k>` (kernel memory);
    the theorem `cand` is `cand_text`, placed in a module importing them."""
    rowtxt = "[" + ",\n    ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows) + "]"
    out = {}
    out[f"MdsQ9/Cert/K62/{C}.lean"] = HEADER + f"""module

public import MdsQ9.Chain.CandS
public import MdsQ9.Chain.Step
public import MdsQ9.Chain.Reps5

/-!
# {title} (generated by `tools/gen_chain.py`, do not edit)

All words of length {n} that agree with every word of `{Rname}` in at most {s} coordinates:
{len(L)} words, in the order of the depth-first search, in 9 sublists by digit 0. The 9 branch
theorems are in `{C}b0 … {C}b{parts - 1}`. Checker: `MdsQ9/Chain/CandS.lean`.
-/

@[expose] public section

set_option maxRecDepth 100000

namespace {ns}.{C}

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

theorem hrows : rows.length = {n} ∧ ∀ k < {n}, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf {Rname} k v := by
  decide +kernel

theorem hTOP : TOP = topOf {Rname} := by decide +kernel

theorem hS0 : S0 = rootB ({3} - {s}) {Rname} := by decide +kernel

end {ns}.{C}
"""
    per = (9 + parts - 1) // parts
    for k in range(parts):
        vs = range(per * k, min(9, per * (k + 1)))
        out[f"MdsQ9/Cert/K62/{C}b{k}.lean"] = mod_head(
            [f"{ns}.{C}"], f"{title}: branches {vs[0]} … {vs[-1]}",
            f"The branch theorems `b{vs[0]} … b{vs[-1]}` of the search over `{C}.L` (`branchS`, "
            f"`MdsQ9/Chain/CandS.lean`).", f"{ns}.{C}") + "\n".join(
            f"theorem b{v} : branchS TOP rows S0 {v} (Ls.getD {v} []) = true := by decide +kernel\n"
            for v in vs) + f"\nend {ns}.{C}\n"
    cand_text = f"""theorem cand : ∀ u : Fin {n} → Fin 9, (∀ a ∈ {Rname}, {n - s} ≤ hammingDist u (dec {n} a)) →
    enc u ∈ {C}.L :=
  candS {n} {s} (by norm_num) (by norm_num) {Rname} {C}.rows {C}.TOP {C}.S0 {C}.Ls {C}.hrows {C}.hTOP {C}.hS0
    fun v hv => by interval_cases v; exacts [{", ".join(f"{C}.b{v}" for v in range(9))}]
"""
    return out, [f"{ns}.{C}b{k}" for k in range(parts)], cand_text


def hm_rows(n, Lname, N):
    """`hM` by `maskChk_of_rows` (MdsQ9/Chain/LayersC.lean): one theorem per column."""
    return "".join(f"theorem hM{j} : bitChkRow {j} M 0 {Lname} = true := by decide +kernel\n\n"
                   for j in range(n)) + f"""theorem hM : M = mkMasks {n} {Lname} :=
  maskChk_of_rows (N := {N}) (by decide +kernel) fun j hj => by
    interval_cases j
    exacts [{", ".join(f"hM{j}" for j in range(n))}]
"""


def ec_base_rows(*args):
    """`ec_base_defs` with `hM` by columns."""
    text = ec_base_defs(*args)
    PWv, M, Ts, root, okP, Lname, lenname, N, setname, setdoc, setv, n, k = args
    old = f"theorem hM : M = mkMasks {n} {Lname} := maskChk_spec (N := {N}) (by decide +kernel)\n"
    assert old in text
    return text.replace(old, hm_rows(n, Lname, N))


def hiso_blocks(n, Rname, Dname, NR, nD, block=1024):
    """`hiso` block by block (`isoL_append_of`), the blocks of `big_list` (`Dname<b>`, `Xl<b>`)."""
    nb = (nD + block - 1) // block
    assert nb > 1
    out = "".join(f"""theorem hiso{b} : isoL {n + 1} sig pi (ywN {n} {NR} PR PW PG) {Dname}{b} Xl{b} = true := by
  decide +kernel

""" for b in range(nb))
    t = "hiso0"
    for b in range(1, nb):
        t = f"isoL_append_of ({t}) hiso{b}"
    return out + f"""theorem hiso : isoL {n + 1} sig pi (ywN {n} {Rname}.length PR PW PG) {Dname} Xl = true := by
  rw [hRlen, {Dname}, Xl]
  exact {t}
"""


def generate6b():
    d = load_step("k6b")
    out = {}
    t3, t4 = d["t3"], d["t4"]
    assert len(t3) == 5 and len(t4) == 3
    k6a = load_step("k6a")
    assert [c["words"] for c in k6a["t3"]] == [c["words"] for c in t3], "t3 differs from k6a"
    for c in t4:
        assert c["words"] == sorted(c["words"]) and len(c["words"]) == 6561
    out["MdsQ9/Chain/Reps46.lean"] = reps46_file(t4)
    out["MdsQ9/Chain/Reps46Ok.lean"] = reps46ok_file(len(t4))
    NS = "MdsQ9.Cert.K62"
    T84, T83 = subsets(8, 4), subsets(8, 3)
    species = []
    for q, c in enumerate(t3):
        R, L = c["words"], d["cands3"][q]
        Rn = f"rep3_6W{q}"
        rows, top, rootc, nodes, Ls = sim_dfsS(R, L, 8, 3)
        assert len(L) == len(set(L)) and all(e < 9 ** 8 for e in L)
        C, U = f"C{q}", f"U{q}"
        cfiles, cmods, cand_text = candS_split(C, f"K6.2: candidates of `{c['id']}`", Rn, L, Ls, 8, 3, rows,
                                               top, rootc, NS)
        out.update(cfiles)
        un = d["union"][q]
        print(f"K6.2 {c['id']}: {len(L)} candidates, {nodes} dfs nodes, union {len(un['records'])} "
              f"records, {len(un['sols'])} solutions", file=sys.stderr)
        species.append(f"{NS}.{U}")
        if not L:
            assert not un["records"] and not un["sols"]
            out[f"MdsQ9/Cert/K62/{U}.lean"] = mod_head(
                ["MdsQ9.Chain.Layers", "MdsQ9.Chain.Reps46"] + cmods,
                f"K6.2: no candidates for `{c['id']}`",
                f"""`{Rn}` has no candidate (`{C}.L = []`), so no `(9, 9⁴, 6)` code has this normalized
shortening (`no_speciesN`, `MdsQ9/Chain/Layers.lean`): the theorem `equiv` holds vacuously.""",
                f"{NS}.{U}") + cand_text + f"""
/-- K6.2 for `{c['id']}`: no `(9, 9⁴, 6)` code has this shortening. -/
""" + equiv6b_stmt(Rn) + f"""  exact (no_speciesN hY2 (by norm_num) hsh cand (by rw [{C}.len]; norm_num)).elim

end {NS}.{U}
"""
            continue
        sols = un["sols"]
        okP_py = lambda P, R=R: pat_ok(P, 8, 4) and all(not all(dgt(a, j) == v for j, v in P) for a in R)
        ec = EC(L, 8, T84, okP_py, set(sols))
        rootU, segsU, statesU, leavesU = ec_tree(ec, un["records"], SEG6B_U)
        MR = masks_of(R, 8)
        okL = "(fun P => patOk 8 4 P && noHitM MR (2 ^ 729 - 1) P)"
        full = f"(2 ^ {len(L)} - 1)"
        conf = ec_conf(full)
        H = f"(patMask M {full})"
        nseg = len(segsU)
        groups = seg_groups(segsU, MOD6B_U)
        out[f"MdsQ9/Cert/K62/{U}.lean"] = mod_head(
            ["MdsQ9.Chain.LayersC"] + cmods,
            f"K6.2: the union cover of `{c['id']}`",
            f"""The search of `union_solsC` (`MdsQ9/Chain/LayersC.lean`) over the candidates `{C}.L`:
every conflict-free set of candidates that hits all patterns of 4 columns missed by `{Rn}`
(test by the column masks `MR` of `{Rn}`, `noHitM`) is one of the {len(sols)} listed sets `sols`
(bit sets over the candidates). The tree below the root consists of chains, cut into {nseg}
segments (`ecTo`, `MdsQ9/Chain/Closed.lean`) between the search states `X<k>` listed here; the
segments are checked in `{U}s0 … {U}s{len(groups) - 1}`.""",
            f"{NS}.{U}") + cand_text + f"""
/-- The column masks `mkMasks 8 {Rn}`. -/
def MR : List (List ℕ) :=
  {lean_ll(MR, per=1)}

theorem hMR : MR = mkMasks 8 {Rn} := maskChk_spec (N := 729) (by decide +kernel)

theorem hRlen : {Rn}.length = 729 := by decide +kernel

""" + ec_base_rows(pack(L, 32), ec.M, T84, rootU, okL, f"{C}.L", f"{C}.len", len(L),
                   "sols", "The listed sets.", sols, 8, 4) + f"""
theorem hok : ∀ P, {okL} P = true → patOk 8 (3 + 1) P = true ∧ noHit {Rn} P = true := by
  intro P h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, noHit_of_noHitM h.1 ?_⟩
  rw [← hMR, hRlen]
  exact h.2

""" + hconf_thm(8, 4, f"{C}.L", f"{C}.len") + "\n" + tree_defs(statesU) + f"\nend {NS}.{U}\n"
        for gi, group in enumerate(groups):
            out[f"MdsQ9/Cert/K62/{U}s{gi}.lean"] = mod_head(
                [f"{NS}.{U}"], f"K6.2: segments of the union cover of `{c['id']}`, part {gi}",
                f"Segments {group[0]} … {group[-1]} of the search below `{U}.root`. Checker: `ecTo`, "
                f"`MdsQ9/Chain/Closed.lean`.",
                f"{NS}.{U}") + seg_thms_group(segsU, group, H, conf, okL, full) + f"\nend {NS}.{U}\n"
        full_l = f"(2 ^ {C}.L.length - 1)"
        conf_l = ec_conf(full_l)
        hsub = f"""/-- The children of the root are closed (form of the hypothesis `hsub` of `union_solsC`). -/
theorem hsub : ∀ i < root.2.length, ECClosed (patMask M {full_l}) {conf_l} {okL} sols
    (ecChild {conf_l} 0 {full_l} (root.2.getD i 0)) := by
  rw [{C}.len]
  intro i hi
  rw [show root.2.length = {len(rootU[1])} from rfl] at hi
  interval_cases i
  exacts [{", ".join(tree_closed(segsU, leavesU, ("root", c), "") for c in range(len(rootU[1])))}]
"""
        # ---- the solutions
        smods, cases, imports = [], [], []
        for si, sd in enumerate(un["split"]):
            m = sols[si]
            assert sd["mask"] == m
            Lw = [e for i, e in enumerate(L) if m >> i & 1]
            assert len(Lw) == 5832
            layers = sd["layers"]
            ecl = EC(Lw, 8, T83, lambda P: pat_ok(P, 8, 3), set(layers))
            rootl, segsL, statesL, leavesL = ec_tree(ecl, sd["records"], SEG6B_L)
            PG = pack(sd["colors"], 4)
            part_ok(layers, PG, len(Lw))
            r = sd["cls"]
            D = t4[r]["words"]
            Yw = R + [w + 9 ** 8 * g for w, g in zip(Lw, sd["colors"])]
            iso = sd["iso"]
            sim_iso(iso["sigma"], iso["pi"], D, iso["index"], Yw, 9)
            S = f"S{q}_{si}"
            smods.append(S)
            okl = "(patOk 8 3)"
            fulll = f"(2 ^ {len(Lw)} - 1)"
            confl = ec_conf(fulll)
            Hl = f"(patMask M {fulll})"
            lgroups = seg_groups(segsL, MOD6B_L)
            out[f"MdsQ9/Cert/K62/{S}.lean"] = mod_head(
                ["MdsQ9.Chain.LayersC", "MdsQ9.Chain.Reps46", f"{NS}.{U}"],
                f"K6.2: solution {si} of the union cover of `{c['id']}`, its layers and `{t4[r]['id']}`",
                f"""`Lw`: the {len(Lw)} candidates in the set `{U}.sols[{si}]`. The search of `layers_isoC`
(`MdsQ9/Chain/LayersC.lean`): every conflict-free set of them that hits all patterns of 3
columns is one of the 8 sets `layers`, which partition `Lw`; `PG` the class of each vertex. The
tree below the root is cut into segments (search states `X<k>` here, segments in
`{S}s0 … {S}s{len(lgroups) - 1}`). `Xl`: the isomorphism from `{t4[r]['id']}` (`rep4_6W{r}`) to
`Y_g = ({Rn} × {{0}}) ∪ {{(w_v, g v)}}`. Checkers: `MdsQ9/Chain/Cover.lean`, `Closed.lean`,
`IsoN.lean`.""",
                f"{NS}.{S}") + big_list("Lw", Lw, f"The candidates in the set `{U}.sols[{si}]`") + f"""
theorem hLw : filterBits ({U}.sols.getD {si} 0) {C}.L = Lw := by decide +kernel

theorem len : Lw.length = {len(Lw)} := by decide +kernel

""" + ec_base_rows(pack(Lw, 32), ecl.M, T83, rootl, okl, "Lw", "len", len(Lw), "layers",
                   "The 8 layers (bit sets over `Lw`).", layers, 8, 3) + "\n" + \
                hconf_thm(8, 3, "Lw", "len") + "\n" + \
                part_defs(PG, "Lw", "len") + "\n" + \
                iso_defs(pack(R, 32), 729, iso["sigma"], iso["pi"], iso["index"], 8, Rn, "Lw", "len", 729,
                         f"rep4_6W{r}") + "\n" + \
                hiso_blocks(8, Rn, f"rep4_6W{r}", 729, len(D)) + "\n" + tree_defs(statesL) + f"\nend {NS}.{S}\n"
            for gi, group in enumerate(lgroups):
                out[f"MdsQ9/Cert/K62/{S}s{gi}.lean"] = mod_head(
                    [f"{NS}.{S}"], f"K6.2: segments of the layer search of `{S}`, part {gi}",
                    f"Segments {group[0]} … {group[-1]} of the search below `{S}.root`. Checker: `ecTo`, "
                    f"`MdsQ9/Chain/Closed.lean`.",
                    f"{NS}.{S}") + seg_thms_group(segsL, group, Hl, confl, okl, fulll) + f"\nend {NS}.{S}\n"
                imports.append(f"{NS}.{S}s{gi}")
            full_w = f"(2 ^ {S}.Lw.length - 1)"
            conf_w = f"(fun u => confMask {S}.M {full_w} (slotW {S}.PW 32 u) {S}.Ts)"
            pre = f"{S}."
            hsubl = f"""    have hsub{si} : ∀ i < {S}.root.2.length, ECClosed (patMask {S}.M {full_w}) {conf_w} (patOk 8 3)
        {S}.layers (ecChild {conf_w} 0 {full_w} ({S}.root.2.getD i 0)) := by
      rw [{S}.len]
      intro i hi
      rw [show {S}.root.2.length = {len(rootl[1])} from rfl] at hi
      interval_cases i
      exacts [{", ".join(tree_closed(segsL, leavesL, ("root", c), pre) for c in range(len(rootl[1])))}]
"""
            cases.append(f"""  · rw [{S}.hLw] at hL
    have hsl : {S}.Lw.Sublist {C}.L := by rw [← {S}.hLw]; exact filterBits_sublist _ _
{hsubl}    exact ⟨{r}, by norm_num, equiv_of_layersC (n := 8) (t := 3) (by norm_num) hY σ π hsh hL
      (hsl.nodup hnd) (fun a ha => hlt a (hsl.subset ha)) {S}.hPW {S}.hPR {S}.hRlt {S}.hM
      (conf := {conf_w}) {S}.hconf {S}.hroot hsub{si} {S}.hpb {S}.hpc {S}.hsig {S}.hpi {S}.hiso {S}.hXl
      (le_of_eq (hY.1.trans (card46_{r}).symm))⟩""")
        E = f"E{q}"
        imps = ["MdsQ9.Chain.Reps46Ok"] + [f"{NS}.{U}s{gi}" for gi in range(len(groups))] + \
            [f"{NS}.{m}" for m in smods] + imports
        out[f"MdsQ9/Cert/K62/{E}.lean"] = mod_head(
            imps, f"K6.2: the `(9, 9⁴, 6)` codes over `{c['id']}`",
            f"""Every `(9, 9⁴, 6)` code whose normalized shortening is `{Rn}` is equivalent to one of
`rep4_6 r`: its prefixes are one of the {len(sols)} listed sets of `{U}` (`union_solsC`, the
chains closed segment by segment), and each set gives the code class (`equiv_of_layersC`, data
in `{smods[0]} …`).""",
            f"{NS}.{U}") + hsub + f"""
/-- K6.2 for `{c['id']}`. -/
""" + equiv6b_stmt(Rn) + f"""  have hnd := nodup_of_ascB _ {C}.nd
  have hlt := all_lt {C}.lt
  obtain ⟨m, hm, hL⟩ := union_solsC (by norm_num) hY2 hsh cand hnd hlt hM
    (conf := {conf_l}) hconf (okP := {okL}) hok hroot hsub
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [← List.getD_eq_getElem _ 0 hi] at hL
  rw [show sols.length = {len(sols)} from rfl] at hi
  interval_cases i
""" + "\n".join(cases) + f"""

end {NS}.{U}
"""
        species[-1] = f"{NS}.{U}"
    # ---- the count
    counts = []
    for r, c in enumerate(t4):
        R, L = c["words"], d["cands4"][r]
        Rn = f"rep4_6W{r}"
        assert len(L) == 9 ** 5 - 9 ** 4 and len(set(L)) == len(L)
        rows, top, rootc, nodes, Ls = sim_dfs16(R, L, 9, 4)
        print(f"count {c['id']}: {len(L)} candidates, {nodes} dfs nodes", file=sys.stderr)
        N = f"N{r}"
        rowtxt = "[" + ",\n    ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows) + "]"
        out[f"MdsQ9/Cert/K62/{N}R.lean"] = mod_head(
            ["MdsQ9.Chain.Cand16", "MdsQ9.Chain.Reps46"], f"The count: tables of `{c['id']}`",
            f"""Tables `tab16 {Rn} j v` of the candidate checker with 4-bit counters
(`MdsQ9/Chain/Cand16.lean`), its top bits and the counters at the root (start value 3, i.e.
`s = 4`), each row checked by its own theorem, block by block (`tab16_append`).""",
            f"{NS}.{N}") + f"""/-- Tables `tab16 {Rn} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {rowtxt}

/-- `top16 {Rn}`. -/
def TOP : ℕ :=
  {top}

/-- `root16 3 {Rn}`. -/
def S0 : ℕ :=
  {rootc}

theorem hTOP : TOP = top16 {Rn} := by decide +kernel

theorem hS0 : S0 = root16 (7 - 4) {Rn} := by decide +kernel

""" + "\n".join(f"""theorem row{j} : ∀ v < 9, (rows.getD {j} []).getD v 0 = tab16 {Rn} {j} v := by
  rw [{Rn}]
  simp only [tab16_append]
  decide +kernel
""" for j in range(9)) + f"""
theorem hrows : rows.length = 9 ∧ ∀ k < 9, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 {Rn} k v := by
  refine ⟨rfl, fun k hk => ?_⟩
  interval_cases k
  exacts [{", ".join(f"row{j}" for j in range(9))}]

end {NS}.{N}
"""
        for v in range(9):
            Lv = Ls[v]
            out[f"MdsQ9/Cert/K62/{N}_{v}.lean"] = mod_head(
                [f"{NS}.{N}R"], f"The count: candidates of `{c['id']}` with digit 0 equal to {v}",
                f"""`Lv`: the candidates with digit 0 equal to {v}, in 81 sublists by the digits 1 and 2
(`branch3`, `MdsQ9/Chain/Cand16.lean`), {sum(len(b) for b in Lv)} words.""",
                f"{NS}.{N}.B{v}") + f"""set_option maxRecDepth 100000

/-- The candidates of the branches `({v}, w, x)`, sublist `9 w + x`. -/
def Lv : List (List ℕ) :=
  {lean_ll(Lv)}

""" + "\n".join(f"""theorem b{w}_{x} : branch3 TOP rows S0 {v} {w} {x} (Lv.getD (9 * {w} + {x}) []) = true := by
  decide +kernel
""" for w in range(9) for x in range(9)) + f"""
theorem hb : ∀ w < 9, ∀ x < 9, branch3 TOP rows S0 {v} w x (Lv.getD (9 * w + x) []) = true := by
  intro w hw x hx
  interval_cases w <;> interval_cases x
  exacts [{", ".join(f"b{w}_{x}" for w in range(9) for x in range(9))}]

end {NS}.{N}.B{v}
"""
        out[f"MdsQ9/Cert/K62/{N}.lean"] = mod_head(
            ["MdsQ9.Chain.Count"] + [f"{NS}.{N}_{v}" for v in range(9)],
            f"The count: the candidates of `{c['id']}`",
            f"""`count`: at most `9⁵ − 9⁴ = 52488` words of length 9 agree with every word of `rep4_6 {r}`
in at most 4 coordinates: the {len(L)} words of `Ls` (`cand16_3`, `card_candSet_le`).""",
            f"{NS}.{N}") + f"""/-- The candidates, by digit 0. -/
def Ls : List (List (List ℕ)) := [{", ".join(f"B{v}.Lv" for v in range(9))}]

theorem hb : ∀ v < 9, ∀ w < 9, ∀ x < 9,
    branch3 TOP rows S0 v w x ((Ls.getD v []).getD (9 * w + x) []) = true := by
  intro v hv
  interval_cases v
  exacts [{", ".join(f"B{v}.hb" for v in range(9))}]

theorem len : Ls.flatten.flatten.length = 9 ^ 5 - 9 ^ 4 := by decide +kernel

/-- **The count for `{c['id']}`.** -/
theorem count : (candSet 4 (rep4_6 {r})).card ≤ 9 ^ 5 - 9 ^ 4 := by
  rw [← len]
  refine card_candSet_le fun u hu => cand16_3 9 4 (by norm_num) (by norm_num) {Rn} rows TOP S0 Ls hrows
    hTOP hS0 hb u fun a ha => hu _ (mem_ofList.mpr ⟨a, ha, rfl⟩)

end {NS}.{N}
"""
        counts.append(f"{NS}.{N}")
    out["MdsQ9/Cert/K62/All.lean"] = mod_head(
        ["MdsQ9.Chain.Reps5Ok", "MdsQ9.Chain.Reps46Ok"] + species + [f"{NS}.E{q}" for q in range(5)
                                                                   if d["cands3"][q]] + counts,
        "K6.2 and the count: all classes",
        "`species`: for every code `rep3_6 q`, a `(9, 9⁴, 6)` code with this normalized shortening is\n"
        "equivalent to one of `rep4_6 r` (the theorems `equiv` of `U<q>` and `E<q>`). `count`: each\n"
        "`rep4_6 r` has at most `9⁵ − 9⁴` candidates (`N<r>`).",
        f"{NS}") + f"""theorem species {{Y : Finset (Fin 9 → Fin 9)}} (hY : IsCode Y (9 ^ 4) 6) (σ : Equiv.Perm (Fin 8))
    (π : Fin 8 → Equiv.Perm (Fin 9)) (q : ℕ) (hq : q < 5)
    (hsh : shorten (Y.image (extMap σ π)) = rep3_6 q) : ∃ r < 3, CodeEquiv Y (rep4_6 r) := by
  interval_cases q
""" + "\n".join(f"  · exact {a}.equiv hY σ π hsh" for a in species) + f"""

theorem count (r : ℕ) (hr : r < 3) : (candSet 4 (rep4_6 r)).card ≤ 9 ^ 5 - 9 ^ 4 := by
  interval_cases r
  exacts [{", ".join(f"{a}.count" for a in counts)}]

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


# ================================================================ t = 7 (stage 5b, part 1)
#
# K7.2 (7, 9^3, 5) -> (8, 9^4, 5), K7.3 (8, 9^4, 5) -> (9, 9^5, 5) and the count step of t = 7
# (certs/k7a.json, k7b.json, k7n.json). As K6.2, with three changes for the sizes of t = 7
# (STUFE5A §§2, 4): long numbers as chunked hex literals (`jn`, MdsQ9/Chain/Forced.lean), checks
# over long lists block by block (`packChk_append`, `partCol_of_T_aux`, `tab16_append`), and the
# forced classes of K7.3 by counting (`prefN_forced`).

SEG7_2U = 300     # records per segment theorem: K7.2 union (13.5 ms, 0.65 GiB per 300 nodes)
SEG7_2L = 400     # K7.2 layers (5 832 vertices, as K6.2)
SEG7_3 = 200      # K7.3 (STUFE5A §4.2: 2.05 GiB for a segment of 300 nodes)
SEG7_3U = 80      # K7.3 union over 104 976 candidates: about 17 MiB of kernel memory per node
MOD7_2 = 6000     # records per segment module, K7.2
MOD7_3 = 4000     # records per segment module, K7.3
CHUNK = 16384     # bits per literal chunk (`jn`)
PCOL = 4096       # vertices per `partColT` theorem


def lit(x):
    """A number literal: hex, chunked by `jn` from 2^14 bits on (least significant chunk first)."""
    if x < 1 << CHUNK:
        return hex(x)
    cs = []
    while x:
        cs.append(x & ((1 << CHUNK) - 1))
        x >>= CHUNK
    return "(jn [" + ",\n    ".join(hex(c) for c in cs) + "])"


def lits(xs):
    return "[" + ",\n    ".join(lit(x) for x in xs) + "]"


def lean_ll_lit(M):
    return "[" + ",\n    ".join(lits(row) for row in M) + "]"


def tree_defs7(states, keys=None):
    keys = range(len(states)) if keys is None else keys
    return "\n".join(f"/-- Search state {k}. -/\ndef X{k} : ℕ × ℕ :=\n  ({lit(states[k][0])},\n  {lit(states[k][1])})\n"
                      for k in keys)


def bal(names):
    """Balanced join `(a ++ b) ++ (c ++ d)` of block names."""
    if len(names) == 1:
        return names[0]
    h = (len(names) + 1) // 2
    return f"({bal(names[:h])} ++ {bal(names[h:])})"


def bal_term(leaves, comb):
    """A proof term of the shape of `bal`: `comb a b` at every inner node."""
    if len(leaves) == 1:
        return leaves[0]
    h = (len(leaves) + 1) // 2
    return comb(bal_term(leaves[:h], comb), bal_term(leaves[h:], comb))


def blocks_of(xs, block=1024):
    return [xs[b:b + block] for b in range(0, len(xs), block)] or [[]]


def plist(xs, B=32):
    assert all(0 <= x < 1 << B for x in xs)
    return f"unpackL {B} {len(xs)} {lit(fast_pack(xs, B))}"


def precs(rs, k, B=20):
    flat = []
    for P, us in rs:
        assert len(P) == k
        for j, v in P:
            flat += [j, v]
        flat.append(len(us))
        flat += list(us)
    return f"recsOf {k} {len(rs)} ({plist(flat, B)})"


def rjoin(names):
    s = "[]"
    for nm in reversed(names):
        s = f"{nm} ++ {s}" if s == "[]" else f"{nm} ++ ({s})"
    return s


def plist_blocks(name, xs, doc, balanced=False, block=1024, sizes=None):
    """A packed list in named blocks `name_b` (sizes `sizes`, else `block`), joined balanced
    or right nested (ending in `++ []`). Returns text and block names."""
    if sizes is None:
        bs = blocks_of(xs, block)
    else:
        assert sum(sizes) == len(xs)
        bs, p = [], 0
        for k in sizes:
            bs.append(xs[p:p + k])
            p += k
    names = [f"{name}_{b}" for b in range(len(bs))]
    out = [f"/-- {doc}, block {b}. -/\ndef {nm} : List ℕ :=\n  {plist(x)}\n" for b, (nm, x) in enumerate(zip(names, bs))]
    out.append(f"/-- {doc}. -/\ndef {name} : List ℕ :=\n  {bal(names) if balanced else rjoin(names)}\n")
    return "\n".join(out), names


def len_thm(thm, Lname, names, N, nil=False):
    return f"""theorem {thm} : {Lname}.length = {N} := by
  simp only [{Lname}, {", ".join(names)}, List.length_append, length_unpackL{", List.length_nil" if nil else ""}]
"""


def shifted(base, names, B):
    """`base` shifted past the blocks `names` (`B` bits per entry), one shift per block, as in
    the hypotheses of `packChk_append` and `filterBits_append_of` (so that the block theorems
    unify syntactically with the chain)."""
    t = base
    for nm in names:
        t = f"({t} >>> ({B} * {nm}.length))" if B != 1 else f"({t} >>> {nm}.length)"
    return t


def pw_chain(Lname, names, xs, B=32, pre="PW"):
    """`pre`: the words of `Lname` (blocks `names`, right nested), `B` bits each; `h<pre>` by
    `packChk_append`, block by block."""
    lo = pre.lower()
    out = [f"/-- The words of `{Lname}`, {B} bits each. -/\ndef {pre} : ℕ :=\n  {lit(fast_pack(xs, B))}\n"]
    for b, nm in enumerate(names):
        out.append(f"theorem {lo}_{b} : packChk {B} ({shifted(pre, names[:b], B)} % 2 ^ ({B} * {nm}.length)) {nm} = true := by\n"
                   f"  decide +kernel\n")
    out.append(f"theorem {lo}_e : packChk {B} {shifted(pre, names, B)} [] = true := by decide +kernel\n")
    t = f"{lo}_e"
    for b in range(len(names) - 1, -1, -1):
        t = f"packChk_append {lo}_{b} ({t})"
    out.append(f"theorem h{pre} : packChk {B} {pre} {Lname} = true :=\n  {t}\n")
    return "\n".join(out)


def fb_chain(mexpr, Lb_names, Lw_name, Lw_names, Lb_name):
    """`hLw : filterBits m Lb = Lw` block by block (`filterBits_append_of`)."""
    out = []
    for b, (lb, lw) in enumerate(zip(Lb_names, Lw_names)):
        out.append(f"theorem fb_{b} : filterBits {shifted('(' + mexpr + ')', Lb_names[:b], 1)} {lb} = {lw} := by\n"
                   f"  decide +kernel\n")
    t = "rfl"
    for b in range(len(Lb_names) - 1, -1, -1):
        t = f"filterBits_append_of fb_{b} ({t})"
    out.append(f"theorem hLw : filterBits ({mexpr}) {Lb_name} = {Lw_name} :=\n  {t}\n")
    return "\n".join(out)


BIG7 = 60000      # more words than this: the rows of the mask check block by block


def hm_rows7(n, Lname, N, lenname, M="M", h="hM", blocks=None):
    """`M = mkMasks n L` by `maskChk_of_rows`, one theorem per column; with `blocks` (names and
    contents of the blocks of `L`, right nested), each row block by block (`bitChkRow_append_of`,
    `MdsQ9/Chain/Slice16.lean`): one row over 104 976 words at once needs more than 6 GiB."""
    if blocks is None:
        rows = "".join(f"theorem {h}{j} : bitChkRow {j} {M} 0 {Lname} = true := by decide +kernel\n\n"
                       for j in range(n))
    else:
        names, xs = blocks
        offs = [0]
        for x in xs:
            offs.append(offs[-1] + len(x))
        rows = ""
        for j in range(n):
            rows += "".join(f"theorem {h}{j}_{b} : bitChkRow {j} {M} {offs[b]} {nm} = true := by decide +kernel\n"
                            for b, nm in enumerate(names))
            t = "rfl"
            for b in range(len(names) - 1, -1, -1):
                t = (f"bitChkRow_append_of (v := {offs[b]}) (w := {offs[b + 1]})\n      "
                     f"(by simp only [{names[b]}, length_unpackL]) {h}{j}_{b} ({t})")
            rows += f"\ntheorem {h}{j} : bitChkRow {j} {M} 0 {Lname} = true := by\n  rw [{Lname}]\n  exact {t}\n\n"
    return rows + f"""theorem {h} : {M} = mkMasks {n} {Lname} :=
  maskChk_of_rows (N := {N}) (by rw [maskShape, {lenname}]; decide +kernel) fun j hj => by
    interval_cases j
    exacts [{", ".join(f"{h}{j}" for j in range(n))}]
"""


def ec_base7(M, Ts, root, okP, Lname, lenname, N, setname, setdoc, setv, n, k, blocks=None):
    return f"""/-- The column masks `mkMasks {n} {Lname}`. -/
def M : List (List ℕ) :=
  {lean_ll_lit(M)}

/-- The column sets of the conflicts: all {k}-sets of the {n} columns. -/
def Ts : List (List ℕ) := [{", ".join("[" + ", ".join(map(str, T)) + "]" for T in Ts)}]

/-- {setdoc} -/
def {setname} : List ℕ := {lits(setv)}

/-- The root record. -/
def root : ECRec := {lean_rec(root)}

""" + hm_rows7(n, Lname, N, lenname, blocks=blocks) + f"""
theorem hTs : tsOk {n} {k} Ts = true := by decide +kernel

theorem hroot : ecNode (patMask M (2 ^ {Lname}.length - 1)) {okP} 0 (2 ^ {Lname}.length - 1) root = true := by
  rw [{lenname}]; decide +kernel
"""


def seg_thms7(segs, group, H, conf, okP, full, k):
    out = []
    for j in group:
        ref, rs, fin = segs[j]
        out.append(f"""/-- Records of segment {j} ({len(rs)} records, packed). -/
def cs{j} : List ECRec :=
  {precs(rs, k)}

theorem g{j} : ecTo {H} {conf} {okP} [{", ".join(f"X{x}" for x in fin)}] cs{j}
    [{ref_text(ref, conf, full)}] = true := by
  decide +kernel
""")
    return "\n".join(out)


def part_defs7(PG, N, Lname, lenname):
    out = [f"""/-- The colors `1..8` of the vertices, 4 bits each. -/
def PG : ℕ :=
  {lit(PG)}

theorem hpb : partBase layers {Lname}.length = true := by rw [{lenname}]; decide +kernel
"""]
    pieces = [(a, min(PCOL, N - a)) for a in range(0, N, PCOL)]
    for i, (a, k) in enumerate(pieces):
        out.append(f"theorem hpc{i} : partColT layers PG {a} {k} = true := by decide +kernel\n")
    t = "rfl"
    for i, (a, k) in enumerate(pieces):
        t = f"partCol_of_T_aux _ _ {k} {a} ({t}) hpc{i}"
    out.append(f"theorem hpc : partCol layers PG {Lname}.length = true := by\n  rw [{lenname}]\n  exact {t}\n")
    return "\n".join(out)


def iso_text7(PR, NR, sig, pi, Xl, n, Rn, hRlt, Lname, lenname, Dname, Dblocks):
    xs, names = plist_blocks("Xl", Xl, f"The indices of the images in `Y_g` (word `x < {NR}`: representative "
                             f"word, else vertex `x − {NR}` with its color)", balanced=True)
    assert len(names) == len(Dblocks)
    out = f"""/-- The words of `{Rn}`, 32 bits each. -/
def PR : ℕ :=
  {lit(PR)}

/-- Column permutation: image coordinate `j` reads coordinate `sig j`. -/
def sig : List ℕ := {nums(sig, indent="", per=12).replace(chr(10), "")}

/-- Symbol permutations of the image coordinates. -/
def pi : List (List ℕ) :=
  {lean_ll(pi, per=12)}

{xs}
theorem hPR : packChk 32 PR {Rn} = true := by decide +kernel

theorem hRlt : ∀ a ∈ {Rn}, a < 9 ^ {n} := {hRlt}

theorem hsig : isPermL {n} sig = true := by decide +kernel

theorem hpi : ∀ j : Fin {n + 1}, isPermL 8 (pi.getD j []) = true := by decide +kernel

theorem hXl : Xl.all (fun x => decide (x < {Rn}.length + {Lname}.length)) = true := by
  rw [hRlen, {lenname}]; decide +kernel

"""
    for b, (dn, xn) in enumerate(zip(Dblocks, names)):
        out += f"""theorem hiso{b} : isoL {n + 1} sig pi (ywN {n} {NR} PR PW PG) {dn} {xn} = true := by
  decide +kernel

"""
    t = bal_term([f"hiso{b}" for b in range(len(names))], lambda a, b: f"isoL_append_of ({a}) ({b})")
    return out + f"""theorem hiso : isoL {n + 1} sig pi (ywN {n} {Rn}.length PR PW PG) {Dname} Xl = true := by
  rw [hRlen]
  exact {t}
"""



def reps_t7_file(name, reps, n, size, mod_doc, packed):
    defs, blocks = [], []
    for r, c in enumerate(reps):
        assert c["words"] == sorted(c["words"]) and len(c["words"]) == size
        doc = f"`{c['id']}` (data set `data/mds_q9`, `sha256_words = {c['sha256_words']}`)"
        if packed:
            text, names = plist_blocks(f"{name}W{r}", c["words"], doc, balanced=True)
            defs.append(text + "\n" + len_thm(f"{name}W{r}_len", f"{name}W{r}", names, size))
        else:
            defs.append(f"/-- {doc}. -/\ndef {name}W{r} : List ℕ := {nums(c['words'])}\n\n"
                        f"theorem {name}W{r}_len : {name}W{r}.length = {size} := by decide +kernel\n")
            names = [f"{name}W{r}"]
        blocks.append(names)
    lst = ", ".join(f"{name}W{r}" for r in range(len(reps)))
    how = ("as packed numbers (`unpackL`, `MdsQ9/Chain/Forced.lean`) in blocks of 1024 words, joined in a\n"
           "balanced way" if packed else "as list literals")
    return HEADER + f"""module

public import MdsQ9.Chain.Words{"\npublic import MdsQ9.Chain.Forced" if packed else ""}

/-!
# {mod_doc} (generated by `tools/gen_chain.py`, do not edit)

`{name}W0 … {name}W{len(reps) - 1}`: the words of {", ".join(f"`{c['id']}`" for c in reps)} of the data set
`data/mds_q9` of `covering-arrays-theory` (length {n}, {size} words), as word numbers
`∑ j, 9^j w_j` (`MdsQ9/Chain/Words.lean`), sorted, {how}.
-/

@[expose] public section

set_option maxRecDepth 100000

namespace MdsQ9.Chain

""" + "\n".join(defs) + f"""
/-- The word lists. -/
def {name}L : List (List ℕ) := [{lst}]

/-- The code number `r`. -/
def {name} (r : ℕ) : Finset (Fin {n} → Fin 9) := ofList {n} ({name}L.getD r [])

""" + "\n".join(f"""theorem {name}_eq{r} : {name} {r} = ofList {n} {name}W{r} := by
  simp only [{name}, {name}L, List.getD_cons_succ, List.getD_cons_zero]
""" for r in range(len(reps))) + """
end MdsQ9.Chain
""", blocks


def reps_t7_ok_file(name, nr, n, size, d, mod, iscode, words=None):
    cards = "\n".join(f"""theorem asc{name}_{r} : ascB (fun x => x) {name}W{r} = true := by decide +kernel

theorem lt{name}_{r} : {name}W{r}.all (fun a => decide (a < 9 ^ {n})) = true := by decide +kernel

theorem hlt{name}_{r} : ∀ a ∈ {name}W{r}, a < 9 ^ {n} := all_lt lt{name}_{r}

theorem card{name}_{r} : (ofList {n} {name}W{r}).card = {size} :=
  (card_ofList_asc asc{name}_{r} lt{name}_{r}).trans {name}W{r}_len
""" for r in range(nr))
    iso, doc = "", f"`card{name}_r`: the {nr} lists have {size} distinct words of length {n}."
    if iscode:
        k = n + 1 - d
        pw = "\n\n".join(f"""/-- The column masks `mkMasks {n} {name}W{r}`. -/
def mw{name}_{r} : List (List ℕ) :=
  {lean_ll_lit(fast_masks(words[r], n))}

theorem hmw{name}_{r} : mw{name}_{r} = mkMasks {n} {name}W{r} := maskChk_spec (N := {size}) (by decide +kernel)

theorem pw{name}_{r} : confSelf mw{name}_{r} (2 ^ {name}W{r}.length - 1) (List.sublistsLen {k} (List.range {n})) 0
    {name}W{r} = true := by
  decide +kernel""" for r in range(nr))
        cases = "\n".join(f"  · have h := isCode_ofListN {n} {d} (by norm_num) {name}W{r}\n"
                           f"      (pairwise_of_confSelf (k := {k}) (by norm_num) hmw{name}_{r} pw{name}_{r})\n"
                           f"    rw [{name}W{r}_len] at h\n"
                           f"    exact h"
                           for r in range(nr))
        iso = f"""{pw}

/-- The {nr} representatives are `({n}, {size}, {d})` codes. -/
theorem isCode_{name} : ∀ p < {nr}, IsCode ({name} p) {size} {d} := by
  intro p hp
  interval_cases p
{cases}

"""
        doc = (f"`isCode_{name}`: each of the {nr} lists `{name} p` is a code of length {n} with {size} words\n"
               f"and minimum distance {d} (two words agree in at most {n - d} coordinates), so the hypothesis\n"
               f"H7 names {nr} codes of the right kind; checked by conflict masks (each word agrees in {k}\n"
               f"coordinates only with itself, `pairwise_of_confSelf`, `MdsQ9/Chain/Forced.lean`). " + doc)
    return HEADER + f"""module

public import MdsQ9.Chain.LayersEquiv
public import MdsQ9.Chain.IsoN
public import MdsQ9.Chain.Forced
public import MdsQ9.Chain.{mod}

/-!
# The codes `{name} r` (generated by `tools/gen_chain.py`, do not edit)

{doc}
-/

@[expose] public section

namespace MdsQ9.Chain

{iso}{cards}
end MdsQ9.Chain
"""


def sim_dfs16_2(R, L, n, s):
    """`cand16` (MdsQ9/Chain/Cand16.lean): `dfsS` on the tables `tab16`, split by the first two
    digits (`branch2`): the leaves of branch (v, w) are Ls[9 v + w]."""
    N = len(R)
    rows = [[sum(16 ** i for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)] for j in range(n)]
    top = sum(8 * 16 ** i for i in range(N))
    root = sum((7 - s) * 16 ** i for i in range(N))
    leaves, nodes = [], [0]

    def rec(j, p, e, S):
        nodes[0] += 1
        if j == n:
            leaves.append(e)
            return
        for v in range(9):
            S2 = S + rows[j][v]
            if S2 & top == 0:
                rec(j + 1, 9 * p, e + p * v, S2)

    Ls = []
    for v in range(9):
        for w in range(9):
            leaves.clear()
            S1 = root + rows[0][v]
            S2 = S1 + rows[1][w]
            if S1 & top == 0 and S2 & top == 0:
                rec(2, 81, v + 9 * w, S2)
            Ls.append(list(leaves))
    assert [e for b in Ls for e in b] == L, "candidates not in search order"
    return rows, top, root, nodes[0], Ls


def sim_dfs16_4(R, L, n, s):
    """`cand16_4`: split by the first four digits; the leaves of branch (v, w, x, y) are
    Ls[v][w][9 x + y]. Without `VERIFY` only the split of `L` (no search, nodes `None`)."""
    if not VERIFY:
        Ls = [[[[] for _ in range(81)] for _ in range(9)] for _ in range(9)]
        for e in L:
            Ls[dgt(e, 0)][dgt(e, 1)][9 * dgt(e, 2) + dgt(e, 3)].append(e)
        return None, None, None, None, Ls
    N = len(R)
    rows = [[sum(1 << (4 * i) for i, a in enumerate(R) if dgt(a, j) == v) for v in range(9)] for j in range(n)]
    top = sum(8 << (4 * i) for i in range(N))
    root = sum((7 - s) << (4 * i) for i in range(N))
    leaves, nodes = [], [0]

    def rec(j, p, e, S):
        nodes[0] += 1
        if j == n:
            leaves.append(e)
            return
        for v in range(9):
            S2 = S + rows[j][v]
            if S2 & top == 0:
                rec(j + 1, 9 * p, e + p * v, S2)

    Ls = []
    for v in range(9):
        Lv = []
        for w in range(9):
            Lw = []
            for x in range(9):
                for y in range(9):
                    leaves.clear()
                    S4 = root + rows[0][v] + rows[1][w] + rows[2][x] + rows[3][y]
                    if S4 & top == 0:
                        rec(4, 6561, v + 9 * w + 81 * x + 729 * y, S4)
                    Lw.append(list(leaves))
            Lv.append(Lw)
        Ls.append(Lv)
    assert [e for Lv in Ls for Lw in Lv for b in Lw for e in b] == L, "candidates not in search order"
    return rows, top, root, nodes[0], Ls


def tab16_rows_text(Rn, rows, top, rootc, s):
    """Tables, top bits and root counters of the candidate checker with 4-bit counters, each row
    checked by its own theorem over the blocks of `Rn` (`tab16_append`, `top16_append`,
    `root16_append`)."""
    return f"""/-- Tables `tab16 {Rn} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {lean_ll_lit(rows)}

/-- `top16 {Rn}`. -/
def TOP : ℕ :=
  {lit(top)}

/-- `root16 {7 - s} {Rn}`. -/
def S0 : ℕ :=
  {lit(rootc)}

theorem hTOP : TOP = top16 {Rn} := by
  rw [{Rn}]
  simp only [top16_append]
  decide +kernel

theorem hS0 : S0 = root16 (7 - {s}) {Rn} := by
  rw [{Rn}]
  simp only [root16_append]
  decide +kernel

""" + "\n".join(f"""theorem row{j} : ∀ v < 9, (rows.getD {j} []).getD v 0 = tab16 {Rn} {j} v := by
  rw [{Rn}]
  simp only [tab16_append]
  decide +kernel
""" for j in range(len(rows))) + f"""
theorem hrows : rows.length = {len(rows)} ∧ ∀ k < {len(rows)}, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 {Rn} k v := by
  refine ⟨rfl, fun k hk => ?_⟩
  interval_cases k
  exacts [{", ".join(f"row{j}" for j in range(len(rows)))}]
"""


def fast_pack(xs, bits):
    """`pack` for long lists (`bits` a multiple of 4), by a hex string."""
    if not xs:
        return 0
    w = bits // 4
    return int("".join(f"{x:0{w}x}" for x in reversed(xs)), 16)


def fast_masks(W, n):
    """`masks_of` for long lists, by bit strings."""
    ds = [[dgt(a, j) for a in W] for j in range(n)]
    return [[int("".join("1" if x == v else "0" for x in reversed(ds[j])) or "0", 2) for v in range(9)]
            for j in range(n)]


class EC7(EC):
    """`EC` with the masks built fast (10^5 vertices)."""

    def __init__(self, W, n, Ts, okP, sols):
        self.N, self.W, self.Ts, self.okP, self.sols = len(W), W, Ts, okP, sols
        self.M = fast_masks(W, n)
        self.full = (1 << self.N) - 1
        self._conf = {}

    def conf(self, u):
        if u not in self._conf:
            self._conf[u] = EC.conf(self, u)
        return self._conf[u]


def nib_int(vals):
    return int("".join(f"{v:x}" for v in reversed(vals)) or "0", 16)


def tables16(R, n, s):
    ds = [[dgt(a, j) for a in R] for j in range(n)]
    rows = [[nib_int([1 if x == v else 0 for x in ds[j]]) for v in range(9)] for j in range(n)]
    return rows, nib_int([8] * len(R)), nib_int([7 - s] * len(R))


def skey_py(n, e):
    acc = 0
    for j in range(n):
        acc = 9 * acc + e // 9 ** j % 9
    return acc


def nd_lt_blocks(n, names, Ls):
    """`nd : L.Nodup` and `lt` for `L` = right nested join of the blocks `names` (contents `Ls`),
    block by block (`ascChk_append`, `all_append_of`): one `decide` over all of `L` needs more
    than 6 GiB for 35 000 words."""
    bounds = [0]
    for x in Ls:
        keys = [skey_py(n, e) for e in x]
        assert all(a < b for a, b in zip(keys, keys[1:])) and (not keys or keys[0] >= bounds[-1])
        bounds.append(keys[-1] + 1 if keys else bounds[-1])
    out = []
    for b, nm in enumerate(names):
        out.append(f"theorem nd_{b} : ascChk (skey {n}) {bounds[b]} {nm} {bounds[b + 1]} = true := by decide +kernel\n")
        out.append(f"theorem lt_{b} : {nm}.all (fun a => decide (a < 9 ^ {n})) = true := by decide +kernel\n")
    t_nd, t_lt = f"ascChk_nil (skey {n}) {bounds[-1]}", "rfl"
    for b in range(len(names) - 1, -1, -1):
        t_nd, t_lt = f"ascChk_append nd_{b} ({t_nd})", f"all_append_of lt_{b} ({t_lt})"
    out.append(f"""/-- The candidates are distinct (ascending in `skey {n}`, block by block). -/
theorem nd : L.Nodup := by
  have h : ascChk (skey {n}) 0 L {bounds[-1]} = true := by
    unfold L
    exact {t_nd}
  exact nodup_of_ascChk h

theorem lt : L.all (fun a => decide (a < 9 ^ {n})) = true := by
  unfold L
  exact {t_lt}
""")
    return "\n".join(out)


def cand_mod7(kind, dirp, NS, C, title, Rn, Rblocks, rep_mod, L, Ls, n, s, rows, top, rootc, parts):
    """The candidate module `C` (sublists `Ls_i` packed, `L` their right nested join) and the
    branch modules `C b<k>`. Returns the files, branch modules, the text of `cand` and the names
    of the blocks of `L`."""
    out = {}
    nb = len(Ls)
    bl = []
    for i, x in enumerate(Ls):
        bl.append(f"/-- The candidates of branch {i}. -/\ndef Ls_{i} : List ℕ :=\n  {plist(x)}\n")
    names = [f"Ls_{i}" for i in range(nb)]
    if kind == "S":
        head = ["MdsQ9.Chain.CandS", "MdsQ9.Chain.Step", "MdsQ9.Chain.Forced", f"MdsQ9.Chain.{rep_mod}"]
        how = f"in 9 sublists by digit 0 (checker with 3-bit counters, `MdsQ9/Chain/CandS.lean`)"
        tables = f"""/-- Tables `tabOf {Rn} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {lean_ll_lit(rows)}

/-- `topOf {Rn}`. -/
def TOP : ℕ :=
  {lit(top)}

/-- `rootB {3 - s} {Rn}`. -/
def S0 : ℕ :=
  {lit(rootc)}

theorem hrows : rows.length = {n} ∧ ∀ k < {n}, ∀ v < 9, (rows.getD k []).getD v 0 = tabOf {Rn} k v := by
  decide +kernel

theorem hTOP : TOP = topOf {Rn} := by decide +kernel

theorem hS0 : S0 = rootB (3 - {s}) {Rn} := by decide +kernel
"""
        br = lambda i: f"branchS TOP rows S0 {i} (Ls.getD {i} [])"
        call = f"candS {n} {s} (by norm_num) (by norm_num) {Rn} {C}.rows {C}.TOP {C}.S0 {C}.Ls {C}.hrows {C}.hTOP {C}.hS0"
        hb = f"""fun v hv => by
      interval_cases v
      exacts [{", ".join(f"{C}.b{i}" for i in range(9))}]"""
    else:
        head = ["MdsQ9.Chain.Cand16", "MdsQ9.Chain.Step", "MdsQ9.Chain.Forced", f"MdsQ9.Chain.{rep_mod}"]
        how = (f"in 81 sublists by the digits 0 and 1 (sublist `9 v + w`; checker with 4-bit counters,\n"
               f"`MdsQ9/Chain/Cand16.lean`, tables checked row by row over the blocks of `{Rn}`)")
        tables = tab16_rows_text(Rn, rows, top, rootc, s)
        br = lambda i: f"branch2 TOP rows S0 {i // 9} {i % 9} (Ls.getD (9 * {i // 9} + {i % 9}) [])"
        call = f"cand16 {n} {s} (by norm_num) (by norm_num) {Rn} {C}.rows {C}.TOP {C}.S0 {C}.Ls {C}.hrows {C}.hTOP {C}.hS0"
        hb = f"""fun v hv w hw => by
      interval_cases v <;> interval_cases w
      exacts [{", ".join(f"{C}.b{i}" for i in range(81))}]"""
    out[f"{dirp}/{C}.lean"] = mod_head(head, title, f"""All words of length {n} that agree with every word of `{Rn}` in at most {s} coordinates:
{len(L)} words, in the order of the depth-first search, {how}. The sublists `Ls_i` are packed
numbers (`unpackL`); `L` is their join. The branch theorems are in `{C}b0 … {C}b{parts - 1}`.""",
        f"{NS}.{C}") + tables.replace("theorem hTOP : TOP = top16", "theorem hTOP : TOP = top16") + "\n" + "\n".join(bl) + f"""
/-- The sublists. -/
def Ls : List (List ℕ) := [{", ".join(names)}]

/-- The candidates. -/
def L : List ℕ :=
  {rjoin(names)}

theorem hL : Ls.flatten = L := by
  simp only [Ls, L, List.flatten_cons, List.flatten_nil]

""" + len_thm("len", "L", names, len(L), nil=True) + "\n" + nd_lt_blocks(n, names, Ls) + f"""
end {NS}.{C}
"""
    per = (nb + parts - 1) // parts
    mods = []
    for k in range(parts):
        idx = range(per * k, min(nb, per * (k + 1)))
        out[f"{dirp}/{C}b{k}.lean"] = mod_head(
            [f"{NS}.{C}"], f"{title}: branches {idx[0]} … {idx[-1]}",
            f"The branch theorems `b{idx[0]} … b{idx[-1]}` of the search over `{C}.L`.", f"{NS}.{C}") + "\n".join(
            f"theorem b{i} : {br(i)} = true := by\n  decide +kernel\n" for i in idx) + f"\nend {NS}.{C}\n"
        mods.append(f"{NS}.{C}b{k}")
    cand_text = f"""theorem cand : ∀ u : Fin {n} → Fin 9, (∀ a ∈ {Rn}, {n - s} ≤ hammingDist u (dec {n} a)) →
    enc u ∈ {C}.L := by
  intro u hu
  rw [← {C}.hL]
  exact {call}
    ({hb}) u hu
"""
    return out, mods, cand_text, [f"{C}.{x}" for x in names]



def equiv_stmt7(Rn, n, t, hi_name, nhi):
    return f"""theorem equiv {{Y : Finset (Fin {n + 1} → Fin 9)}} (hY : IsCode Y (9 ^ {t + 1}) {n - t + 1})
    (σ : Equiv.Perm (Fin {n})) (π : Fin {n} → Equiv.Perm (Fin 9))
    (hsh : shorten (Y.image (extMap σ π)) = ofList {n} {Rn}) : ∃ r < {nhi}, CodeEquiv Y ({hi_name} r) := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ ({t} + 1)) ({n} - {t} + 1) := isCode_extMap σ π hY
"""


def local_tree(segs, leaves, groups):
    """For segment modules with their own search states: the states used only inside one module
    (and the leaves) are defined there; the others (`shared`) in the union module. Each segment
    whose start state is not defined in its own module (an entry) gets a theorem `cl<j>` there:
    its start state is closed if the shared states that its module reaches are (`ext[j]`)."""
    gof = {j: gi for gi, g in enumerate(groups) for j in g}
    start = {r: j for j, (r, _, _) in enumerate(segs)}
    home = {}
    for j, (_, _, fin) in enumerate(segs):
        for x in fin:
            if x in leaves or gof[start[x]] == gof[j]:
                home[x] = gof[j]
    shared = sorted(x for j, (_, _, fin) in enumerate(segs) for x in fin if x not in home)
    entries = [j for j, (r, _, _) in enumerate(segs) if home.get(r) != gof[j]]
    return gof, start, home, shared, entries


def local_cl_text(segs, leaves, start, home, gi, j, ecc):
    """The theorem `cl<j>` (see `local_tree`) and its hypotheses; `ecc x` the claim `ECClosed … x`."""
    ext = []

    def closed(x):
        if x in leaves:
            return "ecClosed_leaf (by decide +kernel)"
        if home.get(x) != gi:
            ext.append(x)
            return f"h{x}"
        return term(start[x])

    def term(i):
        return f"ecClosed_of_ecTo g{i} ({allc(segs[i][2])})"

    def allc(fin):
        if not fin:
            return "fun _ h => absurd h List.not_mem_nil"
        return f"List.forall_mem_cons.2 ⟨{closed(fin[0])}, {allc(fin[1:])}⟩"

    body = term(j)
    hyps = "".join(f"\n    (h{x} : {ecc(x)})" for x in ext)
    return ext, f"""/-- The start of segment {j} is closed if the states of the union module reached here are. -/
theorem cl{j}{hyps} :
    {ecc(segs[j][0])} :=
  {body}
"""


def chain7(d, step, n, t, lo_name, lo_mod, lo_ok, lo_blocks, hi_name, hi_mod, hi_ok_mod, hi_blocks,
           seg_u, seg_l, per_mod, cand_kind, local_u=False):
    """One step of t = 7 (K7.2 or K7.3) from the exporter's `chain_step` data."""
    out = {}
    lo, hi = d["lo"], d["hi"]
    NS, dirp = f"MdsQ9.Cert.{step}", f"MdsQ9/Cert/{step}"
    k = t + 1
    need = 9 ** (t + 1) - 9 ** t
    Tu, Tl = subsets(n, t + 1), subsets(n, t)
    species, ends, stats = [], [], []
    for q, c in enumerate(lo):
        R, L = c["words"], d["cands"][q]
        NR = len(R)
        Rn = f"{lo_name}W{q}"
        C, U = f"C{q}", f"U{q}"
        assert len(L) == len(set(L)) and all(e < 9 ** n for e in L)
        if cand_kind == "S":
            rows, top, rootc, nodes, Ls = sim_dfsS(R, L, n, t)
            parts = 3
        else:
            rows, top, rootc = tables16(R, n, t)
            r2, t2, s2, nodes, Ls = sim_dfs16_2(R, L, n, t)
            assert (r2, t2, s2) == (rows, top, rootc)
            parts = 3
        cfiles, cmods, cand_text, Lbn = cand_mod7(cand_kind, dirp, NS, C, f"{step}: candidates of `{c['id']}`", Rn,
                                                  lo_blocks[q], lo_mod, L, Ls, n, t, rows, top, rootc, parts)
        out.update(cfiles)
        un = d["union"][q]
        print(f"{step} {c['id']}: {len(L)} candidates, {nodes} dfs nodes, forced {un['forced']}, union "
              f"{len(un['records'])} records, {len(un['sols'])} solutions", file=sys.stderr)
        st = {"id": c["id"], "cands": len(L), "dfs": nodes, "forced": un["forced"],
              "union": len(un["records"]), "sols": len(un["sols"]), "layers": []}
        stats.append(st)
        species.append(f"{NS}.{U}")
        if not L:
            assert not un["records"] and not un["sols"]
            out[f"{dirp}/{U}.lean"] = mod_head(
                ["MdsQ9.Chain.Layers", f"MdsQ9.Chain.{hi_mod}"] + cmods,
                f"{step}: no candidates for `{c['id']}`",
                f"""`{Rn}` has no candidate (`{C}.L = []`), so no code has this normalized shortening
(`no_speciesN`, `MdsQ9/Chain/Layers.lean`): the theorem `equiv` holds vacuously.""",
                f"{NS}.{U}") + cand_text + f"""
/-- {step} for `{c['id']}`: no code has this shortening. -/
""" + equiv_stmt7(Rn, n, t, hi_name, len(hi)) + f"""  exact (no_speciesN hY2 (by norm_num) hsh cand (by rw [{C}.len]; norm_num)).elim

end {NS}.{U}
"""
            continue
        forced = un["forced"]
        assert forced == (len(L) == need)
        sols = un["sols"]
        N = len(L)
        Lbs = [len(x) for x in Ls]
        groups, segsU, rootU = [], [], None
        full_l = f"(2 ^ {C}.L.length - 1)"
        conf_l = ec_conf(full_l)
        okL = f"(fun P => patOk {n} {k} P && noHitM MR (2 ^ {NR} - 1) P)"
        if forced:
            assert not un["records"] and len(sols) == 1 and sols[0] == (1 << N) - 1
            out[f"{dirp}/{U}.lean"] = mod_head(
                ["MdsQ9.Chain.Forced"] + cmods, f"{step}: the forced union of `{c['id']}`",
                f"""`{Rn}` has exactly `9^{t + 1} − 9^{t} = {need}` candidates, so every extension uses all of
them (`prefN_forced`, `MdsQ9/Chain/Forced.lean`, in `E{q}`).""",
                f"{NS}.{U}") + cand_text + f"\nend {NS}.{U}\n"
        else:
            MR = fast_masks(R, n)
            fullR = (1 << len(R)) - 1

            def okP_py(P, MR=MR, fullR=fullR):  # `noHitM`: no word of R matches the pattern
                m = fullR
                for j, v in P:
                    m &= MR[j][v]
                return pat_ok(P, n, k) and m == 0
            ec = EC7(L, n, Tu, okP_py, set(sols))
            rootU, segsU, statesU, leavesU = ec_tree(ec, un["records"], seg_u)
            groups = seg_groups(segsU, per_mod)
            if local_u:
                gofU, startU, homeU, sharedU, entriesU = local_tree(segsU, leavesU, groups)
            H = f"(patMask M {full_l})"
            out[f"{dirp}/{U}.lean"] = mod_head(
                ["MdsQ9.Chain.LayersC", "MdsQ9.Chain.Forced", f"MdsQ9.Chain.{lo_ok}"] +
                (["MdsQ9.Chain.Slice16"] if N > BIG7 else []) + cmods,
                f"{step}: the union cover of `{c['id']}`",
                f"""The search of `union_solsC` (`MdsQ9/Chain/LayersC.lean`) over the candidates `{C}.L`:
every conflict-free set of candidates that hits all patterns of {k} columns missed by `{Rn}`
(test by the column masks `MR` of `{Rn}`, `noHitM`) is one of the {len(sols)} listed sets `sols`
(bit sets over the candidates). The tree below the root is cut into {len(segsU)} segments (`ecTo`,
`MdsQ9/Chain/Closed.lean`) between search states `X<k>`; the segments are checked
in `{U}s0 … {U}s{max(len(groups) - 1, 0)}`. {"The states used by several of these modules are listed here, the others in the module that uses them." if local_u else "The states are listed here."}
Long numbers are chunked (`jn`), the packed words are checked block by block (`packChk_append`).""",
                f"{NS}.{U}") + cand_text + f"""
theorem hRlen : {Rn}.length = {NR} := {Rn}_len

/-- The column masks `mkMasks {n} {Rn}`. -/
def MR : List (List ℕ) :=
  {lean_ll_lit(MR)}

""" + hm_rows7(n, Rn, NR, "hRlen", M="MR", h="hMR") + "\n" + pw_chain(f"{C}.L", Lbn, L) + "\n" + \
                ec_base7(ec.M, Tu, rootU, okL, f"{C}.L", f"{C}.len", N, "sols",
                         "The listed sets (bit sets over the candidates).", sols, n, k,
                         blocks=(Lbn, Ls) if N > BIG7 else None) + f"""
theorem hok : ∀ P, {okL} P = true → patOk {n} ({t} + 1) P = true ∧ noHit {Rn} P = true := by
  intro P h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, noHit_of_noHitM h.1 ?_⟩
  rw [← hMR, hRlen]
  exact h.2

""" + hconf_thm(n, k, f"{C}.L", f"{C}.len") + "\n" + \
                (tree_defs7(statesU) if not local_u else tree_defs7(statesU, sharedU)) + f"\nend {NS}.{U}\n"
            extU = {}
            # in the segment modules the length of the candidate list as a literal: the kernel
            # would unpack the whole list for `C.L.length` in every segment theorem (2.5 GiB)
            full_s = f"(2 ^ {N} - 1)" if local_u else full_l
            conf_s = ec_conf(full_s)
            H_s = f"(patMask M {full_s})"
            ecc = lambda x: (f"ECClosed {H_s} {conf_s} {okL} sols\n      "
                             f"{ref_text(x, conf_s, full_s)}")
            for gi, group in enumerate(groups):
                if not local_u:
                    body = seg_thms7(segsU, group, H, conf_l, okL, full_l, k)
                    doc = ""
                else:
                    mine = [x for x in sorted(homeU) if homeU[x] == gi]
                    body = tree_defs7(statesU, mine) + "\n" + seg_thms7(segsU, group, H_s, conf_s, okL, full_s, k)
                    for j in group:
                        if j in entriesU:
                            extU[j], txt = local_cl_text(segsU, leavesU, startU, homeU, gi, j, ecc)
                            body += "\n" + txt
                    doc = (" The search states used only here are defined here; `cl<j>` closes the "
                           "entry segments (`ecClosed_of_ecTo`).")
                out[f"{dirp}/{U}s{gi}.lean"] = mod_head(
                    [f"{NS}.{U}"], f"{step}: segments of the union cover of `{c['id']}`, part {gi}",
                    f"Segments {group[0]} … {group[-1]} of the search below `{U}.root`. Checker: `ecTo`, "
                    f"`MdsQ9/Chain/Closed.lean`." + doc,
                    f"{NS}.{U}") + body + f"\nend {NS}.{U}\n"
        st["union_segments"] = len(segsU)
        st["union_modules"] = len(groups)
        # ---- the solutions
        smods, cases, imports = [], [], []
        for si, sd in enumerate(un["split"]):
            m = sols[si]
            assert sd["mask"] == m
            Lw = [e for i, e in enumerate(L) if m >> i & 1]
            assert len(Lw) == need
            layers = sd["layers"]
            ecl = EC7(Lw, n, Tl, lambda P: pat_ok(P, n, t), set(layers))
            rootl, segsL, statesL, leavesL = ec_tree(ecl, sd["records"], seg_l)
            PG = fast_pack(sd["colors"], 4)
            part_ok(layers, PG, len(Lw))
            r = sd["cls"]
            D = hi[r]["words"]
            Yw = R + [w + 9 ** n * g for w, g in zip(Lw, sd["colors"])]
            iso = sd["iso"]
            sim_iso(iso["sigma"], iso["pi"], D, iso["index"], Yw, n + 1)
            S = f"S{q}_{si}"
            smods.append(S)
            okl = f"(patOk {n} {t})"
            fulll = f"(2 ^ Lw.length - 1)" if not local_u else f"(2 ^ {len(Lw)} - 1)"  # see `full_s`
            confl = ec_conf(fulll)
            Hl = f"(patMask M {fulll})"
            lgroups = seg_groups(segsL, per_mod)
            st["layers"].append({"records": len(sd["records"]), "segments": len(segsL), "modules": len(lgroups),
                                 "cls": hi[r]["id"]})
            if forced:
                lw_text = f"""/-- All candidates (forced). -/
def Lw : List ℕ := {C}.L

theorem hLw : {C}.L = Lw := rfl

theorem len : Lw.length = {len(Lw)} := {C}.len
"""
                Lwn = Lbn
            else:
                sizes = [sum(1 for i in range(sum(Lbs[:b]), sum(Lbs[:b + 1])) if m >> i & 1) for b in range(len(Lbs))]
                txt, Lwn = plist_blocks("Lw", Lw, f"The candidates in the set `{U}.sols[{si}]`", sizes=sizes)
                lw_text = txt + "\n" + fb_chain(f"{U}.sols.getD {si} 0", Lbn, "Lw", Lwn, f"{C}.L") + "\n" + \
                    len_thm("len", "Lw", Lwn, len(Lw), nil=True)
            out[f"{dirp}/{S}.lean"] = mod_head(
                ["MdsQ9.Chain.LayersC", "MdsQ9.Chain.Forced", f"MdsQ9.Chain.{hi_mod}", f"MdsQ9.Chain.{lo_ok}",
                 f"{NS}.{U}"],
                f"{step}: solution {si} of the union cover of `{c['id']}`, its layers and `{hi[r]['id']}`",
                f"""`Lw`: the {len(Lw)} candidates {"in the set `" + U + ".sols[" + str(si) + "]`" if not forced else "(all of them, forced)"}. The search of
`layers_isoC` (`MdsQ9/Chain/LayersC.lean`): every conflict-free set of them that hits all
patterns of {t} columns is one of the 8 sets `layers`, which partition `Lw`; `PG` the class of
each vertex. The tree below the root is cut into segments (search states `X<k>` here, segments
in `{S}s0 … {S}s{max(len(lgroups) - 1, 0)}`). `Xl`: the isomorphism from `{hi[r]['id']}`
(`{hi_name}W{r}`) to `Y_g = ({Rn} × {{0}}) ∪ {{(w_v, g v)}}`. Checkers: `MdsQ9/Chain/Cover.lean`,
`Closed.lean`, `IsoN.lean`.""",
                f"{NS}.{S}") + lw_text + "\n" + pw_chain("Lw", Lwn, Lw) + "\n" + \
                ec_base7(ecl.M, Tl, rootl, okl, "Lw", "len", len(Lw), "layers",
                         "The 8 layers (bit sets over `Lw`).", layers, n, t) + "\n" + \
                hconf_thm(n, t, "Lw", "len") + "\n" + part_defs7(PG, len(Lw), "Lw", "len") + "\n" + \
                f"theorem hRlen : {Rn}.length = {NR} := {Rn}_len\n\n" + \
                iso_text7(fast_pack(R, 32), NR, iso["sigma"], iso["pi"], iso["index"], n, Rn, f"hlt{lo_name}_{q}",
                          "Lw", "len", f"{hi_name}W{r}", hi_blocks[r]) + "\n" + tree_defs7(statesL) + \
                f"\nend {NS}.{S}\n"
            for gi, group in enumerate(lgroups):
                out[f"{dirp}/{S}s{gi}.lean"] = mod_head(
                    [f"{NS}.{S}"], f"{step}: segments of the layer search of `{S}`, part {gi}",
                    f"Segments {group[0]} … {group[-1]} of the search below `{S}.root`. Checker: `ecTo`, "
                    f"`MdsQ9/Chain/Closed.lean`.",
                    f"{NS}.{S}") + seg_thms7(segsL, group, Hl, confl, okl, fulll, t) + f"\nend {NS}.{S}\n"
                imports.append(f"{NS}.{S}s{gi}")
            full_w = f"(2 ^ {S}.Lw.length - 1)"
            conf_w = f"(fun u => confMask {S}.M {full_w} (slotW {S}.PW 32 u) {S}.Ts)"
            hsubl = f"""    have hsub{si} : ∀ i < {S}.root.2.length, ECClosed (patMask {S}.M {full_w}) {conf_w} (patOk {n} {t})
        {S}.layers (ecChild {conf_w} 0 {full_w} ({S}.root.2.getD i 0)) := by
{f"      rw [{S}.len]" + chr(10) if local_u else ""}      intro i hi
      rw [show {S}.root.2.length = {len(rootl[1])} from rfl] at hi
      interval_cases i
      exacts [{", ".join(tree_closed(segsL, leavesL, ("root", cc), f"{S}.") for cc in range(len(rootl[1])))}]
"""
            if forced:
                pre = f"""  · rw [{S}.hLw] at hL
    have hnd : {S}.Lw.Nodup := {C}.nd
    have hlt : ∀ a ∈ {S}.Lw, a < 9 ^ {n} := all_lt {C}.lt
"""
                nd_args = "hnd hlt"
            else:
                pre = f"""  · rw [{S}.hLw] at hL
    have hsl : {S}.Lw.Sublist {C}.L := by rw [← {S}.hLw]; exact filterBits_sublist _ _
"""
                nd_args = "(hsl.nodup hnd) (fun a ha => hlt a (hsl.subset ha))"
            cases.append(pre + hsubl + f"""    refine ⟨{r}, by norm_num, ?_⟩
    rw [{hi_name}_eq{r}]
    exact equiv_of_layersC (n := {n}) (t := {t}) (by norm_num) hY σ π hsh hL
      {nd_args} {S}.hPW {S}.hPR {S}.hRlt {S}.hM
      (conf := {conf_w}) {S}.hconf {S}.hroot hsub{si} {S}.hpb {S}.hpc {S}.hsig {S}.hpi {S}.hiso {S}.hXl
      (le_of_eq (hY.1.trans (card{hi_name}_{r}).symm))""")
        E = f"E{q}"
        imps = [f"MdsQ9.Chain.{hi_ok_mod}", f"{NS}.{U}"] + [f"{NS}.{U}s{gi}" for gi in range(len(groups))] + \
            [f"{NS}.{mm}" for mm in smods] + imports
        hsub = ""
        if forced:
            proof = f"""  have hL := prefN_forced (by norm_num) hY2 hsh cand (by rw [{C}.len]; norm_num)
  refine ?_
""" + "\n".join(cases) + "\n"
        else:
            if rootU[1]:
                hsub_proof = f"""{f"  rw [{C}.len]" + chr(10) if local_u else ""}  intro i hi
  rw [show root.2.length = {len(rootU[1])} from rfl] at hi
  interval_cases i
  exacts [{", ".join(tree_closed(segsU, leavesU, ("root", cc), "") if not local_u else
                    local_closed(startU, extU, ("root", cc)) for cc in range(len(rootU[1])))}]"""
            else:
                hsub_proof = """  intro i hi
  rw [show root.2.length = 0 from rfl] at hi
  exact absurd hi (Nat.not_lt_zero i)"""
            hsub = f"""/-- The children of the root are closed (form of the hypothesis `hsub` of `union_solsC`). -/
theorem hsub : ∀ i < root.2.length, ECClosed (patMask M {full_l}) {conf_l} {okL} sols
    (ecChild {conf_l} 0 {full_l} (root.2.getD i 0)) := by
{hsub_proof}
"""
            proof = f"""  have hnd := {C}.nd
  have hlt := all_lt {C}.lt
  obtain ⟨m, hm, hL⟩ := union_solsC (by norm_num) hY2 hsh cand hnd hlt hM
    (conf := {conf_l}) hconf (okP := {okL}) hok hroot hsub
"""
            if sols:
                proof += f"""  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  rw [← List.getD_eq_getElem _ 0 hi] at hL
  rw [show sols.length = {len(sols)} from rfl] at hi
  interval_cases i
""" + "\n".join(cases) + "\n"
            else:
                proof += "  simp [sols] at hm\n"
        out[f"{dirp}/{E}.lean"] = mod_head(
            imps, f"{step}: the codes over `{c['id']}`",
            f"""Every code whose normalized shortening is `{Rn}` is equivalent to one of `{hi_name} r`:
{"its prefixes are all candidates (`prefN_forced`), and they give the code class (`equiv_of_layersC`, data in `" + smods[0] + "`)." if forced else (
  "its prefixes are one of the " + str(len(sols)) + " listed sets of `" + U + "` (`union_solsC`, the chains closed segment by segment), and each set gives the code\nclass (`equiv_of_layersC`, data in `" + smods[0] + "` …)." if sols else
  "its prefixes would be one of the listed sets of `" + U + "` (`union_solsC`), but the search below the root of `" + U + "` finds\nnone: there is no such code.")}""",
            f"{NS}.{U}") + hsub + f"""
/-- {step} for `{c['id']}`. -/
""" + equiv_stmt7(Rn, n, t, hi_name, len(hi)) + proof + f"""
end {NS}.{U}
"""
        ends.append(f"{NS}.{E}")
    return out, species, ends, stats



def tab16_slices_text(Rn, R, names, rows, top, rootc, s):
    """As `tab16_rows_text`, for a code of 59 049 words: every table is checked slice by slice,
    one theorem per block of `Rn` (1024 words) and row (`slice16`, `MdsQ9/Chain/Slice16.lean`);
    the slices are joined along the balanced block tree of `Rn`."""
    bs = blocks_of(R)
    assert len(bs) == len(names)
    N = len(R)
    offs, o = [], 0
    for x in bs:
        offs.append(o)
        o += len(x)
    nodes = []  # length theorems of the left subtrees: (name, leaves, length)
    lens = {}

    def tree(lo, hi):
        """(shape, offset, length) of the leaves lo .. hi - 1, split as `bal`."""
        if hi - lo == 1:
            return ("leaf", lo), offs[lo], len(bs[lo])
        h = lo + (hi - lo + 1) // 2
        tl, ol, nl = tree(lo, h)
        tr, _, nr = tree(h, hi)
        if h - lo == 1:
            ln = f"len_{lo}"
            if (lo, h) not in lens:
                lens[(lo, h)] = ln
                nodes.append((ln, names[lo:h], nl))
        elif (lo, h) not in lens:
            lens[(lo, h)] = f"len_{lo}_{h}"
            nodes.append((lens[(lo, h)], names[lo:h], nl))
        return ("node", tl, tr, lens[(lo, h)], ol, nl, nr), ol, nl + nr

    shape, _, total = tree(0, len(names))
    assert total == N

    def term(t, leaf, f):
        if t[0] == "leaf":
            return leaf(t[1])
        _, tl, tr, ln, o1, n1, n2 = t
        return (f"(slice16 (f := {f}) (o1 := {o1}) (o2 := {o1 + n1}) (n1 := {n1}) (n2 := {n2}) (n := {n1 + n2}) hf {ln}"
                f" rfl rfl\n      {term(tl, leaf, f)}\n      {term(tr, leaf, f)})")

    out = [f"""/-- Tables `tab16 {Rn} j v` (row `j`, entry `v`). -/
def rows : List (List ℕ) :=
  {lean_ll_lit(rows)}

/-- `top16 {Rn}`. -/
def TOP : ℕ :=
  {lit(top)}

/-- `root16 {7 - s} {Rn}`. -/
def S0 : ℕ :=
  {lit(rootc)}
"""]
    for nm, leaves, n in nodes:
        out.append(f"theorem {nm} : {bal(leaves)}.length = {n} := by\n"
                   f"  simp only [{', '.join(leaves)}, {'List.length_append, ' if len(leaves) > 1 else ''}length_unpackL]\n")
    out.append(f"theorem hX : ∀ k < {len(rows)}, ∀ v < 9, (rows.getD k []).getD v 0 < 16 ^ {N} := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem hXT : TOP < 16 ^ {N} ∧ S0 < 16 ^ {N} := by decide +kernel\n")
    for b, nm in enumerate(names):
        out.append(f"theorem t_{b} : TOP / 16 ^ {offs[b]} % 16 ^ {len(bs[b])} = top16 {nm} := by\n"
                   f"  decide +kernel\n")
        out.append(f"theorem r_{b} : S0 / 16 ^ {offs[b]} % 16 ^ {len(bs[b])} = root16 (7 - {s}) {nm} := by\n"
                   f"  decide +kernel\n")
    for j in range(len(rows)):
        for b, nm in enumerate(names):
            out.append(f"theorem s{j}_{b} : ∀ v < 9, (rows.getD {j} []).getD v 0 / 16 ^ {offs[b]} % 16 ^ {len(bs[b])} =\n"
                       f"    tab16 {nm} {j} v := by\n  decide +kernel\n")
    out.append(f"""theorem hTOP : TOP = top16 {Rn} := by
  suffices h : ∀ X, X = TOP → X = top16 {Rn} from h TOP rfl
  intro X hX
  have hf := top16_append
  rw [{Rn}]
  exact eq_of_slice16 (f := top16) (by rw [hX]; exact hXT.1)
    {term(shape, lambda b: f"(slice_of_eq hX t_{b})", "top16")}

theorem hS0 : S0 = root16 (7 - {s}) {Rn} := by
  suffices h : ∀ X, X = S0 → X = root16 (7 - {s}) {Rn} from h S0 rfl
  intro X hX
  have hf := root16_append (7 - {s})
  rw [{Rn}]
  exact eq_of_slice16 (f := root16 (7 - {s})) (by rw [hX]; exact hXT.2)
    {term(shape, lambda b: f"(slice_of_eq hX r_{b})", f"root16 (7 - {s})")}
""")
    for j in range(len(rows)):
        f = f"fun R => tab16 R {j} v"
        out.append(f"""theorem row{j} : ∀ v < 9, (rows.getD {j} []).getD v 0 = tab16 {Rn} {j} v := by
  intro v hv
  have hf : ∀ A B : List ℕ, tab16 (A ++ B) {j} v = tab16 A {j} v + 16 ^ A.length * tab16 B {j} v :=
    fun A B => tab16_append A B {j} v
  rw [{Rn}]
  exact eq_of_slice16 (f := {f}) (hX {j} (by norm_num) v hv)
    {term(shape, lambda b: f"(s{j}_{b} v hv)", f"({f})")}
""")
    out.append(f"""theorem hrows : rows.length = {len(rows)} ∧ ∀ k < {len(rows)}, ∀ v < 9, (rows.getD k []).getD v 0 = tab16 {Rn} k v := by
  refine ⟨rfl, fun k hk => ?_⟩
  interval_cases k
  exacts [{", ".join(f"row{j}" for j in range(len(rows)))}]
""")
    return "\n".join(out)


def count7_files(d, blocks, NS="MdsQ9.Cert.K7N", dirp="MdsQ9/Cert/K7N"):
    out, counts, stats = {}, [], []
    for r, c in enumerate(d["t5"]):
        R, L = c["words"], d["cands5"][r]
        Rn = f"rep5_5W{r}"
        assert len(L) <= 9 ** 6 - 9 ** 5 and len(set(L)) == len(L)
        rows, top, rootc = tables16(R, 9, 5)
        _, _, _, nodes, Ls = sim_dfs16_4(R, L, 9, 5)
        print(f"count7 {c['id']}: {len(L)} candidates, {nodes} dfs nodes", file=sys.stderr)
        stats.append({"id": c["id"], "cands": len(L), "dfs": nodes})
        N = f"N{r}"
        out[f"{dirp}/{N}R.lean"] = mod_head(
            ["MdsQ9.Chain.Slice16", "MdsQ9.Chain.Reps55", "MdsQ9.Chain.Forced"], f"The count of t = 7: tables of `{c['id']}`",
            f"""Tables `tab16 {Rn} j v` of the candidate checker with 4-bit counters
(`MdsQ9/Chain/Cand16.lean`), its top bits and the counters at the root (start value 2, i.e.
`s = 5`), each checked slice by slice: one theorem per block of 1024 words of `{Rn}` and row,
joined along the balanced block tree (`slice16`, `MdsQ9/Chain/Slice16.lean`).""",
            f"{NS}.{N}") + tab16_slices_text(Rn, R, blocks[r], rows, top, rootc, 5) + f"\nend {NS}.{N}\n"
        mods = []
        for v in range(9):
            for kk in range(3):
                ws = range(3 * kk, 3 * kk + 3)
                mod = f"{N}_{v}_{kk}"
                mods.append(f"{NS}.{mod}")
                body = []
                for w in ws:
                    body.append(f"""/-- The candidates of the branches `({v}, {w}, x, y)`, sublist `9 x + y`. -/
def L{w} : List (List ℕ) :=
  {lean_ll(Ls[v][w])}
""")
                    body += [f"""theorem b{w}_{x}_{y} : branch4 TOP rows S0 {v} {w} {x} {y} (L{w}.getD (9 * {x} + {y}) []) = true := by
  decide +kernel
""" for x in range(9) for y in range(9)]
                    body.append(f"""theorem hb{w} : ∀ x < 9, ∀ y < 9, branch4 TOP rows S0 {v} {w} x y (L{w}.getD (9 * x + y) []) = true := by
  intro x hx y hy
  interval_cases x <;> interval_cases y
  exacts [{", ".join(f"b{w}_{x}_{y}" for x in range(9) for y in range(9))}]
""")
                out[f"{dirp}/{mod}.lean"] = mod_head(
                    [f"{NS}.{N}R"], f"The count of t = 7: `{c['id']}`, branches `({v}, {ws[0]} … {ws[-1]}, x, y)`",
                    f"""`L<w>`: the candidates with digits 0, 1 equal to `{v}, w`, in 81 sublists by the digits 2
and 3 (`branch4`, `MdsQ9/Chain/Cand16.lean`), {sum(len(b) for w in ws for b in Ls[v][w])} words.""",
                    f"{NS}.{N}.B{v}") + "set_option maxRecDepth 100000\n\n" + "\n".join(body) + f"\nend {NS}.{N}.B{v}\n"
        tot = len(L)
        out[f"{dirp}/{N}.lean"] = mod_head(
            ["MdsQ9.Chain.Count"] + mods, f"The count of t = 7: the candidates of `{c['id']}`",
            f"""`count`: at most `9⁶ − 9⁵ = 472392` words of length 9 agree with every word of `rep5_5 {r}`
in at most 5 coordinates: the {tot} words of `Ls` (`cand16_4`, `card_candSet_le`).""",
            f"{NS}.{N}") + f"""/-- The candidates, by the digits 0 and 1. -/
def Ls : List (List (List (List ℕ))) :=
  [{",\n   ".join("[" + ", ".join(f"B{v}.L{w}" for w in range(9)) + "]" for v in range(9))}]

theorem hb : ∀ v < 9, ∀ w < 9, ∀ x < 9, ∀ y < 9,
    branch4 TOP rows S0 v w x y (((Ls.getD v []).getD w []).getD (9 * x + y) []) = true := by
  intro v hv w hw
  interval_cases v <;> interval_cases w
  exacts [{", ".join(f"B{v}.hb{w}" for v in range(9) for w in range(9))}]

{"".join(f"theorem cnt_{v}_{w} : (B{v}.L{w}.map List.length).sum = {sum(len(x) for x in Ls[v][w])} := by decide +kernel{chr(10)}" for v in range(9) for w in range(9))}
/-- The number of candidates, from the 81 sublists (one kernel check each: all {tot} words in one
check need more than 7 GiB). -/
theorem len : (Ls.map fun a => (a.map fun b => (b.map List.length).sum).sum).sum = {tot} := by
  norm_num only [Ls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    {", ".join(f"cnt_{v}_{w}" for v in range(9) for w in range(9))}]

/-- **The count for `{c['id']}`.** -/
theorem count : (candSet 5 (rep5_5 {r})).card ≤ 9 ^ 6 - 9 ^ 5 := by
  refine (card_candSet_le (L := Ls.flatten.flatten.flatten) fun u hu => cand16_4 9 5 (by norm_num)
    (by norm_num) {Rn} rows TOP S0 Ls hrows hTOP hS0 hb u fun a ha => hu _ (mem_ofList.mpr ⟨a, ha, rfl⟩)).trans ?_
  rw [length_flatten3, len]
  norm_num

end {NS}.{N}
"""
        counts.append(f"{NS}.{N}")
    out[f"{dirp}/All.lean"] = mod_head(
        counts, "The count of t = 7: all classes",
        "`count`: each `rep5_5 r` has at most `9⁶ − 9⁵` candidates (`N<r>`).", NS) + f"""theorem count (r : ℕ) (hr : r < 3) : (candSet 5 (rep5_5 r)).card ≤ 9 ^ 6 - 9 ^ 5 := by
  interval_cases r
  exacts [{", ".join(f"{a}.count" for a in counts)}]

end {NS}
"""
    return out, stats


def all7_file(step, NS, species, ends, n, t, lo_name, nlo, hi_name, nhi, extra_imports, doc):
    return mod_head(extra_imports + species + ends, f"{step}: all classes", doc, NS) + f"""theorem species {{Y : Finset (Fin {n + 1} → Fin 9)}} (hY : IsCode Y (9 ^ {t + 1}) {n - t + 1})
    (σ : Equiv.Perm (Fin {n})) (π : Fin {n} → Equiv.Perm (Fin 9)) (q : ℕ) (hq : q < {nlo})
    (hsh : shorten (Y.image (extMap σ π)) = {lo_name} q) : ∃ r < {nhi}, CodeEquiv Y ({hi_name} r) := by
  interval_cases q
""" + "\n".join(f"  · exact {a}.equiv hY σ π (hsh.trans {lo_name}_eq{q})" for q, a in enumerate(species)) + f"""

end {NS}
"""


def generate7():
    da, db, dn = load_step("k7a"), load_step("k7b"), load_step("k7n")
    out = {}
    assert [c["id"] for c in da["lo"]] == [f"n07k3-{i:02d}" for i in range(1, 7)]
    assert [c["words"] for c in da["hi"]] == [c["words"] for c in db["lo"]]
    assert [c["words"] for c in db["hi"]] == [c["words"] for c in dn["t5"]]
    out["MdsQ9/Chain/Reps35.lean"], b35 = reps_t7_file(
        "rep3_5", da["lo"], 7, 729, "The six `(7, 9³, 5)` codes `n07k3-01 … 06` (the classes of the hypothesis H7)",
        False)
    out["MdsQ9/Chain/Reps35Ok.lean"] = reps_t7_ok_file("rep3_5", 6, 7, 729, 5, "Reps35", True,
                                                       [c["words"] for c in da["lo"]])
    out["MdsQ9/Chain/Reps45.lean"], b45 = reps_t7_file(
        "rep4_5", da["hi"], 8, 6561, "The six `(8, 9⁴, 5)` codes `n08k4-01 … 06`", True)
    out["MdsQ9/Chain/Reps45Ok.lean"] = reps_t7_ok_file("rep4_5", 6, 8, 6561, 5, "Reps45", False)
    out["MdsQ9/Chain/Reps55.lean"], b55 = reps_t7_file(
        "rep5_5", db["hi"], 9, 59049, "The three `(9, 9⁵, 5)` codes `n09k5-01 … 03`", True)
    out["MdsQ9/Chain/Reps55Ok.lean"] = reps_t7_ok_file("rep5_5", 3, 9, 59049, 5, "Reps55", False)
    o, sp, en, st2 = chain7(da, "K72", 7, 3, "rep3_5", "Reps35", "Reps35Ok", b35, "rep4_5", "Reps45", "Reps45Ok",
                            b45, SEG7_2U, SEG7_2L, MOD7_2, "S")
    out.update(o)
    out["MdsQ9/Cert/K72/All.lean"] = all7_file(
        "K7.2", "MdsQ9.Cert.K72", sp, en, 7, 3, "rep3_5", 6, "rep4_5", 6,
        ["MdsQ9.Chain.Reps35", "MdsQ9.Chain.Reps45"],
        "`species`: for every code `rep3_5 q`, an `(8, 9⁴, 5)` code with this normalized shortening is\n"
        "equivalent to one of `rep4_5 r` (the theorems `equiv` of `U<q>` and `E<q>`).")
    o, sp, en, st3 = chain7(db, "K73", 8, 4, "rep4_5", "Reps45", "Reps45Ok", b45, "rep5_5", "Reps55", "Reps55Ok",
                            b55, SEG7_3U, SEG7_3, MOD7_3, "16", local_u=True)
    out.update(o)
    out["MdsQ9/Cert/K73/All.lean"] = all7_file(
        "K7.3", "MdsQ9.Cert.K73", sp, en, 8, 4, "rep4_5", 6, "rep5_5", 3,
        ["MdsQ9.Chain.Reps45", "MdsQ9.Chain.Reps55"],
        "`species`: for every code `rep4_5 q`, a `(9, 9⁵, 5)` code with this normalized shortening is\n"
        "equivalent to one of `rep5_5 r` (the theorems `equiv` of `U<q>` and `E<q>`).")
    o, stn = count7_files(dn, b55)
    out.update(o)
    STATS7.update({"K72": st2, "K73": st3, "count": stn})
    return out


STATS7 = {}


ASYNC_OFF = """@[expose] public section

/- Each kernel check frees its memory when its declaration ends (STUFE5A §1.3). -/
set_option Elab.async false
"""


def no_async(rel, text):
    """`set_option Elab.async false` after the opening of the public section of a certificate
    module: the declarations are then elaborated one after another, and the kernel memory of
    each `decide +kernel` check is freed at its end instead of at the end of the module."""
    key = "@[expose] public section\n"
    if key not in text:
        assert "decide" not in text, rel
        return text
    assert text.count(key) == 1, rel
    return text.replace(key, ASYNC_OFF, 1)


def main(argv):
    global VERIFY
    VERIFY = "--check" not in argv
    out = generate()
    out.update(generate5())
    out.update(generate6a())
    out.update(generate6b())
    out.update(generate7())
    out = {rel: no_async(rel, text) for rel, text in out.items()}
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
        if p.exists() and p.read_text(encoding="utf-8") == text:
            continue  # unchanged: keep the file (and its time stamp)
        p.write_text(text, encoding="utf-8")
    print(f"gen_chain: {len(out)} files up to date")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
