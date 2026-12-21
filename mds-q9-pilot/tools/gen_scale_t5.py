#!/usr/bin/env python3
"""Skalierungstest (nur Messung): Endschritt t = 5, PRS(10,4)_9 = [10,4,7]_9, Radius <= 5.

Erzeugt Scale/Defs.lean (Tabellen, schneller Checker ohne Korrektheitsbeweis) und Scale/Part0..8.lean
(je 81 Sätze `chunk<k>`, je 729 Nebenklassen, Kernel-`decide`). 9^6 = 531441 Syndrome.
GF(9)-Kodierung wie tools/gen_cert.py. Deterministisch; SHA-256 der Ausgaben in LAUFPROTOKOLL.md.
Aufruf (im Projektordner): python3 -I tools/gen_scale_t5.py
"""
import itertools, os, sys
sys.set_int_max_str_digits(0)

def add(x, y): return 3 * ((x // 3 + y // 3) % 3) + (x % 3 + y % 3) % 3
def mul(x, y):
    a, b, c, d = x // 3, x % 3, y // 3, y % 3
    return 3 * ((a * c + 2 * b * d) % 3) + (a * d + b * c) % 3
def pw(x, e):
    r = 3
    for _ in range(e): r = mul(r, x)
    return r

m, w = 6, 5
H = [[pw(t, r) for t in range(9)] + [3 if r == m - 1 else 0] for r in range(m)]
N = 9 ** m
ADD = [[add(a, b) for b in range(9)] for a in range(9)]
colv = {(p, v): tuple(mul(H[r][p], v) for r in range(m)) for p in range(10) for v in range(1, 9)}
def idx(s): return sum(c * 9 ** r for r, c in enumerate(s))
leader = [None] * N; leader[0] = []; found = 1
frontier = [((), (0,) * m)]
for wt in range(1, w + 1):
    nf = []
    for pos, s in frontier:
        lo = pos[-1][0] + 1 if pos else 0
        for p in range(lo, 10):
            for v in range(1, 9):
                s2 = tuple(ADD[a][b] for a, b in zip(s, colv[(p, v)]))
                i = idx(s2)
                if leader[i] is None:
                    leader[i] = list(pos) + [(p, v)]; found += 1
                if wt < w: nf.append((pos + ((p, v),), s2))
    frontier = nf
    print(f"Gewicht <= {wt}: {found} von {N}", file=sys.stderr)
assert found == N
enc = []
for L in leader:
    L = L + [(0, 0)] * (w - len(L))
    enc.append(sum((p + 10 * v) * 90 ** i for i, (p, v) in enumerate(L)))
chunks = []
for i in range(0, N, 729):
    c = 0
    for j, e in enumerate(enc[i:i + 729]): c |= e << (33 * j)
    chunks.append(c)
T = 0
for r in range(m):
    for p in range(10):
        for v in range(9):
            T |= mul(H[r][p], v) << (4 * ((r * 10 + p) * 9 + v))
A = 0
for a in range(9):
    for b in range(9): A |= add(a, b) << (4 * (a * 9 + b))
os.makedirs("Scale", exist_ok=True)
with open("Scale/Defs.lean", "w") as f:
    f.write("module\npublic import Mathlib\n@[expose] public section\nset_option maxRecDepth 1000000\nnamespace BigPilot\n")
    f.write(f"def tabT : Nat := {T}\ndef tabA : Nat := {A}\n")
    f.write('''def get4 (t k : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 4 k)) 15
def contrib (r e : Nat) : Nat := get4 tabT (Nat.add (Nat.mul (Nat.add (Nat.mul r 10) (Nat.mod e 10)) 9) (Nat.mod (Nat.div e 10) 9))
def addF (a b : Nat) : Nat := get4 tabA (Nat.add (Nat.mul a 9) b)
def row (r e : Nat) : Nat := addF (addF (addF (addF (contrib r e) (contrib r (Nat.div e 90))) (contrib r (Nat.div e 8100))) (contrib r (Nat.div e 729000))) (contrib r (Nat.div e 65610000))
def synF (e : Nat) : Nat := Nat.add (row 0 e) (Nat.mul 9 (Nat.add (row 1 e) (Nat.mul 9 (Nat.add (row 2 e) (Nat.mul 9 (Nat.add (row 3 e) (Nat.mul 9 (Nat.add (row 4 e) (Nat.mul 9 (row 5 e))))))))))
def inner : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, c, i => Nat.beq (synF (Nat.land c 8589934591)) i && inner k (Nat.shiftRight c 33) (Nat.succ i)
end BigPilot
''')
for fi in range(9):
    with open(f"Scale/Part{fi}.lean", "w") as f:
        f.write("module\npublic import Scale.Defs\n@[expose] public section\nnamespace BigPilot\n")
        for k in range(81 * fi, 81 * fi + 81):
            f.write(f"theorem chunk{k} : inner 729 {chunks[k]} {729 * k} = true := by decide +kernel\n")
        f.write("end BigPilot\n")
