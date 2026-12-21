#!/usr/bin/env python3
"""Erzeugt das Nebenklassen-Zertifikat für den Lean-Pilot (MdsQ9Pilot/Cert*.lean).

GF(9) = Z3[i] mit i^2 = -1, Element a + b i als Zahl 3a + b (wie scripts/fernziel/mds_q9_t7_claude/gen6.py).
Code: Kern der Prüfmatrix H mit Spalten (1, t, ..., t^(m-1)) für t = 0..8 und (0, ..., 0, 1);
m = 4: PRS(10,6)_9 = [10,6,5]_9 (Endschritt t = 7), m = 6: PRS(10,4)_9 = [10,4,7]_9 (Endschritt t = 5).
Für jedes Syndrom s (Index sum s_r 9^r) ein Fehlervektor mit höchstens w Einträgen (Breitensuche nach Gewicht),
kodiert als e = sum_i 90^i (p_i + 10 v_i) mit Position p_i < 10 und Wert v_i < 9 (v_i = 0 als Füllung).
Aufruf: gen_cert.py m w Modulname > Datei.lean
"""
import itertools, sys

def add(x, y): return 3 * ((x // 3 + y // 3) % 3) + (x % 3 + y % 3) % 3
def mul(x, y):
    a, b, c, d = x // 3, x % 3, y // 3, y % 3
    return 3 * ((a * c + 2 * b * d) % 3) + (a * d + b * c) % 3
ONE = 3
def pw(x, e):
    r = ONE
    for _ in range(e): r = mul(r, x)
    return r

def main():
    m, w, mod = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    H = [[pw(t, r) for t in range(9)] + [ONE if r == m - 1 else 0] for r in range(m)]
    N = 9 ** m
    leader = [None] * N
    leader[0] = []
    found = 1
    for wt in range(1, w + 1):
        for pos in itertools.combinations(range(10), wt):
            for vals in itertools.product(range(1, 9), repeat=wt):
                s = 0
                for r in range(m):
                    c = 0
                    for p, v in zip(pos, vals): c = add(c, mul(H[r][p], v))
                    s += c * 9 ** r
                if leader[s] is None:
                    leader[s] = list(zip(pos, vals)); found += 1
        print(f"-- Gewicht <= {wt}: {found} von {N} Syndromen", file=sys.stderr)
    assert found == N, "Radius größer als w"
    enc = []
    for L in leader:
        L = L + [(0, 0)] * (w - len(L))
        enc.append(sum((p + 10 * v) * 90 ** i for i, (p, v) in enumerate(L)))
    print(f"/-\nZertifikat (erzeugt von tools/gen_cert.py {m} {w} {mod}): zu jedem Syndrom-Index i < 9^{m}")
    print(f"ein Fehlervektor mit höchstens {w} Einträgen, kodiert als sum 90^j (p_j + 10 v_j).\n-/")
    print("module\n\n@[expose] public section\n\nset_option maxRecDepth 1000000\n\nnamespace MdsQ9Pilot\n")
    print(f"/-- Nebenklassenvertreter, nach Syndrom-Index geordnet ({N} Einträge). -/")
    print(f"def {mod} : List Nat := [")
    for i in range(0, N, 12):
        print("  " + ", ".join(map(str, enc[i:i + 12])) + ("," if i + 12 < N else ""))
    print("]\n\nend MdsQ9Pilot")

main()
