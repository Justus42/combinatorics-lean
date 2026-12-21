#!/usr/bin/env python3
"""Generate the covering-radius certificates of mds-q9 (stage 2), deterministically.

For each of the five linear codes of length 10 over GF(9) below (check matrices `[A | I_m]`
derived from the data set `data/mds_q9` of covering-arrays-theory; symbol numbers
`s = a + 3 b <-> a + b i`, `i^2 = -1`) this script writes

  MdsQ9/Radius/<K>/Tab.lean   the check matrix, the packed slot table `T` and the finite facts
                              `hT` (slots) and `hId` (identity columns), both by `decide +kernel`;
  MdsQ9/Radius/<K>/C<nn>.lean certificate blocks: `Cov T B w w lo hi` by `decide +kernel`;
  MdsQ9/Radius/<K>/All.lean   `Cov T B w w 0 (8 ^ w)` from the blocks.

The checker and its correctness proof are `MdsQ9/Radius/Checker.lean` (see there for the
encoding). Certificate entry for the normalized syndrome number `i` (rows `r < w` carry the
symbol `(i / 8^r) % 8 + 1`, row `w` the symbol 1): an error of least weight, among the errors
`(u, s - A u)` with `u` an error on the first `k = 10 - m` positions, the first in the order
(weight of `u`, then `u` lexicographically); its nonzero positions in increasing order, each as
the 7-bit digit `9 p + v`.

Usage: gen_radius.py [--check]. Without --check the files are written; with --check they are
compared byte for byte with the files on disk (exit code 1 on any difference). The script checks
every entry independently (syndrome by direct GF(9) arithmetic, weight <= w) and simulates the
Lean checker before writing.
"""
import itertools
import sys
from pathlib import Path

import numpy as np

# name, data set code id, check matrix (rows of symbol numbers), m = 10 - k
CODES = [
    ("K75", "n10k6-01", [
        [2, 1, 4, 1, 5, 7, 1, 0, 0, 0], [8, 2, 2, 5, 2, 4, 0, 1, 0, 0],
        [8, 6, 1, 2, 5, 1, 0, 0, 1, 0], [7, 3, 8, 7, 4, 1, 0, 0, 0, 1]]),
    ("K64a", "n10k5-01", [
        [2, 2, 2, 1, 1, 1, 0, 0, 0, 0], [3, 8, 2, 7, 3, 0, 1, 0, 0, 0],
        [5, 6, 2, 6, 4, 0, 0, 1, 0, 0], [3, 6, 1, 8, 5, 0, 0, 0, 1, 0],
        [4, 7, 1, 6, 3, 0, 0, 0, 0, 1]]),
    ("K64b", "n10k5-02", [
        [2, 2, 2, 1, 1, 1, 0, 0, 0, 0], [7, 4, 2, 3, 7, 0, 1, 0, 0, 0],
        [6, 5, 2, 5, 8, 0, 0, 1, 0, 0], [7, 5, 1, 4, 6, 0, 0, 0, 1, 0],
        [8, 3, 1, 5, 7, 0, 0, 0, 0, 1]]),
    ("K53", "n10k4-01", [
        [2, 2, 2, 2, 1, 0, 0, 0, 0, 0], [2, 1, 6, 8, 0, 1, 0, 0, 0, 0],
        [2, 6, 4, 7, 0, 0, 1, 0, 0, 0], [2, 8, 7, 4, 0, 0, 0, 1, 0, 0],
        [2, 7, 5, 3, 0, 0, 0, 0, 1, 0], [2, 4, 3, 5, 0, 0, 0, 0, 0, 1]]),
    ("K42", "n10k3-01", [
        [2, 2, 2, 1, 0, 0, 0, 0, 0, 0], [2, 1, 6, 0, 1, 0, 0, 0, 0, 0],
        [2, 6, 4, 0, 0, 1, 0, 0, 0, 0], [2, 8, 7, 0, 0, 0, 1, 0, 0, 0],
        [2, 7, 5, 0, 0, 0, 0, 1, 0, 0], [2, 5, 1, 0, 0, 0, 0, 0, 1, 0],
        [2, 4, 3, 0, 0, 0, 0, 0, 0, 1]]),
]

BLOCK = 1024        # certificate entries per theorem
FILE_BLOCKS = 16    # theorems per file
PER_LINE = 12       # numbers per line

HEADER = """/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
"""


def mul(x, y):
    a, b, c, d = x % 3, x // 3, y % 3, y // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def sub(x, y):
    return (x % 3 - y % 3) % 3 + 3 * ((x // 3 - y // 3) % 3)


def syndrome(H, word):
    out = []
    for row in H:
        s = 0
        for h, x in zip(row, word):
            s = add(s, mul(h, x))
        out.append(s)
    return out


def table(H):
    m = len(H)
    B = 8 * m
    T = 0
    for d in range(90):
        p, v = divmod(d, 9)
        slot = 0
        for r in range(m):
            x = mul(H[r][p], v)
            slot += (x % 3 + 16 * (x // 3)) << (8 * r)
        T |= slot << (B * d)
    return T, B


def targets(m):
    """Normalized syndromes with all coordinates nonzero, by number i."""
    w = m - 1
    out = np.zeros((8 ** w, m), dtype=np.int8)
    i = np.arange(8 ** w)
    for r in range(w):
        out[:, r] = (i // 8 ** r) % 8 + 1
    out[:, w] = 1
    return out


def certificate(H):
    m = len(H)
    k = 10 - m
    w = m - 1
    subt = np.array([[sub(x, y) for y in range(9)] for x in range(9)], dtype=np.int8)
    us = sorted(itertools.product(range(9), repeat=k), key=lambda u: (sum(x != 0 for x in u), u))
    U = np.array(us, dtype=np.int8).reshape(len(us), k)
    sig = np.array([syndrome([row[:k] for row in H], u) for u in us], dtype=np.int8)
    uw = (U != 0).sum(1)
    S = targets(m)
    best_w = np.full(len(S), 99, dtype=np.int64)
    best_u = np.zeros(len(S), dtype=np.int64)
    if len(us) <= len(S):
        for j in range(len(us)):
            tot = (subt[S, sig[j]] != 0).sum(1) + uw[j]
            better = tot < best_w
            best_w[better] = tot[better]
            best_u[better] = j
    else:
        for t in range(len(S)):
            tot = (subt[S[t], sig] != 0).sum(1) + uw
            j = int(np.argmin(tot))
            best_w[t], best_u[t] = tot[j], j
    assert best_w.max() <= w, (best_w.max(), w)
    entries = []
    for t in range(len(S)):
        u = us[best_u[t]]
        res = [sub(int(S[t, r]), int(sig[best_u[t], r])) for r in range(m)]
        word = list(u) + res
        digits = [9 * p + word[p] for p in range(10) if word[p] != 0]
        assert len(digits) <= w
        entries.append(sum(dd << (7 * j) for j, dd in enumerate(digits)))
    return entries, best_w


def verify(H, entries):
    """Independent check of every entry, and a simulation of the Lean checker."""
    m = len(H)
    w = m - 1
    T, B = table(H)
    S = targets(m)
    for i, e in enumerate(entries):
        word = [0] * 10
        n = 0
        while e >> (7 * n):
            d = (e >> (7 * n)) & 127
            p, v = divmod(d, 9)
            assert d < 90 and word[p] == 0 and v != 0
            word[p] = v
            n += 1
        assert n <= w
        assert syndrome(H, word) == [int(x) for x in S[i]], i
        # Lean checker: esum, then good
        acc, ee = 0, e
        for _ in range(w):
            acc += (T >> (B * (ee % 128))) % 2 ** B
            ee //= 128
        ii = i
        for r in range(w + 1):
            dig = acc % 16 % 3 + 3 * (acc // 16 % 16 % 3)
            if r < w:
                assert dig == ii % 8 + 1
                acc //= 256
                ii //= 8
            else:
                assert dig == 1 and ii == 0
    return T, B


def lean_list(nums, indent):
    lines = []
    for a in range(0, len(nums), PER_LINE):
        lines.append(indent + ", ".join(str(x) for x in nums[a:a + PER_LINE]))
    return ",\n".join(lines)


def lean_matrix(H):
    return "[" + ",\n    ".join("[" + ", ".join(map(str, row)) + "]" for row in H) + "]"


def tab_file(name, cid, H, T, B):
    m = len(H)
    w = m - 1
    tlines = "  " + str(T)
    return HEADER + f"""module

public import MdsQ9.Radius.Checker

/-!
# `{name}`: check matrix and packed table (generated by `tools/gen_radius.py`, do not edit)

Code `{cid}` of the data set: `linCode H m` with `m = {m}` check rows, radius target `w = {w}`.
`T` holds 90 slots of `B = {B}` bits (see `MdsQ9/Radius/Checker.lean`).
-/

@[expose] public section

namespace MdsQ9.Radius.{name}

/-- Check matrix `[A | I_{m}]` of `{cid}` (symbol numbers). -/
def H : List (List ℕ) :=
  {lean_matrix(H)}

/-- Packed slot table: 90 slots of {B} bits (one literal, {len(str(T))} digits). -/
def T : ℕ :=
{tlines}

theorem hT : ∀ d < 128, slot T {B} d = slotVal H {m} d := by
  decide +kernel

theorem hId : ∀ r < {m}, ∀ r' < {m}, hEntry H r (10 - {m} + r') = if r = r' then (1, 0) else 0 := by
  decide +kernel

end MdsQ9.Radius.{name}
"""


def cert_file(name, f, blocks, B, w):
    parts = []
    names = []
    for lo, hi, nums in blocks:
        nm = f"cov_{lo}"
        names.append((nm, lo, hi))
        parts.append(f"""theorem {nm} : Cov T {B} {w} {w} {lo} {hi} :=
  cov_of_chk {lo} {hi} [
{lean_list(nums, "    ")}] (by decide +kernel)
""")
    lo0, hi0 = names[0][1], names[-1][2]
    chain = names[0][0]
    for nm, _, _ in names[1:]:
        chain = f"cov_trans ({chain}) {nm}" if " " in chain else f"cov_trans {chain} {nm}"
    return HEADER + f"""module

public import MdsQ9.Radius.{name}.Tab

/-!
# `{name}`: certificate entries {lo0} … {hi0 - 1} (generated by `tools/gen_radius.py`, do not edit)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace MdsQ9.Radius.{name}

""" + "\n".join(parts) + f"""
theorem part{f:02d} : Cov T {B} {w} {w} {lo0} {hi0} :=
  {chain}

end MdsQ9.Radius.{name}
"""


def all_file(name, files, B, w):
    imports = "\n".join(f"public import MdsQ9.Radius.{name}.C{f:02d}" for f, _, _ in files)
    chain = f"part{files[0][0]:02d}"
    for f, _, _ in files[1:]:
        chain = f"cov_trans ({chain}) part{f:02d}" if " " in chain else f"cov_trans {chain} part{f:02d}"
    return HEADER + f"""module

{imports}

/-!
# `{name}`: all certificate entries (generated by `tools/gen_radius.py`, do not edit)
-/

@[expose] public section

namespace MdsQ9.Radius.{name}

theorem cov : Cov T {B} {w} {w} 0 (8 ^ {w}) :=
  {chain}

end MdsQ9.Radius.{name}
"""


def generate():
    out = {}
    for name, cid, H in CODES:
        m = len(H)
        w = m - 1
        entries, bw = certificate(H)
        T, B = verify(H, entries)
        hist = {int(x): int((bw == x).sum()) for x in sorted(set(bw.tolist()))}
        print(f"{name} ({cid}): m = {m}, {len(entries)} entries, weights {hist}", file=sys.stderr)
        base = f"MdsQ9/Radius/{name}"
        out[f"{base}/Tab.lean"] = tab_file(name, cid, H, T, B)
        blocks = [(lo, min(lo + BLOCK, len(entries)), entries[lo:lo + BLOCK])
                  for lo in range(0, len(entries), BLOCK)]
        files = []
        for f, a in enumerate(range(0, len(blocks), FILE_BLOCKS)):
            fb = blocks[a:a + FILE_BLOCKS]
            files.append((f, fb[0][0], fb[-1][1]))
            out[f"{base}/C{f:02d}.lean"] = cert_file(name, f, fb, B, w)
        out[f"{base}/All.lean"] = all_file(name, files, B, w)
    return out


def main(argv):
    root = Path(__file__).resolve().parent.parent
    out = generate()
    if "--check" in argv:
        bad = 0
        for rel, text in out.items():
            p = root / rel
            if not p.exists() or p.read_text(encoding="utf-8") != text:
                print(f"DIFFERS {rel}")
                bad += 1
        for p in sorted((root / "MdsQ9/Radius").glob("K*/*.lean")):
            if str(p.relative_to(root)) not in out:
                print(f"EXTRA {p.relative_to(root)}")
                bad += 1
        print(f"gen_radius --check: {len(out)} files, " + ("OK" if not bad else f"{bad} differ"))
        return 1 if bad else 0
    for rel, text in out.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    print(f"gen_radius: wrote {len(out)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
