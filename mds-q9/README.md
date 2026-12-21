# mds-q9 – the MDS conjecture for alphabet size 9, under the hypothesis HP

Lean 4 / Mathlib project (toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, as `bush-excess`).
Building plan: `Justus42/covering-arrays-theory`, `docs/fernziel/LEAN_MDS_Q9_BAUPLAN_OPUS.md`.
Status report of stages 1 and 2: same repository, `docs/fernziel/LEAN_MDS_Q9_STUFE12_OPUS.md`.

**Not a registry entry yet.** `bush-excess` is the running Palomar entry of this repository; this
project is not submitted (stage 6 of the plan). The main theorem `mds_q9` is stated but not yet proved
(`tools/pending-theorems.json`).

## Statements (`Challenge.lean`, imports only Mathlib)

| Theorem | Content | State |
|---|---|---|
| `MdsQ9.mds_q9` | **HP ⇒ E**: under HP, no `(n, 9^k, n − k + 1)` code over 9 symbols with `n ≥ 11`, `k ≥ 2`, `d ≥ 3` | pending (stages 3–5) |
| `MdsQ9.mds_q9_of_length_eleven` | **stage 1**: E follows from the nonexistence of `(11, 9^t, 12 − t)` codes for `t = 4, …, 7` | proved |

**HP** (the only named hypothesis, decision of Justus, 21.12.2026): every 4-MOLS(9), read as a
`(6, 9², 5)` code, has three coordinates whose Latin square is paratopic to one of the 11 planar
squares (Owens–Preece a–k). The 11 squares are a small data list in `Challenge.lean`, fixed by SHA-256
(checked by `tools/compare_statements.py`). HP ⇒ H4 (the 96 species of Egan–Wanless) is the
computation B4, a later chain step (stage 4); the 96 representatives will be proof data, not part of the
statement.

## Further theorems (`Additional.lean`, not in the claim set)

| Theorem | Content | Chain step |
|---|---|---|
| `no_code_eleven_t2` | no `(11, 9², 10)` code (no 9 MOLS(9)) | T2 |
| `no_code_eleven_t3` | no `(11, 9³, 9)` code (Bush), via Theorem D of `bush-excess` | T3 |
| `no_code_eleven_t8` | no `(11, 9⁸, 4)` code (parity after Bespalov) | T8 |
| `no_code_sphere` | no `(k + 2, 9^k, 3)` code for `k ≥ 9` (sphere packing) | `t ≥ 9` |

## Layout

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean`, `Additional.lean`, `Checks.lean` | statements, proofs, further theorems, `#print axioms` |
| `MdsQ9/Defs.lean` | the definitions of `Challenge.lean`, word for word |
| `MdsQ9/Reduction/` | R0 (puncturing, alphabet change, MDS ⇒ OA), sphere packing, T2, T8, `t ≥ 9`, T3 bridge, stage-1 theorem |
| `Can464/` | 11 files copied unchanged from `../bush-excess/Can464` (Theorem D and its dependencies); SHA-256 in `tools/bush-excess-source.sha256` |
| `tools/compare_statements.py` | text checks of the statement file (with `--self-test`) |
| `tools/pending-theorems.json` | stated but not yet proved theorems (CI admits their `sorry` in `Challenge.lean` only) |

## Third-party code

`Can464/DSmallFurediSane.lean` contains Rob Gardiner's Lean proof of Füredi's theorem (Sane's
argument), from `renidrag/covering`, commit `5f6e50d699824ff72233d38e6250fb71915a5be6`, MIT licence;
the file carries the original notice. It is copied here unchanged from `bush-excess`.

## Building

```
lake exe cache get && lake build
```
