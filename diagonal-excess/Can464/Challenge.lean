/-
Statement file for the target `can-464` of `Justus42/open-conjecture-targets`.

Since round 8 (decision of Justus, 30.11.2026) the statements follow the prose chain B2, file
`ziele/can-464/behauptungen/b2-symbolschnitt-t-t2-q.md` (version 2): Glied 0 (definitions),
Satz B2 with inequality (1) for `t ≥ q ≥ 2`, its monotonicity claim, and the bounds 278 (Glied 12)
and 3295 (Glied 13). The old bounds 264 and 3150 of B1 follow from 278 and 3295.
The inequality (F) of B1 (`count_bound`) was removed in round 13 together with the workflow
change (decision of Justus, 30.11.2026); it was never proved and is not pursued.
This file is not copied from formal-conjectures; the statement is our own formalisation.

Proofs of the B2 statements are intentionally left open (`sorry`). Nothing here is claimed to be
proved.

Copy in `Justus42/combinatorics-lean`, project `diagonal-excess`: only the definitions are kept
(`IsCoveringArray`, `lhsB2`, `dB2`); the six theorems with `sorry` are removed, since their proofs
live in `Can464/Solution.lean` and the statement file of this project is `Challenge.lean` at the
project root. Nothing else is changed.
-/
module

public import Mathlib

/-!
# Lower bounds for covering arrays `CA(N; t, t + 2, q)`

A covering array `CA(N; t, k, q)` is a list of `N` rows, each a word of length `k` over the
alphabet `Fin q`, such that for every set `T` of exactly `t` columns and every assignment
`u : T → Fin q` of symbols to these columns, some row agrees with `u` on all columns of `T`.

Conventions, following Glied 0 of B2:
* Rows are given as a function `A : Fin N → Fin k → Fin q`. Two different indices may carry
  the same word, so **repeated rows are allowed**; `N` counts indices.
* The condition is required for **all** `t`-element subsets `T` of the columns.
* The value `CAN(t, k, q)` (least `N` for which a `CA(N; t, k, q)` exists) is not used.
  The bounds are stated as "every `CA(N; t, k, q)` has `N ≥ …`".
* All quantities of inequality (1) are integers (`ℤ`), so no subtraction is truncated at `0`.
  `x / q` and `y % s` are the integer floor division and the non-negative remainder (`Int.ediv`,
  `Int.emod`); for `x ≥ 0` and `q, s > 0` they agree with `⌊x/q⌋` and `y mod s` of B2.
* (1) reads `t x + (qJ − ns) y − J r (s − r) ≥ D / q`. Since `q > 0`, it is stated in the
  equivalent form `D ≤ q * (t x + (qJ − ns) y − J r (s − r))`, without a division.
-/

@[expose] public section

namespace Can464

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. For every set `T` of `t` columns and every
`u : T → Fin q` there is a row `i` with `A i c = u c` for all columns `c ∈ T`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- The left-hand side of inequality (1) of B2, as a function of the integer `x`:
with `n = t + 1`, `s = q − 1`, `J = C(n, 2)`, `y = ⌊x / q⌋`, `r = y mod s`,

  `t x + (q J − n s) y − J r (s − r)`. -/
def lhsB2 (t q : ℕ) (x : ℤ) : ℤ :=
  let n : ℤ := (t : ℤ) + 1
  let s : ℤ := (q : ℤ) - 1
  let J : ℤ := ((t + 1).choose 2 : ℕ)
  let y : ℤ := x / (q : ℤ)
  let r : ℤ := y % s
  (t : ℤ) * x + ((q : ℤ) * J - n * s) * y - J * r * (s - r)

/-- The number `D = q ^ t s (n − q)` of B2, with `n = t + 1`, `s = q − 1`. -/
def dB2 (t q : ℕ) : ℤ :=
  (q : ℤ) ^ t * ((q : ℤ) - 1) * (((t : ℤ) + 1) - (q : ℤ))

end Can464
