/-
Statement file for stage C of the formalisation of K3 (table R1 "Untergrenze, superlinear" of
`Justus42/covering-arrays-theory`), commissioned by `docs/fernziel/AUFTRAG_LEAN_K3_STUFE_C.md`
(06.12.2026): version (c) of `docs/fernziel/K3_LEAN_MACHBARKEIT.md` §1, proof route
`docs/fernziel/K3_POLYNOM_CHATGPT.md` §3, building on stage B (`K3FinChallenge.lean`, `K3FinBound`).

Form: the claim is stated as a proposition (`def … : Prop`), as in `K3FinChallenge.lean`; the build
workflow fails on every `sorry` outside `Challenge.lean`. A claim counts as proved only once a
theorem of exactly this type exists without `sorry`. Nothing here is claimed to be proved.

Imports: only Mathlib (protocol section 10). The covering-array predicate is restated with the same
text as in `Challenge.lean`; the check file shows that it is the same (`Iff.rfl`).
-/
module

public import Mathlib

/-!
# K3: the superlinear lower bound, polynomial form

K3 of `R1_KOPPLUNG_SUPERLINEAR.md` §7.4 says: for odd `q → ∞`, every `CA(N; 3, q + 2, q)` has
`Δ_q = N − q³ ≥ ((9/4)^{1/5} − o(1)) q^{7/5}`, i.e. `liminf Δ_q / q^{7/5} ≥ (9/4)^{1/5}` over odd `q`.

Version (c) avoids `rpow` and limits: raise to the fifth power (`Δ_q ≥ 0`) and quantify over all
rational constants `c < 9/4`. Rows are given as a function `A : Fin N → Fin (q + 2) → Fin q`,
**repeated rows allowed**; `N − q³` is computed in `ℚ`.
-/

@[expose] public section

namespace Can464.K3Limit

/-- `IsCoveringArray N t k q A`: the `N × k` array `A` over the symbols `Fin q` is a covering
array of strength `t`, i.e. a `CA(N; t, k, q)`. Same text as `Can464.IsCoveringArray` in
`Challenge.lean`. -/
def IsCoveringArray (N t k q : ℕ) (A : Fin N → Fin k → Fin q) : Prop :=
  ∀ T : Finset (Fin k), T.card = t →
    ∀ u : T → Fin q, ∃ i : Fin N, ∀ c : T, A i c = u c

/-- **K3**, version (c): for every rational `c < 9/4` there is `q₀` such that for every odd
`q ≥ q₀` and every `CA(N; 3, q + 2, q)` (repeated rows allowed), `c q⁷ ≤ (N − q³)⁵`. -/
def K3Bound : Prop :=
  ∀ c : ℚ, c < 9 / 4 → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Odd q →
    ∀ (N : ℕ) (A : Fin N → Fin (q + 2) → Fin q), IsCoveringArray N 3 (q + 2) q A →
      c * (q : ℚ) ^ 7 ≤ ((N : ℚ) - (q : ℚ) ^ 3) ^ 5

end Can464.K3Limit
