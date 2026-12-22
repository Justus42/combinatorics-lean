/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs
public import LaguerreArcs.SatzK

/-!
# The MDS-code form of `no_oa_four`

* `isOA_of_card_of_agree`: a set of `q ^ t` words of length `n` over `Fin q` in which any two
  distinct words agree in fewer than `t` coordinates is an orthogonal array of strength `t` and
  index 1. (For a set `S` of `t` coordinates, restriction to `S` is injective on the code, hence
  bijective onto the `q ^ t` words on `S`.)
* `isOA_four_of_hammingDist`: a code of length `q + 2` over `Fin q` with `q ^ 4` words and minimum
  Hamming distance at least `q - 1` is an orthogonal array of strength 4 and index 1 (two distinct
  words agree in at most `(q + 2) - (q - 1) = 3` coordinates).
* `no_mds_code_proof`: hence `no_oa_four` rules out such codes for odd `q ≥ 7`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

/-- A set of `q ^ t` words in which two distinct words agree in fewer than `t` coordinates is an
orthogonal array of strength `t` and index 1. -/
theorem isOA_of_card_of_agree {n q t : ℕ} (C : Finset (Fin n → Fin q)) (hcard : C.card = q ^ t)
    (hagree : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (univ.filter fun j => u j = v j).card < t) :
    IsOA t C := by
  intro S hS a
  -- restriction to `S`
  set f : ∀ w ∈ C, S → Fin q := fun w _ i => w i
  have hinj : ∀ u v (hu : u ∈ C) (hv : v ∈ C), f u hu = f v hv → u = v := by
    intro u v hu hv huv
    by_contra hne
    have hsub : S ⊆ univ.filter fun j => u j = v j := fun j hj =>
      mem_filter.2 ⟨mem_univ _, congrFun huv ⟨j, hj⟩⟩
    have := card_le_card hsub
    have := hagree u hu v hv hne
    omega
  have hsurj := surj_on_of_inj_on_of_card_le (t := (univ : Finset (S → Fin q))) f
    (fun _ _ => mem_univ _) hinj (by simp [hS, hcard])
  obtain ⟨w, hw, hwa⟩ := hsurj (fun i => a i) (mem_univ _)
  refine ⟨w, ⟨hw, fun j hj => (congrFun hwa ⟨j, hj⟩).symm⟩, ?_⟩
  rintro v ⟨hv, hva⟩
  exact hinj v w hv hw (funext fun i => (hva i i.2).trans (congrFun hwa i))

/-- Two words agree in `n − d` coordinates if their Hamming distance is `d`. -/
theorem card_agree_add_hammingDist {n q : ℕ} (u v : Fin n → Fin q) :
    (univ.filter fun j => u j = v j).card + hammingDist u v = n := by
  rw [hammingDist, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- A code of length `q + 2` over `Fin q` with `q ^ 4` words and minimum Hamming distance at least
`q - 1` is an orthogonal array of strength 4 and index 1. -/
theorem isOA_four_of_hammingDist {q : ℕ} (hq : 2 ≤ q) (C : Finset (Fin (q + 2) → Fin q))
    (hcard : C.card = q ^ 4) (hd : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q - 1 ≤ hammingDist u v) :
    IsOA 4 C :=
  isOA_of_card_of_agree C hcard fun u hu v hv huv => by
    have h1 := card_agree_add_hammingDist u v
    have h2 := hd u hu v hv huv
    omega

/-- **MDS form of `no_oa_four`.** -/
theorem no_mds_code_proof :
    ∀ (q : ℕ), Odd q → 7 ≤ q → ¬ ∃ C : Finset (Fin (q + 2) → Fin q), C.card = q ^ 4 ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q - 1 ≤ hammingDist u v := by
  rintro q hodd h7 ⟨C, hcard, hd⟩
  exact no_oa_four_proof q hodd h7 C (isOA_four_of_hammingDist (by omega) C hcard hd)

end LaguerreArcs
