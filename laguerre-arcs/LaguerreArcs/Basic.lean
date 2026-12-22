/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import Mathlib
public import LaguerreArcs.Defs

/-!
# Index-1 counts in a Laguerre plane

`L : Finset (Fin (q + 1) → Fin q)` with `IsOA 3 L` (a Laguerre plane of order `q` in index-1
form). Points are pairs `(j, a)` (generator `j`, symbol `a`), circles the words of `L`; the circle
`w` passes through `(j, a)` iff `w j = a`.

* `agr u v`: the columns where the words `u`, `v` agree (their common points).
* `IsOA.eq_of_agree`, `card_agr_le_two`: two circles with three common points are equal.
* `card_pattern`: `q ^ (3 - |S|)` circles agree with a given word on a set `S` of at most three
  columns; special cases `card_filter_one` (`q²` circles through a point), `card_filter_two`
  (`q` circles through two non-parallel points), `card_filter_three` (one circle through three).
* `sum_card_filter_comm`: double counting of incidences.
* `card_fan`: the fan lemma. If every word of a family `F` agrees with `u` in at most one column
  outside a base set `J`, the words of `F` without such a column are counted by
  `|F| − Σ_{m ∉ J} |{v ∈ F : v m = u m}|`.
-/

@[expose] public section

namespace LaguerreArcs

open Finset

variable {q : ℕ}

/-- The columns where the words `u` and `v` agree. -/
def agr {n : ℕ} (u v : Fin n → Fin q) : Finset (Fin n) := univ.filter fun j => u j = v j

@[simp] theorem mem_agr {n : ℕ} {u v : Fin n → Fin q} {j : Fin n} : j ∈ agr u v ↔ u j = v j := by
  simp [agr]

theorem agr_comm {n : ℕ} (u v : Fin n → Fin q) : agr u v = agr v u := by
  ext j; simp [eq_comm]

theorem agr_self {n : ℕ} (u : Fin n → Fin q) : agr u u = univ := by
  ext j; simp

/-- Double counting: `Σ_{x ∈ A} |{y ∈ B : R x y}| = Σ_{y ∈ B} |{x ∈ A : R x y}|`. -/
theorem sum_card_filter_comm {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] :
    ∑ x ∈ A, (B.filter fun y => R x y).card = ∑ y ∈ B, (A.filter fun x => R x y).card := by
  simp only [card_filter]
  exact sum_comm

/-- A sum of values in `{0, 1}` counts the ones. -/
theorem sum_eq_card_of_le_one {α : Type*} (A : Finset α) (f : α → ℕ) (hf : ∀ x ∈ A, f x ≤ 1) :
    ∑ x ∈ A, f x = (A.filter fun x => f x = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun x hx => ?_
  have := hf x hx
  split_ifs with h <;> omega

/-- **Fan lemma.** If every word `v ∈ F` agrees with `u` in at most one column outside `J`, then
the words of `F` that agree with `u` in no column outside `J`, together with
`Σ_{m ∉ J} |{v ∈ F : v m = u m}|`, make up `F`. -/
theorem card_fan {n : ℕ} (u : Fin n → Fin q) (J : Finset (Fin n)) (F : Finset (Fin n → Fin q))
    (hF : ∀ v ∈ F, (agr u v \ J).card ≤ 1) :
    (F.filter fun v => agr u v \ J = ∅).card +
      ∑ m ∈ univ \ J, (F.filter fun v => v m = u m).card = F.card := by
  have h1 : ∑ m ∈ univ \ J, (F.filter fun v => v m = u m).card =
      ∑ v ∈ F, (agr u v \ J).card := by
    rw [← sum_card_filter_comm]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    ext m; simp [agr, eq_comm, and_comm]
  rw [h1, sum_eq_card_of_le_one _ _ hF]
  have h2 : (F.filter fun v => (agr u v \ J).card = 1) =
      F.filter fun v => ¬ agr u v \ J = ∅ := by
    refine filter_congr fun v hv => ?_
    have := hF v hv
    rw [← card_eq_zero]
    omega
  rw [h2, card_filter_add_card_filter_not]

section OA

variable {L : Finset (Fin (q + 1) → Fin q)}

/-- Two circles that agree on three columns are equal. -/
theorem IsOA.eq_of_agree (hL : IsOA 3 L) {S : Finset (Fin (q + 1))} (hS : S.card = 3)
    {u v : Fin (q + 1) → Fin q} (hu : u ∈ L) (hv : v ∈ L) (h : ∀ j ∈ S, u j = v j) : u = v := by
  obtain ⟨w, -, hw⟩ := hL S hS v
  rw [hw u ⟨hu, h⟩, hw v ⟨hv, fun _ _ => rfl⟩]

/-- Two different circles have at most two common points. -/
theorem card_agr_le_two (hL : IsOA 3 L) {u v : Fin (q + 1) → Fin q} (hu : u ∈ L) (hv : v ∈ L)
    (huv : u ≠ v) : (agr u v).card ≤ 2 := by
  by_contra h
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := agr u v) (n := 3) (by omega)
  exact huv (hL.eq_of_agree hSc hu hv fun j hj => mem_agr.1 (hS hj))

/-- **Index-1 count.** For a set `S` of at most three columns, exactly `q ^ (3 - |S|)` circles
agree with the word `u` on `S`. -/
theorem card_pattern (hL : IsOA 3 L) (hq : 2 ≤ q) (u : Fin (q + 1) → Fin q)
    (S : Finset (Fin (q + 1))) (hS : S.card ≤ 3) :
    (L.filter fun w => ∀ j ∈ S, w j = u j).card = q ^ (3 - S.card) := by
  suffices key : ∀ m : ℕ, ∀ (S : Finset (Fin (q + 1))), S.card + m = 3 →
      ∀ u : Fin (q + 1) → Fin q, (L.filter fun w => ∀ j ∈ S, w j = u j).card = q ^ m by
    exact key (3 - S.card) S (by omega) u
  intro m
  induction m with
  | zero =>
    intro S hS u
    obtain ⟨w, hw, hwu⟩ := hL S (by omega) u
    rw [pow_zero, card_eq_one]
    refine ⟨w, ?_⟩
    ext v
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hwu v h, fun h => h ▸ hw⟩
  | succ m ih =>
    intro S hS u
    have hlt : S.card < (univ : Finset (Fin (q + 1))).card := by
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [card_eq_sum_card_fiberwise (f := fun w => w j) (t := univ) (fun _ _ => mem_univ _)]
    have : ∀ b ∈ (univ : Finset (Fin q)),
        ((L.filter fun w => ∀ i ∈ S, w i = u i).filter fun w => w j = b).card = q ^ m := by
      intro b _
      rw [filter_filter, ← ih (insert j S) (by rw [card_insert_of_notMem hj]; omega)
        (Function.update u j b)]
      congr 1
      refine filter_congr fun w _ => ?_
      simp only [mem_insert, forall_eq_or_imp, Function.update_self]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun i hi => ?_⟩
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact h1 i hi
      · rintro ⟨h2, h1⟩
        refine ⟨fun i hi => ?_, h2⟩
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [h1 i hi, Function.update_of_ne hij]
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_succ,
      mul_comm]

/-- `q²` circles pass through a point. -/
theorem card_filter_one (hL : IsOA 3 L) (hq : 2 ≤ q) (i : Fin (q + 1)) (a : Fin q) :
    (L.filter fun w => w i = a).card = q ^ 2 := by
  have := card_pattern hL hq (fun _ => a) {i} (by simp)
  simp only [mem_singleton, forall_eq, card_singleton] at this
  exact this

/-- `q` circles pass through two non-parallel points. -/
theorem card_filter_two (hL : IsOA 3 L) (hq : 2 ≤ q) {i j : Fin (q + 1)} (hij : i ≠ j)
    (a b : Fin q) : (L.filter fun w => w i = a ∧ w j = b).card = q := by
  have := card_pattern hL hq (fun m => if m = i then a else b) {i, j}
    (by rw [card_pair hij]; omega)
  rw [card_pair hij] at this
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true,
    hij.symm, ite_false] at this
  simpa using this

/-- Exactly one circle passes through three pairwise non-parallel points. -/
theorem card_filter_three (hL : IsOA 3 L) (hq : 2 ≤ q) {i j k : Fin (q + 1)} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a b c : Fin q) :
    (L.filter fun w => w i = a ∧ w j = b ∧ w k = c).card = 1 := by
  have h3 : ({i, j, k} : Finset (Fin (q + 1))).card = 3 := by
    rw [card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]
  have := card_pattern hL hq (fun m => if m = i then a else if m = j then b else c) {i, j, k}
    (by omega)
  rw [h3] at this
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true,
    hij.symm, hik.symm, hjk.symm, ite_false] at this
  simpa using this

end OA

end LaguerreArcs
