/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Layer
public import MdsQ9.Radius.Checker

/-!
# Words as numbers

A word `u : Fin n → Fin 9` is the number `enc u = ∑ j, 9^j u_j`; `dec n e` reads the `n` base-9
digits of `e`. `ofList n L` is the set of the words of a list of numbers. The certificates of the
chain (data set `data/mds_q9` of `covering-arrays-theory`) use this encoding.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- Digit `j` of `e` in base 9. -/
def dgt9 (e j : ℕ) : ℕ := e / 9 ^ j % 9

/-- The word of the number `e`: its first `n` base-9 digits. -/
def dec (n e : ℕ) : Fin n → Fin 9 := fun j => ⟨dgt9 e j, Nat.mod_lt _ (by norm_num)⟩

/-- The number of a word. -/
def enc {n : ℕ} (u : Fin n → Fin 9) : ℕ := ∑ j : Fin n, 9 ^ (j : ℕ) * (u j : ℕ)

/-- The words of a list of numbers. -/
def ofList (n : ℕ) (L : List ℕ) : Finset (Fin n → Fin 9) := (L.map (dec n)).toFinset

theorem mem_ofList {n : ℕ} {L : List ℕ} {u : Fin n → Fin 9} :
    u ∈ ofList n L ↔ ∃ a ∈ L, dec n a = u := by
  simp [ofList]

theorem card_ofList_le (n : ℕ) (L : List ℕ) : (ofList n L).card ≤ L.length := by
  unfold ofList
  exact (List.toFinset_card_le _).trans (by simp)

/-- The word as a sequence of numbers (`0` beyond the length). -/
def seq {n : ℕ} (u : Fin n → Fin 9) (j : ℕ) : ℕ := if h : j < n then (u ⟨j, h⟩ : ℕ) else 0

theorem seq_lt {n : ℕ} (u : Fin n → Fin 9) (j : ℕ) : seq u j < 9 := by
  unfold seq; split_ifs <;> omega

theorem enc_eq_sum {n : ℕ} (u : Fin n → Fin 9) : enc u = ∑ j ∈ range n, 9 ^ j * seq u j := by
  rw [enc, ← Fin.sum_univ_eq_sum_range (fun j => 9 ^ j * seq u j)]
  refine sum_congr rfl fun j _ => ?_
  simp [seq]

theorem dgt9_enc {n : ℕ} (u : Fin n → Fin 9) (j : Fin n) : dgt9 (enc u) j = u j := by
  rw [dgt9, enc_eq_sum,
    digit_extract 9 j n (seq u) (fun i _ => seq_lt u i) j.2]
  simp [seq]

theorem dec_enc {n : ℕ} (u : Fin n → Fin 9) : dec n (enc u) = u := by
  funext j; exact Fin.ext (dgt9_enc u j)

theorem enc_injective {n : ℕ} : Function.Injective (enc (n := n)) := by
  intro u v h
  rw [← dec_enc u, ← dec_enc v, h]

theorem enc_mem_ofList {n : ℕ} {L : List ℕ} {u : Fin n → Fin 9} (h : enc u ∈ L) :
    u ∈ ofList n L :=
  mem_ofList.mpr ⟨_, h, dec_enc u⟩

/-- Appending a last digit. -/
theorem dec_snoc {n e a : ℕ} (he : e < 9 ^ n) (ha : a < 9) :
    dec (n + 1) (e + 9 ^ n * a) = snocW (dec n e) ⟨a, ha⟩ := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [snocW_last]
    apply Fin.ext
    simp only [dec, dgt9, Fin.val_last]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt he, zero_add,
      Nat.mod_eq_of_lt ha]
  · have : dec (n + 1) (e + 9 ^ n * a) (Fin.castSucc i) = dec n e i := by
      apply Fin.ext
      simp only [dec, dgt9, Fin.val_castSucc]
      obtain ⟨k, hk⟩ : ∃ k, n = i + 1 + k := ⟨n - i - 1, by omega⟩
      have hp : 9 ^ n = 9 ^ (i : ℕ) * (9 * 9 ^ k) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have h9 : 9 ^ n * a = 9 ^ (i : ℕ) * (9 * (9 ^ k * a)) := by rw [hp]; ring
      rw [h9,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    rw [this]
    simp [snocW]

/-- Agreements as a sum over digits. -/
theorem card_agree {n : ℕ} (u v : Fin n → Fin 9) :
    hammingDist u v + ∑ j ∈ range n, (if seq v j = seq u j then 1 else 0) = n := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if seq v j = seq u j then 1 else 0)]
  have : ∀ j : Fin n, (if seq v j = seq u j then 1 else 0) = if u j = v j then 1 else 0 := by
    intro j
    simp only [seq, j.2, dite_true, Fin.eta]
    congr 1
    exact propext ⟨fun h => (Fin.ext h).symm, fun h => by rw [h]⟩
  rw [sum_congr rfl fun j _ => this j, ← card_filter, hammingDist]
  rw [add_comm, card_filter_add_card_filter_not]
  simp

end MdsQ9.Chain
