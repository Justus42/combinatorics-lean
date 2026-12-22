/-
Copyright (c) 2026 Justus Jeserigk. Released under the Apache License 2.0 (see `LICENSE` at the
repository root).
-/
module

public import MdsQ9.Chain.Layers

/-!
# Code equivalence from the layer step, for any length (stage 4)

`equiv_of_layersN` is `equiv_of_layers` of `MdsQ9/Chain/T5.lean` for words of length `n + 1`
and a target given by any word list `D`: a code `Y` whose normalized form `Y.image (extMap σ π)`
has the shortening `R` and the prefixes `L` (both listed) is equivalent to `ofList (n + 1) D`
once the layer search (`layers_iso`) and the iso from `D` are checked and `D` has at least as many
words as `Y`. The certificates of K6 (`MdsQ9/Cert/K6/`) use it for every listed set of prefixes.
-/

@[expose] public section

namespace MdsQ9.Chain

open Finset

/-- **The layer step gives the code class.** -/
theorem equiv_of_layersN {n t : ℕ} (htn : t < n) {Y : Finset (Fin (n + 1) → Fin 9)}
    (hY : IsCode Y (9 ^ (t + 1)) (n - t + 1))
    (σ : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin 9)) {R L : List ℕ}
    (hsh : shorten (Y.image (extMap σ π)) = ofList n R)
    (hL : prefN (Y.image (extMap σ π)) = ofList n L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < 9 ^ n)
    {PW PR PG : ℕ} (hPW : packChk 32 PW L = true) (hPR : packChk 32 PR R = true)
    (hRlt : ∀ a ∈ R, a < 9 ^ n)
    {M : List (List ℕ)} (hM : M = mkMasks n L) {Ts : List (List ℕ)} (hTs : tsOk n t Ts = true)
    {root : ECRec}
    (hroot : ecNode (patMask M (2 ^ L.length - 1)) (patOk n t) 0 (2 ^ L.length - 1) root = true)
    {layers : List ℕ}
    (hsub : ∀ i < root.2.length, ∃ (f : ℕ) (cs : List ECRec),
      ecRun (patMask M (2 ^ L.length - 1))
        (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) (patOk n t) layers f cs
        [ecChild (fun u => confMask M (2 ^ L.length - 1) (slotW PW 32 u) Ts) 0 (2 ^ L.length - 1)
          (root.2.getD i 0)] = true)
    (hpb : partBase layers L.length = true) (hpc : partCol layers PG L.length = true)
    {sig : List ℕ} {pi : List (List ℕ)} (hsig : isPermL n sig = true)
    (hpi : ∀ j : Fin (n + 1), isPermL 8 (pi.getD j []) = true) {D Xl : List ℕ}
    (hiso : isoL (n + 1) sig pi (ywN n R.length PR PW PG) D Xl = true)
    (hXl : Xl.all (fun x => decide (x < R.length + L.length)) = true)
    (hcard : Y.card ≤ (ofList (n + 1) D).card) :
    CodeEquiv Y (ofList (n + 1) D) := by
  have hY2 : IsCode (Y.image (extMap σ π)) (9 ^ (t + 1)) (n - t + 1) := isCode_extMap σ π hY
  obtain ⟨τ, hτ⟩ := layers_iso htn hY2 hsh hL hnd hlt hPW hPR hRlt hM hTs hroot hsub
    hpb hpc hsig hpi hiso hXl
  refine codeEquiv_of_iso σ π (permOf n sig hsig)
    (piLastN (fun j => permOf 8 (pi.getD j []) (hpi j)) τ) (fun c hc => ?_) hcard
  obtain ⟨d, hd, rfl⟩ := mem_ofList.mp hc
  exact hτ d hd

/-- Word lists given as strictly increasing lists of numbers below `9^n`: their sets have as
many words as the lists. -/
theorem card_ofList_asc {n : ℕ} {L : List ℕ} (hasc : ascB (fun x => x) L = true)
    (hlt : L.all (fun a => decide (a < 9 ^ n)) = true) : (ofList n L).card = L.length :=
  card_ofList (nodup_of_ascB _ hasc) fun a ha => by simpa using List.all_eq_true.mp hlt a ha

/-- The bound check of a word list, as membership statement. -/
theorem all_lt {L : List ℕ} {n : ℕ} (h : L.all (fun a => decide (a < 9 ^ n)) = true) :
    ∀ a ∈ L, a < 9 ^ n := fun a ha => by simpa using List.all_eq_true.mp h a ha

end MdsQ9.Chain
