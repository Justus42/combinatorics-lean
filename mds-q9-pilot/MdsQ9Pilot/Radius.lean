/-
Messpilot zum Lean-Bauplan der nichtlinearen MDS-Vermutung für Alphabetgröße 9
(`Justus42/covering-arrays-theory`, `docs/fernziel/LEAN_MDS_Q9_BAUPLAN_OPUS.md`, §4).

Kettenschritt: Endschritt von `t = 7` (Nr. 330). Der Code `PRS(10,6)_9 = [10,6,5]_9` hat
Überdeckungsradius höchstens 3: Zu jedem Wort `x` gibt es ein Codewort `c` mit
`hammingDist x c ≤ 3`, d. h. kein Wort hat mit allen Codewörtern höchstens 6 Übereinstimmungen.

Route (Zertifikat + geprüfter Checker, nur Kernel-`decide`, kein `native_decide`):
* `GF(9) = Z₃[i]`, `i² = −1`, als `ZMod 3 × ZMod 3`; Element `a + b i` hat die Nummer `3a + b`.
* Code = Kern der Prüfmatrix `H` mit `m` Zeilen und den Spalten `(1, t, …, t^(m−1))`,
  `t ∈ GF(9)`, und `(0, …, 0, 1)` (Normkurve); `m = 4` gibt `PRS(10,6)_9`.
* Das Zertifikat ist eine Liste von `9^m` Fehlervektoren mit je höchstens `w` Einträgen, nach
  Syndrom geordnet. Der Checker `checkAll` rechnet ihre Syndrome in `ℕ` nach.
* `covering_of_check`: Besteht der Checker, so hat jedes Wort Abstand höchstens `w` vom Code.
  Der Beweis ist generisch in `m`, `w` und der Liste.
-/
module

public import Mathlib

@[expose] public section

namespace MdsQ9Pilot

open Finset

/-! ### `GF(9)` und die Zahlkodierung -/

/-- `GF(9) = Z₃[i]` mit `i² = −1`; `(a, b)` steht für `a + b i`. -/
abbrev F9 := ZMod 3 × ZMod 3

/-- Multiplikation in `GF(9)`. -/
def mulF (x y : F9) : F9 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem mulF_add (h x y : F9) : mulF h (x + y) = mulF h x + mulF h y := by
  simp only [mulF, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem mulF_zero (h : F9) : mulF h 0 = 0 := by
  simp [mulF]

theorem mulF_sub (h x y : F9) : mulF h (x - y) = mulF h x - mulF h y := by
  simp only [mulF, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Die Zahl `n` als Element von `GF(9)` (`3a + b ↦ a + b i`). -/
def dec (n : ℕ) : F9 := (((n / 3 : ℕ) : ZMod 3), ((n % 3 : ℕ) : ZMod 3))

/-- Nummer eines Elements, Umkehrung von `dec` auf `0, …, 8`. -/
def enc (x : F9) : ℕ := 3 * x.1.val + x.2.val

theorem enc_lt (x : F9) : enc x < 9 := by
  revert x; decide

theorem dec_enc (x : F9) : dec (enc x) = x := by
  revert x; decide

/-- Addition auf den Nummern. -/
def addN (a b : ℕ) : ℕ := 3 * ((a / 3 + b / 3) % 3) + (a % 3 + b % 3) % 3

/-- Multiplikation auf den Nummern (`−bd ≡ 2bd mod 3`). -/
def mulN (a b : ℕ) : ℕ :=
  3 * ((a / 3 * (b / 3) + 2 * (a % 3 * (b % 3))) % 3) + (a / 3 * (b % 3) + a % 3 * (b / 3)) % 3

theorem addN_lt (a b : ℕ) : addN a b < 9 := by
  unfold addN; omega

theorem mulN_lt (a b : ℕ) : mulN a b < 9 := by
  unfold mulN; omega

theorem dec_addN_small : ∀ a < 9, ∀ b < 9, dec (addN a b) = dec a + dec b := by
  decide

theorem dec_mulN_small : ∀ a < 9, ∀ b < 9, dec (mulN a b) = mulF (dec a) (dec b) := by
  decide

/-! ### Prüfmatrix, Syndrom, Code -/

/-- `x^e` auf den Nummern (`3` ist die Eins). -/
def powN (x : ℕ) : ℕ → ℕ
  | 0 => 3
  | e + 1 => mulN (powN x e) x

/-- Eintrag `(r, j)` der Prüfmatrix mit `m` Zeilen: `t_j^r` für `j < 9`, Spalte `9` ist `e_{m−1}`. -/
def HN (m r j : ℕ) : ℕ := if j < 9 then powN j r else if r + 1 = m then 3 else 0

theorem HN_lt (m r j : ℕ) : HN m r j < 9 := by
  unfold HN
  split_ifs
  · cases r with
    | zero => simp [powN]
    | succ e => exact mulN_lt _ _
  · omega
  · omega

/-- Die Prüfmatrix über `GF(9)`. -/
def H (m : ℕ) (r : Fin m) (j : Fin 10) : F9 := dec (HN m r j)

/-- Syndrom eines Wortes. -/
def syn (m : ℕ) (x : Fin 10 → F9) : Fin m → F9 := fun r => ∑ j, mulF (H m r j) (x j)

/-- Der Code: alle Wörter mit Syndrom `0`. Für `m = 4` ist das `PRS(10,6)_9`. -/
def code (m : ℕ) : Set (Fin 10 → F9) := {c | syn m c = 0}

theorem syn_sub (m : ℕ) (x y : Fin 10 → F9) : syn m (x - y) = syn m x - syn m y := by
  funext r
  simp only [syn, Pi.sub_apply, mulF_sub, Finset.sum_sub_distrib]

theorem syn_add (m : ℕ) (x y : Fin 10 → F9) : syn m (x + y) = syn m x + syn m y := by
  funext r
  simp only [syn, Pi.add_apply, mulF_add, Finset.sum_add_distrib]

theorem syn_single (m : ℕ) (p : Fin 10) (v : F9) (r : Fin m) :
    syn m (Pi.single p v) r = mulF (H m r p) v := by
  simp only [syn]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [hb, mulF_zero]
  · simp

/-! ### Fehlervektoren aus dem Zertifikat -/

/-- Position des `j`-ten Eintrags (`e = ∑ 90^j (p_j + 10 v_j)`). -/
def posN (j e : ℕ) : ℕ := e / 90 ^ j % 10

/-- Wert des `j`-ten Eintrags. -/
def valN (j e : ℕ) : ℕ := e / 90 ^ j / 10 % 9

/-- Position als Koordinate. -/
def posF (j e : ℕ) : Fin 10 := ⟨posN j e, by unfold posN; omega⟩

theorem valN_lt (j e : ℕ) : valN j e < 9 := by
  unfold valN; omega

/-- Der Fehlervektor mit den Einträgen `0, …, w−1` der Zahl `e`. -/
def errVec : ℕ → ℕ → Fin 10 → F9
  | 0, _ => 0
  | w + 1, e => errVec w e + (Pi.single (posF w e) (dec (valN w e)) : Fin 10 → F9)

/-- Zeile `r` des Syndroms von `errVec w e`, auf den Nummern. -/
def compN (m r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, e => addN (compN m r w e) (mulN (HN m r (posN w e)) (valN w e))

theorem compN_lt (m r w e : ℕ) : compN m r w e < 9 := by
  cases w with
  | zero => simp [compN]
  | succ w => exact addN_lt _ _

/-- Träger von `errVec w e`: höchstens die Positionen `posF 0 e, …, posF (w−1) e`. -/
theorem errVec_support (w e : ℕ) (i : Fin 10) (hi : errVec w e i ≠ 0) :
    i ∈ (Finset.range w).image fun j => posF j e := by
  induction w with
  | zero => simp [errVec] at hi
  | succ w ih =>
    simp only [errVec, Pi.add_apply] at hi
    by_cases h : i = posF w e
    · subst h
      exact Finset.mem_image.2 ⟨w, by simp, rfl⟩
    · have : errVec w e i ≠ 0 := by simpa [Pi.single_apply, h] using hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (ih this)
      exact Finset.mem_image.2 ⟨j, by simp at hj ⊢; omega, hji⟩

theorem dist_errVec (x : Fin 10 → F9) (w e : ℕ) : hammingDist x (x - errVec w e) ≤ w := by
  unfold hammingDist
  calc (Finset.univ.filter fun i => x i ≠ (x - errVec w e) i).card
      ≤ ((Finset.range w).image fun j => posF j e).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hi
        apply errVec_support
        intro h0
        exact hi (by rw [h0, sub_zero])
    _ ≤ (Finset.range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

theorem syn_errVec (m w e : ℕ) (r : Fin m) : syn m (errVec w e) r = dec (compN m r w e) := by
  induction w with
  | zero =>
    simp only [errVec, compN, syn, Pi.zero_apply, mulF_zero, Finset.sum_const_zero]
    rfl
  | succ w ih =>
    rw [errVec, syn_add, Pi.add_apply, ih, syn_single, compN,
      dec_addN_small _ (compN_lt _ _ _ _) _ (mulN_lt _ _),
      dec_mulN_small _ (HN_lt _ _ _) _ (valN_lt _ _)]
    rfl

/-! ### Syndrom-Index -/

/-- Zahl zu einer Ziffernliste zur Basis 9 (niedrigste Ziffer zuerst). -/
def encL : List ℕ → ℕ
  | [] => 0
  | c :: l => c + 9 * encL l

theorem encL_digit (l : List ℕ) (hl : ∀ c ∈ l, c < 9) (r : ℕ) :
    encL l / 9 ^ r % 9 = l.getD r 0 := by
  induction l generalizing r with
  | nil => simp [encL]
  | cons c l ih =>
    have hc : c < 9 := hl c (by simp)
    have hl' : ∀ c ∈ l, c < 9 := fun c h => hl c (by simp [h])
    cases r with
    | zero => simp [encL]; omega
    | succ r =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, encL]
      have : (c + 9 * encL l) / 9 = encL l := by omega
      rw [this, ih hl' r]
      simp

theorem encL_lt (l : List ℕ) (hl : ∀ c ∈ l, c < 9) : encL l < 9 ^ l.length := by
  induction l with
  | nil => simp [encL]
  | cons c l ih =>
    have hc : c < 9 := hl c (by simp)
    have := ih (fun c h => hl c (by simp [h]))
    simp only [encL, List.length_cons, pow_succ]
    omega

/-- Syndrom-Index des Fehlervektors der Zahl `e`. -/
def synN (m w e : ℕ) : ℕ := encL ((List.range m).map fun r => compN m r w e)

/-- Der Checker: Eintrag `i` der Liste hat Syndrom-Index `i`, und die Liste hat `9^m` Einträge. -/
def checkAll (m w : ℕ) : ℕ → List ℕ → Bool
  | i, [] => i == 9 ^ m
  | i, e :: es => synN m w e == i && checkAll m w (i + 1) es

theorem checkAll_spec (m w : ℕ) :
    ∀ (l : List ℕ) (k : ℕ), checkAll m w k l = true →
      ∀ i, k ≤ i → i < 9 ^ m → synN m w (l.getD (i - k) 0) = i := by
  intro l
  induction l with
  | nil =>
    intro k h i hki hi
    simp [checkAll] at h
    omega
  | cons e es ih =>
    intro k h i hki hi
    simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hki with hk | hk
    · subst hk
      simpa using h.1
    · have := ih (k + 1) h.2 i hk hi
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]
      simpa using this

/-! ### Hauptsatz des Pilots -/

/-- Besteht das Zertifikat den Checker, so hat jedes Wort Abstand höchstens `w` vom Code. -/
theorem covering_of_check (m w : ℕ) (cert : List ℕ) (h : checkAll m w 0 cert = true) :
    ∀ x : Fin 10 → F9, ∃ c ∈ code m, hammingDist x c ≤ w := by
  intro x
  let s := syn m x
  let digits : List ℕ := (List.range m).map fun r => if hr : r < m then enc (s ⟨r, hr⟩) else 0
  have hd : ∀ c ∈ digits, c < 9 := by
    intro c hc
    simp only [digits, List.mem_map, List.mem_range] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simp [hr, enc_lt]
  let i := encL digits
  have hi : i < 9 ^ m := by simpa [digits] using encL_lt digits hd
  let e := cert.getD i 0
  have hsyn : synN m w e = i := by
    have := checkAll_spec m w cert 0 h i (Nat.zero_le _) hi
    rwa [Nat.sub_zero] at this
  have herr : syn m (errVec w e) = s := by
    funext r
    have h1 : synN m w e / 9 ^ (r : ℕ) % 9 = compN m r w e := by
      rw [synN, encL_digit]
      · simp [List.getD_eq_getElem?_getD, r.isLt]
      · intro c hc
        simp only [List.mem_map, List.mem_range] at hc
        obtain ⟨r', _, rfl⟩ := hc
        exact compN_lt _ _ _ _
    have h2 : i / 9 ^ (r : ℕ) % 9 = enc (s r) := by
      rw [encL_digit digits hd]
      simp [digits, List.getD_eq_getElem?_getD, r.isLt]
    rw [syn_errVec, ← h1, hsyn, h2, dec_enc]
  refine ⟨x - errVec w e, ?_, ?_⟩
  · show syn m (x - errVec w e) = 0
    rw [syn_sub, herr, sub_self]
  · exact dist_errVec x w e

end MdsQ9Pilot
