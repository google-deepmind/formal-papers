module

public import TauCeti.GroupTheory.Coxeter.LongestElement

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Finite Dihedral Coxeter Systems and Bruhat Interval Counting

This module develops the canonical reduced-word parametrization, longest element, Bruhat order
characterization, and exact Bruhat interval level counts for an arbitrary finite dihedral Coxeter
system `cs : CoxeterSystem (CoxeterMatrix.I k) W` (type `I₂(k + 2)`, where `k : ℕ`, so the
rotation `cs.simple 0 * cs.simple 1` has exact order `k + 2 ≥ 2`):

1. **Alternating words, rotation order, and unique parametrization**:
   `CoxeterSystem.dihedralAltWord b r` is the alternating word of length `r` in `Fin 2` ending in
   `b` for `r ≥ 1`. Every `dihedralAltWord b r` with `r ≤ k + 2` is reduced of length `r`, the
   two alternating words of length `r ≤ k + 2` agree in `W` if and only if `r = 0` or `r = k + 2`,
   every element `w : W` satisfies `cs.length w ≤ k + 2` and is spelled by a `dihedralAltWord`,
   `cs.dihedralLongest` is the unique longest element (`cs.IsLongest cs.dihedralLongest`), and
   `(cs.length w, cs.dihedralEndBit w)` uniquely determines `w`. This gives `Finite W`,
   `Nat.card W = 2 * (k + 2)`, and exact length-level counts `card_dihedral_length_eq`.
2. **Dihedral Bruhat order**:
   in type `I₂(k + 2)`, `cs.BruhatLE u v ↔ u = v ∨ cs.length u < cs.length v`
   (`CoxeterSystem.dihedral_bruhatLE_iff`); in particular, `cs.simple 0` and `cs.simple 1` are
   incomparable in the Bruhat order.
3. **Bruhat interval level counting**:
   for `y, x : W`, every length level `d` strictly between `cs.length y` and `cs.length x` inside
   the Bruhat interval `[y, x]` has cardinality `2`, while the endpoints `d = cs.length y` and
   `d = cs.length x` have cardinality `1` (`card_dihedral_bruhatInterval_length`). We deduce the
   signed co-length / relative-length level count (`card_dihedral_bruhatLevel_ext`) and its
   indicator-sum form (`sum_dihedral_bruhatLevel_ext`).
4. **Concrete non-vacuity and sharpness witnesses**:
   explicit verification on `(CoxeterMatrix.I 0).toCoxeterSystem` (`I₂(2)`, order `4`) and
   `(CoxeterMatrix.I 1).toCoxeterSystem` (`I₂(3) ≅ S₃`, order `6`).

## Main declarations

* `CoxeterSystem.dihedralAltWord`, `CoxeterSystem.dihedralAltWord_def`,
  `CoxeterSystem.dihedralAltWord_zero`, `CoxeterSystem.dihedralAltWord_one`,
  `CoxeterSystem.length_dihedralAltWord`, `CoxeterSystem.dihedralAltWord_zero_len`.
* `CoxeterSystem.orderOf_simple_zero_mul_simple_one`,
  `CoxeterSystem.isReduced_dihedralAltWord`, `CoxeterSystem.length_wordProd_dihedralAltWord`,
  `CoxeterSystem.wordProd_dihedralAltWord_eq_iff`, `CoxeterSystem.wordProd_dihedralAltWord_ne`,
  `CoxeterSystem.length_le_dihedral`, `CoxeterSystem.eq_wordProd_dihedralAltWord`.
* `CoxeterSystem.dihedralLongest`, `CoxeterSystem.dihedralLongest_def`,
  `CoxeterSystem.dihedralLongest_eq_wordProd_one`, `CoxeterSystem.length_dihedralLongest`,
  `CoxeterSystem.eq_dihedralLongest_iff`, `CoxeterSystem.isLongest_dihedralLongest`.
* `CoxeterSystem.dihedralEndBit`, `CoxeterSystem.dihedralEndBit_def`,
  `CoxeterSystem.dihedralEndBit_eq_zero_iff`, `CoxeterSystem.dihedralEndBit_eq_one_iff`,
  `CoxeterSystem.wordProd_dihedralAltWord_dihedralEndBit`, `CoxeterSystem.dihedralEndBit_one`,
  `CoxeterSystem.dihedralEndBit_dihedralLongest`,
  `CoxeterSystem.dihedralEndBit_wordProd_dihedralAltWord_zero`,
  `CoxeterSystem.dihedralEndBit_wordProd_dihedralAltWord_one`,
  `CoxeterSystem.eq_iff_length_and_dihedralEndBit`.
* `CoxeterSystem.finite_dihedral`, `CoxeterSystem.card_dihedral_length_eq`,
  `CoxeterSystem.natCard_dihedral`.
* `CoxeterSystem.dihedral_bruhatLE_of_length_lt`, `CoxeterSystem.dihedral_bruhatLE_iff`,
  `CoxeterSystem.not_bruhatLE_simple_zero_simple_one`,
  `CoxeterSystem.not_bruhatLE_simple_one_simple_zero`.
* `CoxeterSystem.card_dihedral_bruhatInterval_length`,
  `CoxeterSystem.card_dihedral_bruhatLevel_ext`, `CoxeterSystem.sum_dihedral_bruhatLevel_ext`.
-/

public section

namespace CoxeterSystem

/-! ### Alternating words in `Fin 2` -/

/-- The alternating word of length `r` in `Fin 2` ending in `b` (for `r ≥ 1`), defined via
Mathlib's `CoxeterSystem.alternatingWord`. -/
def dihedralAltWord (b : Fin 2) (r : ℕ) : List (Fin 2) :=
  if b = 0 then alternatingWord (1 : Fin 2) 0 r else alternatingWord (0 : Fin 2) 1 r

/-- Unfolding identity for `CoxeterSystem.dihedralAltWord`. -/
theorem dihedralAltWord_def (b : Fin 2) (r : ℕ) :
    dihedralAltWord b r =
      if b = 0 then alternatingWord (1 : Fin 2) 0 r else alternatingWord (0 : Fin 2) 1 r := by
  rfl

@[simp]
theorem dihedralAltWord_zero (r : ℕ) :
    dihedralAltWord 0 r = alternatingWord (1 : Fin 2) 0 r := by
  rfl

@[simp]
theorem dihedralAltWord_one (r : ℕ) :
    dihedralAltWord 1 r = alternatingWord (0 : Fin 2) 1 r := by
  rfl

@[simp]
theorem length_dihedralAltWord (b : Fin 2) (r : ℕ) :
    (dihedralAltWord b r).length = r := by
  fin_cases b <;> simp [dihedralAltWord, length_alternatingWord]

@[simp]
theorem dihedralAltWord_zero_len (b : Fin 2) :
    dihedralAltWord b 0 = [] := by
  fin_cases b <;> rfl

/-- Splitting an alternating word of length `r + t` into a prefix of length `r` and suffix of
length `t`. -/
private lemma alternatingWord_add {B : Type*} (i j : B) (r t : ℕ) :
    alternatingWord i j (r + t) =
      (if Even t then alternatingWord i j r else alternatingWord j i r) ++
        alternatingWord i j t := by
  induction t generalizing i j with
  | zero => simp [alternatingWord]
  | succ t ih =>
    rw [← Nat.add_assoc, alternatingWord_succ, ih j i, List.concat_eq_append, List.append_assoc,
      ← List.concat_eq_append, ← alternatingWord_succ]
    by_cases ht : Even t
    · have ht' : ¬Even (t + 1) := by simp only [Nat.even_iff] at *; omega
      simp [ht, ht']
    · have ht' : Even (t + 1) := by simp only [Nat.even_iff] at *; omega
      simp [ht, ht']

/-- Every shorter alternating word in `Fin 2` is a sublist of every strictly longer alternating
word in `Fin 2`, regardless of their ending letters. -/
private lemma sublist_dihedralAltWord_of_lt :
    ∀ {s r : ℕ} (a b : Fin 2), r < s → (dihedralAltWord a r).Sublist (dihedralAltWord b s) := by
  intro s
  induction s with
  | zero =>
    intro r a b h
    exact absurd h (Nat.not_lt_zero r)
  | succ s ih =>
    intro r a b h
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · let b' : Fin 2 := if b = 0 then 1 else 0
      have hb_step : dihedralAltWord b (s + 1) = dihedralAltWord b' s ++ [b] := by
        fin_cases b <;> simp [b', alternatingWord_succ, List.concat_eq_append]
      rw [hb_step]
      by_cases hab : a = b
      · subst hab
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        have ha_step : dihedralAltWord a (r' + 1) = dihedralAltWord b' r' ++ [a] := by
          fin_cases a <;> simp [b', alternatingWord_succ, List.concat_eq_append]
        rw [ha_step]
        exact (ih b' b' (Nat.lt_of_succ_lt_succ h)).append (List.Sublist.refl [a])
      · have hab' : a = b' := by
          fin_cases a <;> fin_cases b <;> simp_all [b']
        subst hab'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
        · exact (ih b' b' hlt).trans (List.sublist_append_left _ _)
        · exact List.sublist_append_left _ _

/-! ### Finite dihedral Coxeter systems -/

section Dihedral

variable {k : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)

/-- In a finite dihedral Coxeter system of type `I₂(k + 2)`, the rotation `s₀ s₁` has exact
order `k + 2`. -/
theorem orderOf_simple_zero_mul_simple_one :
    orderOf (cs.simple 0 * cs.simple 1) = k + 2 := by
  simpa [CoxeterMatrix.I] using cs.orderOf_simple_mul_simple 0 1

/-- Every alternating word in `Fin 2` of length at most `k + 2` is reduced in type `I₂(k + 2)`. -/
theorem isReduced_dihedralAltWord (b : Fin 2) {r : ℕ} (hr : r ≤ k + 2) :
    cs.IsReduced (dihedralAltWord b r) := by
  fin_cases b
  · exact cs.isReduced_alternatingWord (.inl (by simpa [CoxeterMatrix.I] using hr))
  · exact cs.isReduced_alternatingWord (.inl (by simpa [CoxeterMatrix.I] using hr))

/-- The Coxeter length of the product of `dihedralAltWord b r` is `r` for all `r ≤ k + 2`. -/
theorem length_wordProd_dihedralAltWord (b : Fin 2) {r : ℕ} (hr : r ≤ k + 2) :
    cs.length (cs.wordProd (dihedralAltWord b r)) = r := by
  rw [(cs.isReduced_dihedralAltWord b hr).eq, length_dihedralAltWord]

/-- The two alternating words of length `r ≤ k + 2` spell the same element of `W` if and only if
`r = 0` or `r = k + 2`. -/
theorem wordProd_dihedralAltWord_eq_iff {r : ℕ} (hr : r ≤ k + 2) :
    cs.wordProd (dihedralAltWord 0 r) = cs.wordProd (dihedralAltWord 1 r) ↔
      r = 0 ∨ r = k + 2 := by
  simp only [dihedralAltWord_zero, dihedralAltWord_one]
  rw [cs.wordProd_alternatingWord_eq_comm_iff (1 : Fin 2) 0 r, ← orderOf_dvd_iff_pow_eq_one,
    cs.orderOf_simple_mul_simple (1 : Fin 2) 0]
  have hM : (CoxeterMatrix.I k).M 1 0 = k + 2 := by simp [CoxeterMatrix.I]
  change (CoxeterMatrix.I k).M 1 0 ∣ r ↔ r = 0 ∨ r = k + 2
  rw [hM]
  constructor
  · rintro ⟨c, hc⟩
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · exact Or.inl (by omega)
    · have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact Or.inr hc
  · rintro (rfl | rfl)
    · exact dvd_zero _
    · exact dvd_refl _

/-- For `0 < r < k + 2`, the two alternating words of length `r` spell distinct elements of `W`. -/
theorem wordProd_dihedralAltWord_ne {r : ℕ} (hr0 : 0 < r) (hrm : r < k + 2) :
    cs.wordProd (dihedralAltWord 0 r) ≠ cs.wordProd (dihedralAltWord 1 r) := by
  rw [ne_eq, cs.wordProd_dihedralAltWord_eq_iff hrm.le]
  omega

/-- Every element of a finite dihedral Coxeter group of type `I₂(k + 2)` has Coxeter length at
most `k + 2`. -/
theorem length_le_dihedral (w : W) : cs.length w ≤ k + 2 := by
  obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
  have hmem : ∀ j ∈ ω, j = (1 : Fin 2) ∨ j = 0 := fun j _ ↦ by
    fin_cases j <;> simp
  have hlen : ω.length = cs.length w := by
    rw [hprod, hred.eq]
  rw [← hlen]
  by_contra hgt
  push Not at hgt
  rcases cs.eq_alternatingWord_or_of_isReduced hred hmem with hω | hω
  · rw [hω] at hred
    exact cs.not_isReduced_alternatingWord (1 : Fin 2) 0 (by simp [CoxeterMatrix.I])
      (by simpa [CoxeterMatrix.I] using hgt) hred
  · rw [hω] at hred
    exact cs.not_isReduced_alternatingWord (0 : Fin 2) 1 (by simp [CoxeterMatrix.I])
      (by simpa [CoxeterMatrix.I] using hgt) hred

/-- Every element of a finite dihedral Coxeter group is spelled by one of the two alternating words
of its own Coxeter length. -/
theorem eq_wordProd_dihedralAltWord (w : W) :
    w = cs.wordProd (dihedralAltWord 0 (cs.length w)) ∨
      w = cs.wordProd (dihedralAltWord 1 (cs.length w)) := by
  obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
  have hmem : ∀ j ∈ ω, j = (1 : Fin 2) ∨ j = 0 := fun j _ ↦ by
    fin_cases j <;> simp
  have hlen : ω.length = cs.length w := by
    rw [hprod, hred.eq]
  rcases cs.eq_alternatingWord_or_of_isReduced hred hmem with hω | hω
  · left
    rw [dihedralAltWord_zero, ← hlen, ← hω, ← hprod]
  · right
    rw [dihedralAltWord_one, ← hlen, ← hω, ← hprod]

/-- The longest element of a finite dihedral Coxeter system of type `I₂(k + 2)`, defined as the
product of the alternating word of length `k + 2` ending in `0`. -/
def dihedralLongest : W :=
  cs.wordProd (dihedralAltWord 0 (k + 2))

/-- Unfolding identity for `CoxeterSystem.dihedralLongest`. -/
theorem dihedralLongest_def :
    cs.dihedralLongest = cs.wordProd (dihedralAltWord 0 (k + 2)) := by
  rfl

/-- The longest element of type `I₂(k + 2)` is equally spelled by the alternating word of length
`k + 2` ending in `1`. -/
theorem dihedralLongest_eq_wordProd_one :
    cs.dihedralLongest = cs.wordProd (dihedralAltWord 1 (k + 2)) :=
  (cs.wordProd_dihedralAltWord_eq_iff le_rfl).mpr (Or.inr rfl)

/-- The longest element of type `I₂(k + 2)` has Coxeter length `k + 2`. -/
theorem length_dihedralLongest : cs.length cs.dihedralLongest = k + 2 :=
  cs.length_wordProd_dihedralAltWord 0 le_rfl

/-- An element of a finite dihedral Coxeter group of type `I₂(k + 2)` equals `cs.dihedralLongest`
if and only if its Coxeter length is `k + 2`. -/
theorem eq_dihedralLongest_iff {w : W} :
    w = cs.dihedralLongest ↔ cs.length w = k + 2 := by
  constructor
  · rintro rfl
    exact cs.length_dihedralLongest
  · intro hlen
    rcases cs.eq_wordProd_dihedralAltWord w with hw | hw
    · rw [hw, hlen, dihedralLongest_def]
    · rw [hw, hlen, ← cs.dihedralLongest_eq_wordProd_one]

/-- `cs.dihedralLongest` is the longest element of `cs` in the sense of `CoxeterSystem.IsLongest`,
complementing Coxeter lengths under multiplication. -/
theorem isLongest_dihedralLongest : cs.IsLongest cs.dihedralLongest := by
  rw [cs.isLongest_iff]
  intro u
  rw [cs.length_dihedralLongest]
  have hle : cs.length u ≤ k + 2 := cs.length_le_dihedral u
  -- Lower bound from the triangle inequality on `w₀ = u⁻¹ * (u * w₀)`.
  have hlower : k + 2 ≤ cs.length (u * cs.dihedralLongest) + cs.length u := by
    have htri := cs.length_mul_le u⁻¹ (u * cs.dihedralLongest)
    rw [inv_mul_cancel_left, cs.length_dihedralLongest, cs.length_inv] at htri
    omega
  -- Upper bound by writing `u⁻¹` as a prefix of one of the two alternating words for `w₀`.
  have hupper : cs.length (u * cs.dihedralLongest) ≤ k + 2 - cs.length u := by
    set r := cs.length u
    set t := k + 2 - r
    have hrt : r + t = k + 2 := by omega
    have hprefix :
        ∃ a b : Fin 2, a ≠ b ∧
          u = (cs.wordProd (alternatingWord a b r))⁻¹ := by
      rcases cs.eq_wordProd_dihedralAltWord u with hu | hu
      · rw [dihedralAltWord_zero] at hu
        by_cases hr : Even r
        · refine ⟨0, 1, by decide, ?_⟩
          rw [← cs.wordProd_reverse, TauCeti.reverse_alternatingWord]
          simp only [hr, ↓reduceIte]
          exact hu
        · refine ⟨1, 0, by decide, ?_⟩
          rw [← cs.wordProd_reverse, TauCeti.reverse_alternatingWord]
          simp only [hr, ↓reduceIte]
          exact hu
      · rw [dihedralAltWord_one] at hu
        by_cases hr : Even r
        · refine ⟨1, 0, by decide, ?_⟩
          rw [← cs.wordProd_reverse, TauCeti.reverse_alternatingWord]
          simp only [hr, ↓reduceIte]
          exact hu
        · refine ⟨0, 1, by decide, ?_⟩
          rw [← cs.wordProd_reverse, TauCeti.reverse_alternatingWord]
          simp only [hr, ↓reduceIte]
          exact hu
    obtain ⟨a, b, hab, hu_eq⟩ := hprefix
    have hw0 : ∀ x y : Fin 2, x ≠ y →
        cs.dihedralLongest = cs.wordProd (alternatingWord x y (r + t)) := by
      intro x y hxy
      rw [hrt]
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact cs.dihedralLongest_eq_wordProd_one
      · exact cs.dihedralLongest_def
      · exact absurd rfl hxy
    by_cases ht : Even t
    · have hsplit := alternatingWord_add a b r t
      simp only [ht, ↓reduceIte] at hsplit
      rw [hu_eq, hw0 a b hab, hsplit, cs.wordProd_append, inv_mul_cancel_left]
      exact (cs.length_wordProd_le _).trans_eq (length_alternatingWord a b t)
    · have hsplit := alternatingWord_add b a r t
      simp only [ht, ↓reduceIte] at hsplit
      rw [hu_eq, hw0 b a hab.symm, hsplit, cs.wordProd_append, inv_mul_cancel_left]
      exact (cs.length_wordProd_le _).trans_eq (length_alternatingWord b a t)
  omega

/-- Canonical ending bit in `Fin 2` associated to an element `w : W` of a finite dihedral Coxeter
group: `0` if `w` is spelled by `dihedralAltWord 0 (cs.length w)` (in particular for `1` and
`cs.dihedralLongest`), and `1` otherwise. -/
noncomputable def dihedralEndBit (w : W) : Fin 2 :=
  @ite (Fin 2) (w = cs.wordProd (dihedralAltWord 0 (cs.length w))) (Classical.propDecidable _) 0 1

/-- Unfolding identity for `CoxeterSystem.dihedralEndBit`. -/
theorem dihedralEndBit_def [DecidableEq W] (w : W) :
    cs.dihedralEndBit w =
      if w = cs.wordProd (dihedralAltWord 0 (cs.length w)) then 0 else 1 := by
  unfold dihedralEndBit
  split_ifs <;> rfl

theorem dihedralEndBit_eq_zero_iff (w : W) :
    cs.dihedralEndBit w = 0 ↔ w = cs.wordProd (dihedralAltWord 0 (cs.length w)) := by
  unfold dihedralEndBit
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ absurd h10 (by decide), fun hw ↦ absurd hw h⟩

theorem dihedralEndBit_eq_one_iff (w : W) :
    cs.dihedralEndBit w = 1 ↔ w ≠ cs.wordProd (dihedralAltWord 0 (cs.length w)) := by
  unfold dihedralEndBit
  split_ifs with h
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun hne ↦ absurd h hne⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Reconstructing any element `w : W` from its Coxeter length and canonical ending bit. -/
theorem wordProd_dihedralAltWord_dihedralEndBit (w : W) :
    cs.wordProd (dihedralAltWord (cs.dihedralEndBit w) (cs.length w)) = w := by
  unfold dihedralEndBit
  split_ifs with h
  · exact h.symm
  · exact ((cs.eq_wordProd_dihedralAltWord w).resolve_left h).symm

@[simp]
theorem dihedralEndBit_one : cs.dihedralEndBit 1 = 0 :=
  (cs.dihedralEndBit_eq_zero_iff 1).mpr (by simp)

@[simp]
theorem dihedralEndBit_dihedralLongest : cs.dihedralEndBit cs.dihedralLongest = 0 :=
  (cs.dihedralEndBit_eq_zero_iff cs.dihedralLongest).mpr (by
    rw [cs.length_dihedralLongest, dihedralLongest_def])

/-- The alternating word ending in `0` of length `r ≤ k + 2` has canonical ending bit `0`. -/
theorem dihedralEndBit_wordProd_dihedralAltWord_zero {r : ℕ} (hr : r ≤ k + 2) :
    cs.dihedralEndBit (cs.wordProd (dihedralAltWord 0 r)) = 0 :=
  (cs.dihedralEndBit_eq_zero_iff _).mpr (by rw [cs.length_wordProd_dihedralAltWord 0 hr])

/-- For `0 < r < k + 2`, the alternating word ending in `1` of length `r` has canonical ending
bit `1`. -/
theorem dihedralEndBit_wordProd_dihedralAltWord_one {r : ℕ} (hr0 : 0 < r) (hrm : r < k + 2) :
    cs.dihedralEndBit (cs.wordProd (dihedralAltWord 1 r)) = 1 :=
  (cs.dihedralEndBit_eq_one_iff _).mpr (by
    rw [cs.length_wordProd_dihedralAltWord 1 hrm.le]
    exact (cs.wordProd_dihedralAltWord_ne hr0 hrm).symm)

/-- Two elements of a finite dihedral Coxeter group are equal if and only if they have the same
Coxeter length and the same canonical ending bit. -/
theorem eq_iff_length_and_dihedralEndBit (u v : W) :
    u = v ↔ cs.length u = cs.length v ∧ cs.dihedralEndBit u = cs.dihedralEndBit v := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlen, hbit⟩
    rw [← cs.wordProd_dihedralAltWord_dihedralEndBit u,
      ← cs.wordProd_dihedralAltWord_dihedralEndBit v, hlen, hbit]

/-- Exact count of elements of Coxeter length `r` in a finite dihedral Coxeter group of type
`I₂(k + 2)`: `1` when `r = 0` or `r = k + 2`, `2` when `0 < r < k + 2`, and `0` when `r > k + 2`.
-/
theorem card_dihedral_length_eq [Fintype W] (r : ℕ) :
    (Finset.univ.filter fun w : W ↦ cs.length w = r).card =
      if r = 0 ∨ r = k + 2 then 1 else if r < k + 2 then 2 else 0 := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    have hset : (Finset.univ.filter fun w : W ↦ cs.length w = 0) = {1} := by
      ext w
      simp [cs.length_eq_zero_iff]
    rw [hset]
    simp
  · by_cases hrm : r = k + 2
    · subst hrm
      have hset : (Finset.univ.filter fun w : W ↦ cs.length w = k + 2) = {cs.dihedralLongest} := by
        ext w
        simp [cs.eq_dihedralLongest_iff]
      rw [hset]
      simp
    · by_cases hlt : r < k + 2
      · have hpos : 0 < r := Nat.pos_of_ne_zero hr0
        have hset : (Finset.univ.filter fun w : W ↦ cs.length w = r) =
            {cs.wordProd (dihedralAltWord 0 r), cs.wordProd (dihedralAltWord 1 r)} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hw
            rcases cs.eq_wordProd_dihedralAltWord w with h | h <;> rw [hw] at h
            · exact Or.inl h
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact cs.length_wordProd_dihedralAltWord 0 hlt.le
            · exact cs.length_wordProd_dihedralAltWord 1 hlt.le
        rw [hset, Finset.card_pair (cs.wordProd_dihedralAltWord_ne hpos hlt)]
        simp [hr0, hrm, hlt]
      · have hset : (Finset.univ.filter fun w : W ↦ cs.length w = r) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := cs.length_le_dihedral w
          omega
        rw [hset]
        simp [hr0, hrm, hlt]

/-! ### Dihedral Bruhat order -/

/-- In a finite dihedral Coxeter group, any strictly shorter element lies below any strictly
longer element in the Bruhat order. -/
theorem dihedral_bruhatLE_of_length_lt {u v : W} (h : cs.length u < cs.length v) :
    cs.BruhatLE u v := by
  rw [← cs.wordProd_dihedralAltWord_dihedralEndBit u,
    ← cs.wordProd_dihedralAltWord_dihedralEndBit v]
  exact cs.bruhatLE_wordProd_of_sublist
    (cs.isReduced_dihedralAltWord (cs.dihedralEndBit v) (cs.length_le_dihedral v))
    (sublist_dihedralAltWord_of_lt (cs.dihedralEndBit u) (cs.dihedralEndBit v) h)

/-- **Bruhat order characterization for finite dihedral Coxeter groups**: `u ≤ v` in the Bruhat
order if and only if `u = v` or `cs.length u < cs.length v`. -/
theorem dihedral_bruhatLE_iff (u v : W) :
    cs.BruhatLE u v ↔ u = v ∨ cs.length u < cs.length v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (h.length_lt_of_ne huv)
  · rintro (rfl | hlt)
    · exact cs.bruhatLE_refl _
    · exact cs.dihedral_bruhatLE_of_length_lt hlt

/-- The two simple reflections `s₀` and `s₁` are incomparable in the dihedral Bruhat order:
`¬ (s₀ ≤ s₁)`. -/
theorem not_bruhatLE_simple_zero_simple_one :
    ¬cs.BruhatLE (cs.simple 0) (cs.simple 1) := by
  rw [cs.dihedral_bruhatLE_iff, cs.length_simple, cs.length_simple]
  push Not
  exact ⟨cs.simple_injective.ne (by decide), le_rfl⟩

/-- The two simple reflections `s₀` and `s₁` are incomparable in the dihedral Bruhat order:
`¬ (s₁ ≤ s₀)`. -/
theorem not_bruhatLE_simple_one_simple_zero :
    ¬cs.BruhatLE (cs.simple 1) (cs.simple 0) := by
  rw [cs.dihedral_bruhatLE_iff, cs.length_simple, cs.length_simple]
  push Not
  exact ⟨cs.simple_injective.ne (by decide), le_rfl⟩

/-! ### Bruhat interval level counting -/

/-- Exact level-by-level cardinality of a Bruhat interval `[y, x]` in a finite dihedral Coxeter
group: if `y ≤ x` and `ℓ(y) ≤ d ≤ ℓ(x)`, there is `1` element of length `d` when `d = ℓ(y)` or
`d = ℓ(x)`, and `2` elements of length `d` when `ℓ(y) < d < ℓ(x)`; otherwise `0`. -/
theorem card_dihedral_bruhatInterval_length [Fintype W] [DecidableRel cs.BruhatLE]
    (y x : W) (d : ℕ) :
    (Finset.univ.filter fun z : W ↦
        cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d).card =
      if cs.BruhatLE y x ∧ cs.length y ≤ d ∧ d ≤ cs.length x then
        (if d = cs.length y ∨ d = cs.length x then 1 else 2)
      else 0 := by
  classical
  by_cases hcond : cs.BruhatLE y x ∧ cs.length y ≤ d ∧ d ≤ cs.length x
  · rcases hcond with ⟨hyx, hyd, hdx⟩
    by_cases hdy : d = cs.length y
    · have hset : (Finset.univ.filter fun z : W ↦
          cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d) = {y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hyz, -, hzd⟩
          rcases (cs.dihedral_bruhatLE_iff y z).mp hyz with rfl | hlt
          · rfl
          · omega
        · rintro rfl
          exact ⟨cs.bruhatLE_refl _, hyx, hdy.symm⟩
      rw [hset, Finset.card_singleton]
      simp [hyx, hyx.length_le, hdy]
    · by_cases hdx_eq : d = cs.length x
      · have hset : (Finset.univ.filter fun z : W ↦
            cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨-, hzx, hzd⟩
            rcases (cs.dihedral_bruhatLE_iff z x).mp hzx with rfl | hlt
            · rfl
            · omega
          · rintro rfl
            exact ⟨hyx, cs.bruhatLE_refl _, hdx_eq.symm⟩
        rw [hset, Finset.card_singleton]
        simp [hyx, hyx.length_le, hdx_eq]
      · have hlt_y : cs.length y < d := by omega
        have hlt_x : d < cs.length x := by omega
        have hlt_m : d < k + 2 := lt_of_lt_of_le hlt_x (cs.length_le_dihedral x)
        have hset : (Finset.univ.filter fun z : W ↦
            cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d) =
            (Finset.univ.filter fun z : W ↦ cs.length z = d) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2.2
          · intro hzd
            refine ⟨cs.dihedral_bruhatLE_of_length_lt (by omega),
              cs.dihedral_bruhatLE_of_length_lt (by omega), hzd⟩
        rw [hset, cs.card_dihedral_length_eq d]
        have hne0 : d ≠ 0 := by omega
        have hnem : d ≠ k + 2 := by omega
        simp [hyx, hyd, hdx, hdy, hdx_eq, hne0, hnem, hlt_m]
  · simp only [hcond, ↓reduceIte]
    have hset : (Finset.univ.filter fun z : W ↦
        cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hyz, hzx, hzd⟩
      exact hcond ⟨hyz.trans hzx, hzd ▸ hyz.length_le, hzd ▸ hzx.length_le⟩
    rw [hset, Finset.card_empty]

/-- Extended Bruhat interval level count parametrized by co-length `j = ℓ(x) - ℓ(z)` and signed
excess `i` with `ℓ(z) - ℓ(y) = i + j` (so `ℓ(x) - ℓ(y) = 2 * j + i`). -/
theorem card_dihedral_bruhatLevel_ext [Fintype W] [DecidableRel cs.BruhatLE]
    (x y : W) (j : ℕ) (i : ℤ) :
    (Finset.univ.filter fun z : W ↦
        cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length x - cs.length z = j ∧
          (cs.length z : ℤ) - (cs.length y : ℤ) = i + j).card =
      if cs.BruhatLE y x ∧ (cs.length x : ℤ) - (cs.length y : ℤ) = 2 * j + i then
        (if 0 < j ∧ 0 < i + j then 2 else if (j : ℤ) * (i + j) = 0 then 1 else 0)
      else 0 := by
  by_cases hcond : cs.BruhatLE y x ∧ (cs.length x : ℤ) - (cs.length y : ℤ) = 2 * j + i
  · rcases hcond with ⟨hyx, hdiff⟩
    have hylex : cs.length y ≤ cs.length x := hyx.length_le
    by_cases hij : i + j < 0
    · have hjpos : 0 < j := by omega
      have hprod_ne : (j : ℤ) * (i + j) ≠ 0 := mul_ne_zero (by omega) (by omega)
      have hnotpos : ¬(0 < j ∧ 0 < i + j) := by omega
      have hset : (Finset.univ.filter fun z : W ↦
          cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length x - cs.length z = j ∧
            (cs.length z : ℤ) - (cs.length y : ℤ) = i + j) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hyz, -, -, hzdiff⟩
        have := hyz.length_le
        omega
      rw [hset, Finset.card_empty]
      simp [hyx, hdiff, hnotpos, hprod_ne]
    · push Not at hij
      set d : ℕ := cs.length x - j
      have hd_eq : (d : ℤ) = (cs.length x : ℤ) - j := by omega
      have hyd : cs.length y ≤ d := by omega
      have hdx : d ≤ cs.length x := Nat.sub_le _ _
      have hset : (Finset.univ.filter fun z : W ↦
          cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length x - cs.length z = j ∧
            (cs.length z : ℤ) - (cs.length y : ℤ) = i + j) =
          (Finset.univ.filter fun z : W ↦
            cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length z = d) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyz, hzx, hsub, _⟩
          have := hzx.length_le
          exact ⟨hyz, hzx, by omega⟩
        · rintro ⟨hyz, hzx, hzd⟩
          exact ⟨hyz, hzx, by omega, by omega⟩
      rw [hset, cs.card_dihedral_bruhatInterval_length y x d]
      by_cases hpos : 0 < j ∧ 0 < i + j
      · have hne : ¬(d = cs.length y ∨ d = cs.length x) := by omega
        simp [hyx, hyd, hdx, hdiff, hne, hpos]
      · have heq : d = cs.length y ∨ d = cs.length x := by omega
        have hmul0 : (j : ℤ) * (i + j) = 0 := by
          rcases heq with hdy | hdx'
          · have : i + j = 0 := by omega
            simp [this]
          · have : j = 0 := by omega
            simp [this]
        simp [hyx, hyd, hdx, hdiff, heq, hpos, hmul0]
  · simp only [hcond, ↓reduceIte]
    have hset : (Finset.univ.filter fun z : W ↦
        cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length x - cs.length z = j ∧
          (cs.length z : ℤ) - (cs.length y : ℤ) = i + j) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hyz, hzx, hsub, hzdiff⟩
      have hzxle := hzx.length_le
      exact hcond ⟨hyz.trans hzx, by omega⟩
    rw [hset, Finset.card_empty]

/-- Indicator-sum formulation of `CoxeterSystem.card_dihedral_bruhatLevel_ext`, summing over
elements `z ≤ x` of co-length `j = ℓ(x) - ℓ(z)`. -/
theorem sum_dihedral_bruhatLevel_ext [Fintype W] [DecidableRel cs.BruhatLE]
    (x y : W) (j : ℕ) (i : ℤ) :
    ∑ z ∈ Finset.univ.filter (fun z : W ↦ cs.BruhatLE z x ∧ cs.length x - cs.length z = j),
        (if cs.BruhatLE y z ∧ (i + j : ℤ) = (cs.length z : ℤ) - (cs.length y : ℤ) then
          (1 : ℕ) else 0) =
      if cs.BruhatLE y x ∧ (cs.length x : ℤ) - (cs.length y : ℤ) = 2 * j + i then
        (if 0 < j ∧ 0 < i + j then 2 else if (j : ℤ) * (i + j) = 0 then 1 else 0)
      else 0 := by
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  have hset : (Finset.univ.filter fun z : W ↦
      (cs.BruhatLE z x ∧ cs.length x - cs.length z = j) ∧
        (cs.BruhatLE y z ∧ (i + j : ℤ) = (cs.length z : ℤ) - (cs.length y : ℤ))) =
      (Finset.univ.filter fun z : W ↦
        cs.BruhatLE y z ∧ cs.BruhatLE z x ∧ cs.length x - cs.length z = j ∧
          (cs.length z : ℤ) - (cs.length y : ℤ) = i + j) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hset]
  exact cs.card_dihedral_bruhatLevel_ext x y j i

end Dihedral

section Cardinality

variable {k : ℕ} {W : Type*} [Group W]

/-- Every finite dihedral Coxeter group of type `I₂(k + 2)` is finite. -/
theorem finite_dihedral (cs : CoxeterSystem (CoxeterMatrix.I k) W) : Finite W := by
  refine Finite.of_injective
    (fun w : W ↦ (⟨cs.length w, Nat.lt_succ_of_le (cs.length_le_dihedral w)⟩,
      cs.dihedralEndBit w) : W → Fin (k + 3) × Fin 2) ?_
  intro u v huv
  have h1 : cs.length u = cs.length v := congrArg (fun p : Fin (k + 3) × Fin 2 ↦ p.1.val) huv
  have h2 : cs.dihedralEndBit u = cs.dihedralEndBit v := congrArg Prod.snd huv
  exact (cs.eq_iff_length_and_dihedralEndBit u v).mpr ⟨h1, h2⟩

/-- A finite dihedral Coxeter group of type `I₂(k + 2)` has cardinality `2 * (k + 2)`. -/
theorem natCard_dihedral (cs : CoxeterSystem (CoxeterMatrix.I k) W) :
    Nat.card W = 2 * (k + 2) := by
  have _ : Finite W := cs.finite_dihedral
  have _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Fintype.card]
  have hpart : (Finset.univ : Finset W).card =
      ∑ r ∈ Finset.range (k + 3), (Finset.univ.filter fun w : W ↦ cs.length w = r).card := by
    refine Finset.card_eq_sum_card_fiberwise fun w _ ↦ ?_
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cs.length_le_dihedral w))
  rw [hpart]
  have hsum : ∀ r ∈ Finset.range (k + 3),
      (Finset.univ.filter fun w : W ↦ cs.length w = r).card =
        if r = 0 ∨ r = k + 2 then 1 else 2 := by
    intro r hr
    rw [cs.card_dihedral_length_eq r]
    have hrlt : r < k + 3 := Finset.mem_range.mp hr
    by_cases h0 : r = 0 ∨ r = k + 2
    · simp [h0]
    · have hlt : r < k + 2 := by omega
      simp [h0, hlt]
  rw [Finset.sum_congr rfl hsum]
  rw [Finset.sum_range_succ]
  simp only [or_true, ↓reduceIte]
  rw [Finset.sum_range_succ']
  simp only [true_or, ↓reduceIte]
  have hmid : ∑ x ∈ Finset.range (k + 1), (if x + 1 = 0 ∨ x + 1 = k + 2 then 1 else 2) =
      ∑ _x ∈ Finset.range (k + 1), 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < k + 1 := Finset.mem_range.mp hx
    have hne : x ≠ k + 1 := by omega
    simp [hne]
  rw [hmid, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end Cardinality

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity and sharpness witness on `I₂(2)` (`(CoxeterMatrix.I 0).toCoxeterSystem`, order `4`):
the rotation has order `2`, `s₀ < w₀` in Bruhat order, and `s₀, s₁` are incomparable. -/
theorem dihedral_I0_witness :
    Nat.card (CoxeterMatrix.I 0).Group = 4 ∧
      orderOf ((CoxeterMatrix.I 0).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.I 0).toCoxeterSystem.simple 1) = 2 ∧
      (CoxeterMatrix.I 0).toCoxeterSystem.BruhatLE
        ((CoxeterMatrix.I 0).toCoxeterSystem.simple 0)
        (CoxeterMatrix.I 0).toCoxeterSystem.dihedralLongest ∧
      ¬(CoxeterMatrix.I 0).toCoxeterSystem.BruhatLE
        ((CoxeterMatrix.I 0).toCoxeterSystem.simple 0)
        ((CoxeterMatrix.I 0).toCoxeterSystem.simple 1) := by
  let cs := (CoxeterMatrix.I 0).toCoxeterSystem
  refine ⟨cs.natCard_dihedral, cs.orderOf_simple_zero_mul_simple_one, ?_,
    cs.not_bruhatLE_simple_zero_simple_one⟩
  exact cs.dihedral_bruhatLE_of_length_lt
    (by rw [cs.length_simple, cs.length_dihedralLongest]; omega)

/-- Non-vacuity and sharpness witness on `I₂(3) ≅ S₃` (`(CoxeterMatrix.I 1).toCoxeterSystem`,
order `6`): the rotation has order `3`, `s₀ < w₀` in Bruhat order, and `s₀, s₁` are incomparable.
-/
theorem dihedral_I1_witness :
    Nat.card (CoxeterMatrix.I 1).Group = 6 ∧
      orderOf ((CoxeterMatrix.I 1).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.I 1).toCoxeterSystem.simple 1) = 3 ∧
      (CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE
        ((CoxeterMatrix.I 1).toCoxeterSystem.simple 0)
        (CoxeterMatrix.I 1).toCoxeterSystem.dihedralLongest ∧
      ¬(CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE
        ((CoxeterMatrix.I 1).toCoxeterSystem.simple 0)
        ((CoxeterMatrix.I 1).toCoxeterSystem.simple 1) := by
  let cs := (CoxeterMatrix.I 1).toCoxeterSystem
  refine ⟨cs.natCard_dihedral, cs.orderOf_simple_zero_mul_simple_one, ?_,
    cs.not_bruhatLE_simple_zero_simple_one⟩
  exact cs.dihedral_bruhatLE_of_length_lt
    (by rw [cs.length_simple, cs.length_dihedralLongest]; omega)

/-- Concrete Bruhat interval level count witness on `I₂(3) ≅ S₃`: between `1` and `w₀`, there are
`2` elements at length `1`. -/
theorem dihedral_I1_bruhatInterval_witness :
    ∃ (_ : Fintype (CoxeterMatrix.I 1).Group)
      (_ : DecidableRel (CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE),
      (Finset.univ.filter fun z : (CoxeterMatrix.I 1).Group ↦
          (CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE 1 z ∧
            (CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE z
              (CoxeterMatrix.I 1).toCoxeterSystem.dihedralLongest ∧
            (CoxeterMatrix.I 1).toCoxeterSystem.length z = 1).card = 2 := by
  have _ : Finite (CoxeterMatrix.I 1).Group := (CoxeterMatrix.I 1).toCoxeterSystem.finite_dihedral
  have _ : Fintype (CoxeterMatrix.I 1).Group := Fintype.ofFinite _
  have _ : DecidableRel (CoxeterMatrix.I 1).toCoxeterSystem.BruhatLE := Classical.decRel _
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [(CoxeterMatrix.I 1).toCoxeterSystem.card_dihedral_bruhatInterval_length]
  simp [(CoxeterMatrix.I 1).toCoxeterSystem.one_bruhatLE,
    (CoxeterMatrix.I 1).toCoxeterSystem.length_one,
    (CoxeterMatrix.I 1).toCoxeterSystem.length_dihedralLongest]

end CoxeterSystem
