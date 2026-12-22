/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Data.Finset.Max
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Haiman's Elementary Dual Equivalence Involutions

Haiman's elementary dual equivalence involutions `d_i` (`1 ≤ i`, `i + 1 < n` in 0-indexed
conventions) act on permutations `Equiv.Perm (Fin n)` and, via the bottom-to-top left-to-right
row reading word, on standard Young tableaux `TauCeti.StandardYoungTableau μ`.

On a permutation `w : Equiv.Perm (Fin n)` viewed as the word `w(0), w(1), …, w(n - 1)`, the
involution `permDualEquiv` fixes `w` if the value `i` lies strictly between `i - 1` and `i + 1`
in the word, and otherwise swaps `i` with whichever of `i - 1` or `i + 1` is not between the
other two. Equivalently, on the inverse permutation `w⁻¹`, this is the elementary Knuth
transformation acting on the three consecutive entries at positions `i - 1, i, i + 1`.

We verify the involution, fixed-point, local descent flip, far descent invariance, adjacent
descent equality, and far commutativity axioms for both `permDualEquiv` and `sytDualEquiv`,
together with reading-word compatibility, straight-shape connectivity, top-color minimality,
and nontrivial small-shape witnesses. Full interval minimality via RSK/Knuth compatibility is
developed in a companion module.

## Main declarations

* `DualEquivalence.permInvDes`: the inverse descent set of a permutation `w : Equiv.Perm (Fin n)`.
* `DualEquivalence.permDualEquiv`: Haiman's elementary dual equivalence involution on
  `Equiv.Perm (Fin n)`.
* `DualEquivalence.permDualWord`: iterated action of a list of elementary dual equivalence
  involutions on `Equiv.Perm (Fin n)`.
* `DualEquivalence.sytDes`: the descent set of a standard Young tableau.
* `DualEquivalence.sytReadingPos`, `DualEquivalence.sytReadingEquiv`,
  `DualEquivalence.sytReadingWord`: the bottom-to-top left-to-right row reading word of a
  standard Young tableau, as a permutation in `Equiv.Perm (Fin μ.card)`.
* `DualEquivalence.sytDualEquiv`: Haiman's elementary dual equivalence involution on
  `TauCeti.StandardYoungTableau μ`.
* `DualEquivalence.sytDualWord`: iterated action of a list of elementary dual equivalence
  involutions on `TauCeti.StandardYoungTableau μ`.
* `DualEquivalence.permDualEquiv_sytReadingWord`: reading-word compatibility
  `sytReadingWord (sytDualEquiv i hi1 hi2 T) = permDualEquiv i hi1 hi2 (sytReadingWord T)`.
* `DualEquivalence.sytDualEquiv_involutive`, `DualEquivalence.sytDualEquiv_eq_self_iff`,
  `DualEquivalence.sytDualEquiv_des_flip`, `DualEquivalence.sytDualEquiv_des_eq_of_far`,
  `DualEquivalence.sytDualEquiv_des_pred_ne_iff`,
  `DualEquivalence.sytDualEquiv_des_succ_ne_iff`, `DualEquivalence.sytDualEquiv_comm_of_far`:
  involution, descent, and commutativity properties for `sytDualEquiv` (and their counterparts
  for `permDualEquiv`).
* `DualEquivalence.sytDualEquiv_connected`: any two standard Young tableaux of the same shape
  are connected by a sequence of elementary dual equivalence involutions.
* `DualEquivalence.sytDualEquiv_top_minimal`: any two standard Young tableaux of the same shape
  are connected using the top color at most once.
* `DualEquivalence.permDualEquiv_nontrivial`, `DualEquivalence.sytDualEquiv_nontrivial`:
  nontrivial witnesses on `Equiv.Perm (Fin 3)` and shape `(2, 1)`.

## References

* Oleg Ogievetsky, Senya Shlosman, *The major index (maj) and its Schützenberger dual*,
  arXiv:2502.02262 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace DualEquivalence

open TauCeti

/-! ### Elementary dual equivalence on permutations -/

section Perm

variable {n : ℕ}

/-- The inverse descent set of a permutation `w : Equiv.Perm (Fin n)`: a natural number `k` is an
inverse descent of `w` if `k + 1 < n` and the value `k + 1` appears before `k` in the word
`w(0), …, w(n - 1)`, i.e., `w⁻¹ ⟨k + 1, _⟩ < w⁻¹ ⟨k, _⟩`. -/
def permInvDes (w : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range n).filter fun k =>
    ∃ hk : k + 1 < n, w.symm ⟨k + 1, hk⟩ < w.symm ⟨k, Nat.lt_of_succ_lt hk⟩

theorem permInvDes_def (w : Equiv.Perm (Fin n)) :
    permInvDes w = (Finset.range n).filter (fun k =>
      ∃ hk : k + 1 < n, w.symm ⟨k + 1, hk⟩ < w.symm ⟨k, Nat.lt_of_succ_lt hk⟩) :=
  (rfl)

@[simp]
theorem mem_permInvDes_iff (w : Equiv.Perm (Fin n)) (k : ℕ) :
    k ∈ permInvDes w ↔
      ∃ hk : k + 1 < n, w.symm ⟨k + 1, hk⟩ < w.symm ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp only [permInvDes, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hk, _⟩; omega

theorem mem_permInvDes_iff_of_lt (w : Equiv.Perm (Fin n)) {k : ℕ} (hk : k + 1 < n) :
    k ∈ permInvDes w ↔ w.symm ⟨k + 1, hk⟩ < w.symm ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [hk]

/-- Whether `b` lies strictly between `a` and `c` in a linear order. -/
private abbrev strictlyBetween {α : Type*} [LinearOrder α] (a b c : α) : Prop :=
  (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- The left transposition factor (or identity) applied by `permDualEquiv`. -/
private def permDualFactor (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if strictlyBetween (w.symm ⟨i, by omega⟩) (w.symm ⟨i - 1, by omega⟩) (w.symm ⟨i + 1, hi2⟩) then
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi2⟩
  else if strictlyBetween (w.symm ⟨i - 1, by omega⟩) (w.symm ⟨i + 1, hi2⟩)
      (w.symm ⟨i, by omega⟩) then
    Equiv.swap ⟨i - 1, by omega⟩ ⟨i, by omega⟩
  else 1

/-- Haiman's elementary dual equivalence involution `d_i` on `Equiv.Perm (Fin n)` for 0-indexed
`1 ≤ i` and `i + 1 < n`, acting on the triple of values `{i - 1, i, i + 1}` in the word
`w(0), …, w(n - 1)`. -/
def permDualEquiv (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  permDualFactor i hi1 hi2 w * w

theorem permDualEquiv_def (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (w : Equiv.Perm (Fin n)) :
    permDualEquiv i hi1 hi2 w =
      if (w.symm ⟨i, by omega⟩ < w.symm ⟨i - 1, by omega⟩ ∧
          w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i + 1, hi2⟩) ∨
         (w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i - 1, by omega⟩ ∧
          w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i, by omega⟩) then
        Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi2⟩ * w
      else if (w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i + 1, hi2⟩ ∧
          w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i, by omega⟩) ∨
         (w.symm ⟨i, by omega⟩ < w.symm ⟨i + 1, hi2⟩ ∧
          w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i - 1, by omega⟩) then
        Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, by omega⟩ * w
      else
        w := by
  unfold permDualEquiv permDualFactor
  split_ifs <;> simp

private theorem permDualFactor_apply_of_ne {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) {x : Fin n}
    (h0 : x.val ≠ i - 1) (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) :
    permDualFactor i hi1 hi2 w x = x := by
  unfold permDualFactor
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
      (fun h => h2 (congrArg Fin.val h))
  · exact Equiv.swap_apply_of_ne_of_ne (fun h => h0 (congrArg Fin.val h))
      (fun h => h1 (congrArg Fin.val h))
  · rfl

private theorem permDualFactor_symm (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    (permDualFactor i hi1 hi2 w).symm = permDualFactor i hi1 hi2 w := by
  unfold permDualFactor; split_ifs <;> rfl

private theorem permDualEquiv_symm_apply (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) (x : Fin n) :
    (permDualEquiv i hi1 hi2 w).symm x = w.symm (permDualFactor i hi1 hi2 w x) := by
  simp [permDualEquiv, Equiv.Perm.mul_def, permDualFactor_symm]

private theorem permDualEquiv_symm_apply_of_ne {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) {x : Fin n}
    (h0 : x.val ≠ i - 1) (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) :
    (permDualEquiv i hi1 hi2 w).symm x = w.symm x := by
  rw [permDualEquiv_symm_apply, permDualFactor_apply_of_ne hi1 hi2 w h0 h1 h2]

private theorem fin_ne_of_val_ne {m : ℕ} {a b : Fin m} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-- Haiman's elementary dual equivalence map on permutations is an involution. -/
@[simp]
theorem permDualEquiv_involutive (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    permDualEquiv i hi1 hi2 (permDualEquiv i hi1 hi2 w) = w := by
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let v₁ : Fin n := ⟨i, by omega⟩
  let v₂ : Fin n := ⟨i + 1, hi2⟩
  have hfac :
      permDualFactor i hi1 hi2 (permDualEquiv i hi1 hi2 w) = permDualFactor i hi1 hi2 w := by
    by_cases h1 : strictlyBetween (w.symm v₁) (w.symm v₀) (w.symm v₂)
    · have hf : permDualFactor i hi1 hi2 w = Equiv.swap v₁ v₂ := by
        unfold permDualFactor; exact ite_eq_left h1
      have h1' : strictlyBetween ((permDualEquiv i hi1 hi2 w).symm v₁)
          ((permDualEquiv i hi1 hi2 w).symm v₀) ((permDualEquiv i hi1 hi2 w).symm v₂) := by
        rw [permDualEquiv_symm_apply, permDualEquiv_symm_apply, permDualEquiv_symm_apply, hf,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₀, v₁]; omega))
            (fin_ne_of_val_ne (by dsimp [v₀, v₂]; omega))]
        exact h1.symm
      rw [hf]; unfold permDualFactor; exact ite_eq_left h1'
    · by_cases h2 : strictlyBetween (w.symm v₀) (w.symm v₂) (w.symm v₁)
      · have hf : permDualFactor i hi1 hi2 w = Equiv.swap v₀ v₁ := by
          unfold permDualFactor; rw [ite_eq_right h1, ite_eq_left h2]
        have h1' : ¬ strictlyBetween ((permDualEquiv i hi1 hi2 w).symm v₁)
            ((permDualEquiv i hi1 hi2 w).symm v₀) ((permDualEquiv i hi1 hi2 w).symm v₂) := by
          rw [permDualEquiv_symm_apply, permDualEquiv_symm_apply, permDualEquiv_symm_apply, hf,
            Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₂, v₀]; omega))
              (fin_ne_of_val_ne (by dsimp [v₂, v₁]; omega))]
          simp only [strictlyBetween, Fin.lt_def] at h2 ⊢; omega
        have h2' : strictlyBetween ((permDualEquiv i hi1 hi2 w).symm v₀)
            ((permDualEquiv i hi1 hi2 w).symm v₂) ((permDualEquiv i hi1 hi2 w).symm v₁) := by
          rw [permDualEquiv_symm_apply, permDualEquiv_symm_apply, permDualEquiv_symm_apply, hf,
            Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₂, v₀]; omega))
              (fin_ne_of_val_ne (by dsimp [v₂, v₁]; omega))]
          exact h2.symm
        rw [hf]; unfold permDualFactor; rw [ite_eq_right h1', ite_eq_left h2']
      · have hf : permDualFactor i hi1 hi2 w = 1 := by
          unfold permDualFactor; rw [ite_eq_right h1, ite_eq_right h2]
        rw [show permDualEquiv i hi1 hi2 w = w by simp [permDualEquiv, hf]]
  have hsq : permDualFactor i hi1 hi2 w * permDualFactor i hi1 hi2 w = 1 := by
    unfold permDualFactor; split_ifs <;> simp
  rw [permDualEquiv, hfac, permDualEquiv, ← mul_assoc, hsq, one_mul]

private theorem symm_val_ne {w : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a.val ≠ b.val) :
    (w.symm a).val ≠ (w.symm b).val :=
  fun h => (fin_ne_of_val_ne hab) (w.symm.injective (Fin.ext h))

private theorem swap_ne_one_of_ne {a b : Fin n} (hab : a.val ≠ b.val) : Equiv.swap a b ≠ 1 :=
  fun h => hab.symm (congrArg Fin.val
    (by simpa using congrArg (fun e : Equiv.Perm (Fin n) => e a) h))

/-- A permutation is fixed by `permDualEquiv i` if and only if `i - 1` and `i` have the same
inverse descent status (equivalently, `i` lies between `i - 1` and `i + 1` in `w`). -/
theorem permDualEquiv_eq_self_iff (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    permDualEquiv i hi1 hi2 w = w ↔ (i - 1 ∈ permInvDes w ↔ i ∈ permInvDes w) := by
  have h01 := symm_val_ne (w := w) (a := ⟨i - 1, by omega⟩) (b := ⟨i, by omega⟩) (by dsimp; omega)
  have h02 := symm_val_ne (w := w) (a := ⟨i - 1, by omega⟩) (b := ⟨i + 1, hi2⟩) (by dsimp; omega)
  have h12 := symm_val_ne (w := w) (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi2⟩) (by dsimp; omega)
  rw [mem_permInvDes_iff_of_lt w (by omega), mem_permInvDes_iff_of_lt w hi2,
    show (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega),
    permDualEquiv, mul_eq_right]
  unfold permDualFactor
  split_ifs with h1 h2
  · refine ⟨fun h => absurd h (swap_ne_one_of_ne (by dsimp; omega)), fun hiff => ?_⟩
    simp only [strictlyBetween, Fin.lt_def] at h1 hiff; omega
  · refine ⟨fun h => absurd h (swap_ne_one_of_ne (by dsimp; omega)), fun hiff => ?_⟩
    simp only [strictlyBetween, Fin.lt_def] at h2 hiff; omega
  · simp only [true_iff, strictlyBetween, Fin.lt_def] at h1 h2 ⊢; omega

/-- When `permDualEquiv i` moves `w`, it flips the inverse descent status at both `i - 1` and
`i`. -/
theorem permDualEquiv_des_flip (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    {w : Equiv.Perm (Fin n)} (hne : permDualEquiv i hi1 hi2 w ≠ w) :
    (i - 1 ∈ permInvDes (permDualEquiv i hi1 hi2 w) ↔ i - 1 ∉ permInvDes w) ∧
    (i ∈ permInvDes (permDualEquiv i hi1 hi2 w) ↔ i ∉ permInvDes w) := by
  have h01 := symm_val_ne (w := w) (a := ⟨i - 1, by omega⟩) (b := ⟨i, by omega⟩) (by dsimp; omega)
  have h02 := symm_val_ne (w := w) (a := ⟨i - 1, by omega⟩) (b := ⟨i + 1, hi2⟩) (by dsimp; omega)
  have h12 := symm_val_ne (w := w) (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi2⟩) (by dsimp; omega)
  have hd0 : ∀ u : Equiv.Perm (Fin n),
      i - 1 ∈ permInvDes u ↔ u.symm ⟨i, by omega⟩ < u.symm ⟨i - 1, by omega⟩ := fun u => by
    rw [mem_permInvDes_iff_of_lt u (by omega),
      show (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega)]
  rw [hd0, hd0, mem_permInvDes_iff_of_lt _ hi2, mem_permInvDes_iff_of_lt _ hi2,
    permDualEquiv_symm_apply, permDualEquiv_symm_apply, permDualEquiv_symm_apply]
  rw [permDualEquiv, ne_eq, mul_eq_right] at hne
  unfold permDualFactor at hne ⊢
  split_ifs with h1 h2
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
        (fin_ne_of_val_ne (by dsimp; omega))]
    simp only [Fin.lt_def] at h1 ⊢; omega
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
        (fin_ne_of_val_ne (by dsimp; omega))]
    simp only [Fin.lt_def] at h2 ⊢; omega
  · simp [ite_eq_right h1, ite_eq_right h2] at hne

/-- `permDualEquiv i` preserves inverse descents at all indices `k` with `k + 2 < i` or
`i + 1 < k`. -/
theorem permDualEquiv_des_eq_of_far (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) {k : ℕ} (hk : k + 2 < i ∨ i + 1 < k) :
    k ∈ permInvDes (permDualEquiv i hi1 hi2 w) ↔ k ∈ permInvDes w := by
  by_cases hkn : k + 1 < n
  · rw [mem_permInvDes_iff_of_lt _ hkn, mem_permInvDes_iff_of_lt _ hkn,
      permDualEquiv_symm_apply_of_ne hi1 hi2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega),
      permDualEquiv_symm_apply_of_ne hi1 hi2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)]
  · simp [hkn]

/-- When `permDualEquiv i` moves `w` and `2 ≤ i`, the descent status at `i - 2` changes if and
only if `permDualEquiv i w = permDualEquiv (i - 1) w` (axiom (iii), lower side). -/
theorem permDualEquiv_des_pred_ne_iff (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 < n)
    {w : Equiv.Perm (Fin n)} (hne : permDualEquiv i (by omega) hin w ≠ w) :
    (i - 2 ∈ permInvDes (permDualEquiv i (by omega) hin w) ↔ i - 2 ∉ permInvDes w) ↔
      permDualEquiv i (by omega) hin w = permDualEquiv (i - 1) (by omega) (by omega) w := by
  let vm : Fin n := ⟨i - 2, by omega⟩
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let v₁ : Fin n := ⟨i, by omega⟩
  let v₂ : Fin n := ⟨i + 1, hin⟩
  have hpm0 := symm_val_ne (w := w) (a := vm) (b := v₀) (by dsimp [vm, v₀]; omega)
  have hpm1 := symm_val_ne (w := w) (a := vm) (b := v₁) (by dsimp [vm, v₁]; omega)
  have hp01 := symm_val_ne (w := w) (a := v₀) (b := v₁) (by dsimp [v₀, v₁]; omega)
  have hdm : ∀ u : Equiv.Perm (Fin n), i - 2 ∈ permInvDes u ↔ u.symm v₀ < u.symm vm := fun u => by
    rw [mem_permInvDes_iff_of_lt u (by omega),
      show (⟨i - 2 + 1, by omega⟩ : Fin n) = v₀ from Fin.ext (by dsimp [v₀]; omega)]
  rw [hdm, hdm, permDualEquiv_symm_apply, permDualEquiv_symm_apply,
    permDualEquiv, permDualEquiv, mul_left_inj]
  rw [permDualEquiv, ne_eq, mul_eq_right] at hne
  by_cases h1 : strictlyBetween (w.symm v₁) (w.symm v₀) (w.symm v₂)
  · have hfi : permDualFactor i (by omega) hin w = Equiv.swap v₁ v₂ := by
      unfold permDualFactor; exact ite_eq_left h1
    rw [hfi, Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₀, v₁]; omega))
        (fin_ne_of_val_ne (by dsimp [v₀, v₂]; omega)),
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [vm, v₁]; omega))
        (fin_ne_of_val_ne (by dsimp [vm, v₂]; omega))]
    refine ⟨fun h => absurd h (by tauto), fun heq => ?_⟩
    have hv2 := congrArg (fun e : Equiv.Perm (Fin n) => e v₂) heq
    rw [Equiv.swap_apply_right,
      permDualFactor_apply_of_ne (by omega) (by omega) w (by dsimp [v₂]; omega)
        (by dsimp [v₂]; omega) (by dsimp [v₂]; omega)] at hv2
    exact absurd (congrArg Fin.val hv2) (by dsimp [v₁, v₂]; omega)
  · have h2 : strictlyBetween (w.symm v₀) (w.symm v₂) (w.symm v₁) := by
      by_contra h2; apply hne; unfold permDualFactor; rw [ite_eq_right h1, ite_eq_right h2]
    have hfi : permDualFactor i (by omega) hin w = Equiv.swap v₀ v₁ := by
      unfold permDualFactor; rw [ite_eq_right h1, ite_eq_left h2]
    rw [hfi, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [vm, v₀]; omega))
        (fin_ne_of_val_ne (by dsimp [vm, v₁]; omega))]
    have hfac_prev : permDualFactor (i - 1) (by omega) (by omega) w =
        if strictlyBetween (w.symm v₀) (w.symm vm) (w.symm v₁) then Equiv.swap v₀ v₁
        else if strictlyBetween (w.symm vm) (w.symm v₁) (w.symm v₀) then Equiv.swap vm v₀
        else 1 := by
      unfold permDualFactor
      rw [show (⟨i - 1 - 1, by omega⟩ : Fin n) = vm from Fin.ext (by dsimp [vm]; omega),
        show (⟨i - 1 + 1, by omega⟩ : Fin n) = v₁ from Fin.ext (by dsimp [v₁]; omega)]
    rw [hfac_prev]
    by_cases h3 : strictlyBetween (w.symm v₀) (w.symm vm) (w.symm v₁)
    · rw [ite_eq_left h3]; simp only [iff_true, Fin.lt_def] at h3 ⊢; omega
    · rw [ite_eq_right h3]
      refine ⟨fun hiff => by simp only [Fin.lt_def] at h3 hiff; omega, fun heq => ?_⟩
      have hv1 := congrArg (fun e : Equiv.Perm (Fin n) => e v₁) heq
      have hfix : (if strictlyBetween (w.symm vm) (w.symm v₁) (w.symm v₀) then Equiv.swap vm v₀
          else 1) v₁ = v₁ := by
        split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₁, vm]; omega))
            (fin_ne_of_val_ne (by dsimp [v₁, v₀]; omega))
        · rfl
      rw [Equiv.swap_apply_right, hfix] at hv1
      exact absurd (congrArg Fin.val hv1) (by dsimp [v₀, v₁]; omega)

/-- When `permDualEquiv i` moves `w` and `i + 2 < n`, the descent status at `i + 1` changes if and
only if `permDualEquiv i w = permDualEquiv (i + 1) w` (axiom (iii), upper side). -/
theorem permDualEquiv_des_succ_ne_iff (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 2 < n)
    {w : Equiv.Perm (Fin n)} (hne : permDualEquiv i hi1 (by omega) w ≠ w) :
    (i + 1 ∈ permInvDes (permDualEquiv i hi1 (by omega) w) ↔ i + 1 ∉ permInvDes w) ↔
      permDualEquiv i hi1 (by omega) w = permDualEquiv (i + 1) (by omega) hin w := by
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let v₁ : Fin n := ⟨i, by omega⟩
  let v₂ : Fin n := ⟨i + 1, by omega⟩
  let vp : Fin n := ⟨i + 2, hin⟩
  have hp12 := symm_val_ne (w := w) (a := v₁) (b := v₂) (by dsimp [v₁, v₂]; omega)
  have hp1p := symm_val_ne (w := w) (a := v₁) (b := vp) (by dsimp [v₁, vp]; omega)
  have hp2p := symm_val_ne (w := w) (a := v₂) (b := vp) (by dsimp [v₂, vp]; omega)
  have hdp : ∀ u : Equiv.Perm (Fin n), i + 1 ∈ permInvDes u ↔ u.symm vp < u.symm v₂ :=
    fun u => mem_permInvDes_iff_of_lt u hin
  rw [hdp, hdp, permDualEquiv_symm_apply, permDualEquiv_symm_apply,
    permDualEquiv, permDualEquiv, mul_left_inj]
  rw [permDualEquiv, ne_eq, mul_eq_right] at hne
  by_cases h1 : strictlyBetween (w.symm v₁) (w.symm v₀) (w.symm v₂)
  · have hfi : permDualFactor i hi1 (by omega) w = Equiv.swap v₁ v₂ := by
      unfold permDualFactor; exact ite_eq_left h1
    rw [hfi, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [vp, v₁]; omega))
        (fin_ne_of_val_ne (by dsimp [vp, v₂]; omega))]
    have hfac_next : permDualFactor (i + 1) (by omega) hin w =
        if strictlyBetween (w.symm v₂) (w.symm v₁) (w.symm vp) then Equiv.swap v₂ vp
        else if strictlyBetween (w.symm v₁) (w.symm vp) (w.symm v₂) then Equiv.swap v₁ v₂
        else 1 := by
      unfold permDualFactor
      rw [show (⟨i + 1 - 1, by omega⟩ : Fin n) = v₁ from Fin.ext (Nat.add_sub_cancel i 1)]
    rw [hfac_next]
    by_cases h3 : strictlyBetween (w.symm v₁) (w.symm vp) (w.symm v₂)
    · have hn2 : ¬ strictlyBetween (w.symm v₂) (w.symm v₁) (w.symm vp) := by
        simp only [strictlyBetween, Fin.lt_def] at h3 ⊢; omega
      rw [ite_eq_right hn2, ite_eq_left h3]
      simp only [iff_true, strictlyBetween, Fin.lt_def] at h3 ⊢; omega
    · refine ⟨fun hiff => by simp only [strictlyBetween, Fin.lt_def] at h3 hiff; omega,
        fun heq => ?_⟩
      have hv1 := congrArg (fun e : Equiv.Perm (Fin n) => e v₁) heq
      have hfix : (if strictlyBetween (w.symm v₂) (w.symm v₁) (w.symm vp) then Equiv.swap v₂ vp
          else if strictlyBetween (w.symm v₁) (w.symm vp) (w.symm v₂) then Equiv.swap v₁ v₂
          else 1) v₁ = v₁ := by
        rw [ite_eq_right h3]; split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₁, v₂]; omega))
            (fin_ne_of_val_ne (by dsimp [v₁, vp]; omega))
        · rfl
      rw [Equiv.swap_apply_left, hfix] at hv1
      exact absurd (congrArg Fin.val hv1) (by dsimp [v₁, v₂]; omega)
  · have h2 : strictlyBetween (w.symm v₀) (w.symm v₂) (w.symm v₁) := by
      by_contra h2; apply hne; unfold permDualFactor; rw [ite_eq_right h1, ite_eq_right h2]
    have hfi : permDualFactor i hi1 (by omega) w = Equiv.swap v₀ v₁ := by
      unfold permDualFactor; rw [ite_eq_right h1, ite_eq_left h2]
    rw [hfi, Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [vp, v₀]; omega))
        (fin_ne_of_val_ne (by dsimp [vp, v₁]; omega)),
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp [v₂, v₀]; omega))
        (fin_ne_of_val_ne (by dsimp [v₂, v₁]; omega))]
    refine ⟨fun h => absurd h (by tauto), fun heq => ?_⟩
    have hv0 := congrArg (fun e : Equiv.Perm (Fin n) => e v₀) heq
    rw [Equiv.swap_apply_left,
      permDualFactor_apply_of_ne (by omega) hin w (by dsimp [v₀]; omega)
        (by dsimp [v₀]; omega) (by dsimp [v₀]; omega)] at hv0
    exact absurd (congrArg Fin.val hv0) (by dsimp [v₀, v₁]; omega)

/-- Elementary dual equivalence involutions at distance at least `3` commute on permutations. -/
theorem permDualEquiv_comm_of_far (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (hj1 : 1 ≤ j) (hj2 : j + 1 < n) (hfar : i + 3 ≤ j ∨ j + 3 ≤ i)
    (w : Equiv.Perm (Fin n)) :
    permDualEquiv i hi1 hi2 (permDualEquiv j hj1 hj2 w) =
      permDualEquiv j hj1 hj2 (permDualEquiv i hi1 hi2 w) := by
  have hfi : permDualFactor i hi1 hi2 (permDualEquiv j hj1 hj2 w) = permDualFactor i hi1 hi2 w := by
    unfold permDualFactor
    rw [permDualEquiv_symm_apply_of_ne hj1 hj2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega),
      permDualEquiv_symm_apply_of_ne hj1 hj2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega),
      permDualEquiv_symm_apply_of_ne hj1 hj2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)]
  have hfj : permDualFactor j hj1 hj2 (permDualEquiv i hi1 hi2 w) = permDualFactor j hj1 hj2 w := by
    unfold permDualFactor
    rw [permDualEquiv_symm_apply_of_ne hi1 hi2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega),
      permDualEquiv_symm_apply_of_ne hi1 hi2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega),
      permDualEquiv_symm_apply_of_ne hi1 hi2 w (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega)]
  have hmem_fac : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (x : Fin n),
      (x.val = k - 1 ∨ x.val = k ∨ x.val = k + 1) →
      (permDualFactor k hk1 hk2 w x).val = k - 1 ∨
        (permDualFactor k hk1 hk2 w x).val = k ∨ (permDualFactor k hk1 hk2 w x).val = k + 1 := by
    intro k hk1 hk2 x hx
    unfold permDualFactor; split_ifs
    · by_cases hxa : x = ⟨k, by omega⟩
      · rw [hxa, Equiv.swap_apply_left]; exact Or.inr (Or.inr rfl)
      · by_cases hxb : x = ⟨k + 1, hk2⟩
        · rw [hxb, Equiv.swap_apply_right]; exact Or.inr (Or.inl rfl)
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hx
    · by_cases hxa : x = ⟨k - 1, by omega⟩
      · rw [hxa, Equiv.swap_apply_left]; exact Or.inr (Or.inl rfl)
      · by_cases hxb : x = ⟨k, by omega⟩
        · rw [hxb, Equiv.swap_apply_right]; exact Or.inl rfl
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hx
    · exact hx
  have hcomm : permDualFactor i hi1 hi2 w * permDualFactor j hj1 hj2 w =
      permDualFactor j hj1 hj2 w * permDualFactor i hi1 hi2 w := by
    ext x; simp only [Equiv.Perm.mul_apply]
    by_cases hx : x.val = i - 1 ∨ x.val = i ∨ x.val = i + 1
    · have hmem := hmem_fac i hi1 hi2 x hx
      rw [permDualFactor_apply_of_ne hj1 hj2 w (by omega) (by omega) (by omega),
        permDualFactor_apply_of_ne hj1 hj2 w (by omega) (by omega) (by omega)]
    · have h1 := permDualFactor_apply_of_ne hi1 hi2 w (x := x) (by omega) (by omega) (by omega)
      rw [h1]
      by_cases hy : x.val = j - 1 ∨ x.val = j ∨ x.val = j + 1
      · have hmem := hmem_fac j hj1 hj2 x hy
        rw [permDualFactor_apply_of_ne hi1 hi2 w (by omega) (by omega) (by omega)]
      · rw [permDualFactor_apply_of_ne hj1 hj2 w (by omega) (by omega) (by omega), h1]
  conv_lhs => rw [permDualEquiv, hfi, permDualEquiv]
  conv_rhs => rw [permDualEquiv, hfj, permDualEquiv]
  rw [← mul_assoc, ← mul_assoc, hcomm]

/-- Iterated action of a list of elementary dual equivalence colors on a permutation (applying each
color `k` in order from left to right; out-of-range colors act as the identity). -/
def permDualWord (ls : List ℕ) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ls.foldl (fun u k => if hk : 1 ≤ k ∧ k + 1 < n then permDualEquiv k hk.1 hk.2 u else u) w

@[simp]
theorem permDualWord_nil (w : Equiv.Perm (Fin n)) : permDualWord [] w = w := (rfl)

@[simp]
theorem permDualWord_cons (k : ℕ) (ls : List ℕ) (w : Equiv.Perm (Fin n)) :
    permDualWord (k :: ls) w =
      permDualWord ls (if hk : 1 ≤ k ∧ k + 1 < n then permDualEquiv k hk.1 hk.2 w else w) :=
  (rfl)

theorem permDualWord_append (ls₁ ls₂ : List ℕ) (w : Equiv.Perm (Fin n)) :
    permDualWord (ls₁ ++ ls₂) w = permDualWord ls₂ (permDualWord ls₁ w) :=
  List.foldl_append

@[simp]
theorem permDualWord_reverse_self (ls : List ℕ) (w : Equiv.Perm (Fin n)) :
    permDualWord ls.reverse (permDualWord ls w) = w := by
  induction ls generalizing w with
  | nil => rfl
  | cons k ls ih =>
    rw [permDualWord_cons, List.reverse_cons, permDualWord_append, ih, permDualWord_cons,
      permDualWord_nil]
    split_ifs <;> simp

end Perm

/-! ### Reading word and descent set of a standard Young tableau -/

section SYTReading

variable {μ : YoungDiagram}

/-- The descent set of a standard Young tableau `T`: `k ∈ sytDes T` iff `k + 1 < μ.card` and
label `k + 1` lies in a strictly lower row than label `k` (in English notation). -/
def sytDes (T : StandardYoungTableau μ) : Finset ℕ :=
  (Finset.range μ.card).filter fun k =>
    ∃ hk : k + 1 < μ.card,
      YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ <
        YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩

theorem sytDes_def (T : StandardYoungTableau μ) :
    sytDes T = (Finset.range μ.card).filter (fun k =>
      ∃ hk : k + 1 < μ.card,
        YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ <
          YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩) :=
  (rfl)

@[simp]
theorem mem_sytDes_iff (T : StandardYoungTableau μ) (k : ℕ) :
    k ∈ sytDes T ↔
      ∃ hk : k + 1 < μ.card,
        YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ <
          YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩ := by
  simp only [sytDes, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hk, _⟩; omega

theorem mem_sytDes_iff_of_lt (T : StandardYoungTableau μ) {k : ℕ} (hk : k + 1 < μ.card) :
    k ∈ sytDes T ↔
      YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ <
        YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩ := by
  simp [hk]

/-- The bottom-to-top, left-to-right reading position of a cell `c ∈ μ`: the number of cells in
strictly lower rows than `c.1`, plus the column index `c.2`. -/
def sytReadingPos (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.cells.filter fun d => c.1 < d.1).card + c.2

theorem sytReadingPos_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    sytReadingPos μ c = (μ.cells.filter fun d => c.1 < d.1).card + c.2 :=
  (rfl)

private theorem card_row_prefix {c : ℕ × ℕ} (hc : c ∈ μ) :
    (μ.cells.filter fun d => d.1 = c.1 ∧ d.2 ≤ c.2).card = c.2 + 1 := by
  have heq : (μ.cells.filter fun d => d.1 = c.1 ∧ d.2 ≤ c.2) =
      (Finset.range (c.2 + 1)).image (fun j => (c.1, j)) := by
    ext ⟨r, j⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, rfl, hj⟩; exact ⟨j, by omega, rfl, rfl⟩
    · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨μ.up_left_mem le_rfl (by omega) hc, rfl, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

private theorem sytReadingPos_lt_card {c : ℕ × ℕ} (hc : c ∈ μ) :
    sytReadingPos μ c < μ.card := by
  unfold sytReadingPos
  set S₁ := μ.cells.filter fun d => c.1 < d.1
  set S₂ := μ.cells.filter fun d => d.1 = c.1 ∧ d.2 ≤ c.2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun d h1 h2 => by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hle : S₁.card + S₂.card ≤ μ.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hcard : S₂.card = c.2 + 1 := card_row_prefix hc
  omega

private theorem sytReadingPos_lt_of_fst_gt {c d : ℕ × ℕ} (hc : c ∈ μ) (h : d.1 < c.1) :
    sytReadingPos μ c < sytReadingPos μ d := by
  unfold sytReadingPos
  set S₁ := μ.cells.filter fun x => c.1 < x.1
  set S₂ := μ.cells.filter fun x => x.1 = c.1 ∧ x.2 ≤ c.2
  set S₃ := μ.cells.filter fun x => d.1 < x.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hsub : S₁ ∪ S₂ ⊆ S₃ := fun x hx => by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxm, hx1⟩ | ⟨hxm, hx1, _⟩ <;> exact ⟨hxm, by omega⟩
  have hle : S₁.card + S₂.card ≤ S₃.card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  have hcard : S₂.card = c.2 + 1 := card_row_prefix hc
  omega

private theorem sytReadingPos_lt_of_snd_lt {c d : ℕ × ℕ} (hrow : c.1 = d.1) (h : c.2 < d.2) :
    sytReadingPos μ c < sytReadingPos μ d := by
  unfold sytReadingPos; rw [hrow]; omega

theorem sytReadingPos_lt_iff {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ) :
    sytReadingPos μ c < sytReadingPos μ d ↔ d.1 < c.1 ∨ (c.1 = d.1 ∧ c.2 < d.2) := by
  constructor
  · intro hlt
    rcases lt_trichotomy d.1 c.1 with h1 | h1 | h1
    · exact Or.inl h1
    · rcases lt_trichotomy c.2 d.2 with h2 | h2 | h2
      · exact Or.inr ⟨h1.symm, h2⟩
      · rw [Prod.ext h1.symm h2] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd (sytReadingPos_lt_of_snd_lt (μ := μ) h1 h2) (asymm hlt)
    · exact absurd (sytReadingPos_lt_of_fst_gt hd h1) (asymm hlt)
  · rintro (h1 | ⟨h1, h2⟩)
    · exact sytReadingPos_lt_of_fst_gt hc h1
    · exact sytReadingPos_lt_of_snd_lt h1 h2

private theorem eq_of_sytReadingPos_eq {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : sytReadingPos μ c = sytReadingPos μ d) : c = d := by
  rcases lt_trichotomy c.1 d.1 with h1 | h1 | h1
  · exact absurd h (sytReadingPos_lt_of_fst_gt hd h1).ne'
  · rcases lt_trichotomy c.2 d.2 with h2 | h2 | h2
    · exact absurd h (sytReadingPos_lt_of_snd_lt (μ := μ) h1 h2).ne
    · exact Prod.ext h1 h2
    · exact absurd h (sytReadingPos_lt_of_snd_lt (μ := μ) h1.symm h2).ne'
  · exact absurd h (sytReadingPos_lt_of_fst_gt hc h1).ne

/-- Bijection between the cells of `μ` and `Fin μ.card` in bottom-to-top, left-to-right row
reading order. -/
noncomputable def sytReadingEquiv (μ : YoungDiagram) : ↥μ.cells ≃ Fin μ.card :=
  Equiv.ofBijective (fun c => ⟨sytReadingPos μ c.val, sytReadingPos_lt_card c.property⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun c d h => Subtype.ext (eq_of_sytReadingPos_eq c.property d.property (congrArg Fin.val h)),
        by simp⟩)

@[simp]
theorem sytReadingEquiv_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (sytReadingEquiv μ c).val = sytReadingPos μ c.val := (rfl)

/-- The bottom-to-top, left-to-right row reading word of a standard Young tableau `T`, packaged
as a permutation `Equiv.Perm (Fin μ.card)` sending reading position `p` to the entry at `p`. -/
noncomputable def sytReadingWord (T : StandardYoungTableau μ) : Equiv.Perm (Fin μ.card) :=
  (sytReadingEquiv μ).symm.trans T.toTableau

theorem sytReadingWord_def (T : StandardYoungTableau μ) :
    sytReadingWord T = (sytReadingEquiv μ).symm.trans T.toTableau := (rfl)

@[simp]
theorem sytReadingWord_symm_apply_val (T : StandardYoungTableau μ) (x : Fin μ.card) :
    ((sytReadingWord T).symm x).val =
      sytReadingPos μ
        (YoungTableau.rowIndex T.toTableau x, YoungTableau.colIndex T.toTableau x) := by
  simp only [sytReadingWord, Equiv.symm_trans_apply, Equiv.symm_symm, sytReadingEquiv_apply_val,
    YoungTableau.rowIndex_def, YoungTableau.colIndex_def, Prod.mk.eta]

theorem sytReadingWord_injective : Function.Injective (sytReadingWord (μ := μ)) := by
  intro T U h
  apply StandardYoungTableau.ext
  intro c
  have := congrArg (fun e : Equiv.Perm (Fin μ.card) => e (sytReadingEquiv μ c)) h
  simpa [sytReadingWord] using this

/-- The descent set of a standard Young tableau equals the inverse descent set of its bottom-to-top
left-to-right reading word. -/
@[simp]
theorem permInvDes_sytReadingWord (T : StandardYoungTableau μ) :
    permInvDes (sytReadingWord T) = sytDes T := by
  ext k
  by_cases hk : k + 1 < μ.card
  · rw [mem_permInvDes_iff_of_lt _ hk, mem_sytDes_iff_of_lt _ hk, Fin.lt_def,
      sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
      sytReadingPos_lt_iff (YoungTableau.rowIndex_colIndex_mem T.toTableau _)
        (YoungTableau.rowIndex_colIndex_mem T.toTableau _)]
    refine ⟨?_, Or.inl⟩
    rintro (hrow | ⟨hrow, hcol⟩)
    · exact hrow
    · have hlt := T.lt_of_colIndex_lt hrow hcol
      simp only [Fin.lt_def] at hlt; omega
  · simp [hk]

end SYTReading

/-! ### Elementary dual equivalence on standard Young tableaux -/

section SYTDualEquiv

variable {μ : YoungDiagram}

private theorem swap_adj_lt_of_lt {m : ℕ} {a b x y : Fin m} (hab : a.val + 1 = b.val)
    (hxy : x < y) (hne : ¬ (x = a ∧ y = b)) :
    Equiv.swap a b x < Equiv.swap a b y := by
  have hlt : x.val < y.val := Fin.lt_def.mp hxy
  rw [Fin.lt_def]
  by_cases hxa : x = a
  · subst hxa
    have hyb : y ≠ b := fun h => hne ⟨rfl, h⟩
    have hya : y ≠ x := fin_ne_of_val_ne (by omega)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
    have : y.val ≠ b.val := fun h => hyb (Fin.ext h)
    omega
  · by_cases hxb : x = b
    · subst hxb
      have hya : y ≠ a := fin_ne_of_val_ne (by omega)
      have hyb : y ≠ x := fin_ne_of_val_ne (by omega)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hya : y = a
      · rw [hya, Equiv.swap_apply_left]; omega
      · by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right]
          have : x.val ≠ a.val := fun h => hxa (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hlt

/-- Swapping two adjacent labels `k` and `k + 1` in a standard Young tableau preserves standardness
whenever they lie in distinct rows and distinct columns. -/
private def sytSwapAdj (T : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card)
    (hrow : YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ ≠
      YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩)
    (hcol : YoungTableau.colIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ ≠
      YoungTableau.colIndex T.toTableau ⟨k + 1, hk⟩) : StandardYoungTableau μ where
  toTableau := T.toTableau.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
  row_strict' {r j₁ j₂} hj hcell := by
    apply swap_adj_lt_of_lt rfl (T.row_strict hj hcell)
    rintro ⟨h1, h2⟩
    apply hrow
    have hr1 := YoungTableau.rowIndex_apply T.toTableau
      ⟨(r, j₁), μ.up_left_mem le_rfl hj.le hcell⟩
    have hr2 := YoungTableau.rowIndex_apply T.toTableau ⟨(r, j₂), hcell⟩
    simp only [StandardYoungTableau.toTableau_apply, h1, h2] at hr1 hr2
    exact hr1.trans hr2.symm
  col_strict' {r₁ r₂ c} hr hcell := by
    apply swap_adj_lt_of_lt rfl (T.col_strict hr hcell)
    rintro ⟨h1, h2⟩
    apply hcol
    have hc1 := YoungTableau.colIndex_apply T.toTableau
      ⟨(r₁, c), μ.up_left_mem hr.le le_rfl hcell⟩
    have hc2 := YoungTableau.colIndex_apply T.toTableau ⟨(r₂, c), hcell⟩
    simp only [StandardYoungTableau.toTableau_apply, h1, h2] at hc1 hc2
    exact hc1.trans hc2.symm

private theorem syt_adj_col_succ (T : StandardYoungTableau μ) {k : ℕ} (hk : k + 1 < μ.card)
    (hcol : YoungTableau.colIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ =
      YoungTableau.colIndex T.toTableau ⟨k + 1, hk⟩) :
    YoungTableau.rowIndex T.toTableau ⟨k + 1, hk⟩ =
      YoungTableau.rowIndex T.toTableau ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 := by
  set a : Fin μ.card := ⟨k, Nat.lt_of_succ_lt hk⟩
  set b : Fin μ.card := ⟨k + 1, hk⟩
  have hrow : YoungTableau.rowIndex T.toTableau a < YoungTableau.rowIndex T.toTableau b :=
    (T.lt_iff_rowIndex_lt hcol).mp (Fin.lt_def.mpr (by dsimp [a, b]; omega))
  by_contra hne
  have hm : (YoungTableau.rowIndex T.toTableau a + 1, YoungTableau.colIndex T.toTableau a) ∈ μ :=
    μ.up_left_mem (by omega) (by rw [hcol]) (YoungTableau.rowIndex_colIndex_mem T.toTableau b)
  set m := T ⟨_, hm⟩
  have hmr : YoungTableau.rowIndex T.toTableau m = YoungTableau.rowIndex T.toTableau a + 1 :=
    YoungTableau.rowIndex_apply T.toTableau _
  have hmc : YoungTableau.colIndex T.toTableau m = YoungTableau.colIndex T.toTableau a :=
    YoungTableau.colIndex_apply T.toTableau _
  have ham := T.lt_of_rowIndex_lt hmc.symm (by omega : YoungTableau.rowIndex T.toTableau a < _)
  have hmb := T.lt_of_rowIndex_lt (hmc.trans hcol)
    (by omega : _ < YoungTableau.rowIndex T.toTableau b)
  simp only [Fin.lt_def] at ham hmb; dsimp [a, b] at ham hmb; omega

private theorem syt_ne_row_col_upper (T : StandardYoungTableau μ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card)
    (hbet : strictlyBetween ((sytReadingWord T).symm ⟨i, by omega⟩)
      ((sytReadingWord T).symm ⟨i - 1, by omega⟩) ((sytReadingWord T).symm ⟨i + 1, hi2⟩)) :
    YoungTableau.rowIndex T.toTableau ⟨i, by omega⟩ ≠
        YoungTableau.rowIndex T.toTableau ⟨i + 1, hi2⟩ ∧
      YoungTableau.colIndex T.toTableau ⟨i, by omega⟩ ≠
        YoungTableau.colIndex T.toTableau ⟨i + 1, hi2⟩ := by
  set v₀ : Fin μ.card := ⟨i - 1, by omega⟩
  set v₁ : Fin μ.card := ⟨i, by omega⟩
  set v₂ : Fin μ.card := ⟨i + 1, hi2⟩
  set r₀ := YoungTableau.rowIndex T.toTableau v₀; set c₀ := YoungTableau.colIndex T.toTableau v₀
  set r₁ := YoungTableau.rowIndex T.toTableau v₁; set c₁ := YoungTableau.colIndex T.toTableau v₁
  set r₂ := YoungTableau.rowIndex T.toTableau v₂; set c₂ := YoungTableau.colIndex T.toTableau v₂
  have hm0 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₀
  have hm1 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₁
  have hm2 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₂
  simp only [strictlyBetween, Fin.lt_def, sytReadingWord_symm_apply_val,
    sytReadingPos_lt_iff hm1 hm0, sytReadingPos_lt_iff hm0 hm2,
    sytReadingPos_lt_iff hm2 hm0, sytReadingPos_lt_iff hm0 hm1] at hbet
  constructor
  · intro hr
    have hc12 : c₁ < c₂ := (T.lt_iff_colIndex_lt hr).mp (Fin.lt_def.mpr (by dsimp [v₁, v₂]; omega))
    rcases hbet with ⟨h10, h02⟩ | ⟨h20, h01⟩
    · rcases h10 with h10 | ⟨h10, hc10⟩
      · rcases h02 with h02 | ⟨h02, _⟩ <;> omega
      · have hlt := T.lt_of_colIndex_lt h10 hc10
        simp only [Fin.lt_def] at hlt; dsimp [v₀, v₁] at hlt; omega
    · rcases h20 with h20 | ⟨h20, _⟩ <;> rcases h01 with h01 | ⟨h01, _⟩ <;> omega
  · intro hc
    have hr2 : r₂ = r₁ + 1 := syt_adj_col_succ T hi2 hc
    rcases hbet with ⟨h10, h02⟩ | ⟨h20, h01⟩
    · rcases h10 with h10 | ⟨h10, _⟩ <;> rcases h02 with h02 | ⟨h02, _⟩ <;> omega
    · rcases h20 with h20 | ⟨h20, hc20⟩
      · rcases h01 with h01 | ⟨h01, hc01⟩
        · omega
        · have hmx : (r₁ + 1, c₀) ∈ μ := μ.up_left_mem (by omega) (by omega) hm2
          set x := T ⟨(r₁ + 1, c₀), hmx⟩
          have hxr : YoungTableau.rowIndex T.toTableau x = r₁ + 1 :=
            YoungTableau.rowIndex_apply T.toTableau _
          have hxc : YoungTableau.colIndex T.toTableau x = c₀ :=
            YoungTableau.colIndex_apply T.toTableau _
          have h0x := T.lt_of_rowIndex_lt hxc.symm (by omega : r₀ < _)
          have hx2 := T.lt_of_colIndex_lt (hxr.trans hr2.symm) (by omega : _ < c₂)
          have hxv1 : x = v₁ := Fin.ext (by
            simp only [Fin.lt_def] at h0x hx2; dsimp [v₀, v₁, v₂] at h0x hx2 ⊢; omega)
          have : r₁ + 1 = r₁ := by rw [← hxr, hxv1]
          omega
      · have hlt := T.lt_of_colIndex_lt h20 hc20
        simp only [Fin.lt_def] at hlt; dsimp [v₀, v₂] at hlt; omega

private theorem syt_ne_row_col_lower (T : StandardYoungTableau μ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i + 1 < μ.card)
    (hbet : strictlyBetween ((sytReadingWord T).symm ⟨i - 1, by omega⟩)
      ((sytReadingWord T).symm ⟨i + 1, hi2⟩) ((sytReadingWord T).symm ⟨i, by omega⟩)) :
    YoungTableau.rowIndex T.toTableau ⟨i - 1, by omega⟩ ≠
        YoungTableau.rowIndex T.toTableau ⟨i - 1 + 1, by omega⟩ ∧
      YoungTableau.colIndex T.toTableau ⟨i - 1, by omega⟩ ≠
        YoungTableau.colIndex T.toTableau ⟨i - 1 + 1, by omega⟩ := by
  set v₀ : Fin μ.card := ⟨i - 1, by omega⟩
  set v₁ : Fin μ.card := ⟨i, by omega⟩
  set v₂ : Fin μ.card := ⟨i + 1, hi2⟩
  have hv1_eq : (⟨i - 1 + 1, by omega⟩ : Fin μ.card) = v₁ := Fin.ext (by dsimp [v₁]; omega)
  rw [hv1_eq]
  set r₀ := YoungTableau.rowIndex T.toTableau v₀; set c₀ := YoungTableau.colIndex T.toTableau v₀
  set r₁ := YoungTableau.rowIndex T.toTableau v₁; set c₁ := YoungTableau.colIndex T.toTableau v₁
  set r₂ := YoungTableau.rowIndex T.toTableau v₂; set c₂ := YoungTableau.colIndex T.toTableau v₂
  have hm0 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₀
  have hm1 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₁
  have hm2 := YoungTableau.rowIndex_colIndex_mem T.toTableau v₂
  simp only [strictlyBetween, Fin.lt_def, sytReadingWord_symm_apply_val,
    sytReadingPos_lt_iff hm0 hm2, sytReadingPos_lt_iff hm2 hm1,
    sytReadingPos_lt_iff hm1 hm2, sytReadingPos_lt_iff hm2 hm0] at hbet
  constructor
  · intro hr
    have hc01 : c₀ < c₁ := (T.lt_iff_colIndex_lt hr).mp (Fin.lt_def.mpr (by dsimp [v₀, v₁]; omega))
    rcases hbet with ⟨h02, h21⟩ | ⟨h12, h20⟩
    · rcases h02 with h02 | ⟨h02, _⟩
      · rcases h21 with h21 | ⟨h21, _⟩ <;> omega
      · rcases h21 with h21 | ⟨h21, hc21⟩
        · omega
        · have hlt := T.lt_of_colIndex_lt h21 hc21
          simp only [Fin.lt_def] at hlt; dsimp [v₁, v₂] at hlt; omega
    · rcases h12 with h12 | ⟨h12, _⟩ <;> rcases h20 with h20 | ⟨h20, _⟩ <;> omega
  · intro hc
    have hr1 : r₁ = r₀ + 1 := by
      simpa [hv1_eq] using syt_adj_col_succ T (k := i - 1) (by omega) (by simpa [hv1_eq] using hc)
    rcases hbet with ⟨h02, h21⟩ | ⟨h12, h20⟩
    · rcases h02 with h02 | ⟨h02, _⟩ <;> rcases h21 with h21 | ⟨h21, _⟩ <;> omega
    · rcases h12 with h12 | ⟨h12, hc12⟩
      · rcases h20 with h20 | ⟨h20, hc20⟩
        · omega
        · have hlt := T.lt_of_colIndex_lt h20 hc20
          simp only [Fin.lt_def] at hlt; dsimp [v₀, v₂] at hlt; omega
      · have hmx : (r₀, c₂) ∈ μ := μ.up_left_mem (by omega) le_rfl hm2
        set x := T ⟨(r₀, c₂), hmx⟩
        have hxr : YoungTableau.rowIndex T.toTableau x = r₀ :=
          YoungTableau.rowIndex_apply T.toTableau _
        have hxc : YoungTableau.colIndex T.toTableau x = c₂ :=
          YoungTableau.colIndex_apply T.toTableau _
        have h0x := T.lt_of_colIndex_lt hxr.symm (by omega : c₀ < _)
        have hx2 := T.lt_of_rowIndex_lt hxc (by omega : _ < r₂)
        have hxv1 : x = v₁ := Fin.ext (by
          simp only [Fin.lt_def] at h0x hx2; dsimp [v₀, v₁, v₂] at h0x hx2 ⊢; omega)
        have : r₀ = r₁ := by rw [← hxr, hxv1]
        omega

/-- Haiman's elementary dual equivalence involution `d_i` on `StandardYoungTableau μ`, for 0-indexed
`1 ≤ i` and `i + 1 < μ.card`. -/
noncomputable def sytDualEquiv (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (T : StandardYoungTableau μ) : StandardYoungTableau μ :=
  if h1 : strictlyBetween ((sytReadingWord T).symm ⟨i, by omega⟩)
      ((sytReadingWord T).symm ⟨i - 1, by omega⟩) ((sytReadingWord T).symm ⟨i + 1, hi2⟩) then
    sytSwapAdj T i hi2 (syt_ne_row_col_upper T hi1 hi2 h1).1 (syt_ne_row_col_upper T hi1 hi2 h1).2
  else if h2 : strictlyBetween ((sytReadingWord T).symm ⟨i - 1, by omega⟩)
      ((sytReadingWord T).symm ⟨i + 1, hi2⟩) ((sytReadingWord T).symm ⟨i, by omega⟩) then
    sytSwapAdj T (i - 1) (by omega)
      (syt_ne_row_col_lower T hi1 hi2 h2).1 (syt_ne_row_col_lower T hi1 hi2 h2).2
  else
    T

/-- Reading-word compatibility: `sytDualEquiv` acts on standard Young tableaux via `permDualEquiv`
on their bottom-to-top, left-to-right row reading word. -/
@[simp]
theorem permDualEquiv_sytReadingWord (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (T : StandardYoungTableau μ) :
    sytReadingWord (sytDualEquiv i hi1 hi2 T) = permDualEquiv i hi1 hi2 (sytReadingWord T) := by
  unfold sytDualEquiv permDualEquiv permDualFactor
  split_ifs with h1 h2
  · ext p; simp [sytReadingWord, sytSwapAdj, Equiv.Perm.mul_def]
  · ext p
    have hv1 : (⟨i - 1 + 1, by omega⟩ : Fin μ.card) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    simp [sytReadingWord, sytSwapAdj, Equiv.Perm.mul_def, hv1]
  · simp

/-- Iterated action of a list of elementary dual equivalence colors on a standard Young tableau. -/
noncomputable def sytDualWord (ls : List ℕ) (T : StandardYoungTableau μ) :
    StandardYoungTableau μ :=
  ls.foldl (fun U k => if hk : 1 ≤ k ∧ k + 1 < μ.card then sytDualEquiv k hk.1 hk.2 U else U) T

@[simp]
theorem sytDualWord_nil (T : StandardYoungTableau μ) : sytDualWord [] T = T := (rfl)

@[simp]
theorem sytDualWord_cons (k : ℕ) (ls : List ℕ) (T : StandardYoungTableau μ) :
    sytDualWord (k :: ls) T =
      sytDualWord ls (if hk : 1 ≤ k ∧ k + 1 < μ.card then sytDualEquiv k hk.1 hk.2 T else T) :=
  (rfl)

theorem sytDualWord_append (ls₁ ls₂ : List ℕ) (T : StandardYoungTableau μ) :
    sytDualWord (ls₁ ++ ls₂) T = sytDualWord ls₂ (sytDualWord ls₁ T) :=
  List.foldl_append

@[simp]
theorem permDualWord_sytReadingWord (ls : List ℕ) (T : StandardYoungTableau μ) :
    sytReadingWord (sytDualWord ls T) = permDualWord ls (sytReadingWord T) := by
  induction ls generalizing T with
  | nil => rfl
  | cons k ls ih =>
    simp only [sytDualWord_cons, permDualWord_cons]
    split_ifs <;> simp [ih]

/-- Haiman's elementary dual equivalence map on standard Young tableaux is an involution. -/
@[simp]
theorem sytDualEquiv_involutive (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (T : StandardYoungTableau μ) :
    sytDualEquiv i hi1 hi2 (sytDualEquiv i hi1 hi2 T) = T :=
  sytReadingWord_injective (by simp)

@[simp]
theorem sytDualWord_reverse_self (ls : List ℕ) (T : StandardYoungTableau μ) :
    sytDualWord ls.reverse (sytDualWord ls T) = T :=
  sytReadingWord_injective (by simp)

/-- A standard Young tableau is fixed by `sytDualEquiv i` if and only if `i - 1` and `i` have the
same descent status (axiom (i)). -/
theorem sytDualEquiv_eq_self_iff (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (T : StandardYoungTableau μ) :
    sytDualEquiv i hi1 hi2 T = T ↔ (i - 1 ∈ sytDes T ↔ i ∈ sytDes T) := by
  rw [← sytReadingWord_injective.eq_iff, permDualEquiv_sytReadingWord,
    permDualEquiv_eq_self_iff, permInvDes_sytReadingWord]

/-- When `sytDualEquiv i` moves `T`, it flips the descent status at both `i - 1` and `i`
(axiom (ii), local part). -/
theorem sytDualEquiv_des_flip (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    {T : StandardYoungTableau μ} (hne : sytDualEquiv i hi1 hi2 T ≠ T) :
    (i - 1 ∈ sytDes (sytDualEquiv i hi1 hi2 T) ↔ i - 1 ∉ sytDes T) ∧
    (i ∈ sytDes (sytDualEquiv i hi1 hi2 T) ↔ i ∉ sytDes T) := by
  have hne' : permDualEquiv i hi1 hi2 (sytReadingWord T) ≠ sytReadingWord T := by
    rw [← permDualEquiv_sytReadingWord]; exact sytReadingWord_injective.ne hne
  simpa only [← permInvDes_sytReadingWord, permDualEquiv_sytReadingWord] using
    permDualEquiv_des_flip i hi1 hi2 hne'

/-- `sytDualEquiv i` preserves descents at all indices `k` with `k + 2 < i` or `i + 1 < k`
(axiom (ii), far part). -/
theorem sytDualEquiv_des_eq_of_far (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (T : StandardYoungTableau μ) {k : ℕ} (hk : k + 2 < i ∨ i + 1 < k) :
    k ∈ sytDes (sytDualEquiv i hi1 hi2 T) ↔ k ∈ sytDes T := by
  simpa only [← permInvDes_sytReadingWord, permDualEquiv_sytReadingWord] using
    permDualEquiv_des_eq_of_far i hi1 hi2 (sytReadingWord T) hk

/-- When `sytDualEquiv i` moves `T` and `2 ≤ i`, the descent status at `i - 2` changes if and only
if `sytDualEquiv i T = sytDualEquiv (i - 1) T` (axiom (iii), lower side). -/
theorem sytDualEquiv_des_pred_ne_iff (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 < μ.card)
    {T : StandardYoungTableau μ} (hne : sytDualEquiv i (by omega) hin T ≠ T) :
    (i - 2 ∈ sytDes (sytDualEquiv i (by omega) hin T) ↔ i - 2 ∉ sytDes T) ↔
      sytDualEquiv i (by omega) hin T = sytDualEquiv (i - 1) (by omega) (by omega) T := by
  have hne' : permDualEquiv i (by omega) hin (sytReadingWord T) ≠ sytReadingWord T := by
    rw [← permDualEquiv_sytReadingWord]; exact sytReadingWord_injective.ne hne
  simpa only [← permInvDes_sytReadingWord, ← sytReadingWord_injective.eq_iff,
    permDualEquiv_sytReadingWord] using permDualEquiv_des_pred_ne_iff i hi2 hin hne'

/-- When `sytDualEquiv i` moves `T` and `i + 2 < μ.card`, the descent status at `i + 1` changes if
and only if `sytDualEquiv i T = sytDualEquiv (i + 1) T` (axiom (iii), upper side). -/
theorem sytDualEquiv_des_succ_ne_iff (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 2 < μ.card)
    {T : StandardYoungTableau μ} (hne : sytDualEquiv i hi1 (by omega) T ≠ T) :
    (i + 1 ∈ sytDes (sytDualEquiv i hi1 (by omega) T) ↔ i + 1 ∉ sytDes T) ↔
      sytDualEquiv i hi1 (by omega) T = sytDualEquiv (i + 1) (by omega) hin T := by
  have hne' : permDualEquiv i hi1 (by omega) (sytReadingWord T) ≠ sytReadingWord T := by
    rw [← permDualEquiv_sytReadingWord]; exact sytReadingWord_injective.ne hne
  simpa only [← permInvDes_sytReadingWord, ← sytReadingWord_injective.eq_iff,
    permDualEquiv_sytReadingWord] using permDualEquiv_des_succ_ne_iff i hi1 hin hne'

/-- Elementary dual equivalence involutions at distance at least `3` commute on standard Young
tableaux (axiom (iv)). -/
theorem sytDualEquiv_comm_of_far (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < μ.card)
    (hj1 : 1 ≤ j) (hj2 : j + 1 < μ.card) (hfar : i + 3 ≤ j ∨ j + 3 ≤ i)
    (T : StandardYoungTableau μ) :
    sytDualEquiv i hi1 hi2 (sytDualEquiv j hj1 hj2 T) =
      sytDualEquiv j hj1 hj2 (sytDualEquiv i hi1 hi2 T) := by
  apply sytReadingWord_injective
  simp only [permDualEquiv_sytReadingWord]
  exact permDualEquiv_comm_of_far i j hi1 hi2 hj1 hj2 hfar (sytReadingWord T)

end SYTDualEquiv

/-! ### Straight-shape connectivity and top-color minimality -/

section SYTConnectivity

private theorem sytSwapAdj_apply {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : ℕ)
    (hk : k + 1 < μ.card) (hrow hcol) (d : ↥μ.cells) :
    sytSwapAdj T k hk hrow hcol d = Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (T d) :=
  rfl

private theorem sytDualEquiv_extend {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < (YoungDiagram.erase μ c).card) :
    sytDualEquiv k hk1 (by have := hc.card_erase; omega) (StandardYoungTableau.extend hc T) =
      StandardYoungTableau.extend hc (sytDualEquiv k hk1 hk2 T) := by
  have hcard := hc.card_erase
  have hpos_lt : ∀ a b : Fin (YoungDiagram.erase μ c).card,
      (sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨a.val, by omega⟩ <
        (sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨b.val, by omega⟩ ↔
      (sytReadingWord T).symm a < (sytReadingWord T).symm b := by
    intro a b
    have hrc : ∀ x : Fin (YoungDiagram.erase μ c).card,
        (YoungTableau.rowIndex (StandardYoungTableau.extend hc T).toTableau ⟨x.val, by omega⟩,
          YoungTableau.colIndex (StandardYoungTableau.extend hc T).toTableau ⟨x.val, by omega⟩) =
        (YoungTableau.rowIndex T.toTableau x, YoungTableau.colIndex T.toTableau x) := fun x => by
      set d := T.toTableau.symm x
      have hd : d.val ≠ c := (hc.mem_erase_iff.mp d.property).2
      have hval : (StandardYoungTableau.extend hc T).toTableau ⟨d.val,
        (hc.mem_erase_iff.mp d.property).1⟩ =
          ⟨x.val, by omega⟩ := Fin.ext (by
        rw [StandardYoungTableau.toTableau_apply,
          StandardYoungTableau.extend_apply_val_of_ne hc T _ hd]
        exact congrArg Fin.val (T.toTableau.apply_symm_apply x))
      have hcell : ((StandardYoungTableau.extend hc T).toTableau.symm ⟨x.val, by omega⟩ : ℕ × ℕ) =
          (T.toTableau.symm x : ℕ × ℕ) :=
        congrArg Subtype.val ((Equiv.symm_apply_apply _ _).symm.trans
          (congrArg (StandardYoungTableau.extend hc T).toTableau.symm hval)).symm
      simp only [YoungTableau.rowIndex_def, YoungTableau.colIndex_def, Prod.mk.eta, hcell]
    rw [Fin.lt_def, Fin.lt_def, sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
      sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
      sytReadingPos_lt_iff (YoungTableau.rowIndex_colIndex_mem _ _)
        (YoungTableau.rowIndex_colIndex_mem _ _),
      sytReadingPos_lt_iff (YoungTableau.rowIndex_colIndex_mem _ _)
        (YoungTableau.rowIndex_colIndex_mem _ _),
      hrc a, hrc b]
  have hbet1 :
      strictlyBetween
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k - 1, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k + 1, by omega⟩) ↔
      strictlyBetween ((sytReadingWord T).symm ⟨k, by omega⟩)
        ((sytReadingWord T).symm ⟨k - 1, by omega⟩) ((sytReadingWord T).symm ⟨k + 1, hk2⟩) := by
    simp only [strictlyBetween, hpos_lt ⟨k, by omega⟩ ⟨k - 1, by omega⟩,
      hpos_lt ⟨k - 1, by omega⟩ ⟨k + 1, hk2⟩, hpos_lt ⟨k + 1, hk2⟩ ⟨k - 1, by omega⟩,
      hpos_lt ⟨k - 1, by omega⟩ ⟨k, by omega⟩]
  have hbet2 :
      strictlyBetween
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k - 1, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k + 1, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k, by omega⟩) ↔
      strictlyBetween ((sytReadingWord T).symm ⟨k - 1, by omega⟩)
        ((sytReadingWord T).symm ⟨k + 1, hk2⟩) ((sytReadingWord T).symm ⟨k, by omega⟩) := by
    simp only [strictlyBetween, hpos_lt ⟨k - 1, by omega⟩ ⟨k + 1, hk2⟩,
      hpos_lt ⟨k + 1, hk2⟩ ⟨k, by omega⟩, hpos_lt ⟨k, by omega⟩ ⟨k + 1, hk2⟩,
      hpos_lt ⟨k + 1, hk2⟩ ⟨k - 1, by omega⟩]
  have hswap_ext : ∀ (j : ℕ) (hj : j + 1 < (YoungDiagram.erase μ c).card)
      (hj' : j + 1 < μ.card) (hr1) (hc1) (hr2) (hc2),
      sytSwapAdj (StandardYoungTableau.extend hc T) j hj' hr1 hc1 =
        StandardYoungTableau.extend hc (sytSwapAdj T j hj hr2 hc2) := by
    intro j hj hj' hr1 hc1 hr2 hc2
    apply StandardYoungTableau.ext; intro d; apply Fin.ext; rw [sytSwapAdj_apply]
    by_cases hdc : d.val = c
    · have hval := StandardYoungTableau.extend_apply_val_of_eq hc T d hdc
      rw [StandardYoungTableau.extend_apply_val_of_eq hc _ d hdc,
        Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
          (fin_ne_of_val_ne (by dsimp; omega)), hval]
    · rw [StandardYoungTableau.extend_apply_val_of_ne hc _ d hdc, sytSwapAdj_apply]
      set x := T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hdc⟩⟩
      have hval := StandardYoungTableau.extend_apply_val_of_ne hc T d hdc
      by_cases hx1 : x.val = j
      · rw [show StandardYoungTableau.extend hc T d = ⟨j, by omega⟩ from Fin.ext (hval.trans hx1),
          show x = ⟨j, by omega⟩ from Fin.ext hx1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hx2 : x.val = j + 1
        · rw [show StandardYoungTableau.extend hc T d = ⟨j + 1, by omega⟩ from
              Fin.ext (hval.trans hx2),
            show x = ⟨j + 1, hj⟩ from Fin.ext hx2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
              (fin_ne_of_val_ne (by dsimp; omega)),
            Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
              (fin_ne_of_val_ne (by dsimp; omega)), hval]
  by_cases h1 : strictlyBetween
      ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k, by omega⟩)
      ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k - 1, by omega⟩)
      ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k + 1, by omega⟩)
  · unfold sytDualEquiv
    rw [dite_eq_left h1, dite_eq_left (hbet1.mp h1)]
    exact hswap_ext k hk2 (by omega) _ _ _ _
  · by_cases h2 : strictlyBetween
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k - 1, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k + 1, by omega⟩)
        ((sytReadingWord (StandardYoungTableau.extend hc T)).symm ⟨k, by omega⟩)
    · unfold sytDualEquiv
      rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right (mt hbet1.mpr h1),
        dite_eq_left (hbet2.mp h2)]
      exact hswap_ext (k - 1) (by omega) (by omega) _ _ _ _
    · unfold sytDualEquiv
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right (mt hbet1.mpr h1),
        dite_eq_right (mt hbet2.mpr h2)]

private theorem sytDualWord_extend {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau (YoungDiagram.erase μ c))
    (ls : List ℕ) (hls : ∀ k ∈ ls, 1 ≤ k ∧ k + 1 < (YoungDiagram.erase μ c).card) :
    sytDualWord ls (StandardYoungTableau.extend hc T) =
      StandardYoungTableau.extend hc (sytDualWord ls T) := by
  have hcard := hc.card_erase
  induction ls generalizing T with
  | nil => rfl
  | cons k ls ih =>
    have hk := hls k (List.mem_cons_self ..)
    simp only [sytDualWord_cons, dite_eq_left (⟨hk.1, by omega⟩ : 1 ≤ k ∧ k + 1 < μ.card),
      dite_eq_left hk]
    rw [sytDualEquiv_extend hc T hk.1 hk.2, ih _ fun j hj => hls j (List.mem_cons_of_mem _ hj)]

private theorem syt_subsingleton_of_card_le_two {μ : YoungDiagram} (hμ : μ.card ≤ 2)
    (T₁ T₂ : StandardYoungTableau μ) : T₁ = T₂ := by
  by_cases hr : μ.rowLen 0 ≤ 1
  · exact (StandardYoungTableau.subsingleton_of_rowLen_le_one hr).elim T₁ T₂
  · have hc : μ.colLen 0 ≤ 1 := by
      by_contra hc
      have hsub : {(0, 0), (0, 1), (1, 0)} ⊆ μ.cells := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hle := Finset.card_le_card hsub
      change ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).card ≤ μ.card at hle
      simp at hle; omega
    exact (StandardYoungTableau.subsingleton_of_colLen_le_one hc).elim T₁ T₂

private theorem toTableau_symm_eq {μ : YoungDiagram} (U : StandardYoungTableau μ)
    {c : ℕ × ℕ} (hc : c ∈ μ) {x : Fin μ.card} (hx : (U ⟨c, hc⟩).val = x.val) :
    (U.toTableau.symm x : ℕ × ℕ) = c := by
  have h1 : U.toTableau ⟨c, hc⟩ = x := Fin.ext hx
  exact congrArg Subtype.val ((Equiv.symm_apply_apply _ _).symm.trans
    (congrArg U.toTableau.symm h1)).symm

/-- Any two standard Young tableaux of the same straight shape `μ` are connected by a sequence of
elementary dual equivalence involutions in `{1, …, μ.card - 2}` using the top color `μ.card - 2`
at most once. -/
theorem sytDualEquiv_top_minimal (μ : YoungDiagram) (T₁ T₂ : StandardYoungTableau μ) :
    ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < μ.card) ∧
      ls.count (μ.card - 2) ≤ 1 ∧ sytDualWord ls T₁ = T₂ := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    subst hn
    by_cases hn2 : μ.card ≤ 2
    · exact ⟨[], by simp, by simp, syt_subsingleton_of_card_le_two hn2 T₁ T₂⟩
    · have hμ : 0 < μ.card := by omega
      set c₁ := T₁.maxCell hμ; set c₂ := T₂.maxCell hμ
      have hc₁ : YoungDiagram.IsCorner μ c₁ := T₁.isCorner_maxCell hμ
      have hc₂ : YoungDiagram.IsCorner μ c₂ := T₂.isCorner_maxCell hμ
      by_cases hceq : c₁ = c₂
      · have hmax₂ : (T₂ ⟨c₁, hc₁.mem⟩).val + 1 = μ.card := by
          simpa [c₂, ← hceq] using T₂.apply_maxCell hμ
        set T₁' := StandardYoungTableau.restrict hc₁ T₁ (T₁.apply_maxCell hμ)
        set T₂' := StandardYoungTableau.restrict hc₁ T₂ hmax₂
        have hcard := hc₁.card_erase
        obtain ⟨ls, hls, _, heq⟩ := ih (YoungDiagram.erase μ c₁).card (by omega) _ T₁' T₂' rfl
        refine ⟨ls, fun k hk => ⟨(hls k hk).1, by have := (hls k hk).2; omega⟩, ?_, ?_⟩
        · rw [List.count_eq_zero_of_not_mem (fun hm => by have := (hls _ hm).2; omega)]
          exact Nat.zero_le 1
        · rw [← StandardYoungTableau.extend_restrict hc₁ T₁ (T₁.apply_maxCell hμ),
            ← StandardYoungTableau.extend_restrict hc₁ T₂ hmax₂,
            sytDualWord_extend hc₁ T₁' ls hls, heq]
      · have hstep : ∀ (A B : StandardYoungTableau μ),
            (A.maxCell hμ).1 < (B.maxCell hμ).1 →
            ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < μ.card) ∧
              ls.count (μ.card - 2) ≤ 1 ∧ sytDualWord ls A = B := by
          intro A B hrow
          set a := A.maxCell hμ; set b := B.maxCell hμ
          have ha : YoungDiagram.IsCorner μ a := A.isCorner_maxCell hμ
          have hb : YoungDiagram.IsCorner μ b := B.isCorner_maxCell hμ
          have hab : a ≠ b := fun h => by have := congrArg Prod.fst h; omega
          have hcol : b.2 < a.2 := by
            by_contra hle
            exact hab (ha.eq_of_le hb.mem ⟨hrow.le, Nat.le_of_not_lt hle⟩).symm
          have hb_er : YoungDiagram.IsCorner (YoungDiagram.erase μ a) b :=
            (YoungDiagram.isCorner_def _ _).mpr ⟨ha.mem_erase_iff.mpr ⟨hb.mem, hab.symm⟩,
              fun h => hb.right_notMem (YoungDiagram.mem_of_mem_erase h),
              fun h => hb.below_notMem (YoungDiagram.mem_of_mem_erase h)⟩
          set μ' := YoungDiagram.erase (YoungDiagram.erase μ a) b
          have hcard1 := ha.card_erase
          have hcard2 : μ'.card + 1 = (YoungDiagram.erase μ a).card := hb_er.card_erase
          have hcardb := hb.card_erase
          set S := μ'.cells.filter fun x => a.1 ≤ x.1 ∧ x.1 < b.1 ∧ b.2 ≤ x.2
          have hS_ne : S.Nonempty := ⟨(a.1, b.2), Finset.mem_filter.mpr
            ⟨hb_er.mem_erase_iff.mpr ⟨ha.mem_erase_iff.mpr
                ⟨μ.up_left_mem le_rfl hcol.le ha.mem, fun h => by
                  have := congrArg Prod.snd h; dsimp at this; omega⟩,
              fun h => by have := congrArg Prod.fst h; dsimp at this; omega⟩,
              le_rfl, hrow, le_rfl⟩⟩
          obtain ⟨c₃, hc₃S, hc₃max⟩ := S.exists_max_image (fun x => x.1 + x.2) hS_ne
          obtain ⟨hc₃_mem, hc₃_a, hc₃_b, hc₃_col⟩ := Finset.mem_filter.mp hc₃S
          have hc₃_cor : YoungDiagram.IsCorner μ' c₃ := by
            rw [YoungDiagram.isCorner_def]
            refine ⟨hc₃_mem, fun hr => ?_, fun hd => ?_⟩
            · have := hc₃max _ (Finset.mem_filter.mpr ⟨hr, hc₃_a, hc₃_b, by omega⟩)
              dsimp at this; omega
            · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hc₃_b) with hlt | heq
              · have := hc₃max _ (Finset.mem_filter.mpr ⟨hd, by omega, hlt, hc₃_col⟩)
                dsimp at this; omega
              · exact (hb_er.mem_erase_iff.mp hd).2 (hb.eq_of_le
                  (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hd))
                  ⟨by omega, hc₃_col⟩)
          have hc₃_mem_μ : c₃ ∈ μ :=
            YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc₃_mem)
          have hc₃_c1_lt : a.1 < c₃.1 ∨ (c₃.1 = a.1 ∧ c₃.2 < a.2) := by
            rcases Nat.lt_or_eq_of_le hc₃_a with hlt | heq
            · exact Or.inl hlt
            · refine Or.inr ⟨heq.symm, ?_⟩
              by_contra hge
              exact (ha.mem_erase_iff.mp (YoungDiagram.mem_of_mem_erase hc₃_mem)).2
                (ha.eq_of_le hc₃_mem_μ ⟨heq.le, Nat.le_of_not_lt hge⟩)
          set U₂ := StandardYoungTableau.extend hb_er (StandardYoungTableau.extend hc₃_cor
            (StandardYoungTableau.rowSuperstandard (YoungDiagram.erase μ' c₃)))
          set U := StandardYoungTableau.extend ha U₂
          have hUa : (U ⟨a, ha.mem⟩).val = μ.card - 1 :=
            StandardYoungTableau.extend_apply_val_of_eq ha U₂ ⟨a, ha.mem⟩ rfl
          have hUb : (U ⟨b, hb.mem⟩).val = μ.card - 2 := by
            rw [StandardYoungTableau.extend_apply_val_of_ne ha U₂ ⟨b, hb.mem⟩ hab.symm,
              StandardYoungTableau.extend_apply_val_of_eq hb_er _ _ rfl]
            omega
          have hUc3 : (U ⟨c₃, hc₃_mem_μ⟩).val = μ.card - 3 := by
            have := hc₃_cor.card_erase
            rw [StandardYoungTableau.extend_apply_val_of_ne ha U₂ ⟨c₃, hc₃_mem_μ⟩
                (ha.mem_erase_iff.mp (YoungDiagram.mem_of_mem_erase hc₃_mem)).2,
              StandardYoungTableau.extend_apply_val_of_ne hb_er _ _
                (hb_er.mem_erase_iff.mp hc₃_mem).2,
              StandardYoungTableau.extend_apply_val_of_eq hc₃_cor _ _ rfl]
            omega
          set top := μ.card - 2
          have htop1 : 1 ≤ top := by omega
          have htop2 : top + 1 < μ.card := by omega
          have hsym_a := toTableau_symm_eq U ha.mem (x := ⟨top + 1, htop2⟩) (by dsimp [top]; omega)
          have hsym_b := toTableau_symm_eq U hb.mem (x := ⟨top, by omega⟩) (by dsimp [top]; omega)
          have hsym_c3 := toTableau_symm_eq U hc₃_mem_μ (x := ⟨top - 1, by omega⟩)
            (by dsimp [top]; omega)
          have hbet : strictlyBetween ((sytReadingWord U).symm ⟨top, by omega⟩)
              ((sytReadingWord U).symm ⟨top - 1, by omega⟩)
              ((sytReadingWord U).symm ⟨top + 1, htop2⟩) := by
            refine Or.inl ⟨?_, ?_⟩ <;>
              rw [Fin.lt_def, sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val] <;>
              simp only [YoungTableau.rowIndex_def, YoungTableau.colIndex_def, Prod.mk.eta,
                hsym_a, hsym_b, hsym_c3]
            · exact (sytReadingPos_lt_iff hb.mem hc₃_mem_μ).mpr (Or.inl hc₃_b)
            · exact (sytReadingPos_lt_iff hc₃_mem_μ ha.mem).mpr hc₃_c1_lt
          set V := sytDualEquiv top htop1 htop2 U
          have hVb : (V ⟨b, hb.mem⟩).val + 1 = μ.card := by
            have hV : V = sytSwapAdj U top htop2
                (syt_ne_row_col_upper U htop1 htop2 hbet).1
                (syt_ne_row_col_upper U htop1 htop2 hbet).2 := by
              unfold V sytDualEquiv; exact dite_eq_left hbet
            rw [hV, sytSwapAdj_apply, show U ⟨b, hb.mem⟩ = ⟨top, by omega⟩ from
              Fin.ext (by dsimp [top]; omega), Equiv.swap_apply_left]
            dsimp [top]; omega
          obtain ⟨ls₁, hls₁, _, heq₁⟩ := ih (YoungDiagram.erase μ a).card (by omega) _
            (StandardYoungTableau.restrict ha A (A.apply_maxCell hμ)) U₂ rfl
          obtain ⟨ls₂, hls₂, _, heq₂⟩ := ih (YoungDiagram.erase μ b).card (by omega) _
            (StandardYoungTableau.restrict hb V hVb)
            (StandardYoungTableau.restrict hb B (B.apply_maxCell hμ)) rfl
          refine ⟨ls₁ ++ [top] ++ ls₂, fun k hk => ?_, ?_, ?_⟩
          · rcases List.mem_append.mp hk with hk | hk
            · rcases List.mem_append.mp hk with hk | hk
              · exact ⟨(hls₁ k hk).1, by have := (hls₁ k hk).2; omega⟩
              · simp only [List.mem_singleton] at hk; exact hk ▸ ⟨htop1, htop2⟩
            · exact ⟨(hls₂ k hk).1, by have := (hls₂ k hk).2; omega⟩
          · have hnot1 : top ∉ ls₁ := fun hm => by have := (hls₁ _ hm).2; omega
            have hnot2 : top ∉ ls₂ := fun hm => by have := (hls₂ _ hm).2; omega
            simp [List.count_append, List.count_eq_zero_of_not_mem hnot1,
              List.count_eq_zero_of_not_mem hnot2]
          · rw [sytDualWord_append, sytDualWord_append,
              ← StandardYoungTableau.extend_restrict ha A (A.apply_maxCell hμ),
              sytDualWord_extend ha _ ls₁ hls₁, heq₁]
            simp only [sytDualWord_cons, sytDualWord_nil,
              dite_eq_left (⟨htop1, htop2⟩ : 1 ≤ top ∧ top + 1 < μ.card)]
            change sytDualWord ls₂ V = B
            rw [← StandardYoungTableau.extend_restrict hb V hVb,
              ← StandardYoungTableau.extend_restrict hb B (B.apply_maxCell hμ),
              sytDualWord_extend hb _ ls₂ hls₂, heq₂]
        rcases lt_or_gt_of_ne (fun h => hceq (hc₁.eq_of_fst_eq hc₂ h)) with hlt | hlt
        · exact hstep T₁ T₂ hlt
        · obtain ⟨ls, hls, hcnt, heq⟩ := hstep T₂ T₁ hlt
          exact ⟨ls.reverse, fun k hk => hls k (List.mem_reverse.mp hk), by simpa using hcnt,
            by rw [← heq, sytDualWord_reverse_self]⟩

/-- Any two standard Young tableaux of the same straight shape `μ` are connected by a sequence of
Haiman's elementary dual equivalence involutions. -/
theorem sytDualEquiv_connected (μ : YoungDiagram) (T₁ T₂ : StandardYoungTableau μ) :
    ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < μ.card) ∧ sytDualWord ls T₁ = T₂ := by
  obtain ⟨ls, hls, _, heq⟩ := sytDualEquiv_top_minimal μ T₁ T₂
  exact ⟨ls, hls, heq⟩

end SYTConnectivity

/-! ### Nontrivial small-shape witnesses -/

section Witnesses

/-- Concrete witness on `Equiv.Perm (Fin 3)` showing that `permDualEquiv 1` is neither the identity
nor trivial: it moves the transposition `(0 1)` and fixes the identity permutation. -/
theorem permDualEquiv_nontrivial :
    (∃ w : Equiv.Perm (Fin 3), permDualEquiv 1 le_rfl (by decide) w ≠ w) ∧
    (∃ w : Equiv.Perm (Fin 3), permDualEquiv 1 le_rfl (by decide) w = w) := by
  refine ⟨⟨Equiv.swap (0 : Fin 3) 1, ?_⟩, ⟨1, ?_⟩⟩
  · intro h
    have hiff := (permDualEquiv_eq_self_iff 1 le_rfl (by decide) (Equiv.swap (0 : Fin 3) 1)).mp h
    have h0 : 0 ∈ permInvDes (Equiv.swap (0 : Fin 3) 1) := by
      rw [mem_permInvDes_iff_of_lt _ (by decide)]
      decide
    have h1 : 1 ∉ permInvDes (Equiv.swap (0 : Fin 3) 1) := by
      rw [mem_permInvDes_iff_of_lt _ (by decide)]
      decide
    exact h1 (hiff.mp h0)
  · rw [permDualEquiv_eq_self_iff, mem_permInvDes_iff_of_lt _ (by decide),
      mem_permInvDes_iff_of_lt _ (by decide)]
    decide

/-- Concrete witness on the hook Young diagram `μ = (2, 1)` of size `3` showing that
`sytDualEquiv 1` moves a standard Young tableau of shape `(2, 1)` (in fact swapping its two
distinct standard Young tableaux) and that `sytDualEquiv 1` fixes the unique tableau of shape
`(3)`. -/
theorem sytDualEquiv_nontrivial :
    (∃ (μ : YoungDiagram) (h : 1 + 1 < μ.card) (T : StandardYoungTableau μ),
      sytDualEquiv 1 le_rfl h T ≠ T) ∧
    (∃ (μ : YoungDiagram) (h : 1 + 1 < μ.card) (T : StandardYoungTableau μ),
      sytDualEquiv 1 le_rfl h T = T) := by
  constructor
  · set μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    have hcells : μ.cells = {(0, 0), (0, 1), (1, 0)} := by
      ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, μ, YoungDiagram.mem_ofRowLens, List.length_cons,
        List.length_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases r with _ | _ | r <;> simp; omega
    have hcard : μ.card = 3 := by
      change μ.cells.card = 3; rw [hcells]; decide
    have hlt : 1 + 1 < μ.card := by omega
    set T : StandardYoungTableau μ := StandardYoungTableau.rowSuperstandard μ
    refine ⟨μ, hlt, T, ?_⟩
    intro hfix
    have hiff := (sytDualEquiv_eq_self_iff 1 le_rfl hlt T).mp hfix
    have hmem00 : (0, 0) ∈ μ := by
      change (0, 0) ∈ μ.cells; rw [hcells]; decide
    have hmem01 : (0, 1) ∈ μ := by
      change (0, 1) ∈ μ.cells; rw [hcells]; decide
    have hmem10 : (1, 0) ∈ μ := by
      change (1, 0) ∈ μ.cells; rw [hcells]; decide
    have hrl0 : μ.rowLen 0 = 2 := by
      simpa [μ] using YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
    have hT00 : (T ⟨(0, 0), hmem00⟩).val = 0 := by
      rw [show T = StandardYoungTableau.rowSuperstandard μ from rfl,
        StandardYoungTableau.rowSuperstandard_apply_val, YoungDiagram.readingIndex_zero]
    have hT01 : (T ⟨(0, 1), hmem01⟩).val = 1 := by
      rw [show T = StandardYoungTableau.rowSuperstandard μ from rfl,
        StandardYoungTableau.rowSuperstandard_apply_val, YoungDiagram.readingIndex_zero]
    have hT10 : (T ⟨(1, 0), hmem10⟩).val = 2 := by
      rw [show T = StandardYoungTableau.rowSuperstandard μ from rfl,
        StandardYoungTableau.rowSuperstandard_apply_val, YoungDiagram.readingIndex_one_zero, hrl0]
    have hr0 : YoungTableau.rowIndex T.toTableau ⟨0, by omega⟩ = 0 := by
      simpa [YoungTableau.rowIndex_def] using
        congrArg Prod.fst (toTableau_symm_eq T hmem00 (x := ⟨0, by omega⟩) hT00)
    have hr1 : YoungTableau.rowIndex T.toTableau ⟨1, by omega⟩ = 0 := by
      simpa [YoungTableau.rowIndex_def] using
        congrArg Prod.fst (toTableau_symm_eq T hmem01 (x := ⟨1, by omega⟩) hT01)
    have hr2 : YoungTableau.rowIndex T.toTableau ⟨2, by omega⟩ = 1 := by
      simpa [YoungTableau.rowIndex_def] using
        congrArg Prod.fst (toTableau_symm_eq T hmem10 (x := ⟨2, by omega⟩) hT10)
    have h0 : 0 ∉ sytDes T := by
      rw [mem_sytDes_iff_of_lt T (by omega), hr0, hr1]; decide
    have h1 : 1 ∈ sytDes T := by
      rw [mem_sytDes_iff_of_lt T hlt, hr1, hr2]; decide
    exact h0 (hiff.mpr h1)
  · set μ : YoungDiagram := YoungDiagram.ofRowLens [3] (by decide)
    have hcells : μ.cells = {(0, 0), (0, 1), (0, 2)} := by
      ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, μ, YoungDiagram.mem_ofRowLens, List.length_cons,
        List.length_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases r with _ | r <;> simp; omega
    have hcard : μ.card = 3 := by
      change μ.cells.card = 3; rw [hcells]; decide
    have hcol : μ.colLen 0 ≤ 1 := by
      by_contra h
      have hm : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      change (1, 0) ∈ μ.cells at hm
      rw [hcells] at hm
      revert hm; decide
    refine ⟨μ, by omega, StandardYoungTableau.rowSuperstandard μ,
      (StandardYoungTableau.subsingleton_of_colLen_le_one hcol).elim _ _⟩

end Witnesses

end DualEquivalence
