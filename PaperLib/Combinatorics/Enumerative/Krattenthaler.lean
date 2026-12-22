module

public import PaperLib.Combinatorics.Enumerative.PlanarMatching.DyckWord
public import Mathlib.Data.Fin.Rev

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Combinatorics.Enumerative.DyckWord
import TauCeti.Data.List.OfFn

/-!
# 123-Avoiding Permutations, Dyck-Word Geometry, and Krattenthaler's Bijection

Develops `123`-avoiding permutations on `Fin n`, height/peak/up-step geometry on Mathlib's
`DyckWord` (reusing `DyckWord.reflect`), and Krattenthaler's explicit bijection
`Equiv.Perm.krattenthalerDyckWordEquiv` yielding `Equiv.Perm.card_avoids123_eq_catalan`.

## Main declarations

- `Equiv.Perm.Avoids123`, `lrMinFinset`, `rlMaxFinset`, `antiFixedPtFinset`, `strictLRMinFinset`,
  `strictRLMaxFinset`, and anti-diagonal/uniqueness theorems (`Avoids123.isLRMin_iff_le_rev`,
  `Avoids123.eq_of_lrMinFinset_eq`, `Avoids123.eq_of_strictLRMin_eq`).
- `DyckWord.upStepFinset`, `IsDyckUpStepSet`, `equivDyckUpStepSet`, `height`, `IsPeak`,
  `peakFinset`, `HeightLe`, `heightLe_iff_forall_isPeak`, `LiesNWOfGraph`.
- `Equiv.Perm.krattenthalerDyckWord`, `krattenthalerPeakEquiv`, `height_krattenthalerDyckWord_peak`,
  `liesNWOfGraph_reflect_krattenthalerDyckWord`, `krattenthalerDyckWord_inv`,
  `krattenthalerDyckWordEquiv`, `card_avoids123_eq_catalan`.
-/

public section
open DyckStep Finset PaperLib.DyckStep PaperLib.DyckWord

/-! ### 123-avoiding permutations, extremal positions, and anti-fixed points -/

namespace Equiv.Perm
section PatternAvoidance
variable {n : ℕ}

/-- A permutation `w : Equiv.Perm (Fin n)` avoids `123` if it has no strictly increasing
subsequence of length `3`. -/
def Avoids123 (w : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ w i < w j ∧ w j < w k
/-- `Avoids123` is decidable on `Equiv.Perm (Fin n)`. -/
instance instDecidablePredAvoids123 (n : ℕ) : DecidablePred (Avoids123 (n := n)) := fun w ↦
  inferInstanceAs (Decidable (¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ w i < w j ∧ w j < w k))
theorem avoids123_def (w : Equiv.Perm (Fin n)) :
    w.Avoids123 ↔ ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ w i < w j ∧ w j < w k := Iff.rfl
theorem avoids123_iff (w : Equiv.Perm (Fin n)) :
    w.Avoids123 ↔ ∀ i j k : Fin n, i < j → j < k → w i < w j → w k < w j := by
  rw [avoids123_def]; push Not
  exact ⟨fun h i j k hij hjk hw ↦ lt_of_le_of_ne (h i j k hij hjk hw)
    (fun heq ↦ hjk.ne (w.injective heq).symm), fun h i j k hij hjk hw ↦ (h i j k hij hjk hw).le⟩
/-- The inverse of a `123`-avoiding permutation also avoids `123`. -/
theorem Avoids123.inv {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) : w⁻¹.Avoids123 := by
  rw [avoids123_def] at hw ⊢; rintro ⟨i, j, k, hij, hjk, hwij, hwjk⟩
  exact hw ⟨w⁻¹ i, w⁻¹ j, w⁻¹ k, hwij, hwjk, by simpa using hij, by simpa using hjk⟩
@[simp, grind =] theorem avoids123_inv_iff (w : Equiv.Perm (Fin n)) :
    w⁻¹.Avoids123 ↔ w.Avoids123 := ⟨fun h ↦ by simpa using h.inv, Avoids123.inv⟩
/-- Conjugating a `123`-avoiding permutation by `Fin.revPerm` preserves `123`-avoidance. -/
theorem Avoids123.revPerm_conj {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) :
    (Fin.revPerm * w * Fin.revPerm).Avoids123 := by
  rw [avoids123_def] at hw ⊢; rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  simp only [coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h1 h2
  exact hw ⟨k.rev, j.rev, i.rev, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, h2, h1⟩
@[simp, grind =] theorem avoids123_revPerm_conj_iff (w : Equiv.Perm (Fin n)) :
    (Fin.revPerm * w * Fin.revPerm).Avoids123 ↔ w.Avoids123 :=
  ⟨fun h ↦ by
    have hmul : Fin.revPerm * (Fin.revPerm * w * Fin.revPerm) * Fin.revPerm = w := by ext x; simp
    simpa [hmul] using h.revPerm_conj, Avoids123.revPerm_conj⟩
/-- The reversal permutation `Fin.revPerm` avoids `123` for every `n`. -/
@[simp] theorem avoids123_revPerm (n : ℕ) : (Fin.revPerm (n := n)).Avoids123 := by
  rw [avoids123_def]; rintro ⟨i, j, _, hij, _, hwij, _⟩
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev] at hwij; exact hij.not_gt hwij
/-- The identity permutation on `Fin n` avoids `123` if and only if `n ≤ 2`. -/
@[simp] theorem avoids123_one_iff (n : ℕ) : (1 : Equiv.Perm (Fin n)).Avoids123 ↔ n ≤ 2 := by
  rw [avoids123_def]
  exact ⟨fun h ↦ by by_contra! hgt; exact h ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, hgt⟩,
    Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
    Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩,
    fun hn ⟨i, j, k, hij, hjk, _, _⟩ ↦ by omega⟩
/-- Positive witness for `Avoids123` on the nontrivial group `Equiv.Perm (Fin 3)`. -/
theorem exists_avoids123_finThree : ∃ w : Equiv.Perm (Fin 3), w.Avoids123 :=
  ⟨Fin.revPerm, avoids123_revPerm 3⟩
/-- Negative witness for `Avoids123` on the nontrivial group `Equiv.Perm (Fin 3)`. -/
theorem exists_not_avoids123_finThree : ∃ w : Equiv.Perm (Fin 3), ¬ w.Avoids123 :=
  ⟨1, by rw [avoids123_one_iff]; omega⟩

/-- Position `j : Fin n` is a left-to-right minimum of `w` if `w j < w i` for all `i < j`. -/
def IsLRMin (w : Equiv.Perm (Fin n)) (j : Fin n) : Prop := ∀ i : Fin n, i < j → w j < w i
instance instDecidableIsLRMin (w : Equiv.Perm (Fin n)) (j : Fin n) : Decidable (w.IsLRMin j) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i < j → w j < w i))
theorem isLRMin_def (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w.IsLRMin j ↔ ∀ i : Fin n, i < j → w j < w i := Iff.rfl
/-- Finset of left-to-right minima of `w : Equiv.Perm (Fin n)`. -/
def lrMinFinset (w : Equiv.Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter (w.IsLRMin ·)
@[simp, grind =] theorem mem_lrMinFinset (w : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ lrMinFinset w ↔ w.IsLRMin j := by simp [lrMinFinset]
/-- Position `j : Fin n` is a right-to-left maximum of `w` if `w k < w j` for all `j < k`. -/
def IsRLMax (w : Equiv.Perm (Fin n)) (j : Fin n) : Prop := ∀ k : Fin n, j < k → w k < w j
instance instDecidableIsRLMax (w : Equiv.Perm (Fin n)) (j : Fin n) : Decidable (w.IsRLMax j) :=
  inferInstanceAs (Decidable (∀ k : Fin n, j < k → w k < w j))
theorem isRLMax_def (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w.IsRLMax j ↔ ∀ k : Fin n, j < k → w k < w j := Iff.rfl
/-- Finset of right-to-left maxima of `w : Equiv.Perm (Fin n)`. -/
def rlMaxFinset (w : Equiv.Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter (w.IsRLMax ·)
@[simp, grind =] theorem mem_rlMaxFinset (w : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ rlMaxFinset w ↔ w.IsRLMax j := by simp [rlMaxFinset]
/-- Position `j : Fin n` is an anti-fixed point of `w` if `w j = j.rev`. -/
def IsAntiFixedPt (w : Equiv.Perm (Fin n)) (j : Fin n) : Prop := w j = j.rev
instance instDecidableIsAntiFixedPt (w : Equiv.Perm (Fin n)) (j : Fin n) :
    Decidable (w.IsAntiFixedPt j) := inferInstanceAs (Decidable (w j = j.rev))
theorem isAntiFixedPt_def (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w.IsAntiFixedPt j ↔ w j = j.rev := Iff.rfl
theorem isAntiFixedPt_iff_add_add_one (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w.IsAntiFixedPt j ↔ (w j : ℕ) + (j : ℕ) + 1 = n := by
  rw [isAntiFixedPt_def, Fin.ext_iff, Fin.val_rev]; omega
/-- Finset of anti-fixed points of `w : Equiv.Perm (Fin n)`. -/
def antiFixedPtFinset (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (w.IsAntiFixedPt ·)
@[simp, grind =] theorem mem_antiFixedPtFinset (w : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ antiFixedPtFinset w ↔ w.IsAntiFixedPt j := by simp [antiFixedPtFinset]
/-- Finset of strict left-to-right minima (`lrMinFinset w \ rlMaxFinset w`). -/
def strictLRMinFinset (w : Equiv.Perm (Fin n)) : Finset (Fin n) := lrMinFinset w \ rlMaxFinset w
@[simp, grind =] theorem mem_strictLRMinFinset (w : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ strictLRMinFinset w ↔ w.IsLRMin j ∧ ¬ w.IsRLMax j := by simp [strictLRMinFinset]
/-- Finset of strict right-to-left maxima (`rlMaxFinset w \ lrMinFinset w`). -/
def strictRLMaxFinset (w : Equiv.Perm (Fin n)) : Finset (Fin n) := rlMaxFinset w \ lrMinFinset w
@[simp, grind =] theorem mem_strictRLMaxFinset (w : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ strictRLMaxFinset w ↔ w.IsRLMax j ∧ ¬ w.IsLRMin j := by simp [strictRLMaxFinset]

theorem isLRMin_zero (w : Equiv.Perm (Fin n)) (hn : 0 < n) : w.IsLRMin ⟨0, hn⟩ :=
  fun _ hi ↦ absurd (Fin.lt_def.mp hi) (Nat.not_lt_zero _)
theorem isLRMin_inv_zero (w : Equiv.Perm (Fin n)) (hn : 0 < n) : w.IsLRMin (w⁻¹ ⟨0, hn⟩) := by
  intro i hi; rw [inv_def, Equiv.apply_symm_apply]
  exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _))
    (fun h ↦ hi.ne (w.injective (by rw [← h]; simp)))
/-- `w` is strictly decreasing on its left-to-right minima. -/
theorem strictAntiOn_lrMinFinset (w : Equiv.Perm (Fin n)) :
    StrictAntiOn w (lrMinFinset w : Set (Fin n)) :=
  fun _ _ _ hb hab ↦ (mem_lrMinFinset w _).mp hb _ hab
/-- `w` is strictly decreasing on its right-to-left maxima. -/
theorem strictAntiOn_rlMaxFinset (w : Equiv.Perm (Fin n)) :
    StrictAntiOn w (rlMaxFinset w : Set (Fin n)) :=
  fun _ ha _ _ hab ↦ (mem_rlMaxFinset w _).mp ha _ hab
/-- Every position `j` is weakly preceded by a left-to-right minimum `i ≤ j` with `w i ≤ w j`. -/
theorem exists_lrMin_le_and_apply_le (w : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ i ∈ lrMinFinset w, i ≤ j ∧ w i ≤ w j := by
  obtain ⟨i, hiS, himin⟩ := (Iic j).exists_min_image w ⟨j, mem_Iic.mpr le_rfl⟩
  have hij : i ≤ j := mem_Iic.mp hiS
  exact ⟨i, (mem_lrMinFinset w i).mpr fun a hai ↦ lt_of_le_of_ne
    (himin a (mem_Iic.mpr (hai.le.trans hij))) (fun h ↦ hai.ne' (w.injective h)),
    hij, himin j (mem_Iic.mpr le_rfl)⟩
/-- Every left-to-right minimum `j` of any permutation `w` satisfies `w j ≤ j.rev`. -/
theorem IsLRMin.le_rev {w : Equiv.Perm (Fin n)} {j : Fin n} (hj : w.IsLRMin j) :
    w j ≤ j.rev := by
  have hsub : (Iio j).image w ⊆ Ioi (w j) := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨i, hi, rfl⟩; exact mem_Ioi.mpr (hj i (mem_Iio.mp hi))
  have hcard := (card_image_of_injective (Iio j) w.injective).symm.trans_le (card_le_card hsub)
  rw [Fin.card_Iio, Fin.card_Ioi] at hcard; rw [Fin.le_def, Fin.val_rev]; omega
private theorem isLRMin_revPerm_conj_iff (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (Fin.revPerm * w * Fin.revPerm).IsLRMin j.rev ↔ w.IsRLMax j :=
  ⟨fun h k hjk ↦ by simpa [Fin.rev_lt_rev] using h k.rev (Fin.rev_lt_rev.mpr hjk),
   fun h i hi ↦ by simpa [Fin.rev_lt_rev] using h i.rev (by simpa using Fin.rev_lt_rev.mpr hi)⟩
/-- Every right-to-left maximum `j` of any permutation `w` satisfies `j.rev ≤ w j`. -/
theorem IsRLMax.rev_le {w : Equiv.Perm (Fin n)} {j : Fin n} (hj : w.IsRLMax j) :
    j.rev ≤ w j := by
  have hle := ((isLRMin_revPerm_conj_iff w j).mpr hj).le_rev
  simp only [coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at hle
  exact Fin.rev_le_rev.mp (by simpa using hle)
@[simp, grind =] theorem isLRMin_inv_apply (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w⁻¹.IsLRMin (w j) ↔ w.IsLRMin j := by
  refine ⟨fun h i hij ↦ ?_, fun h k hk ↦ ?_⟩ <;> by_contra! hle
  · exact hij.not_gt (by simpa using h (w i) (lt_of_le_of_ne hle fun e ↦ hij.ne (w.injective e)))
  · have hlt : w⁻¹ k < j := lt_of_le_of_ne (by simpa using hle) fun e ↦ hk.ne (by rw [← e]; simp)
    exact hk.not_gt (by simpa using h (w⁻¹ k) hlt)
@[simp, grind =] theorem isRLMax_inv_apply (w : Equiv.Perm (Fin n)) (j : Fin n) :
    w⁻¹.IsRLMax (w j) ↔ w.IsRLMax j := by
  refine ⟨fun h k hjk ↦ ?_, fun h k hk ↦ ?_⟩ <;> by_contra! hle
  · exact hjk.not_gt (by simpa using h (w k) (lt_of_le_of_ne hle fun e ↦ hjk.ne (w.injective e)))
  · have hlt : j < w⁻¹ k := lt_of_le_of_ne (by simpa using hle) fun e ↦ hk.ne (by rw [e]; simp)
    exact hk.not_gt (by simpa using h (w⁻¹ k) hlt)
/-- Left-to-right minima of `w⁻¹` are the `w`-images of left-to-right minima of `w`. -/
theorem lrMinFinset_inv (w : Equiv.Perm (Fin n)) :
    lrMinFinset w⁻¹ = (lrMinFinset w).map w.toEmbedding := by
  ext k; simp only [mem_lrMinFinset, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hk ↦ ⟨w⁻¹ k, (isLRMin_inv_apply w _).mp (by simpa using hk),
      Equiv.apply_symm_apply w k⟩, fun ⟨j, hj, h⟩ ↦ h ▸ (isLRMin_inv_apply w j).mpr hj⟩
/-- Right-to-left maxima of `w⁻¹` are the `w`-images of right-to-left maxima of `w`. -/
theorem rlMaxFinset_inv (w : Equiv.Perm (Fin n)) :
    rlMaxFinset w⁻¹ = (rlMaxFinset w).map w.toEmbedding := by
  ext k; simp only [mem_rlMaxFinset, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hk ↦ ⟨w⁻¹ k, (isRLMax_inv_apply w _).mp (by simpa using hk),
      Equiv.apply_symm_apply w k⟩, fun ⟨j, hj, h⟩ ↦ h ▸ (isRLMax_inv_apply w j).mpr hj⟩
/-- Anti-fixed points of `w⁻¹` are the `Fin.revPerm`-images of anti-fixed points of `w`. -/
theorem antiFixedPtFinset_inv (w : Equiv.Perm (Fin n)) :
    antiFixedPtFinset w⁻¹ = (antiFixedPtFinset w).map Fin.revPerm.toEmbedding := by
  ext k; simp only [mem_antiFixedPtFinset, isAntiFixedPt_def, mem_map, Equiv.coe_toEmbedding,
    Fin.revPerm_apply]
  exact ⟨fun hk ↦ ⟨k.rev, by rw [Fin.rev_rev, ← hk, inv_def, Equiv.apply_symm_apply],
      Fin.rev_rev k⟩,
    fun ⟨j, hj, h⟩ ↦ by subst h; rw [Fin.rev_rev, ← hj, inv_def, Equiv.symm_apply_apply]⟩
/-- Strict left-to-right minima of `w⁻¹` are the `w`-images of those of `w`. -/
theorem strictLRMinFinset_inv (w : Equiv.Perm (Fin n)) :
    strictLRMinFinset w⁻¹ = (strictLRMinFinset w).map w.toEmbedding := by
  simp only [strictLRMinFinset, lrMinFinset_inv, rlMaxFinset_inv, Finset.map_sdiff]
/-- Strict right-to-left maxima of `w⁻¹` are the `w`-images of those of `w`. -/
theorem strictRLMaxFinset_inv (w : Equiv.Perm (Fin n)) :
    strictRLMaxFinset w⁻¹ = (strictRLMaxFinset w).map w.toEmbedding := by
  simp only [strictRLMaxFinset, lrMinFinset_inv, rlMaxFinset_inv, Finset.map_sdiff]

/-- In a `123`-avoiding permutation, every position is an LR-minimum or an RL-maximum. -/
theorem Avoids123.isLRMin_or_isRLMax {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) (j : Fin n) :
    w.IsLRMin j ∨ w.IsRLMax j := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩
  rw [isLRMin_def] at h1; rw [isRLMax_def] at h2; push Not at h1 h2
  rcases h1 with ⟨i, hij, hwij⟩; rcases h2 with ⟨k, hjk, hwjk⟩
  exact hw ⟨i, j, k, hij, hjk, lt_of_le_of_ne hwij (fun h ↦ hij.ne (w.injective h)),
    lt_of_le_of_ne hwjk (fun h ↦ hjk.ne (w.injective h))⟩
/-- **Anti-diagonal criterion for left-to-right minima**: in a `123`-avoiding permutation `w`,
position `j` is a left-to-right minimum if and only if `w j ≤ j.rev`. -/
theorem Avoids123.isLRMin_iff_le_rev {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) (j : Fin n) :
    w.IsLRMin j ↔ w j ≤ j.rev := by
  refine ⟨IsLRMin.le_rev, fun hle ↦ ?_⟩
  by_contra hnot; rw [isLRMin_def] at hnot; push Not at hnot; rcases hnot with ⟨i, hij, hwij⟩
  have hwi : w i < w j := lt_of_le_of_ne hwij fun h ↦ hij.ne (w.injective h)
  have hsub : (Ioi (w j)).image (w⁻¹ : Equiv.Perm (Fin n)) ⊆ (Iio j).erase i := fun k hk ↦ by
    rcases mem_image.mp hk with ⟨y, hy, rfl⟩; have hygt : w j < y := mem_Ioi.mp hy
    refine mem_erase.mpr ⟨fun hEq ↦ (hwi.trans hygt).ne (by rw [← hEq]; simp), mem_Iio.mpr ?_⟩
    by_contra! hjle; rcases eq_or_lt_of_le hjle with e | hjk
    · rw [e] at hygt; simp at hygt
    · exact hw ⟨i, j, w⁻¹ y, hij, hjk, hwi, by simpa using hygt⟩
  have hcard :=
    (card_image_of_injective (Ioi (w j)) w⁻¹.injective).symm.trans_le (card_le_card hsub)
  have hA : #((Iio j).erase i) + 1 = (j : ℕ) := by
    rw [card_erase_add_one (mem_Iio.mpr hij), Fin.card_Iio]
  rw [Fin.card_Ioi] at hcard; rw [Fin.le_def, Fin.val_rev] at hle; omega
/-- **Anti-diagonal criterion for right-to-left maxima**: in a `123`-avoiding permutation `w`,
position `j` is a right-to-left maximum if and only if `j.rev ≤ w j`. -/
theorem Avoids123.isRLMax_iff_rev_le {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) (j : Fin n) :
    w.IsRLMax j ↔ j.rev ≤ w j := by
  have hconj := hw.revPerm_conj.isLRMin_iff_le_rev j.rev
  rw [isLRMin_revPerm_conj_iff] at hconj
  simp only [coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at hconj
  rw [hconj]; exact ⟨fun h ↦ by simpa using Fin.rev_le_rev.mpr h,
    fun h ↦ by simpa using Fin.rev_le_rev.mpr h⟩
/-- In a `123`-avoiding permutation, `j` is an anti-fixed point iff it is both an LR-minimum and
an RL-maximum. -/
theorem Avoids123.isAntiFixedPt_iff {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) (j : Fin n) :
    w.IsAntiFixedPt j ↔ w.IsLRMin j ∧ w.IsRLMax j := by
  rw [isAntiFixedPt_def, hw.isLRMin_iff_le_rev, hw.isRLMax_iff_rev_le, le_antisymm_iff]
theorem Avoids123.mem_strictLRMinFinset_iff {w : Equiv.Perm (Fin n)} (hw : w.Avoids123)
    (j : Fin n) : j ∈ strictLRMinFinset w ↔ w j < j.rev := by
  rw [mem_strictLRMinFinset, hw.isLRMin_iff_le_rev, hw.isRLMax_iff_rev_le, not_le]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩
theorem Avoids123.mem_strictRLMaxFinset_iff {w : Equiv.Perm (Fin n)} (hw : w.Avoids123)
    (j : Fin n) : j ∈ strictRLMaxFinset w ↔ j.rev < w j := by
  rw [mem_strictRLMaxFinset, hw.isRLMax_iff_rev_le, hw.isLRMin_iff_le_rev, not_le]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩
theorem Avoids123.lrMinFinset_union_rlMaxFinset {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) :
    lrMinFinset w ∪ rlMaxFinset w = Finset.univ := by ext j; simp [hw.isLRMin_or_isRLMax j]
theorem Avoids123.lrMinFinset_inter_rlMaxFinset {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) :
    lrMinFinset w ∩ rlMaxFinset w = antiFixedPtFinset w := by ext j; simp [hw.isAntiFixedPt_iff]
theorem disjoint_strictLRMin_strictRLMax (w : Equiv.Perm (Fin n)) :
    _root_.Disjoint (strictLRMinFinset w) (strictRLMaxFinset w) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((mem_strictLRMinFinset w _).mp h1).2 ((mem_strictRLMaxFinset w _).mp h2).1
theorem Avoids123.disjoint_strictLRMin_antiFixedPt {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) :
    _root_.Disjoint (strictLRMinFinset w) (antiFixedPtFinset w) :=
  Finset.disjoint_left.mpr fun j h1 h2 ↦
    ((hw.mem_strictLRMinFinset_iff j).mp h1).ne ((mem_antiFixedPtFinset w j).mp h2)
theorem Avoids123.disjoint_strictRLMax_antiFixedPt {w : Equiv.Perm (Fin n)} (hw : w.Avoids123) :
    _root_.Disjoint (strictRLMaxFinset w) (antiFixedPtFinset w) :=
  Finset.disjoint_left.mpr fun j h1 h2 ↦
    ((hw.mem_strictRLMaxFinset_iff j).mp h1).ne' ((mem_antiFixedPtFinset w j).mp h2)
/-- For a `123`-avoiding permutation, `Finset.univ` is the union of `strictLRMinFinset w`,
`strictRLMaxFinset w`, and `antiFixedPtFinset w`. -/
theorem Avoids123.strictLRMin_union_strictRLMax_union_antiFixedPt {w : Equiv.Perm (Fin n)}
    (hw : w.Avoids123) :
    strictLRMinFinset w ∪ strictRLMaxFinset w ∪ antiFixedPtFinset w = Finset.univ := by
  ext j; simp only [mem_union, hw.mem_strictLRMinFinset_iff, hw.mem_strictRLMaxFinset_iff,
    mem_antiFixedPtFinset, isAntiFixedPt_def, mem_univ, iff_true]
  rcases lt_trichotomy (w j) j.rev with h | h | h <;> tauto

/-- A permutation avoids `123` iff it is strictly decreasing on the complement of its LR-minima. -/
theorem avoids123_iff_strictAntiOn_compl_lrMinFinset (w : Equiv.Perm (Fin n)) :
    w.Avoids123 ↔ StrictAntiOn w (lrMinFinset w : Set (Fin n))ᶜ := by
  refine ⟨fun hw a ha _ _ hab ↦
    (hw.isLRMin_or_isRLMax a).resolve_left (by simpa [Set.mem_compl_iff] using ha) _ hab,
    fun hanti ↦ ?_⟩
  rw [avoids123_def]; rintro ⟨i, j, k, hij, hjk, hwij, hwjk⟩
  exact hwjk.not_gt (hanti
    (by rw [Set.mem_compl_iff, mem_coe, mem_lrMinFinset]; exact fun h ↦ hwij.not_gt (h i hij))
    (by rw [Set.mem_compl_iff, mem_coe, mem_lrMinFinset]; exact fun h ↦ hwjk.not_gt (h j hjk)) hjk)
/-- A permutation avoids `123` iff `Fin n` splits into two subsets on each of which `w` is
strictly decreasing. -/
theorem avoids123_iff_exists_two_strictAntiOn (w : Equiv.Perm (Fin n)) :
    w.Avoids123 ↔ ∃ S : Set (Fin n), StrictAntiOn w S ∧ StrictAntiOn w Sᶜ := by
  refine ⟨fun hw ↦ ⟨_, strictAntiOn_lrMinFinset w,
    (avoids123_iff_strictAntiOn_compl_lrMinFinset w).mp hw⟩, fun ⟨S, hS, hSc⟩ ↦ ?_⟩
  rw [avoids123_def]; rintro ⟨i, j, k, hij, hjk, hwij, hwjk⟩
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · exact hwij.not_gt (hS hi hj hij)
  · by_cases hk : k ∈ S
    · exact (hwij.trans hwjk).not_gt (hS hi hk (hij.trans hjk))
    · exact hwjk.not_gt (hSc hj hk hjk)
  · by_cases hk : k ∈ S
    · exact hwjk.not_gt (hS hj hk hjk)
    · exact (hwij.trans hwjk).not_gt (hSc hi hk (hij.trans hjk))
  · exact hwij.not_gt (hSc hi hj hij)
private theorem eq_on_compl_of_strictAntiOn {w₁ w₂ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (heq : ∀ j ∈ S, w₁ j = w₂ j) (h1 : StrictAntiOn w₁ (S : Set (Fin n))ᶜ)
    (h2 : StrictAntiOn w₂ (S : Set (Fin n))ᶜ) : w₁ = w₂ := by
  have himg : Sᶜ.image w₁ = Sᶜ.image w₂ := by
    have hmem (w : Equiv.Perm (Fin n)) (y : Fin n) : y ∈ Sᶜ.image w ↔ y ∉ S.image w := by
      simp only [mem_image, mem_compl]
      exact ⟨fun ⟨_, hx, hxy⟩ ⟨_, hz, hzy⟩ ↦ hx (w.injective (hxy.trans hzy.symm) ▸ hz),
        fun hy ↦ ⟨w⁻¹ y, fun h ↦ hy ⟨w⁻¹ y, h, Equiv.apply_symm_apply w y⟩,
          Equiv.apply_symm_apply w y⟩⟩
    ext y; rw [hmem, hmem, image_congr heq]
  have hcard : #(Sᶜ.image w₁) = #Sᶜ := card_image_of_injective Sᶜ w₁.injective
  have hemb (w : Equiv.Perm (Fin n)) (hw : StrictAntiOn w (S : Set (Fin n))ᶜ)
      (hi : Sᶜ.image w = Sᶜ.image w₁) :
      (fun r : Fin #Sᶜ ↦ w (Sᶜ.orderEmbOfFin rfl r.rev)) = (Sᶜ.image w₁).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun r ↦ hi ▸ mem_image_of_mem w (Finset.orderEmbOfFin_mem Sᶜ rfl r.rev))
      (fun _ _ hab ↦ hw (mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl _))
        (mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl _))
        ((Sᶜ.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hab)))
  have hfun := (hemb w₁ h1 rfl).trans (hemb w₂ h2 himg.symm).symm
  ext j; by_cases hj : j ∈ S
  · exact congrArg Fin.val (heq j hj)
  · let r := (Sᶜ.orderIsoOfFin rfl).symm ⟨j, mem_compl.mpr hj⟩
    have hj_eq : Sᶜ.orderEmbOfFin rfl r.rev.rev = j := by
      rw [Fin.rev_rev, ← Finset.coe_orderIsoOfFin_apply]; simp [r]
    exact congrArg Fin.val (by simpa only [hj_eq] using congrFun hfun r.rev)
/-- A `123`-avoiding permutation is uniquely determined by its left-to-right minima and values on
them. -/
theorem Avoids123.eq_of_lrMinFinset_eq {w₁ w₂ : Equiv.Perm (Fin n)}
    (hw₁ : w₁.Avoids123) (hw₂ : w₂.Avoids123)
    (hS : lrMinFinset w₁ = lrMinFinset w₂) (heq : ∀ j ∈ lrMinFinset w₁, w₁ j = w₂ j) : w₁ = w₂ :=
  eq_on_compl_of_strictAntiOn heq ((avoids123_iff_strictAntiOn_compl_lrMinFinset w₁).mp hw₁)
    (by rw [hS]; exact (avoids123_iff_strictAntiOn_compl_lrMinFinset w₂).mp hw₂)
/-- A `123`-avoiding permutation is uniquely determined by its strict left-to-right minima and
values on them. -/
theorem Avoids123.eq_of_strictLRMin_eq {w₁ w₂ : Equiv.Perm (Fin n)}
    (hw₁ : w₁.Avoids123) (hw₂ : w₂.Avoids123)
    (hL : strictLRMinFinset w₁ = strictLRMinFinset w₂)
    (heq : ∀ j ∈ strictLRMinFinset w₁, w₁ j = w₂ j) : w₁ = w₂ := by
  have hcompl (w : Equiv.Perm (Fin n)) (hw : w.Avoids123) :
      (strictLRMinFinset w : Set (Fin n))ᶜ = (rlMaxFinset w : Set (Fin n)) := by
    ext j; simp only [Set.mem_compl_iff, mem_coe, mem_strictLRMinFinset, mem_rlMaxFinset]
    exact ⟨fun h ↦ by by_contra hn; exact h ⟨(hw.isLRMin_or_isRLMax j).resolve_right hn, hn⟩,
      fun hrl h ↦ h.2 hrl⟩
  exact eq_on_compl_of_strictAntiOn heq (hcompl w₁ hw₁ ▸ strictAntiOn_rlMaxFinset w₁)
    (by rw [hL, hcompl w₂ hw₂]; exact strictAntiOn_rlMaxFinset w₂)

end PatternAvoidance
end Equiv.Perm

/-! ### Dyck-word up-step sets, prefix height, peaks, height dominance, and NW relation -/

namespace DyckWord
section UpStepAndHeight

/-- Up-step index set of a Dyck word `p` of semilength `n` inside `Fin (2 * n)`. -/
def upStepFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i : Fin (2 * n) ↦
    p.toList[i.val]'(by rw [← p.two_mul_semilength_eq_length, hp]; exact i.isLt) = U
@[simp, grind =] theorem mem_upStepFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n)
    (i : Fin (2 * n)) : i ∈ p.upStepFinset hp ↔ p.toList[i.val]? = some U := by
  have hi : i.val < p.toList.length := by rw [← p.two_mul_semilength_eq_length, hp]; exact i.isLt
  simp [upStepFinset, List.getElem?_eq_getElem hi]
/-- A subset `I ⊆ Fin (2 * n)` is a Dyck up-step set if `#I = n` and every prefix of length
`k ≤ 2 * n` satisfies `k ≤ 2 * #(I.filter (·.val < k))`. -/
def IsDyckUpStepSet {n : ℕ} (I : Finset (Fin (2 * n))) : Prop :=
  #I = n ∧ ∀ k ≤ 2 * n, k ≤ 2 * #(I.filter fun i : Fin (2 * n) ↦ (i : ℕ) < k)
instance instDecidablePredIsDyckUpStepSet (n : ℕ) : DecidablePred (IsDyckUpStepSet (n := n)) :=
  fun I ↦ inferInstanceAs
    (Decidable (#I = n ∧ ∀ k ≤ 2 * n, k ≤ 2 * #(I.filter fun i : Fin (2 * n) ↦ (i : ℕ) < k)))
theorem isDyckUpStepSet_def {n : ℕ} (I : Finset (Fin (2 * n))) :
    IsDyckUpStepSet I ↔
      #I = n ∧ ∀ k ≤ 2 * n, k ≤ 2 * #(I.filter fun i : Fin (2 * n) ↦ (i : ℕ) < k) := Iff.rfl
private theorem list_eq_ofFn_getElem (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    p.toList = List.ofFn fun i : Fin (2 * n) ↦
      p.toList[i.val]'(by rw [← p.two_mul_semilength_eq_length, hp]; exact i.isLt) :=
  List.ext_getElem (by rw [List.length_ofFn, ← p.two_mul_semilength_eq_length, hp])
    fun _ _ _ ↦ by simp
@[simp, grind =] theorem card_upStepFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    #(p.upStepFinset hp) = n := by
  have hcount : (p.toList.take (2 * n)).count U = #(p.upStepFinset hp) := by
    conv_lhs => rw [list_eq_ofFn_getElem p hp, List.count_take_ofFn]
    congr 1; ext i; simp [upStepFinset]
  rw [← hcount, List.take_of_length_le (by rw [← p.two_mul_semilength_eq_length, hp])]; exact hp
theorem isDyckUpStepSet_upStepFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    IsDyckUpStepSet (p.upStepFinset hp) := by
  refine ⟨card_upStepFinset p hp, fun k hk ↦ ?_⟩
  have hcount : (p.toList.take k).count U =
      #((p.upStepFinset hp).filter fun i : Fin (2 * n) ↦ (i : ℕ) < k) := by
    conv_lhs => rw [list_eq_ofFn_getElem p hp, List.count_take_ofFn]
    congr 1; ext i; simp [upStepFinset, and_comm]
  have hsum := List.count_U_add_count_D (p.toList.take k)
  rw [List.length_take, ← p.two_mul_semilength_eq_length, hp, min_eq_left hk] at hsum
  have hle := p.count_D_le_count_U k; omega
/-- Construct a Dyck word of semilength `n` from a valid Dyck up-step set `I ⊆ Fin (2 * n)`. -/
def ofUpStepFinset {n : ℕ} (I : Finset (Fin (2 * n))) (hI : IsDyckUpStepSet I) :
    {p : DyckWord // p.semilength = n} :=
  let f : Fin (2 * n) → DyckStep := fun i ↦ if i ∈ I then U else D
  have hU : ∀ k, ((List.ofFn f).take k).count U =
      #(I.filter fun i : Fin (2 * n) ↦ (i : ℕ) < k) := fun k ↦ by
    rw [List.count_take_ofFn]; congr 1; ext i; simp [f, and_comm]
  have hUall : (List.ofFn f).count U = n := by
    have := hU (2 * n); rw [List.take_of_length_le (by simp)] at this
    rw [this, show I.filter (fun i : Fin (2 * n) ↦ (i : ℕ) < 2 * n) = I by ext i; simp, hI.1]
  ⟨⟨List.ofFn f, by
    have hsum := List.count_U_add_count_D (List.ofFn f)
    rw [List.length_ofFn, hUall] at hsum; omega,
    fun k ↦ by
      have hsum := List.count_U_add_count_D ((List.ofFn f).take k)
      rw [List.length_take, List.length_ofFn] at hsum
      have hle := hI.2 (min k (2 * n)) (min_le_right k (2 * n))
      rw [show I.filter (fun i : Fin (2 * n) ↦ (i : ℕ) < min k (2 * n)) =
          I.filter (fun i : Fin (2 * n) ↦ (i : ℕ) < k) by ext i; simp [lt_min_iff], ← hU k] at hle
      omega⟩, hUall⟩
/-- Equivalence between Dyck words of semilength `n` and Dyck up-step sets in `Fin (2 * n)`. -/
def equivDyckUpStepSet (n : ℕ) :
    {p : DyckWord // p.semilength = n} ≃ {I : Finset (Fin (2 * n)) // IsDyckUpStepSet I} where
  toFun p := ⟨p.val.upStepFinset p.property, isDyckUpStepSet_upStepFinset p.val p.property⟩
  invFun I := ofUpStepFinset I.val I.property
  left_inv p := by
    ext1; apply DyckWord.ext
    refine List.ext_getElem
      (by simp [ofUpStepFinset, ← p.val.two_mul_semilength_eq_length, p.property]) fun i _ hi₂ ↦ ?_
    simp only [ofUpStepFinset, List.getElem_ofFn, mem_upStepFinset, List.getElem?_eq_getElem hi₂]
    rcases DyckStep.dichotomy p.val.toList[i] with h | h <;> simp [h]
  right_inv I := by ext i; simp [ofUpStepFinset]
@[simp, grind =] theorem equivDyckUpStepSet_apply (n : ℕ) (p : {p : DyckWord // p.semilength = n}) :
    (equivDyckUpStepSet n p).val = p.val.upStepFinset p.property := (rfl)
@[simp, grind =] theorem equivDyckUpStepSet_symm_apply (n : ℕ)
    (I : {I : Finset (Fin (2 * n)) // IsDyckUpStepSet I}) :
    (equivDyckUpStepSet n).symm I = ofUpStepFinset I.val I.property := (rfl)
/-- Positive witness for `IsDyckUpStepSet` on `n = 2`. -/
theorem exists_isDyckUpStepSet_two : ∃ I : Finset (Fin (2 * 2)), IsDyckUpStepSet I :=
  ⟨{0, 1}, by rw [isDyckUpStepSet_def]; decide⟩
/-- Negative witness for `IsDyckUpStepSet` on `n = 2`. -/
theorem exists_not_isDyckUpStepSet_two : ∃ I : Finset (Fin (2 * 2)), ¬ IsDyckUpStepSet I :=
  ⟨{1, 3}, by rw [isDyckUpStepSet_def]; decide⟩

/-- Height of a Dyck word `p` after `k` steps (`count U - count D` on `p.toList.take k`). -/
def height (p : DyckWord) (k : ℕ) : ℕ := (p.toList.take k).count U - (p.toList.take k).count D
theorem height_def (p : DyckWord) (k : ℕ) :
    p.height k = (p.toList.take k).count U - (p.toList.take k).count D := (rfl)
theorem height_add_count_D (p : DyckWord) (k : ℕ) :
    p.height k + (p.toList.take k).count D = (p.toList.take k).count U :=
  Nat.sub_add_cancel (p.count_D_le_count_U k)
theorem two_mul_count_U_eq_height_add (p : DyckWord) (k : ℕ) :
    2 * (p.toList.take k).count U = p.height k + min k (2 * p.semilength) := by
  have hsum := List.count_U_add_count_D (p.toList.take k)
  rw [List.length_take, ← p.two_mul_semilength_eq_length] at hsum
  have hh := height_add_count_D p k; omega
@[simp, grind =] theorem height_zero (p : DyckWord) : p.height 0 = 0 := by simp [height]
theorem height_eq_zero_of_ge (p : DyckWord) {k : ℕ} (hk : 2 * p.semilength ≤ k) :
    p.height k = 0 := by
  rw [height, List.take_of_length_le (by rw [← p.two_mul_semilength_eq_length]; exact hk),
    p.count_U_eq_count_D, Nat.sub_self]
theorem height_two_mul_semilength (p : DyckWord) :
    p.height (2 * p.semilength) = 0 := height_eq_zero_of_ge p le_rfl
/-- Prefix `U`-count of `reflect p` plus complementary prefix `D`-count of `p` equals
`p.semilength`. -/
theorem count_U_take_reflect (p : DyckWord) (k : ℕ) :
    ((reflect p).toList.take k).count U + (p.toList.take (2 * p.semilength - k)).count D =
      p.semilength := by
  have hflip : ∀ l : List DyckStep, (l.map flip).count U = l.count D := fun l ↦ by
    induction l with | nil => rfl | cons s l ih => cases s <;> simp [ih]
  rw [toList_reflect, ← List.map_take, hflip, List.take_reverse, List.count_reverse,
    ← p.two_mul_semilength_eq_length]
  have htot := p.semilength_eq_count_D
  rw [← List.take_append_drop (2 * p.semilength - k) p.toList, List.count_append] at htot; omega
/-- Reflection symmetry of height: `(reflect p).height k = p.height (2 * p.semilength - k)`. -/
theorem height_reflect (p : DyckWord) {k : ℕ} (hk : k ≤ 2 * p.semilength) :
    (reflect p).height k = p.height (2 * p.semilength - k) := by
  have h1 := two_mul_count_U_eq_height_add (reflect p) k
  rw [semilength_reflect, min_eq_left hk] at h1
  have h2 := two_mul_count_U_eq_height_add p (2 * p.semilength - k)
  rw [min_eq_left (Nat.sub_le _ _)] at h2
  have := count_U_take_reflect p k; have := height_add_count_D p (2 * p.semilength - k); omega

/-- A Dyck word `p` has a peak at `0`-based index `k` if step `k` is `U` and step `k + 1` is `D`. -/
def IsPeak (p : DyckWord) (k : ℕ) : Prop := p.toList[k]? = some U ∧ p.toList[k + 1]? = some D
instance instDecidableIsPeak (p : DyckWord) (k : ℕ) : Decidable (p.IsPeak k) :=
  inferInstanceAs (Decidable (p.toList[k]? = some U ∧ p.toList[k + 1]? = some D))
theorem isPeak_def (p : DyckWord) (k : ℕ) :
    p.IsPeak k ↔ p.toList[k]? = some U ∧ p.toList[k + 1]? = some D := Iff.rfl
theorem IsPeak.add_one_lt_length {p : DyckWord} {k : ℕ} (hk : p.IsPeak k) :
    k + 1 < p.toList.length := by
  by_contra! hge; have hnone := List.getElem?_eq_none hge; rw [hk.2] at hnone; cases hnone
theorem isPeak_iff (p : DyckWord) (k : ℕ) :
    p.IsPeak k ↔ ∃ h : k + 1 < p.toList.length,
      p.toList[k]'(by omega) = U ∧ p.toList[k + 1]'h = D := by
  refine ⟨fun hk ↦ ?_, fun ⟨hlt, h1, h2⟩ ↦ ⟨by rw [List.getElem?_eq_getElem (by omega), h1],
    by rw [List.getElem?_eq_getElem hlt, h2]⟩⟩
  have hlt := hk.add_one_lt_length
  exact ⟨hlt, Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hk.1]),
    Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hk.2])⟩
/-- The height `p.height (k + 1)` at any peak `k` of `p` is strictly positive. -/
theorem IsPeak.height_pos {p : DyckWord} {k : ℕ} (hk : p.IsPeak k) : 0 < p.height (k + 1) := by
  have h1 : (p.toList.take (k + 1)).count U = (p.toList.take k).count U + 1 := by
    rw [List.take_add_one, List.count_append, hk.1]; simp
  have h2 : (p.toList.take (k + 1)).count D = (p.toList.take k).count D := by
    rw [List.take_add_one, List.count_append, hk.1]; simp
  have hle := p.count_D_le_count_U k; rw [height_def, h1, h2]; omega
/-- Finset of all peak indices of a Dyck word `p`. -/
def peakFinset (p : DyckWord) : Finset ℕ := (Finset.range (2 * p.semilength)).filter (p.IsPeak ·)
@[simp, grind =] theorem mem_peakFinset (p : DyckWord) (k : ℕ) :
    k ∈ p.peakFinset ↔ p.IsPeak k := by
  simp only [peakFinset, mem_filter, mem_range, and_iff_right_iff_imp]
  intro hk; have hlt := hk.add_one_lt_length; rw [← p.two_mul_semilength_eq_length] at hlt; omega
/-- Peak symmetry under `DyckWord.reflect`. -/
theorem isPeak_reflect_iff (p : DyckWord) {k : ℕ} (hk : k + 1 < 2 * p.semilength) :
    (reflect p).IsPeak k ↔ p.IsPeak (2 * p.semilength - 2 - k) := by
  have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  have hlenR : (reflect p).toList.length = 2 * p.semilength := by
    rw [← (reflect p).two_mul_semilength_eq_length, semilength_reflect]
  have hget (m) (hm : m < 2 * p.semilength) : (reflect p).toList[m]'(by omega) =
      flip (p.toList[2 * p.semilength - 1 - m]'(by omega)) := by
    simp only [toList_reflect, List.getElem_map, List.getElem_reverse]; congr 2; omega
  rw [isPeak_iff, isPeak_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by omega, ?_, ?_⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, ?_, ?_⟩⟩
  · rw [hget (k + 1) hk, flip_eq_D_iff] at h2
    simpa only [show 2 * p.semilength - 2 - k = 2 * p.semilength - 1 - (k + 1) by omega] using h2
  · rw [hget k (by omega), flip_eq_U_iff] at h1
    simpa only [show 2 * p.semilength - 2 - k + 1 = 2 * p.semilength - 1 - k by omega] using h1
  · rw [hget k (by omega), flip_eq_U_iff]
    simpa only [show 2 * p.semilength - 1 - k = 2 * p.semilength - 2 - k + 1 by omega] using h2
  · rw [hget (k + 1) hk, flip_eq_D_iff]
    simpa only [show 2 * p.semilength - 1 - (k + 1) = 2 * p.semilength - 2 - k by omega] using h1
/-- Positive witness for `DyckWord.IsPeak`. -/
theorem exists_isPeak_two : ∃ p : DyckWord, p.semilength = 2 ∧ p.IsPeak 1 :=
  ⟨nest (nest 0), by simp, by rw [isPeak_def]; decide⟩
/-- Negative witness for `DyckWord.IsPeak`. -/
theorem exists_not_isPeak_two : ∃ p : DyckWord, p.semilength = 2 ∧ ¬ p.IsPeak 0 :=
  ⟨nest (nest 0), by simp, by rw [isPeak_def]; decide⟩

/-- Height-dominance partial order on Dyck words of equal semilength. -/
def HeightLe (p₁ p₂ : DyckWord) : Prop :=
  p₁.semilength = p₂.semilength ∧ ∀ k, p₁.height k ≤ p₂.height k
theorem heightLe_def (p₁ p₂ : DyckWord) :
    p₁.HeightLe p₂ ↔ p₁.semilength = p₂.semilength ∧ ∀ k, p₁.height k ≤ p₂.height k := Iff.rfl
theorem heightLe_refl (p : DyckWord) : p.HeightLe p := ⟨rfl, fun _ ↦ le_rfl⟩
theorem heightLe_trans {p₁ p₂ p₃ : DyckWord} (h12 : p₁.HeightLe p₂) (h23 : p₂.HeightLe p₃) :
    p₁.HeightLe p₃ := ⟨h12.1.trans h23.1, fun k ↦ (h12.2 k).trans (h23.2 k)⟩
theorem heightLe_iff_count_U_le {p₁ p₂ : DyckWord} (hsemi : p₁.semilength = p₂.semilength) :
    p₁.HeightLe p₂ ↔ ∀ k, (p₁.toList.take k).count U ≤ (p₂.toList.take k).count U := by
  rw [heightLe_def, and_iff_right hsemi]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;>
    have h1 := two_mul_count_U_eq_height_add p₁ k <;>
    have h2 := two_mul_count_U_eq_height_add p₂ k <;> have hk := h k <;> omega
theorem heightLe_antisymm {p₁ p₂ : DyckWord} (h12 : p₁.HeightLe p₂) (h21 : p₂.HeightLe p₁) :
    p₁ = p₂ := by
  have hcount : ∀ k, (p₁.toList.take k).count U = (p₂.toList.take k).count U := fun k ↦
    le_antisymm ((heightLe_iff_count_U_le h12.1).mp h12 k)
      ((heightLe_iff_count_U_le h21.1).mp h21 k)
  refine DyckWord.ext (List.ext_getElem
    (by rw [← p₁.two_mul_semilength_eq_length, ← p₂.two_mul_semilength_eq_length, h12.1])
    fun k hk₁ hk₂ ↦ ?_)
  have hstep := hcount (k + 1)
  rw [List.take_add_one, List.take_add_one, List.count_append, List.count_append, hcount k,
    List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] at hstep
  rcases DyckStep.dichotomy p₁.toList[k] with h1 | h1 <;>
    rcases DyckStep.dichotomy p₂.toList[k] with h2 | h2 <;> simp_all
@[simp, grind =] theorem heightLe_reflect_iff (p₁ p₂ : DyckWord) :
    (reflect p₁).HeightLe (reflect p₂) ↔ p₁.HeightLe p₂ := by
  have hfwd : ∀ q₁ q₂ : DyckWord, q₁.HeightLe q₂ → (reflect q₁).HeightLe (reflect q₂) := by
    rintro q₁ q₂ ⟨hsemi, h⟩; refine ⟨by simp [hsemi], fun k ↦ ?_⟩
    by_cases hk : k ≤ 2 * q₁.semilength
    · rw [height_reflect q₁ hk, height_reflect q₂ (by omega), hsemi]; exact h _
    · rw [height_eq_zero_of_ge (reflect q₁) (by rw [semilength_reflect]; omega)]
      exact Nat.zero_le _
  exact ⟨fun h ↦ by simpa only [reflect_reflect] using hfwd _ _ h, hfwd p₁ p₂⟩
private theorem count_take_mono (s : DyckStep) (l : List DyckStep) {a b : ℕ} (hab : a ≤ b) :
    (l.take a).count s ≤ (l.take b).count s := by
  have h1 := List.take_append_drop a (l.take b); rw [List.take_take, min_eq_left hab] at h1
  rw [← h1, List.count_append]; exact Nat.le_add_right _ _
private theorem count_U_take_le_add (l : List DyckStep) {a b : ℕ} (hab : a ≤ b) :
    (l.take b).count U ≤ (l.take a).count U + (b - a) := by
  have h1 := List.take_append_drop a (l.take b); rw [List.take_take, min_eq_left hab] at h1
  rw [← h1, List.count_append]
  exact Nat.add_le_add_left (List.count_le_length.trans
    (by rw [List.length_drop, List.length_take]; omega)) _
private theorem count_U_take_eq_of_forall_eq (l : List DyckStep) (s : DyckStep) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ l.length) (hs : ∀ r (hr : r < l.length), a ≤ r → r < b → l[r]'hr = s) :
    (l.take b).count U = (l.take a).count U + if s = U then b - a else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.take_add_one, List.count_append,
      List.getElem?_eq_getElem (by omega), hs (a + d) (by omega) (Nat.le_add_right _ _) (by omega)]
    have ih' := ih (Nat.le_add_right a d) (by omega) (fun r hr h1 h2 ↦ hs r hr h1 (by omega))
    cases s <;> simp at ih' ⊢ <;> omega
private theorem exists_peak_between (p : DyckWord) {a b : ℕ} (hab : a < b)
    (hb : b < p.toList.length) (haU : p.toList[a]? = some U) (hbD : p.toList[b]? = some D) :
    ∃ k, a ≤ k ∧ k < b ∧ p.IsPeak k := by
  classical
  have hex : ∃ m, a < m ∧ m ≤ b ∧ p.toList[m]? = some D := ⟨b, hab, le_rfl, hbD⟩
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex - 1, by omega, by omega, ?_,
    by rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hm.2.2⟩
  by_cases hprev : Nat.find hex - 1 = a
  · rwa [hprev]
  · have hlt : Nat.find hex - 1 < p.toList.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some ((DyckStep.dichotomy _).resolve_right fun hD ↦ Nat.find_min hex
      (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨by omega, by omega, by rw [List.getElem?_eq_getElem hlt, hD]⟩)
/-- **Peak criterion for height dominance**: for two Dyck words `p₁, p₂` of equal semilength,
`p₁.HeightLe p₂` holds iff `p₁.height (k + 1) ≤ p₂.height (k + 1)` at every peak `k` of `p₁`. -/
theorem heightLe_iff_forall_isPeak {p₁ p₂ : DyckWord} (hsemi : p₁.semilength = p₂.semilength) :
    p₁.HeightLe p₂ ↔ ∀ k ∈ p₁.peakFinset, p₁.height (k + 1) ≤ p₂.height (k + 1) := by
  refine ⟨fun h k _ ↦ h.2 (k + 1), fun hpeaks ↦ ?_⟩
  have hpeakU : ∀ k, p₁.IsPeak k →
      (p₁.toList.take (k + 1)).count U ≤ (p₂.toList.take (k + 1)).count U := fun k hk ↦ by
    have := two_mul_count_U_eq_height_add p₁ (k + 1)
    have := two_mul_count_U_eq_height_add p₂ (k + 1)
    have := hpeaks k ((mem_peakFinset p₁ k).mpr hk); omega
  rw [heightLe_iff_count_U_le hsemi]; intro t
  by_cases h0 : p₁ = 0
  · subst h0; have : p₂ = 0 := toList_eq_nil.mp (List.length_eq_zero_iff.mp
      (by rw [← p₂.two_mul_semilength_eq_length, ← hsemi]; simp)); subst this; simp
  have hne_nil : p₁.toList ≠ [] := toList_ne_nil.mpr h0
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases htge : 2 * p₁.semilength ≤ t
  · rw [List.take_of_length_le (by rw [← p₁.two_mul_semilength_eq_length]; exact htge),
      List.take_of_length_le (by rw [← p₂.two_mul_semilength_eq_length, ← hsemi]; exact htge)]
    change p₁.semilength ≤ p₂.semilength; omega
  push Not at htge; have htlen : t < p₁.toList.length := by rwa [← p₁.two_mul_semilength_eq_length]
  rcases DyckStep.dichotomy p₁.toList[t] with hU | hD
  · have hlast : p₁.toList[p₁.toList.length - 1]? = some D := by
      rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne_nil,
        p₁.getLast_eq_D hne_nil]
    have htlt : t < p₁.toList.length - 1 := by
      by_contra! hle; have hEq : t = p₁.toList.length - 1 := by omega
      rw [← hEq, List.getElem?_eq_getElem htlen, hU] at hlast; cases hlast
    classical
    have hex : ∃ m, t < m ∧ m < p₁.toList.length ∧ p₁.toList[m]? = some D :=
      ⟨p₁.toList.length - 1, htlt, by omega, hlast⟩
    have hm := Nat.find_spec hex
    have hmin : ∀ r (hr : r < p₁.toList.length), t ≤ r → r < Nat.find hex →
        p₁.toList[r]'hr = U := fun r hr hr1 hr2 ↦ (eq_or_lt_of_le hr1).elim (fun e ↦ e ▸ hU)
      fun hlt ↦ (DyckStep.dichotomy _).resolve_right fun hrD ↦
        Nat.find_min hex hr2 ⟨hlt, hr, by rw [List.getElem?_eq_getElem hr, hrD]⟩
    have hp : p₁.IsPeak (Nat.find hex - 1) :=
      ⟨by rw [List.getElem?_eq_getElem (by omega), hmin _ (by omega) (by omega) (by omega)],
        by rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hm.2.2⟩
    have h1 := count_U_take_eq_of_forall_eq p₁.toList U (a := t) (b := Nat.find hex)
      (by omega) (by omega) hmin
    have h2 := count_U_take_le_add p₂.toList (a := t) (b := Nat.find hex) (by omega)
    have h3 := hpeakU (Nat.find hex - 1) hp
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h3; simp at h1; omega
  · set F := (Finset.range t).filter (fun r ↦ p₁.toList[r]? = some U)
    have hne : F.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by
      rw [List.getElem?_eq_getElem (by omega), ← List.head_eq_getElem_zero hne_nil,
        p₁.head_eq_U hne_nil]⟩⟩
    have hk_mem := Finset.max'_mem F hne
    have hkt : F.max' hne < t := mem_range.mp (mem_filter.mp hk_mem).1
    have hallD : ∀ r (hr : r < p₁.toList.length), F.max' hne + 1 ≤ r → r < t + 1 →
        p₁.toList[r]'hr = D := fun r hr hr1 hr2 ↦
      (eq_or_lt_of_le (Nat.lt_succ_iff.mp hr2)).elim (fun e ↦ e ▸ hD) fun hrt ↦
        (DyckStep.dichotomy _).resolve_left fun hrU ↦ by
          have := Finset.le_max' F r (mem_filter.mpr
            ⟨mem_range.mpr hrt, by rw [List.getElem?_eq_getElem hr, hrU]⟩); omega
    have hp : p₁.IsPeak (F.max' hne) := ⟨(mem_filter.mp hk_mem).2, by
      rw [List.getElem?_eq_getElem (by omega), hallD _ (by omega) le_rfl (by omega)]⟩
    have h1 := count_U_take_eq_of_forall_eq p₁.toList D (a := F.max' hne + 1) (b := t)
      (by omega) (by omega) (fun r hr h1 h2 ↦ hallD r hr h1 (by omega))
    have h2 := count_take_mono U p₂.toList (a := F.max' hne + 1) (b := t) (by omega)
    have h3 := hpeakU (F.max' hne) hp; simp at h1; omega
/-- Positive witness for `HeightLe` on semilength `2`: `UDUD` lies below `UUDD`. -/
theorem exists_heightLe_two :
    ∃ p₁ p₂ : DyckWord, p₁.semilength = 2 ∧ p₂.semilength = 2 ∧ p₁ ≠ p₂ ∧ p₁.HeightLe p₂ := by
  refine ⟨nest 0 + nest 0, nest (nest 0), by simp, by simp,
    fun h ↦ absurd (congrArg DyckWord.toList h) (by decide), ⟨by simp, fun k ↦ ?_⟩⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [height]; decide
  | _ + 5 => rw [height_eq_zero_of_ge (nest 0 + nest 0) (by simp)]; exact Nat.zero_le _
/-- Negative witness for `HeightLe` on semilength `2`: `UUDD` does not lie below `UDUD`. -/
theorem exists_not_heightLe_two :
    ∃ p₁ p₂ : DyckWord, p₁.semilength = 2 ∧ p₂.semilength = 2 ∧ ¬ p₁.HeightLe p₂ :=
  ⟨nest (nest 0), nest 0 + nest 0, by simp, by simp, fun h ↦ by
    have h2 := h.2 2
    have : (nest (nest 0)).height 2 = 2 ∧ (nest 0 + nest 0).height 2 = 0 := by
      simp only [height]; decide
    omega⟩
/-- A Dyck word `p` of semilength `n` lies weakly northwest of the graph of `w : Equiv.Perm (Fin n)`
if for every `j : Fin n`, after `w j + (n - j)` steps it has taken at least `n - j` `U` steps. -/
def LiesNWOfGraph (p : DyckWord) {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  p.semilength = n ∧ ∀ j : Fin n, n - (j : ℕ) ≤ (p.toList.take ((w j : ℕ) + (n - (j : ℕ)))).count U
theorem liesNWOfGraph_def (p : DyckWord) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    p.LiesNWOfGraph w ↔ p.semilength = n ∧
      ∀ j : Fin n, n - (j : ℕ) ≤ (p.toList.take ((w j : ℕ) + (n - (j : ℕ)))).count U := Iff.rfl
/-- Equivalent `D`-step formulation of `LiesNWOfGraph`. -/
theorem liesNWOfGraph_iff_count_D_le (p : DyckWord) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    p.LiesNWOfGraph w ↔ p.semilength = n ∧
      ∀ j : Fin n, (p.toList.take ((w j : ℕ) + (n - (j : ℕ)))).count D ≤ (w j : ℕ) := by
  rw [liesNWOfGraph_def]; refine and_congr_right fun hsemi ↦ forall_congr' fun j ↦ ?_
  have hsum := List.count_U_add_count_D (p.toList.take ((w j : ℕ) + (n - (j : ℕ))))
  rw [List.length_take, ← p.two_mul_semilength_eq_length, hsemi,
    min_eq_left (by have := j.isLt; have := (w j).isLt; omega)] at hsum; omega

end UpStepAndHeight
end DyckWord

/-! ### Krattenthaler's bijection and Catalan enumeration of 123-avoiding permutations -/

namespace Equiv.Perm
section Krattenthaler

private def nextFst (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => n
  | (i, _) :: _ => i
private theorem nextFst_nil (n : ℕ) : nextFst n [] = n := rfl
private theorem nextFst_cons (n i v : ℕ) (rest : List (ℕ × ℕ)) :
    nextFst n ((i, v) :: rest) = i := rfl
private def runLengthSteps (n : ℕ) : ℕ → List (ℕ × ℕ) → List DyckStep
  | _, [] => []
  | vPrev, (i, v) :: rest =>
      List.replicate (vPrev - v) U ++ List.replicate (nextFst n rest - i) D ++
        runLengthSteps n v rest
private def ValidRunSeq (n : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | vPrev, [] => vPrev = 0
  | vPrev, (i, v) :: rest => v < vPrev ∧ i < nextFst n rest ∧ vPrev + i ≤ n ∧ ValidRunSeq n v rest
private theorem ValidRunSeq.nextFst_le {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) : nextFst n ps ≤ n := by
  induction ps generalizing vPrev with
  | nil => exact le_rfl
  | cons _ _ ih => exact hv.2.1.le.trans (ih hv.2.2.2)
private theorem ValidRunSeq.mem_lt {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) {q : ℕ × ℕ} (hq : q ∈ ps) :
    q.1 < n ∧ q.2 < vPrev ∧ nextFst n ps ≤ q.1 := by
  induction ps generalizing vPrev with
  | nil => cases hq
  | cons _ _ ih =>
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact ⟨hv.2.1.trans_le hv.2.2.2.nextFst_le, hv.1, le_rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih hv.2.2.2 hmem; exact ⟨h1, h2.trans hv.1, hv.2.1.le.trans h3⟩
private theorem ValidRunSeq.add_nextFst_le {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) : vPrev + nextFst n ps ≤ n := by
  cases ps with
  | nil => simp only [ValidRunSeq] at hv; simp [nextFst_nil, hv]
  | cons _ _ => exact hv.2.2.1
private theorem count_U_runLengthSteps {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) : (runLengthSteps n vPrev ps).count U = vPrev := by
  induction ps generalizing vPrev with
  | nil => simp only [ValidRunSeq] at hv; simp [runLengthSteps, hv]
  | cons _ _ ih =>
    simp only [runLengthSteps, List.count_append, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, reduceCtorEq, beq_iff_eq, ih hv.2.2.2]; have := hv.1; omega
private theorem count_D_runLengthSteps {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) : (runLengthSteps n vPrev ps).count D = n - nextFst n ps := by
  induction ps generalizing vPrev with
  | nil => simp [runLengthSteps, nextFst_nil]
  | cons p _ ih =>
    rcases p with ⟨i, v⟩; have hle := hv.2.2.2.nextFst_le
    simp only [runLengthSteps, nextFst_cons, List.count_append, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq, ih hv.2.2.2]; have := hv.2.1; omega
private theorem count_D_le_count_U_runLengthSteps {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) (t : ℕ) :
    nextFst n ps + ((runLengthSteps n vPrev ps).take t).count D ≤
      (n - vPrev) + ((runLengthSteps n vPrev ps).take t).count U := by
  induction ps generalizing vPrev t with
  | nil => simp only [ValidRunSeq] at hv; simp [runLengthSteps, nextFst_nil, hv]
  | cons p rest ih =>
    rcases p with ⟨i, v⟩; rcases hv with ⟨hv1, hi, hle, hrest⟩; have hle2 := hrest.add_nextFst_le
    simp only [runLengthSteps, nextFst_cons, List.append_assoc, List.take_append,
      List.take_replicate, List.length_replicate, List.count_append, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq]
    by_cases h1 : t ≤ vPrev - v
    · simp only [Nat.sub_eq_zero_of_le h1, Nat.zero_sub, List.take_zero, List.count_nil,
        Nat.min_eq_left h1]; omega
    · by_cases h2 : t - (vPrev - v) ≤ nextFst n rest - i
      · simp only [Nat.sub_eq_zero_of_le h2, List.take_zero, List.count_nil]; omega
      · have := ih hrest (t - (vPrev - v) - (nextFst n rest - i)); omega

private theorem isPeak_runLengthSteps_iff {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) (k : ℕ) :
    ((runLengthSteps n vPrev ps)[k]? = some U ∧ (runLengthSteps n vPrev ps)[k + 1]? = some D) ↔
      ∃ p ∈ ps, k + (n - vPrev) + nextFst n ps = (n - 1 - p.2) + p.1 := by
  induction ps generalizing vPrev k with
  | nil => simp [runLengthSteps]
  | cons p₁ rest ih =>
    rcases p₁ with ⟨i, v⟩; rcases hv with ⟨hv1, hi, hle, hrest⟩
    set a := vPrev - v; set b := nextFst n rest - i; set l' := runLengthSteps n v rest
    have hlab : (List.replicate a U ++ List.replicate b D).length = a + b := by simp
    have hgetU : ∀ m < a, (List.replicate a U ++ List.replicate b D ++ l')[m]? = some U :=
      fun m hm ↦ by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hm]), List.getElem?_replicate]
        simp [hm]
    have hgetD : ∀ m, a ≤ m → m < a + b →
        (List.replicate a U ++ List.replicate b D ++ l')[m]? = some D := fun m h1 h2 ↦ by
      rw [List.append_assoc, List.getElem?_append_right (by simp [h1]), List.length_replicate,
        List.getElem?_append_left (by simp only [List.length_replicate]; omega),
        List.getElem?_replicate]; simp [show m - a < b by omega]
    simp only [runLengthSteps, nextFst_cons]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨p, hp, hpk⟩ ↦ ?_⟩
    · by_cases hlt : k < a
      · have hk_eq : k = a - 1 := by
          by_contra hne; rw [hgetU (k + 1) (by omega)] at h2; cases h2
        exact ⟨(i, v), List.mem_cons_self .., by omega⟩
      · by_cases hmid : k < a + b
        · rw [hgetD k (by omega) hmid] at h1; cases h1
        · rw [List.getElem?_append_right (by rw [hlab]; omega), hlab] at h1 h2
          rw [show k + 1 - (a + b) = k - (a + b) + 1 by omega] at h2
          obtain ⟨p, hp, hpk⟩ := (ih hrest (k - (a + b))).mp ⟨h1, h2⟩
          exact ⟨p, List.mem_cons_of_mem _ hp, by omega⟩
    · rcases List.mem_cons.mp hp with rfl | hmem
      · have hk_eq : k = a - 1 := by omega
        subst hk_eq; exact ⟨hgetU _ (by omega), hgetD _ (by omega) (by omega)⟩
      · obtain ⟨_, hlt_v, hge_i⟩ := hrest.mem_lt hmem; have hle2 := hrest.add_nextFst_le
        have hkab : a + b ≤ k := by omega
        obtain ⟨h1', h2'⟩ := (ih hrest (k - (a + b))).mpr ⟨p, hmem, by omega⟩
        exact ⟨by rw [List.getElem?_append_right (by rw [hlab]; omega), hlab]; exact h1',
          by rw [List.getElem?_append_right (by rw [hlab]; omega), hlab,
               show k + 1 - (a + b) = k - (a + b) + 1 by omega]; exact h2'⟩
private theorem counts_at_peak_runLengthSteps {n vPrev : ℕ} {ps : List (ℕ × ℕ)}
    (hv : ValidRunSeq n vPrev ps) {p : ℕ × ℕ} (hp : p ∈ ps)
    {k : ℕ} (hk : k + (n - vPrev) + nextFst n ps = (n - 1 - p.2) + p.1) :
    (n - vPrev) + ((runLengthSteps n vPrev ps).take (k + 1)).count U = n - p.2 ∧
      nextFst n ps + ((runLengthSteps n vPrev ps).take (k + 1)).count D = p.1 := by
  induction ps generalizing vPrev k with
  | nil => cases hp
  | cons p₁ rest ih =>
    rcases p₁ with ⟨i, v⟩; rcases hv with ⟨hv1, hi, hle, hrest⟩
    simp only [runLengthSteps, nextFst_cons, List.append_assoc, List.take_append,
      List.take_replicate, List.length_replicate, List.count_append, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq] at hk ⊢
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hk1 : k + 1 = vPrev - v := by omega
      simp only [hk1, Nat.sub_self, Nat.zero_sub, List.take_zero, List.count_nil, min_self]; omega
    · obtain ⟨_, hlt_v, hge_i⟩ := hrest.mem_lt hmem; have hle2 := hrest.add_nextFst_le
      have hkab : (vPrev - v) + (nextFst n rest - i) ≤ k := by omega
      have hih := ih hrest hmem (k := k - ((vPrev - v) + (nextFst n rest - i))) (by omega)
      rw [show k + 1 - (vPrev - v) - (nextFst n rest - i) =
        k - ((vPrev - v) + (nextFst n rest - i)) + 1 by omega]; omega
private def lrMinPairs {n : ℕ} (w : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  ((lrMinFinset w).sort (· ≤ ·)).map fun j : Fin n ↦ ((j : ℕ), (w j : ℕ))
private theorem valley_ineq_of_adj_lrMin {n : ℕ} (w : Equiv.Perm (Fin n))
    {i₁ i₂ : Fin n} (h1 : i₁ ∈ lrMinFinset w)
    (hadj : ∀ j ∈ lrMinFinset w, i₁ < j → i₂ ≤ j) : (w i₁ : ℕ) + (i₂ : ℕ) ≤ n := by
  have hsub : (Iio i₂).image w ⊆ Ici (w i₁) := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba, hwba⟩ := exists_lrMin_le_and_apply_le w a
    have hbi1 : b ≤ i₁ := by
      by_contra! hgt; exact (hadj b hb hgt).not_gt (hba.trans_lt (mem_Iio.mp ha))
    exact mem_Ici.mpr ((eq_or_lt_of_le hbi1).elim (fun e ↦ e ▸ hwba)
      fun hlt ↦ (strictAntiOn_lrMinFinset w hb h1 hlt).le.trans hwba)
  have hcard := (card_image_of_injective (Iio i₂) w.injective).symm.trans_le (card_le_card hsub)
  rw [Fin.card_Iio, Fin.card_Ici] at hcard; omega
private theorem validRunSeq_lrMinPairs {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ValidRunSeq n n (lrMinPairs w) := by
  set L := (lrMinFinset w).sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := (lrMinFinset w).sortedLT_sort.pairwise
  have hmemL : ∀ j : Fin n, j ∈ L ↔ j ∈ lrMinFinset w := fun _ ↦ Finset.mem_sort (· ≤ ·)
  have hlast : ∀ l₁ x, l₁ ++ [x] = L → (w x : ℕ) = 0 := fun l₁ x hL ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x
    have hinv0 := (hmemL _).mpr ((mem_lrMinFinset w _).mpr (isLRMin_inv_zero w hn))
    have hxL : x ∈ L := hL ▸ List.mem_append_right _ (List.mem_singleton_self _)
    rw [← hL] at hinv0 hsorted
    have hle : w⁻¹ ⟨0, hn⟩ ≤ x := (List.mem_append.mp hinv0).elim
      (fun h ↦ ((List.pairwise_append.mp hsorted).2.2 _ h x (List.mem_singleton_self _)).le)
      (fun h ↦ (List.mem_singleton.mp h).le)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hlt' := strictAntiOn_lrMinFinset w ((mem_lrMinFinset w _).mpr (isLRMin_inv_zero w hn))
        ((hmemL _).mp hxL) hlt
      rw [inv_def, Equiv.apply_symm_apply] at hlt'
      exact absurd (Fin.lt_def.mp hlt') (Nat.not_lt_zero _)
  have haux : ∀ (vPrev : ℕ) (xs : List (Fin n)), (∃ l₁, l₁ ++ xs = L) →
      (∀ x ∈ xs, (w x : ℕ) < vPrev) → (xs = [] → vPrev = 0) →
      (∀ x, xs.head? = some x → vPrev + (x : ℕ) ≤ n) →
      ValidRunSeq n vPrev (xs.map fun j : Fin n ↦ ((j : ℕ), (w j : ℕ))) := by
    intro vPrev xs; induction xs generalizing vPrev with
    | nil => intro _ _ hnil _; exact hnil rfl
    | cons x₁ xs ih =>
      rintro ⟨l₁, hl⟩ hlt _ hhead
      have hpa := List.pairwise_append.mp (hl ▸ hsorted)
      have hsub : ∀ x ∈ x₁ :: xs, x ∈ lrMinFinset w := fun x hx ↦
        (hmemL x).mp (hl ▸ List.mem_append_right _ hx)
      refine ⟨hlt x₁ (List.mem_cons_self ..), ?_, hhead x₁ rfl,
        ih (w x₁ : ℕ) ⟨l₁ ++ [x₁], by simpa [List.append_assoc] using hl⟩
          (fun x hx ↦ strictAntiOn_lrMinFinset w (hsub x₁ (List.mem_cons_self ..))
            (hsub x (List.mem_cons_of_mem _ hx)) ((List.pairwise_cons.mp hpa.2.1).1 x hx))
          (fun hnil ↦ hlast l₁ x₁ (hnil ▸ hl)) ?_⟩
      · cases xs with
        | nil => exact x₁.isLt
        | cons x₂ _ => exact (List.pairwise_cons.mp hpa.2.1).1 x₂ (List.mem_cons_self ..)
      · intro x hx; cases xs with
        | nil => cases hx
        | cons x₂ _ =>
          simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
          refine valley_ineq_of_adj_lrMin w (hsub x₁ (List.mem_cons_self ..)) fun j hj h1j ↦ ?_
          by_contra! hj2; have hjL := (hmemL j).mpr hj; rw [← hl] at hjL
          rcases List.mem_append.mp hjL with hl' | hr'
          · exact h1j.not_gt (hpa.2.2 j hl' x₁ (List.mem_cons_self ..))
          · rcases List.mem_cons.mp hr' with rfl | hr''
            · exact h1j.false
            · rcases List.mem_cons.mp hr'' with rfl | htail
              · exact hj2.false
              · exact hj2.not_gt
                  ((List.pairwise_cons.mp (List.pairwise_cons.mp hpa.2.1).2).1 j htail)
  refine haux n L ⟨[], rfl⟩ (fun x _ ↦ (w x).isLt) (fun hnil ↦ ?_) (fun x hx ↦ ?_)
  · by_contra h0
    have := (hmemL _).mpr ((mem_lrMinFinset w _).mpr (isLRMin_zero w (Nat.pos_of_ne_zero h0)))
    rw [hnil] at this; cases this
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x
    have h0L := (hmemL _).mpr ((mem_lrMinFinset w _).mpr (isLRMin_zero w hn))
    obtain ⟨ys, hL⟩ := List.head?_eq_some_iff.mp hx; rw [hL] at h0L hsorted
    rcases List.mem_cons.mp h0L with rfl | h0
    · simp
    · have h := (List.pairwise_cons.mp hsorted).1 ⟨0, hn⟩ h0
      exact absurd (Fin.lt_def.mp h) (Nat.not_lt_zero _)
private theorem nextFst_lrMinPairs {n : ℕ} (w : Equiv.Perm (Fin n)) :
    nextFst n (lrMinPairs w) = 0 := by
  by_cases h0 : n = 0
  · subst h0; have hv := validRunSeq_lrMinPairs w
    cases hps : lrMinPairs w with
    | nil => rfl | cons _ _ => rw [hps] at hv; exact absurd hv.1 (Nat.not_lt_zero _)
  · have hmem : ((0 : ℕ), (w ⟨0, Nat.pos_of_ne_zero h0⟩ : ℕ)) ∈ lrMinPairs w :=
      List.mem_map.mpr ⟨⟨0, Nat.pos_of_ne_zero h0⟩, (Finset.mem_sort (· ≤ ·)).mpr
        ((mem_lrMinFinset w _).mpr (isLRMin_zero w (Nat.pos_of_ne_zero h0))), rfl⟩
    exact Nat.eq_zero_of_le_zero ((validRunSeq_lrMinPairs w).mem_lt hmem).2.2
/-- **Krattenthaler's Dyck word** of `w : Equiv.Perm (Fin n)`: if `i₁ < ⋯ < iₖ` are the
left-to-right minima of `w`, then `krattenthalerDyckWord w` is the Dyck word of semilength `n`
given by `U^(n - w i₁) D^(i₂ - i₁) U^(w i₁ - w i₂) D^(i₃ - i₂) ⋯ U^(w i_{k-1} - w iₖ) D^(n - iₖ)`.
-/
def krattenthalerDyckWord {n : ℕ} (w : Equiv.Perm (Fin n)) : {p : DyckWord // p.semilength = n} :=
  ⟨⟨runLengthSteps n n (lrMinPairs w), by
      rw [count_U_runLengthSteps (validRunSeq_lrMinPairs w),
        count_D_runLengthSteps (validRunSeq_lrMinPairs w), nextFst_lrMinPairs, Nat.sub_zero],
    fun t ↦ by simpa [nextFst_lrMinPairs] using
      count_D_le_count_U_runLengthSteps (validRunSeq_lrMinPairs w) t⟩,
    count_U_runLengthSteps (validRunSeq_lrMinPairs w)⟩
/-- Peak membership of `krattenthalerDyckWord w`: peaks are precisely `(n - 1 - w j) + j` for
left-to-right minima `j` of `w`. -/
theorem mem_peakFinset_krattenthalerDyckWord_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    k ∈ (krattenthalerDyckWord w).val.peakFinset ↔
      ∃ j ∈ lrMinFinset w, k = (n - 1 - (w j : ℕ)) + (j : ℕ) := by
  rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def]
  change ((runLengthSteps n n (lrMinPairs w))[k]? = some U ∧
    (runLengthSteps n n (lrMinPairs w))[k + 1]? = some D) ↔ _
  rw [isPeak_runLengthSteps_iff (validRunSeq_lrMinPairs w)]
  simp only [Nat.sub_self, nextFst_lrMinPairs, add_zero]
  exact ⟨fun ⟨_, hp, hk⟩ ↦ by
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩; exact ⟨j, (Finset.mem_sort (· ≤ ·)).mp hj, hk⟩,
    fun ⟨j, hj, hk⟩ ↦ ⟨((j : ℕ), (w j : ℕ)),
      List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr hj, rfl⟩, hk⟩⟩
private theorem counts_krattenthalerDyckWord_peak {n : ℕ} (w : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : w.IsLRMin j) :
    ((krattenthalerDyckWord w).val.toList.take ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1)).count U =
        n - (w j : ℕ) ∧
      ((krattenthalerDyckWord w).val.toList.take ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1)).count D =
        (j : ℕ) := by
  change ((runLengthSteps n n (lrMinPairs w)).take _).count U = _ ∧
    ((runLengthSteps n n (lrMinPairs w)).take _).count D = _
  have hmem : ((j : ℕ), (w j : ℕ)) ∈ lrMinPairs w :=
    List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr ((mem_lrMinFinset w j).mpr hj), rfl⟩
  simpa [nextFst_lrMinPairs] using counts_at_peak_runLengthSteps (validRunSeq_lrMinPairs w) hmem
    (k := (n - 1 - (w j : ℕ)) + (j : ℕ)) (by simp [nextFst_lrMinPairs])
/-- **Peak bijection**: `j ↦ (n - 1 - w j) + j` bijects `lrMinFinset w` onto the peaks of
`krattenthalerDyckWord w`. -/
noncomputable def krattenthalerPeakEquiv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    {j : Fin n // j ∈ lrMinFinset w} ≃ {k : ℕ // k ∈ (krattenthalerDyckWord w).val.peakFinset} :=
  Equiv.ofBijective
    (fun j ↦ ⟨(n - 1 - (w j.val : ℕ)) + (j.val : ℕ),
      (mem_peakFinset_krattenthalerDyckWord_iff w _).mpr ⟨j.val, j.property, rfl⟩⟩)
    ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h ↦ by
      have heq : (n - 1 - (w j₁ : ℕ)) + (j₁ : ℕ) = (n - 1 - (w j₂ : ℕ)) + (j₂ : ℕ) :=
        congrArg Subtype.val h
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := strictAntiOn_lrMinFinset w hj₁ hj₂ hlt; have := (w j₁).isLt; omega
      · rfl
      · have := strictAntiOn_lrMinFinset w hj₂ hj₁ hgt; have := (w j₂).isLt; omega,
     fun ⟨k, hk⟩ ↦ by
      obtain ⟨j, hj, rfl⟩ := (mem_peakFinset_krattenthalerDyckWord_iff w k).mp hk
      exact ⟨⟨j, hj⟩, rfl⟩⟩
@[simp, grind =] theorem krattenthalerPeakEquiv_apply {n : ℕ} (w : Equiv.Perm (Fin n))
    (j : {j : Fin n // j ∈ lrMinFinset w}) :
    (krattenthalerPeakEquiv w j).val = (n - 1 - (w j.val : ℕ)) + (j.val : ℕ) := (rfl)
/-- **Peak-height formula**: for every LR-minimum `j`, peak `(n - 1 - w j) + j` has height
`n - w j - j`. -/
theorem height_krattenthalerDyckWord_peak {n : ℕ} (w : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : w.IsLRMin j) :
    (krattenthalerDyckWord w).val.height ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1) =
      n - (w j : ℕ) - (j : ℕ) := by
  obtain ⟨hU, hD⟩ := counts_krattenthalerDyckWord_peak w hj; rw [DyckWord.height_def, hU, hD]
/-- Additive form of the peak-height formula: `height + w j + j = n` for every LR-minimum `j`. -/
theorem height_add_apply_add_eq_krattenthalerDyckWord {n : ℕ} (w : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : w.IsLRMin j) :
    (krattenthalerDyckWord w).val.height ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1) + (w j : ℕ) + (j : ℕ) =
      n := by
  rw [height_krattenthalerDyckWord_peak w hj]
  have hle := Fin.le_def.mp hj.le_rev; rw [Fin.val_rev] at hle; omega
/-- An LR-minimum `j` gives a peak of height `1` in `krattenthalerDyckWord w` iff `j` is an
anti-fixed point of `w`. -/
theorem height_krattenthalerDyckWord_peak_eq_one_iff {n : ℕ} (w : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : w.IsLRMin j) :
    (krattenthalerDyckWord w).val.height ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1) = 1 ↔
      w.IsAntiFixedPt j := by
  rw [isAntiFixedPt_iff_add_add_one]
  have := height_add_apply_add_eq_krattenthalerDyckWord w hj; omega
/-- Combined characterization for `123`-avoiding permutations: `j` is an LR-minimum iff
`(n - 1 - w j) + j` is a peak of `krattenthalerDyckWord w` with `height + w j + j = n`. -/
theorem Avoids123.isLRMin_iff_isPeak_and_height {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : w.Avoids123) (j : Fin n) :
    w.IsLRMin j ↔ (krattenthalerDyckWord w).val.IsPeak ((n - 1 - (w j : ℕ)) + (j : ℕ)) ∧
      (krattenthalerDyckWord w).val.height ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1) +
        (w j : ℕ) + (j : ℕ) = n := by
  refine ⟨fun hj ↦ ⟨(DyckWord.mem_peakFinset _ _).mp
    ((mem_peakFinset_krattenthalerDyckWord_iff w _).mpr ⟨j, (mem_lrMinFinset w j).mpr hj, rfl⟩),
    height_add_apply_add_eq_krattenthalerDyckWord w hj⟩, fun ⟨hpk, hsum⟩ ↦ ?_⟩
  have hpos := hpk.height_pos; rw [hw.isLRMin_iff_le_rev, Fin.le_def, Fin.val_rev]; omega
/-- **Geometric NW property**: `DyckWord.reflect (krattenthalerDyckWord w).1` lies weakly northwest
of the graph of `w`. -/
theorem liesNWOfGraph_reflect_krattenthalerDyckWord {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (reflect (krattenthalerDyckWord w).val).LiesNWOfGraph w := by
  have hsemi : (krattenthalerDyckWord w).val.semilength = n := (krattenthalerDyckWord w).property
  set q := reflect (krattenthalerDyckWord w).val
  refine ⟨by rw [semilength_reflect, hsemi], fun j ↦ ?_⟩
  obtain ⟨i, hi, hij, hwij⟩ := exists_lrMin_le_and_apply_le w j
  have hi_lr : w.IsLRMin i := (mem_lrMinFinset w i).mp hi
  have hle_i := Fin.le_def.mp hi_lr.le_rev; rw [Fin.val_rev] at hle_i
  set ki := (w i : ℕ) + (n - (i : ℕ)); set kj := (w j : ℕ) + (n - (j : ℕ))
  have hU_i : (q.toList.take ki).count U = n - (i : ℕ) := by
    have hcnt := DyckWord.count_U_take_reflect (krattenthalerDyckWord w).val ki
    rw [hsemi, show 2 * n - ki = (n - 1 - (w i : ℕ)) + (i : ℕ) + 1 by omega,
      (counts_krattenthalerDyckWord_peak w hi_lr).2] at hcnt
    exact Nat.eq_sub_of_add_eq hcnt
  by_cases hkk : ki ≤ kj
  · have := DyckWord.count_take_mono U q.toList hkk; have := Fin.le_def.mp hij; omega
  · push Not at hkk
    have hsi := List.count_U_add_count_D (q.toList.take ki)
    have hsj := List.count_U_add_count_D (q.toList.take kj)
    rw [List.length_take, ← DyckWord.two_mul_semilength_eq_length, semilength_reflect,
      hsemi, min_eq_left (by have := (w i).isLt; omega)] at hsi
    rw [List.length_take, ← DyckWord.two_mul_semilength_eq_length, semilength_reflect,
      hsemi, min_eq_left (by have := (w j).isLt; omega)] at hsj
    have := DyckWord.count_take_mono D q.toList hkk.le; have := Fin.le_def.mp hwij; omega
/-- **Geometric NW minimality**: `DyckWord.reflect (krattenthalerDyckWord w).1` is the minimum
Dyck word (under `DyckWord.HeightLe`) lying weakly northwest of the graph of `w`. -/
theorem reflect_krattenthalerDyckWord_heightLe_of_liesNWOfGraph {n : ℕ} (w : Equiv.Perm (Fin n))
    {p : DyckWord} (hp : p.LiesNWOfGraph w) :
    (reflect (krattenthalerDyckWord w).val).HeightLe p := by
  have hsemi : (krattenthalerDyckWord w).val.semilength = p.semilength :=
    (krattenthalerDyckWord w).property.trans hp.1.symm
  rw [← DyckWord.heightLe_reflect_iff, reflect_reflect,
    DyckWord.heightLe_iff_forall_isPeak (by rw [semilength_reflect, hsemi])]
  intro k hk; obtain ⟨j, hj, rfl⟩ := (mem_peakFinset_krattenthalerDyckWord_iff w k).mp hk
  have hj_lr : w.IsLRMin j := (mem_lrMinFinset w j).mp hj
  have hle_j := Fin.le_def.mp hj_lr.le_rev; rw [Fin.val_rev] at hle_j
  rw [height_krattenthalerDyckWord_peak w hj_lr, DyckWord.height_reflect p (by rw [hp.1]; omega),
    hp.1, show 2 * n - ((n - 1 - (w j : ℕ)) + (j : ℕ) + 1) = (w j : ℕ) + (n - (j : ℕ)) by omega]
  have h2U := DyckWord.two_mul_count_U_eq_height_add p ((w j : ℕ) + (n - (j : ℕ)))
  rw [hp.1, min_eq_left (by have := (w j).isLt; omega)] at h2U; have := hp.2 j; omega
/-- **Inversion-reflection intertwining**: `krattenthalerDyckWord w⁻¹` is `DyckWord.reflect` of
`krattenthalerDyckWord w`. -/
theorem krattenthalerDyckWord_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (krattenthalerDyckWord w⁻¹).val = reflect (krattenthalerDyckWord w).val := by
  have hle : ∀ (u : Equiv.Perm (Fin n)),
      (krattenthalerDyckWord u⁻¹).val.HeightLe (reflect (krattenthalerDyckWord u).val) := by
    intro u
    rw [DyckWord.heightLe_iff_forall_isPeak (by rw [(krattenthalerDyckWord u⁻¹).property,
      semilength_reflect, (krattenthalerDyckWord u).property])]
    intro k hk; obtain ⟨a, ha, rfl⟩ := (mem_peakFinset_krattenthalerDyckWord_iff u⁻¹ k).mp hk
    have ha_lr : u⁻¹.IsLRMin a := (mem_lrMinFinset u⁻¹ a).mp ha; set j := u⁻¹ a
    have hj_lr : u.IsLRMin j := (isLRMin_inv_apply u j).mp (by simpa [j] using ha_lr)
    have haj : u j = a := Equiv.apply_symm_apply u a
    have hle_j := Fin.le_def.mp hj_lr.le_rev; rw [Fin.val_rev] at hle_j
    rw [height_krattenthalerDyckWord_peak u⁻¹ ha_lr,
      DyckWord.height_reflect _ (by rw [(krattenthalerDyckWord u).property]; have := a.isLt; omega),
      (krattenthalerDyckWord u).property,
      show 2 * n - ((n - 1 - (j : ℕ)) + (a : ℕ) + 1) = (n - 1 - (u j : ℕ)) + (j : ℕ) + 1
        by rw [haj]; omega, height_krattenthalerDyckWord_peak u hj_lr, haj]; omega
  refine DyckWord.heightLe_antisymm (hle w) ?_
  have h2 := hle w⁻¹; rw [inv_inv] at h2
  rwa [← DyckWord.heightLe_reflect_iff, reflect_reflect] at h2

/-! #### Explicit inverse map and Krattenthaler's equivalence -/

private theorem count_D_take_lt_of_isPeak {p : DyckWord} {n k : ℕ} (hp : p.semilength = n)
    (hk : p.IsPeak k) : (p.toList.take (k + 1)).count D < n := by
  have hlt := hk.add_one_lt_length
  have h1 : (p.toList.take (k + 2)).count D = (p.toList.take (k + 1)).count D + 1 := by
    rw [List.take_add_one, List.count_append, hk.2]; simp
  have h2 := DyckWord.count_take_mono D p.toList (a := k + 2) (b := p.toList.length) (by omega)
  rw [List.take_length, ← p.semilength_eq_count_D, hp] at h2; omega
private theorem sub_count_U_take_lt_of_isPeak {p : DyckWord} {n k : ℕ} (hp : p.semilength = n)
    (hk : p.IsPeak k) : n - (p.toList.take (k + 1)).count U < n := by
  have hlt := hk.add_one_lt_length; rw [← p.two_mul_semilength_eq_length, hp] at hlt
  have h1 : (p.toList.take (k + 1)).count U = (p.toList.take k).count U + 1 := by
    rw [List.take_add_one, List.count_append, hk.1]; simp
  omega
private theorem peak_counts_lt {p : DyckWord} {n k₁ k₂ : ℕ} (hp : p.semilength = n)
    (h1 : p.IsPeak k₁) (h2 : p.IsPeak k₂) (h12 : k₁ < k₂) :
    (p.toList.take (k₁ + 1)).count D < (p.toList.take (k₂ + 1)).count D ∧
      n - (p.toList.take (k₂ + 1)).count U < n - (p.toList.take (k₁ + 1)).count U := by
  have hne : k₁ + 1 ≠ k₂ := fun h ↦ by have := h1.2; rw [h, h2.1] at this; cases this
  have hD1 : (p.toList.take (k₁ + 2)).count D = (p.toList.take (k₁ + 1)).count D + 1 := by
    rw [List.take_add_one, List.count_append, h1.2]; simp
  have hD2 := DyckWord.count_take_mono D p.toList (a := k₁ + 2) (b := k₂ + 1) (by omega)
  have hU1 := DyckWord.count_take_mono U p.toList (a := k₁ + 1) (b := k₂) (by omega)
  have hU2 : (p.toList.take (k₂ + 1)).count U = (p.toList.take k₂).count U + 1 := by
    rw [List.take_add_one, List.count_append, h2.1]; simp
  have hUle := DyckWord.count_take_mono U p.toList (a := k₂ + 1) (b := p.toList.length)
    (by have := h2.add_one_lt_length; omega)
  rw [List.take_length] at hUle; change _ ≤ p.semilength at hUle; omega
private def peakDFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) : Finset (Fin n) :=
  p.peakFinset.attach.image fun k ↦
    ⟨(p.toList.take (k.val + 1)).count D,
      count_D_take_lt_of_isPeak hp ((DyckWord.mem_peakFinset p k.val).mp k.property)⟩
private def peakVFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) : Finset (Fin n) :=
  p.peakFinset.attach.image fun k ↦
    ⟨n - (p.toList.take (k.val + 1)).count U,
      sub_count_U_take_lt_of_isPeak hp ((DyckWord.mem_peakFinset p k.val).mp k.property)⟩
private theorem card_peakDFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    #(peakDFinset p hp) = #p.peakFinset := by
  rw [peakDFinset, card_image_of_injective _ fun a b h ↦ Subtype.ext <|
    (lt_trichotomy a.val b.val).elim
      (fun h1 ↦ absurd (congrArg Fin.val h) (peak_counts_lt hp
        ((DyckWord.mem_peakFinset p _).mp a.property)
            ((DyckWord.mem_peakFinset p _).mp b.property) h1).1.ne)
      fun h1 ↦ h1.elim id fun h2 ↦ absurd (congrArg Fin.val h) (peak_counts_lt hp
        ((DyckWord.mem_peakFinset p _).mp b.property)
            ((DyckWord.mem_peakFinset p _).mp a.property) h2).1.ne',
    card_attach]
private theorem card_peakVFinset (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    #(peakVFinset p hp) = #p.peakFinset := by
  rw [peakVFinset, card_image_of_injective _ fun a b h ↦ Subtype.ext <|
    (lt_trichotomy a.val b.val).elim
      (fun h1 ↦ absurd (congrArg Fin.val h) (peak_counts_lt hp
        ((DyckWord.mem_peakFinset p _).mp a.property)
            ((DyckWord.mem_peakFinset p _).mp b.property) h1).2.ne')
      fun h1 ↦ h1.elim id fun h2 ↦ absurd (congrArg Fin.val h) (peak_counts_lt hp
        ((DyckWord.mem_peakFinset p _).mp b.property)
            ((DyckWord.mem_peakFinset p _).mp a.property) h2).2.ne,
    card_attach]
private def antiBijection {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V) : S ≃ V :=
  ((S.orderIsoOfFin rfl).symm.toEquiv.trans Fin.revPerm).trans
    ((Fin.castOrderIso hSV).toEquiv.trans (V.orderIsoOfFin rfl).toEquiv)
private def permOfTwoFinsets {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V) : Equiv.Perm (Fin n) :=
  have hSVc : #Sᶜ = #Vᶜ := by rw [card_compl, card_compl, hSV]
  let eCompl (A : Finset (Fin n)) : {x : Fin n // x ∉ A} ≃ (Aᶜ : Finset (Fin n)) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_compl.symm
  ((Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr (antiBijection S V hSV)
      (((eCompl S).trans (antiBijection Sᶜ Vᶜ hSVc)).trans (eCompl V).symm))).trans
    (Equiv.sumCompl (· ∈ V))
private theorem permOfTwoFinsets_mem {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V)
    {x : Fin n} (hx : x ∈ S) :
    permOfTwoFinsets S V hSV x = (antiBijection S V hSV ⟨x, hx⟩ : Fin n) := by
  simp [permOfTwoFinsets, Equiv.sumCompl_symm_apply_of_pos hx]
private theorem permOfTwoFinsets_notMem {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V)
    {x : Fin n} (hx : x ∉ S) :
    permOfTwoFinsets S V hSV x = (antiBijection Sᶜ Vᶜ (by rw [card_compl, card_compl, hSV])
      ⟨x, mem_compl.mpr hx⟩ : Fin n) := by
  simp [permOfTwoFinsets, Equiv.sumCompl_symm_apply_of_neg hx]; rfl
private theorem antiBijection_strictAnti {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V) :
    StrictAnti fun x : S ↦ (antiBijection S V hSV x : Fin n) := fun _ _ hab ↦ by
  simp only [antiBijection, Equiv.trans_apply, OrderIso.toEquiv_symm, OrderIso.coe_toEquiv,
    Fin.revPerm_apply, Fin.castOrderIso_apply]
  exact (V.orderIsoOfFin rfl).strictMono ((Fin.castOrderIso hSV).strictMono
    (Fin.rev_lt_rev.mpr ((S.orderIsoOfFin rfl).symm.strictMono hab)))
private theorem permOfTwoFinsets_avoids123 {n : ℕ} (S V : Finset (Fin n)) (hSV : #S = #V) :
    (permOfTwoFinsets S V hSV).Avoids123 := by
  rw [avoids123_iff_exists_two_strictAntiOn]
  refine ⟨(S : Set (Fin n)), fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [permOfTwoFinsets_mem S V hSV ha, permOfTwoFinsets_mem S V hSV hb]
    exact antiBijection_strictAnti S V hSV hab
  · rw [permOfTwoFinsets_notMem S V hSV ha, permOfTwoFinsets_notMem S V hSV hb]
    exact antiBijection_strictAnti Sᶜ Vᶜ (by rw [card_compl, card_compl, hSV]) hab
private theorem card_filter_gt_antiBijection {n : ℕ} (A B : Finset (Fin n)) (hAB : #A = #B)
    (x : A) :
    #(B.filter ((antiBijection A B hAB x : Fin n) < ·)) = #(A.filter (· < (x : Fin n))) := by
  let e := antiBijection A B hAB
  have hanti : StrictAnti fun a : A ↦ (e a : Fin n) := antiBijection_strictAnti A B hAB
  refine card_nbij' (fun y ↦ if hy : y ∈ B then (e.symm ⟨y, hy⟩ : Fin n) else x)
    (fun a ↦ if ha : a ∈ A then (e ⟨a, ha⟩ : Fin n) else (e x : Fin n)) ?_ ?_ ?_ ?_
  · intro y hy; rw [mem_coe, mem_filter] at hy ⊢; simp only [hy.1, ↓reduceDIte]
    exact ⟨(e.symm ⟨y, hy.1⟩).property, hanti.lt_iff_gt.mp (by simpa using hy.2)⟩
  · intro a ha; rw [mem_coe, mem_filter] at ha ⊢; simp only [ha.1, ↓reduceDIte]
    exact ⟨(e ⟨a, ha.1⟩).property, hanti ha.2⟩
  · intro y hy; rw [mem_coe, mem_filter] at hy; simp [hy.1]
  · intro a ha; rw [mem_coe, mem_filter] at ha; simp [ha.1]
private theorem card_filter_add_compl {n : ℕ} (A : Finset (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] : #(A.filter p) + #(Aᶜ.filter p) = #(Finset.univ.filter p) := by
  rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1)]
  congr 1; ext x; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
  by_cases hx : x ∈ A <;> simp [hx]
/-- Construct the unique `123`-avoiding permutation corresponding to a Dyck word of semilength `n`
under the inverse of Krattenthaler's bijection. -/
def ofKrattenthalerDyckWord {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    {w : Equiv.Perm (Fin n) // w.Avoids123} :=
  ⟨permOfTwoFinsets (peakDFinset p.val p.property) (peakVFinset p.val p.property)
      ((card_peakDFinset p.val p.property).trans (card_peakVFinset p.val p.property).symm),
    permOfTwoFinsets_avoids123 _ _ _⟩

private theorem valley_ineq_of_adj_peaks (p : DyckWord) {n : ℕ} (hp : p.semilength = n)
    {k₁ k₂ : ℕ} (h2 : p.IsPeak k₂) (h12 : k₁ < k₂)
    (hadj : ∀ k, k₁ < k → k < k₂ → ¬ p.IsPeak k) :
    (p.toList.take (k₂ + 1)).count D ≤ (p.toList.take (k₁ + 1)).count U := by
  classical
  have hlen : p.toList.length = 2 * n := by rw [← p.two_mul_semilength_eq_length, hp]
  have hlt2 : k₂ + 1 < 2 * n := hlen ▸ h2.add_one_lt_length
  have hexU : ∃ t, k₁ < t ∧ t ≤ k₂ ∧ p.toList[t]? = some U := ⟨k₂, h12, le_rfl, h2.1⟩
  have ht := Nat.find_spec hexU
  have hD_seg : ∀ r (hr : r < p.toList.length), k₁ + 1 ≤ r → r < Nat.find hexU →
      p.toList[r]'hr = D := fun r hr hr1 hr2 ↦ (DyckStep.dichotomy _).resolve_left fun hU ↦
    Nat.find_min hexU hr2 ⟨by omega, by omega, by rw [List.getElem?_eq_getElem hr, hU]⟩
  have hU_seg : ∀ r (hr : r < p.toList.length), Nat.find hexU ≤ r → r < k₂ + 1 →
      p.toList[r]'hr = U := fun r hr hr1 hr2 ↦ (DyckStep.dichotomy _).resolve_right fun hD ↦ by
    have htr : Nat.find hexU < r := lt_of_le_of_ne hr1 fun e ↦ by
      have h2' := ht.2.2; rw [e, List.getElem?_eq_getElem hr, hD] at h2'; cases h2'
    obtain ⟨k, _, _, hpk⟩ := DyckWord.exists_peak_between p htr hr ht.2.2
      (by rw [List.getElem?_eq_getElem hr, hD])
    exact hadj k (by omega) (by omega) hpk
  have hU_t := DyckWord.count_U_take_eq_of_forall_eq p.toList D (a := k₁ + 1)
    (b := Nat.find hexU) (by omega) (by omega) hD_seg
  have hU_k2 := DyckWord.count_U_take_eq_of_forall_eq p.toList U (a := Nat.find hexU)
    (b := k₂ + 1) (by omega) (by omega) hU_seg
  have hs1 := List.count_U_add_count_D (p.toList.take (Nat.find hexU))
  have hs2 := List.count_U_add_count_D (p.toList.take (k₂ + 1))
  rw [List.length_take, min_eq_left (by omega)] at hs1 hs2
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hU_t; simp only [↓reduceIte] at hU_k2
  have := p.count_D_le_count_U (Nat.find hexU); omega
private theorem krattenthalerDyckWord_ofKrattenthalerDyckWord {n : ℕ}
    (p : {p : DyckWord // p.semilength = n}) :
    krattenthalerDyckWord (ofKrattenthalerDyckWord p).val = p := by
  ext1; by_cases h0 : n = 0
  · subst h0; exact DyckWord.ext <| (List.length_eq_zero_iff.mp (by
      rw [← DyckWord.two_mul_semilength_eq_length,
        (krattenthalerDyckWord (ofKrattenthalerDyckWord p).val).property])).trans
      (List.length_eq_zero_iff.mp
          (by rw [← DyckWord.two_mul_semilength_eq_length, p.property])).symm
  have hpos : 0 < n := Nat.pos_of_ne_zero h0
  have hlen : p.val.toList.length = 2 * n := by
      rw [← p.val.two_mul_semilength_eq_length, p.property]
  have hne_p : p.val.toList ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
  have hhd_p : p.val.toList[0]? = some U := by
    rw [List.getElem?_eq_getElem
        (by omega), ← List.head_eq_getElem_zero hne_p, p.val.head_eq_U hne_p]
  have hlt_p : p.val.toList[2 * n - 1]? = some D := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [show 2 * n - 1 = p.val.toList.length - 1 by omega, ← List.getLast_eq_getElem hne_p,
      p.val.getLast_eq_D hne_p]
  set S := peakDFinset p.val p.property; set V := peakVFinset p.val p.property
  have hcardD : #S = #p.val.peakFinset := card_peakDFinset p.val p.property
  have hcardV : #V = #p.val.peakFinset := card_peakVFinset p.val p.property
  have hSV : #S = #V := hcardD.trans hcardV.symm
  set w := permOfTwoFinsets S V hSV
  have hw_avoids : w.Avoids123 := permOfTwoFinsets_avoids123 S V hSV
  let kp : Fin #p.val.peakFinset ↪o ℕ := p.val.peakFinset.orderEmbOfFin rfl
  let eS : Fin #p.val.peakFinset ≃o S := S.orderIsoOfFin hcardD
  have hkp_pk : ∀ r, p.val.IsPeak (kp r) := fun r ↦
    (DyckWord.mem_peakFinset p.val _).mp (Finset.orderEmbOfFin_mem p.val.peakFinset rfl r)
  have hkp_idx : ∀ k, p.val.IsPeak k → ∃ rk, kp rk = k := fun k hk ↦
    ⟨(p.val.peakFinset.orderIsoOfFin rfl).symm ⟨k, (DyckWord.mem_peakFinset p.val _).mpr hk⟩,
      by simp [kp, ← Finset.coe_orderIsoOfFin_apply]⟩
  let fD : Fin #p.val.peakFinset → Fin n := fun r ↦
    ⟨(p.val.toList.take (kp r + 1)).count D, count_D_take_lt_of_isPeak p.property (hkp_pk r)⟩
  let fV : Fin #p.val.peakFinset → Fin n := fun r ↦
    ⟨n - (p.val.toList.take (kp r.rev +
        1)).count U, sub_count_U_take_lt_of_isPeak p.property (hkp_pk r.rev)⟩
  have hfD_eq : ⇑(S.orderEmbOfFin hcardD) = fD := (Finset.orderEmbOfFin_unique hcardD
    (fun r ↦ mem_image.mpr ⟨⟨kp r, Finset.orderEmbOfFin_mem _ rfl r⟩, mem_attach _ _, rfl⟩)
    (fun a b hab ↦ Fin.lt_def.mpr
      (peak_counts_lt p.property (hkp_pk a) (hkp_pk b) (kp.strictMono hab)).1)).symm
  have hfV_eq : ⇑(V.orderEmbOfFin hcardV) = fV := (Finset.orderEmbOfFin_unique hcardV
    (fun r ↦ mem_image.mpr ⟨⟨kp r.rev, Finset.orderEmbOfFin_mem _ rfl r.rev⟩, mem_attach _ _, rfl⟩)
    (fun a b hab ↦ Fin.lt_def.mpr (peak_counts_lt p.property (hkp_pk b.rev) (hkp_pk a.rev)
      (kp.strictMono (Fin.rev_lt_rev.mpr hab))).2)).symm
  have hcast : ∀ {A : Finset (Fin n)} {m : ℕ} (hm : #A = m) (i : Fin m),
      (A.orderIsoOfFin rfl (Fin.cast hm.symm i) : Fin n) = A.orderEmbOfFin hm i := by
    rintro A _ rfl i; exact Finset.coe_orderIsoOfFin_apply A rfl i
  have hDV_r : ∀ r : Fin #p.val.peakFinset,
      ((eS r : Fin n) : ℕ) = (p.val.toList.take (kp r + 1)).count D ∧
      (w (eS r : Fin n) : ℕ) = n - (p.val.toList.take (kp r + 1)).count U := fun r ↦ by
    have hD : (eS r : Fin n) = fD r := by
      rw [← congrFun hfD_eq r]; exact Finset.coe_orderIsoOfFin_apply S hcardD r
    have hV : w (eS r : Fin n) = fV r.rev := by
      rw [permOfTwoFinsets_mem S V hSV (eS r).property]
      have hcastS : (S.orderIsoOfFin rfl).symm (eS r) = Fin.cast hcardD.symm r :=
        (S.orderIsoOfFin rfl).injective (Subtype.ext <| by
          rw [OrderIso.apply_symm_apply, hcast hcardD r]
          exact Finset.coe_orderIsoOfFin_apply S hcardD r)
      have hrev : Fin.cast hSV (Fin.cast hcardD.symm r).rev = Fin.cast hcardV.symm r.rev :=
        Fin.ext (by simp [hcardD])
      change (V.orderIsoOfFin rfl (Fin.cast hSV ((S.orderIsoOfFin rfl).symm (eS r)).rev) : Fin n) =
        _
      rw [hcastS, hrev, hcast hcardV r.rev, hfV_eq]
    exact ⟨congrArg Fin.val hD, by simpa [fV, Fin.rev_rev] using congrArg Fin.val hV⟩
  have hU_le : ∀ r : Fin #p.val.peakFinset, (p.val.toList.take (kp r + 1)).count U ≤ n := fun r ↦ by
    have h := DyckWord.count_take_mono U p.val.toList (a := kp r + 1) (b := p.val.toList.length)
      (by have := (hkp_pk r).add_one_lt_length; omega)
    rw [List.take_length] at h; change _ ≤ p.val.semilength at h; omega
  have h0S : ⟨0, hpos⟩ ∈ S := by
    classical
    have hexD : ∃ t, t < p.val.toList.length ∧ p.val.toList[t]? = some D :=
        ⟨2 * n - 1, by omega, hlt_p⟩
    have ht := Nat.find_spec hexD
    have ht0 : 0 < Nat.find hexD := Nat.pos_of_ne_zero fun e ↦ by
      have h2 := ht.2; rw [e, hhd_p] at h2; cases h2
    have hallU : ∀ r (hr : r < p.val.toList.length), 0 ≤ r → r < Nat.find hexD →
        p.val.toList[r]'hr = U := fun r hr _ hrt ↦ (DyckStep.dichotomy _).resolve_right fun hD ↦
      Nat.find_min hexD hrt ⟨hr, by rw [List.getElem?_eq_getElem hr, hD]⟩
    have hpk : p.val.IsPeak (Nat.find hexD - 1) :=
      ⟨by rw [List.getElem?_eq_getElem (by omega), hallU _ (by omega) (Nat.zero_le _) (by omega)],
        by rw [show Nat.find hexD - 1 + 1 = Nat.find hexD by omega]; exact ht.2⟩
    have hU := DyckWord.count_U_take_eq_of_forall_eq p.val.toList U (a := 0) (b := Nat.find hexD)
      (Nat.zero_le _) (by omega) hallU
    have hsum := List.count_U_add_count_D (p.val.toList.take (Nat.find hexD))
    rw [List.length_take, min_eq_left (by omega)] at hsum; simp at hU
    exact mem_image.mpr ⟨⟨Nat.find hexD - 1, (DyckWord.mem_peakFinset p.val _).mpr hpk⟩,
      mem_attach _ _, Fin.ext (by change (p.val.toList.take (Nat.find hexD - 1 + 1)).count D = 0
                                  rw [show Nat.find hexD - 1 + 1 = Nat.find hexD by omega]; omega)⟩
  have hnot_lr : ∀ j : Fin n, j ∉ S → ∃ i ∈ S, i < j ∧ w i < w j := fun j hj ↦ by
    have hne_lt : (S.filter (· < j)).Nonempty := ⟨⟨0, hpos⟩, mem_filter.mpr ⟨h0S,
      lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) (fun h ↦ hj (h ▸ h0S))⟩⟩
    set i := (S.filter (· < j)).max' hne_lt
    have ⟨hiS, hij⟩ := mem_filter.mp (Finset.max'_mem _ hne_lt)
    have hS_lt : #(S.filter (· < j)) = #(S.filter (· < i)) + 1 := by
      have hsub : S.filter (· < j) = insert i (S.filter (· < i)) := by
        ext x; simp only [mem_filter, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le (Finset.le_max' _ x (mem_filter.mpr ⟨h1, h2⟩))).imp
          id fun h ↦ ⟨h1, h⟩, fun h ↦ h.elim (fun e ↦ e ▸ ⟨hiS, hij⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hij⟩⟩
      rw [hsub, card_insert_of_notMem (by simp)]
    have hsumS := card_filter_add_compl S (· < j)
    rw [show Finset.univ.filter (· < j) = Iio j by ext; simp, Fin.card_Iio, hS_lt] at hsumS
    have hcardVc_wj : #(Vᶜ.filter (w j < ·)) = #(Sᶜ.filter (· < j)) := by
      rw [permOfTwoFinsets_notMem S V hSV hj]
      exact card_filter_gt_antiBijection Sᶜ Vᶜ (by rw [card_compl, card_compl, hSV])
        ⟨j, mem_compl.mpr hj⟩
    have hcardV_wi : #(V.filter (w i < ·)) = #(S.filter (· < i)) := by
      rw [permOfTwoFinsets_mem S V hSV hiS]; exact card_filter_gt_antiBijection S V hSV ⟨i, hiS⟩
    have hsumV := card_filter_add_compl V (w i < ·)
    rw [show Finset.univ.filter (w i < ·) = Ioi (w i) by ext; simp, Fin.card_Ioi,
      hcardV_wi] at hsumV
    let r := eS.symm ⟨i, hiS⟩; have hi_eq : (eS r : Fin n) = i := by simp [r]
    have hwi_val : (w i : ℕ) = n - (p.val.toList.take (kp r + 1)).count U := hi_eq ▸ (hDV_r r).2
    have hjwi : (j : ℕ) + (w i : ℕ) < n := by
      by_cases hnext : r.val + 1 < #p.val.peakFinset
      · let r' : Fin #p.val.peakFinset := ⟨r.val + 1, hnext⟩
        have hj_lt : j < (eS r' : Fin n) := by
          by_contra! hge; rcases eq_or_lt_of_le hge with e | hlt
          · exact hj (e ▸ (eS r').property)
          · have hle : (eS r' : Fin n) ≤ i := Finset.le_max' (S.filter (· < j)) (eS r' : Fin n)
              (mem_filter.mpr ⟨(eS r').property, hlt⟩)
            rw [← hi_eq] at hle; have := Fin.le_def.mp (eS.strictMono.le_iff_le.mp hle)
            simp only [r'] at this; omega
        have hadj : ∀ k, kp r < k → k < kp r' → ¬ p.val.IsPeak k := fun k h1 h2 hk ↦ by
          obtain ⟨rk, hrk⟩ := hkp_idx k hk
          have h1' := Fin.lt_def.mp (kp.strictMono.lt_iff_lt.mp (hrk.symm ▸ h1))
          have h2' := Fin.lt_def.mp (kp.strictMono.lt_iff_lt.mp (hrk.symm ▸ h2))
          simp [r'] at h1' h2'; omega
        have hval := valley_ineq_of_adj_peaks p.val p.property (hkp_pk r')
          (kp.strictMono (Fin.lt_def.mpr (by simp [r']))) hadj
        have := (hDV_r r').1; have := Fin.lt_def.mp hj_lt; have := hU_le r; omega
      · have hallD : ∀ t (ht : t < p.val.toList.length), kp r + 1 ≤ t → t < 2 * n →
            p.val.toList[t]'ht = D :=
                fun t ht h1 h2 ↦ (DyckStep.dichotomy _).resolve_left fun hU ↦ by
          have htlt : t < 2 * n - 1 := by
            by_contra! hge; have e : t = 2 * n - 1 := by omega
            rw [← e, List.getElem?_eq_getElem ht, hU] at hlt_p; cases hlt_p
          obtain ⟨k, _, _, hpk⟩ := DyckWord.exists_peak_between p.val htlt (by omega)
            (by rw [List.getElem?_eq_getElem ht, hU]) hlt_p
          obtain ⟨rk, hrk⟩ := hkp_idx k hpk
          have := Fin.lt_def.mp (kp.strictMono.lt_iff_lt.mp (show kp r < kp rk by omega))
          have := rk.isLt; omega
        have hU := DyckWord.count_U_take_eq_of_forall_eq p.val.toList D (a := kp r + 1) (b := 2 * n)
          (by have := (hkp_pk r).add_one_lt_length; omega) (by omega) hallD
        simp only [reduceCtorEq, ↓reduceIte, add_zero] at hU
        rw [← hlen, List.take_length] at hU; change p.val.semilength = _ at hU; have :=
            j.isLt; omega
    refine ⟨i, hiS, hij, ?_⟩; by_contra! hge
    have hle_c := card_le_card (s := Vᶜ.filter (w i < ·)) (t := Vᶜ.filter (w j < ·))
      fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1, hge.trans_lt (mem_filter.mp hx).2⟩
    omega
  have hlr_eq : lrMinFinset w = S := by
    ext j; rw [mem_lrMinFinset]
    refine ⟨fun hj ↦ by
      by_contra hjS; obtain ⟨i, _, hij, hwij⟩ := hnot_lr j hjS; exact hwij.not_gt (hj i hij),
      fun hjS ↦ ?_⟩
    rw [hw_avoids.isLRMin_iff_le_rev, Fin.le_def, Fin.val_rev]
    let r := eS.symm ⟨j, hjS⟩; obtain ⟨h1, h2⟩ := hDV_r r
    rw [show (eS r : Fin n) = j by simp [r]] at h1 h2
    have hpos_h := (hkp_pk r).height_pos; rw [DyckWord.height_def] at hpos_h; have := hU_le r; omega
  have hpeak_match : ∀ r : Fin #p.val.peakFinset,
      (n - 1 - (w (eS r : Fin n) : ℕ)) + (eS r : Fin n).val = kp r ∧
      (krattenthalerDyckWord w).val.height (kp r + 1) = p.val.height (kp r + 1) := fun r ↦ by
    obtain ⟨hD_r, hV_r⟩ := hDV_r r
    have hsum := List.count_U_add_count_D (p.val.toList.take (kp r + 1))
    rw [List.length_take, min_eq_left (by have := (hkp_pk r).add_one_lt_length; omega)] at hsum
    have hUpos := (hkp_pk r).height_pos; rw [DyckWord.height_def] at hUpos; have := hU_le r
    have hkeq : (n - 1 - (w (eS r : Fin n) : ℕ)) + (eS r : Fin n).val = kp r := by omega
    have hj_lr : w.IsLRMin (eS r : Fin n) :=
        (mem_lrMinFinset w _).mp (hlr_eq.symm ▸ (eS r).property)
    exact ⟨hkeq, by conv_lhs => rw [← hkeq]
                    rw [height_krattenthalerDyckWord_peak w hj_lr, DyckWord.height_def]; omega⟩
  have hsemi : (krattenthalerDyckWord w).val.semilength = p.val.semilength :=
    (krattenthalerDyckWord w).property.trans p.property.symm
  refine DyckWord.heightLe_antisymm
    ((DyckWord.heightLe_iff_forall_isPeak hsemi).mpr fun k hk ↦ ?_)
    ((DyckWord.heightLe_iff_forall_isPeak hsemi.symm).mpr fun k hk ↦ ?_)
  · obtain ⟨j, hj, rfl⟩ := (mem_peakFinset_krattenthalerDyckWord_iff w k).mp hk
    let r := eS.symm ⟨j, hlr_eq ▸ hj⟩; obtain ⟨hk_eq, hh_eq⟩ := hpeak_match r
    rw [show (eS r : Fin n) = j by simp [r]] at hk_eq; rw [hk_eq, hh_eq]
  · obtain ⟨rk, hrk⟩ := hkp_idx k ((DyckWord.mem_peakFinset p.val k).mp hk)
    exact (hrk ▸ (hpeak_match rk).2).ge
/-- Injectivity of `krattenthalerDyckWord` on `123`-avoiding permutations. -/
theorem Avoids123.eq_of_krattenthalerDyckWord_eq {n : ℕ} {w₁ w₂ : Equiv.Perm (Fin n)}
    (hw₁ : w₁.Avoids123) (hw₂ : w₂.Avoids123)
    (hD : (krattenthalerDyckWord w₁).val = (krattenthalerDyckWord w₂).val) : w₁ = w₂ := by
  have hmem : ∀ {u₁ u₂ : Equiv.Perm (Fin n)},
      (krattenthalerDyckWord u₁).val = (krattenthalerDyckWord u₂).val →
      ∀ j ∈ lrMinFinset u₁, j ∈ lrMinFinset u₂ ∧ u₁ j = u₂ j := by
    intro u₁ u₂ heq j hj; have hj1 : u₁.IsLRMin j := (mem_lrMinFinset u₁ j).mp hj
    have hpk : (n - 1 - (u₁ j : ℕ)) + (j : ℕ) ∈ (krattenthalerDyckWord u₂).val.peakFinset :=
      heq ▸ (mem_peakFinset_krattenthalerDyckWord_iff u₁ _).mpr ⟨j, hj, rfl⟩
    obtain ⟨j₂, hj₂, hkeq⟩ := (mem_peakFinset_krattenthalerDyckWord_iff u₂ _).mp hpk
    have hh1 := height_add_apply_add_eq_krattenthalerDyckWord u₁ hj1
    have hh2 := height_add_apply_add_eq_krattenthalerDyckWord u₂ ((mem_lrMinFinset u₂ j₂).mp hj₂)
    rw [heq, hkeq] at hh1
    have hjeq : j = j₂ := Fin.ext (by have := (u₁ j).isLt; have := (u₂ j₂).isLt; omega)
    subst hjeq; exact ⟨hj₂, Fin.ext (by omega)⟩
  exact hw₁.eq_of_lrMinFinset_eq hw₂
    (by ext j; exact ⟨fun h ↦ (hmem hD j h).1, fun h ↦ (hmem hD.symm j h).1⟩)
    fun j hj ↦ (hmem hD j hj).2
/-- **Krattenthaler's bijection** between `123`-avoiding permutations of `Fin n` and Dyck words of
semilength `n`. -/
def krattenthalerDyckWordEquiv (n : ℕ) :
    {w : Equiv.Perm (Fin n) // w.Avoids123} ≃ {p : DyckWord // p.semilength = n} where
  toFun w := krattenthalerDyckWord w.val
  invFun p := ofKrattenthalerDyckWord p
  left_inv w := Subtype.ext <|
    (ofKrattenthalerDyckWord
        (krattenthalerDyckWord w.val)).property.eq_of_krattenthalerDyckWord_eq w.property
      (congrArg Subtype.val (krattenthalerDyckWord_ofKrattenthalerDyckWord _))
  right_inv p := krattenthalerDyckWord_ofKrattenthalerDyckWord p
@[simp, grind =] theorem krattenthalerDyckWordEquiv_apply (n : ℕ)
    (w : {w : Equiv.Perm (Fin n) // w.Avoids123}) :
    krattenthalerDyckWordEquiv n w = krattenthalerDyckWord w.val := (rfl)
@[simp, grind =] theorem krattenthalerDyckWordEquiv_symm_apply (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    (krattenthalerDyckWordEquiv n).symm p = ofKrattenthalerDyckWord p := (rfl)
/-- **Catalan enumeration of `123`-avoiding permutations**: the number of `123`-avoiding
permutations of `Fin n` equals `catalan n`. -/
theorem card_avoids123_eq_catalan (n : ℕ) :
    #{w : Equiv.Perm (Fin n) | w.Avoids123} = catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan n,
    ← Fintype.card_congr (krattenthalerDyckWordEquiv n), Fintype.card_subtype]
/-- Explicit verification on the `123`-avoiding permutation `(5, 3, 6, 4, 2, 0, 1)` of `Fin 7`
(1-indexed `6475312`), yielding `UUDUUDDDUDUUDD`. -/
theorem krattenthalerDyckWord_example_seven :
    ∃ w : Equiv.Perm (Fin 7), w.Avoids123 ∧
      (∀ i : Fin 7, w i = ![5, 3, 6, 4, 2, 0, 1] i) ∧
      (krattenthalerDyckWord w).val.toList = [U, U, D, U, U, D, D, D, U, D, U, U, D, D] := by
  let w : Equiv.Perm (Fin 7) :=
    { toFun := ![5, 3, 6, 4, 2, 0, 1], invFun := ![5, 6, 4, 1, 3, 0, 2]
      left_inv := by decide, right_inv := by decide }
  refine ⟨w, by rw [avoids123_def]; decide, fun _ ↦ rfl, ?_⟩
  change runLengthSteps 7 7 (lrMinPairs w) = _
  have hlr : lrMinFinset w = {0, 1, 4, 5} := by
    ext j; rw [mem_lrMinFinset, isLRMin_def]; fin_cases j <;> decide
  have hsort : (lrMinFinset w).sort (· ≤ ·) = [0, 1, 4, 5] := by
    rw [hlr]; repeat rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide)]
    rw [Finset.sort_singleton]
  have hpairs : lrMinPairs w = [(0, 5), (1, 3), (4, 2), (5, 0)] := by
    simp only [lrMinPairs, hsort]; decide
  rw [hpairs]; rfl

end Krattenthaler
end Equiv.Perm
end
