/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Basic.Real.Pointwise

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Generalized-Hukuhara Interval Algebra, Dominance Order, and Extended Intervals

Algebraic and order-theoretic foundations for generalized-Hukuhara ($gH$) interval calculus on
`NonemptyInterval ℝ` ($I(\mathbb{R})$), `WithTop (WithBot (NonemptyInterval ℝ))`
($\overline{I(\mathbb{R})}$), `WithTop (NonemptyInterval ℝ)` ($I_+(\mathbb{R})$), and
`ι → NonemptyInterval ℝ` ($I(\mathbb{R})^\iota$).

## Main declarations

* `NonemptyInterval.smulReal`, `NonemptyInterval.mulReal`, `NonemptyInterval.ghSub`,
  `NonemptyInterval.ghSub_eq_iff_add_or_sub`, `NonemptyInterval.smulReal_add`,
  `NonemptyInterval.smulReal_smulReal`, `NonemptyInterval.add_smulReal_of_mul_nonneg`,
  `NonemptyInterval.smulReal_ghSub`, `NonemptyInterval.mulReal_assoc`.
* `NonemptyInterval.domLe`, `NonemptyInterval.domLt`, `NonemptyInterval.strongDomLt`,
  `NonemptyInterval.Comparable`, `IntervalDominance` (`≼`, `≺`),
  `NonemptyInterval.domLe_refl`, `NonemptyInterval.domLe_trans`, `NonemptyInterval.domLe_antisymm`,
  `NonemptyInterval.domLt_iff_domLe_and_ne`, `NonemptyInterval.domLt_trans`,
  `NonemptyInterval.domLt_irrefl`, `NonemptyInterval.domLt_asymm`,
  `NonemptyInterval.domLe_add`, `NonemptyInterval.add_domLe_add`,
  `NonemptyInterval.smulReal_domLe_of_nonneg`,
  `NonemptyInterval.domLe_ghSub_of_add_domLe_add`, `NonemptyInterval.ghSub_domLe_of_domLe_add`,
  `NonemptyInterval.ghSub_domLe_ghSub_left`, `NonemptyInterval.ghSub_domLe_ghSub_right`.
* `NonemptyInterval.sInfDom`, `NonemptyInterval.sSupDom`,
  `NonemptyInterval.finsetMaxDom`, `NonemptyInterval.finsetMinDom`,
  `NonemptyInterval.finsetMaxDom_mem_image`, `NonemptyInterval.finsetMinDom_mem_image`.
* `NonemptyInterval.ExtInterval`, `NonemptyInterval.toExt`, `NonemptyInterval.toExtOfWithTop`,
  `NonemptyInterval.extDomLe`, `NonemptyInterval.extDomLt`, `NonemptyInterval.extAdd`,
  `NonemptyInterval.extSmulReal`, `NonemptyInterval.extGhSub`,
  `NonemptyInterval.extInf`, `NonemptyInterval.extSup`.
* `NonemptyInterval.piDomLe`, `NonemptyInterval.piDomLt`, `NonemptyInterval.piGhSub`,
  `NonemptyInterval.piSmulReal`, `NonemptyInterval.piDotInterval`,
  `NonemptyInterval.piDotInterval_add_right`, `NonemptyInterval.smulReal_neg_one_piDotInterval`,
  `NonemptyInterval.piDotInterval_smulReal`, `NonemptyInterval.piDotInterval_piSmulReal`,
  `NonemptyInterval.domLe_piDotInterval_of_piDomLe`.

## References

* Anshika, Debdas Ghosh, Ram Surat Chauhan, Radko Mesiar, *Generalized-Hukuhara Subdifferential
  Analysis and Its Application in Nonconvex Composite Optimization Problems with Interval-valued
  Functions*, arXiv:2109.14586 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Pointwise

namespace NonemptyInterval

/-! ### 1. Real scalar multiplication and Moore interval multiplication -/

section ScalarMul

/-- Real scalar multiplication `r ⊙ X` on `NonemptyInterval ℝ`. -/
def smulReal (r : ℝ) (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min (r * X.fst) (r * X.snd), max (r * X.fst) (r * X.snd)), min_le_max⟩

theorem smulReal_def (r : ℝ) (X : NonemptyInterval ℝ) : X.smulReal r =
    ⟨(min (r * X.fst) (r * X.snd), max (r * X.fst) (r * X.snd)), min_le_max⟩ := rfl
@[simp, grind =] theorem fst_smulReal (r : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r).fst = min (r * X.fst) (r * X.snd) := rfl
@[simp, grind =] theorem snd_smulReal (r : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r).snd = max (r * X.fst) (r * X.snd) := rfl

theorem fst_smulReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (X : NonemptyInterval ℝ) :
    (X.smulReal r).fst = r * X.fst := by
  simp [min_eq_left (mul_le_mul_of_nonneg_left X.fst_le_snd hr)]
theorem snd_smulReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (X : NonemptyInterval ℝ) :
    (X.smulReal r).snd = r * X.snd := by
  simp [max_eq_right (mul_le_mul_of_nonneg_left X.fst_le_snd hr)]
theorem fst_smulReal_of_nonpos {r : ℝ} (hr : r ≤ 0) (X : NonemptyInterval ℝ) :
    (X.smulReal r).fst = r * X.snd := by
  simp [min_eq_right (mul_le_mul_of_nonpos_left X.fst_le_snd hr)]
theorem snd_smulReal_of_nonpos {r : ℝ} (hr : r ≤ 0) (X : NonemptyInterval ℝ) :
    (X.smulReal r).snd = r * X.fst := by
  simp [max_eq_left (mul_le_mul_of_nonpos_left X.fst_le_snd hr)]

@[simp, grind =] theorem smulReal_zero (X : NonemptyInterval ℝ) : X.smulReal 0 = 0 := by
  ext <;> simp
@[simp, grind =] theorem zero_smulReal (r : ℝ) : (0 : NonemptyInterval ℝ).smulReal r = 0 := by
  ext <;> simp
@[simp, grind =] theorem smulReal_one (X : NonemptyInterval ℝ) : X.smulReal 1 = X := by
  ext <;> simp [X.fst_le_snd]
theorem smulReal_neg_one (X : NonemptyInterval ℝ) : X.smulReal (-1) = -X := by
  ext <;> simp [X.fst_le_snd]
@[simp, grind =] theorem smulReal_pure (r a : ℝ) : (pure a).smulReal r = pure (r * a) := by
  ext <;> simp
@[simp, grind =] theorem neg_smulReal (r : ℝ) (X : NonemptyInterval ℝ) :
    (-X).smulReal r = -(X.smulReal r) := by
  rcases le_total 0 r with hr | hr <;> ext <;>
    simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg,
      fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, hr, fst_neg, snd_neg, mul_neg]
@[simp, grind =] theorem smulReal_neg (r : ℝ) (X : NonemptyInterval ℝ) :
    X.smulReal (-r) = -(X.smulReal r) := by ext <;> simp [neg_mul, min_neg_neg, max_neg_neg]

theorem smulReal_add (r : ℝ) (X Y : NonemptyInterval ℝ) :
    (X + Y).smulReal r = X.smulReal r + Y.smulReal r := by
  rcases le_total 0 r with hr | hr <;> ext <;>
    simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg,
      fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, hr, fst_add, snd_add, mul_add]
theorem smulReal_sub (r : ℝ) (X Y : NonemptyInterval ℝ) :
    (X - Y).smulReal r = X.smulReal r - Y.smulReal r := by
  rw [sub_eq_add_neg, smulReal_add, neg_smulReal, ← sub_eq_add_neg]

theorem smulReal_smulReal (r₁ r₂ : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r₂).smulReal r₁ = X.smulReal (r₁ * r₂) := by
  rcases le_total 0 r₁ with h₁ | h₁ <;> rcases le_total 0 r₂ with h₂ | h₂
  · have h₁₂ := mul_nonneg h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg, h₁, h₂, h₁₂, mul_assoc]
  · have h₁₂ := mul_nonpos_of_nonneg_of_nonpos h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg,
      fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, h₁, h₂, h₁₂, mul_assoc]
  · have h₁₂ := mul_nonpos_of_nonpos_of_nonneg h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg,
      fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, h₁, h₂, h₁₂, mul_assoc]
  · have h₁₂ := mul_nonneg_of_nonpos_of_nonpos h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg,
      fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, h₁, h₂, h₁₂, mul_assoc]

theorem add_smulReal_of_mul_nonneg {r₁ r₂ : ℝ} (h : 0 ≤ r₁ * r₂) (X : NonemptyInterval ℝ) :
    X.smulReal (r₁ + r₂) = X.smulReal r₁ + X.smulReal r₂ := by
  rcases mul_nonneg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₁₂ := add_nonneg h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonneg, snd_smulReal_of_nonneg, fst_add, snd_add,
      h₁, h₂, h₁₂, add_mul]
  · have h₁₂ := add_nonpos h₁ h₂
    ext <;> simp only [fst_smulReal_of_nonpos, snd_smulReal_of_nonpos, fst_add, snd_add,
      h₁, h₂, h₁₂, add_mul]

theorem smulReal_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) (r : ℝ) :
    (∑ i ∈ s, f i).smulReal r = ∑ i ∈ s, (f i).smulReal r := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, smulReal_add, ih, Finset.sum_insert hi]

@[simp, grind =] theorem length_smulReal (r : ℝ) (X : NonemptyInterval ℝ) :
    (X.smulReal r).length = |r| * X.length := by
  rcases le_total 0 r with hr | hr
  · simp only [length, fst_smulReal_of_nonneg hr, snd_smulReal_of_nonneg hr,
      abs_of_nonneg hr, mul_sub]
  · simp only [length, fst_smulReal_of_nonpos hr, snd_smulReal_of_nonpos hr,
      abs_of_nonpos hr, neg_mul, mul_sub]; ring

/-- Moore interval multiplication `X ⊙ Y = [min S, max S]` over corner products. -/
def mulReal (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)),
    max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd))),
    (min_le_left _ _ |>.trans (min_le_left _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _))⟩

theorem mulReal_def (X Y : NonemptyInterval ℝ) : X.mulReal Y =
    ⟨(min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)),
      max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd))),
      (min_le_left _ _ |>.trans (min_le_left _ _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))⟩ := rfl
@[simp, grind =] theorem fst_mulReal (X Y : NonemptyInterval ℝ) : (X.mulReal Y).fst =
    min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)) := rfl
@[simp, grind =] theorem snd_mulReal (X Y : NonemptyInterval ℝ) : (X.mulReal Y).snd =
    max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) := rfl

theorem mul_mem_mulReal {X Y : NonemptyInterval ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) :
    x * y ∈ X.mulReal Y := by
  have hxb : ∀ v, min (X.fst * v) (X.snd * v) ≤ x * v ∧
      x * v ≤ max (X.fst * v) (X.snd * v) := fun v ↦ by
    rcases le_total 0 v with hv | hv
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hv),
        (mul_le_mul_of_nonneg_right hx.2 hv).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hv),
        (mul_le_mul_of_nonpos_right hx.1 hv).trans (le_max_left _ _)⟩
  have hyb : ∀ u, min (u * Y.fst) (u * Y.snd) ≤ u * y ∧
      u * y ≤ max (u * Y.fst) (u * Y.snd) := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hu),
        (mul_le_mul_of_nonneg_left hy.2 hu).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hu),
        (mul_le_mul_of_nonpos_left hy.1 hu).trans (le_max_left _ _)⟩
  exact ⟨le_trans (le_min ((min_le_left _ _).trans (hyb X.fst).1)
    ((min_le_right _ _).trans (hyb X.snd).1)) (hxb y).1,
    le_trans (hxb y).2 (max_le ((hyb X.fst).2.trans (le_max_left _ _))
      ((hyb X.snd).2.trans (le_max_right _ _)))⟩

private theorem exists_between_affine_left {a b y z : ℝ} (hab : a ≤ b)
    (hz1 : min (a * y) (b * y) ≤ z) (hz2 : z ≤ max (a * y) (b * y)) :
    ∃ x ∈ Set.Icc a b, x * y = z := by
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, min_self, max_self] at hz1 hz2
    exact ⟨a, Set.left_mem_Icc.2 hab, by simp [le_antisymm hz2 hz1]⟩
  · refine ⟨z / y, ?_, div_mul_cancel₀ z hy⟩
    rcases lt_or_gt_of_ne hy with hy0 | hy0
    · rw [min_eq_right (mul_le_mul_of_nonpos_right hab hy0.le)] at hz1
      rw [max_eq_left (mul_le_mul_of_nonpos_right hab hy0.le)] at hz2
      exact ⟨(le_div_iff_of_neg hy0).2 hz2, (div_le_iff_of_neg hy0).2 hz1⟩
    · rw [min_eq_left (mul_le_mul_of_nonneg_right hab hy0.le)] at hz1
      rw [max_eq_right (mul_le_mul_of_nonneg_right hab hy0.le)] at hz2
      exact ⟨(le_div_iff₀ hy0).2 hz1, (div_le_iff₀ hy0).2 hz2⟩

private theorem exists_between_affine_right {x c d z : ℝ} (hcd : c ≤ d)
    (hz1 : min (x * c) (x * d) ≤ z) (hz2 : z ≤ max (x * c) (x * d)) :
    ∃ y ∈ Set.Icc c d, x * y = z := by
  have h1 : min (c * x) (d * x) ≤ z := by simpa [mul_comm] using hz1
  have h2 : z ≤ max (c * x) (d * x) := by simpa [mul_comm] using hz2
  obtain ⟨y, hy, hyz⟩ := exists_between_affine_left hcd h1 h2
  exact ⟨y, hy, by simpa [mul_comm] using hyz⟩

theorem mem_mulReal_iff {X Y : NonemptyInterval ℝ} {z : ℝ} :
    z ∈ X.mulReal Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ mul_mem_mulReal hx hy⟩
  rcases hz with ⟨hz1, hz2⟩; dsimp [fst_mulReal, snd_mulReal] at hz1 hz2
  by_cases hA : min (X.fst * Y.fst) (X.fst * Y.snd) ≤ z ∧ z ≤ max (X.fst * Y.fst) (X.fst * Y.snd)
  · obtain ⟨y, hy, rfl⟩ := exists_between_affine_right Y.fst_le_snd hA.1 hA.2
    exact ⟨X.fst, Set.left_mem_Icc.2 X.fst_le_snd, y, hy, rfl⟩
  · by_cases hB : min (X.snd * Y.fst) (X.snd * Y.snd) ≤ z ∧
        z ≤ max (X.snd * Y.fst) (X.snd * Y.snd)
    · obtain ⟨y, hy, rfl⟩ := exists_between_affine_right Y.fst_le_snd hB.1 hB.2
      exact ⟨X.snd, Set.right_mem_Icc.2 X.fst_le_snd, y, hy, rfl⟩
    · by_cases hC : min (X.fst * Y.fst) (X.snd * Y.fst) ≤ z ∧
          z ≤ max (X.fst * Y.fst) (X.snd * Y.fst)
      · obtain ⟨x, hx, rfl⟩ := exists_between_affine_left X.fst_le_snd hC.1 hC.2
        exact ⟨x, hx, Y.fst, Set.left_mem_Icc.2 Y.fst_le_snd, rfl⟩
      · have hD : min (X.fst * Y.snd) (X.snd * Y.snd) ≤ z ∧
            z ≤ max (X.fst * Y.snd) (X.snd * Y.snd) := by grind
        obtain ⟨x, hx, rfl⟩ := exists_between_affine_left X.fst_le_snd hD.1 hD.2
        exact ⟨x, hx, Y.snd, Set.right_mem_Icc.2 Y.fst_le_snd, rfl⟩

theorem mulReal_comm (X Y : NonemptyInterval ℝ) : X.mulReal Y = Y.mulReal X := by
  ext <;> simp [mul_comm, min_left_comm, min_comm, max_left_comm, max_comm]
@[simp, grind =] theorem zero_mulReal (X : NonemptyInterval ℝ) :
    (0 : NonemptyInterval ℝ).mulReal X = 0 := by ext <;> simp
@[simp, grind =] theorem mulReal_zero (X : NonemptyInterval ℝ) : X.mulReal 0 = 0 := by
  rw [mulReal_comm, zero_mulReal]
@[simp, grind =] theorem one_mulReal (X : NonemptyInterval ℝ) :
    (1 : NonemptyInterval ℝ).mulReal X = X := by ext <;> simp [X.fst_le_snd]
@[simp, grind =] theorem mulReal_one (X : NonemptyInterval ℝ) : X.mulReal 1 = X := by
  rw [mulReal_comm, one_mulReal]
@[simp, grind =] theorem pure_mulReal (a : ℝ) (X : NonemptyInterval ℝ) :
    (pure a).mulReal X = X.smulReal a := by ext <;> simp
@[simp, grind =] theorem mulReal_pure (X : NonemptyInterval ℝ) (b : ℝ) :
    X.mulReal (pure b) = X.smulReal b := by rw [mulReal_comm, pure_mulReal]
theorem mulReal_assoc (X Y Z : NonemptyInterval ℝ) :
    (X.mulReal Y).mulReal Z = X.mulReal (Y.mulReal Z) := by
  apply SetLike.coe_injective; ext w; simp only [SetLike.mem_coe, mem_mulReal_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, (mul_assoc x y z).symm⟩
  · rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, mul_assoc x y z⟩
@[simp, grind =] theorem neg_mulReal (X Y : NonemptyInterval ℝ) :
    (-X).mulReal Y = -(X.mulReal Y) := by
  ext <;> simp only [fst_mulReal, snd_mulReal, fst_neg, snd_neg, neg_mul,
    min_neg_neg, max_neg_neg] <;> simp only [min_comm, max_comm]
@[simp, grind =] theorem mulReal_neg (X Y : NonemptyInterval ℝ) :
    X.mulReal (-Y) = -(X.mulReal Y) := by rw [mulReal_comm, neg_mulReal, mulReal_comm]

theorem mulReal_add_subset (X Y Z : NonemptyInterval ℝ) :
    X.mulReal (Y + Z) ≤ X.mulReal Y + X.mulReal Z := by
  rw [← coe_subset_coe]; intro w hw; rw [SetLike.mem_coe, mem_mulReal_iff] at hw
  obtain ⟨x, hx, yz, ⟨hyz1, hyz2⟩, rfl⟩ := hw; rw [fst_add] at hyz1; rw [snd_add] at hyz2
  have h_sum : ∃ y ∈ Y, ∃ z ∈ Z, y + z = yz := by
    by_cases h1 : yz ≤ Y.fst + Z.snd
    · refine ⟨Y.fst, Set.left_mem_Icc.2 Y.fst_le_snd, yz - Y.fst, ⟨?_, ?_⟩, by ring⟩ <;> linarith
    · refine ⟨yz - Z.snd, ⟨?_, ?_⟩, Z.snd, Set.right_mem_Icc.2 Z.fst_le_snd, by ring⟩ <;> linarith
  obtain ⟨y, hy, z, hz, rfl⟩ := h_sum; rw [mul_add]
  exact ⟨add_le_add (mul_mem_mulReal hx hy).1 (mul_mem_mulReal hx hz).1,
    add_le_add (mul_mem_mulReal hx hy).2 (mul_mem_mulReal hx hz).2⟩

end ScalarMul

/-! ### 2. Generalized-Hukuhara difference -/

section GhSub

/-- Generalized Hukuhara ($gH$) difference `X ⊖_{gH} Y`. -/
def ghSub (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min (X.fst - Y.fst) (X.snd - Y.snd), max (X.fst - Y.fst) (X.snd - Y.snd)), min_le_max⟩

theorem ghSub_def (X Y : NonemptyInterval ℝ) : X.ghSub Y =
    ⟨(min (X.fst - Y.fst) (X.snd - Y.snd), max (X.fst - Y.fst) (X.snd - Y.snd)), min_le_max⟩ := rfl
@[simp, grind =] theorem fst_ghSub (X Y : NonemptyInterval ℝ) :
    (X.ghSub Y).fst = min (X.fst - Y.fst) (X.snd - Y.snd) := rfl
@[simp, grind =] theorem snd_ghSub (X Y : NonemptyInterval ℝ) :
    (X.ghSub Y).snd = max (X.fst - Y.fst) (X.snd - Y.snd) := rfl

theorem ghSub_eq_iff_add_or_sub (X Y C : NonemptyInterval ℝ) :
    C = X.ghSub Y ↔ X = Y + C ∨ Y = X - C := by
  constructor
  · rintro rfl; rcases le_total (X.fst - Y.fst) (X.snd - Y.snd) with h | h
    · left; ext <;> simp [h]
    · right; ext <;> simp [h]
  · rintro (h | h)
    · have h1 := congr_arg (fun I : NonemptyInterval ℝ ↦ I.fst) h
      have h2 := congr_arg (fun I : NonemptyInterval ℝ ↦ I.snd) h
      simp only [fst_add, snd_add] at h1 h2
      have h12 : X.fst - Y.fst ≤ X.snd - Y.snd := by linarith [C.fst_le_snd]
      ext <;> simp [h12] <;> linarith
    · have h1 := congr_arg (fun I : NonemptyInterval ℝ ↦ I.fst) h
      have h2 := congr_arg (fun I : NonemptyInterval ℝ ↦ I.snd) h
      simp only [fst_sub, snd_sub] at h1 h2
      have h21 : X.snd - Y.snd ≤ X.fst - Y.fst := by linarith [C.fst_le_snd]
      ext <;> simp [h21] <;> linarith

@[simp, grind =] theorem ghSub_self (X : NonemptyInterval ℝ) : X.ghSub X = 0 := by ext <;> simp
@[simp, grind =] theorem ghSub_zero (X : NonemptyInterval ℝ) : X.ghSub 0 = X := by
  ext <;> simp [X.fst_le_snd]
@[simp, grind =] theorem zero_ghSub (X : NonemptyInterval ℝ) :
    (0 : NonemptyInterval ℝ).ghSub X = -X := by ext <;> simp [X.fst_le_snd]
@[simp, grind =] theorem pure_ghSub_pure (a b : ℝ) :
    (pure a).ghSub (pure b) = pure (a - b) := by ext <;> simp
theorem neg_ghSub (X Y : NonemptyInterval ℝ) : -(X.ghSub Y) = Y.ghSub X := by
  ext
  · rw [fst_neg, snd_ghSub, fst_ghSub, ← min_neg_neg, neg_sub, neg_sub]
  · rw [snd_neg, fst_ghSub, snd_ghSub, ← max_neg_neg, neg_sub, neg_sub]
theorem ghSub_neg (X Y : NonemptyInterval ℝ) : (-X).ghSub (-Y) = -(X.ghSub Y) := by
  rw [neg_ghSub]; ext <;>
    simp only [fst_ghSub, snd_ghSub, fst_neg, snd_neg, neg_sub_neg, min_comm, max_comm]

theorem smulReal_ghSub (r : ℝ) (X Y : NonemptyInterval ℝ) :
    (X.ghSub Y).smulReal r = (X.smulReal r).ghSub (Y.smulReal r) := by
  rcases le_total 0 r with hr | hr
  · ext
    · simp only [fst_smulReal_of_nonneg hr, snd_smulReal_of_nonneg hr, fst_ghSub, ← mul_sub]
      exact Monotone.map_min fun _ _ h ↦ mul_le_mul_of_nonneg_left h hr
    · simp only [fst_smulReal_of_nonneg hr, snd_smulReal_of_nonneg hr, snd_ghSub, ← mul_sub]
      exact Monotone.map_max fun _ _ h ↦ mul_le_mul_of_nonneg_left h hr
  · ext
    · simp only [fst_smulReal_of_nonpos hr, snd_smulReal_of_nonpos hr,
        snd_ghSub, fst_ghSub, ← mul_sub]
      rw [min_comm]; exact Antitone.map_max fun _ _ h ↦ mul_le_mul_of_nonpos_left h hr
    · simp only [fst_smulReal_of_nonpos hr, snd_smulReal_of_nonpos hr,
        fst_ghSub, snd_ghSub, ← mul_sub]
      rw [max_comm]; exact Antitone.map_min fun _ _ h ↦ mul_le_mul_of_nonpos_left h hr

@[simp, grind =] theorem add_ghSub_add_right (X Y Z : NonemptyInterval ℝ) :
    (X + Z).ghSub (Y + Z) = X.ghSub Y := by ext <;> simp
@[simp, grind =] theorem add_ghSub_add_left (Z X Y : NonemptyInterval ℝ) :
    (Z + X).ghSub (Z + Y) = X.ghSub Y := by ext <;> simp
@[simp, grind =] theorem length_ghSub (X Y : NonemptyInterval ℝ) :
    (X.ghSub Y).length = |X.length - Y.length| := by
  simp only [length, snd_ghSub, fst_ghSub, max_sub_min_eq_abs]; congr 1; ring
theorem ghSub_le_ghSub_add_ghSub (X Y Z : NonemptyInterval ℝ) :
    X.ghSub Z ≤ X.ghSub Y + Y.ghSub Z := by
  rw [le_def]; simp only [fst_add, fst_ghSub, snd_add, snd_ghSub]
  exact ⟨le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (by ring))
      ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (by ring)),
    max_le ((by ring : X.fst - Z.fst = (X.fst - Y.fst) + (Y.fst - Z.fst)).symm ▸
        add_le_add (le_max_left _ _) (le_max_left _ _))
      ((by ring : X.snd - Z.snd = (X.snd - Y.snd) + (Y.snd - Z.snd)).symm ▸
        add_le_add (le_max_right _ _) (le_max_right _ _))⟩

end GhSub

/-! ### 3. Interval dominance relations, comparability, and $gH$-difference inequalities -/

section Dominance

/-- Interval dominance partial order `X ≼ Y ↔ X.fst ≤ Y.fst ∧ X.snd ≤ Y.snd`. -/
def domLe (X Y : NonemptyInterval ℝ) : Prop := X.fst ≤ Y.fst ∧ X.snd ≤ Y.snd
theorem domLe_def (X Y : NonemptyInterval ℝ) : X.domLe Y ↔ X.fst ≤ Y.fst ∧ X.snd ≤ Y.snd :=
  Iff.rfl
@[simp, grind =] theorem domLe_iff (X Y : NonemptyInterval ℝ) :
    X.domLe Y ↔ X.fst ≤ Y.fst ∧ X.snd ≤ Y.snd := Iff.rfl

/-- Strict interval dominance `X ≺ Y ↔ X.domLe Y ∧ X ≠ Y`. -/
def domLt (X Y : NonemptyInterval ℝ) : Prop := X.domLe Y ∧ X ≠ Y
theorem domLt_def (X Y : NonemptyInterval ℝ) : X.domLt Y ↔ X.domLe Y ∧ X ≠ Y := Iff.rfl
@[simp, grind =] theorem domLt_iff_domLe_and_ne (X Y : NonemptyInterval ℝ) :
    X.domLt Y ↔ X.domLe Y ∧ X ≠ Y := Iff.rfl
theorem domLt_iff (X Y : NonemptyInterval ℝ) :
    X.domLt Y ↔ (X.fst ≤ Y.fst ∧ X.snd ≤ Y.snd) ∧ (X.fst < Y.fst ∨ X.snd < Y.snd) := by
  rw [domLt_iff_domLe_and_ne, domLe_iff]; constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩; refine ⟨⟨h1, h2⟩, ?_⟩
    by_contra h; push Not at h; exact hne (by ext <;> exact le_antisymm (by assumption) (by grind))
  · rintro ⟨⟨h1, h2⟩, h | h⟩
    · exact ⟨⟨h1, h2⟩, fun heq ↦ h.ne (congr_arg (fun I : NonemptyInterval ℝ ↦ I.fst) heq)⟩
    · exact ⟨⟨h1, h2⟩, fun heq ↦ h.ne (congr_arg (fun I : NonemptyInterval ℝ ↦ I.snd) heq)⟩

/-- Strong strict dominance `X ≺_s Y ↔ X.fst < Y.fst ∧ X.snd < Y.snd`. -/
def strongDomLt (X Y : NonemptyInterval ℝ) : Prop := X.fst < Y.fst ∧ X.snd < Y.snd
theorem strongDomLt_def (X Y : NonemptyInterval ℝ) :
    X.strongDomLt Y ↔ X.fst < Y.fst ∧ X.snd < Y.snd := Iff.rfl
@[simp, grind =] theorem strongDomLt_iff (X Y : NonemptyInterval ℝ) :
    X.strongDomLt Y ↔ X.fst < Y.fst ∧ X.snd < Y.snd := Iff.rfl

/-- Comparability under interval dominance: `X.domLe Y ∨ Y.domLe X`. -/
def Comparable (X Y : NonemptyInterval ℝ) : Prop := X.domLe Y ∨ Y.domLe X
theorem comparable_def (X Y : NonemptyInterval ℝ) : Comparable X Y ↔ X.domLe Y ∨ Y.domLe X :=
  Iff.rfl
@[simp, grind =] theorem comparable_iff (X Y : NonemptyInterval ℝ) :
    Comparable X Y ↔ X.domLe Y ∨ Y.domLe X := Iff.rfl
theorem comparable_refl (X : NonemptyInterval ℝ) : Comparable X X := Or.inl ⟨le_rfl, le_rfl⟩
theorem comparable_symm {X Y : NonemptyInterval ℝ} (h : Comparable X Y) : Comparable Y X := h.symm

theorem pure_domLe_pure (a b : ℝ) : (pure a).domLe (pure b) ↔ a ≤ b := by simp
theorem pure_domLt_pure (a b : ℝ) : (pure a).domLt (pure b) ↔ a < b := by
  simp [pure_injective.eq_iff, lt_iff_le_and_ne]

theorem domLe_refl (X : NonemptyInterval ℝ) : X.domLe X := ⟨le_rfl, le_rfl⟩
theorem domLe_trans {X Y Z : NonemptyInterval ℝ} (h1 : X.domLe Y) (h2 : Y.domLe Z) :
    X.domLe Z := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
theorem domLe_antisymm {X Y : NonemptyInterval ℝ} (h1 : X.domLe Y) (h2 : Y.domLe X) :
    X = Y := by ext <;> exact le_antisymm (by grind) (by grind)
theorem domLe_of_domLt {X Y : NonemptyInterval ℝ} (h : X.domLt Y) : X.domLe Y := h.1
theorem domLt_irrefl (X : NonemptyInterval ℝ) : ¬X.domLt X := fun h ↦ h.2 rfl
theorem domLt_asymm {X Y : NonemptyInterval ℝ} (h : X.domLt Y) : ¬Y.domLt X :=
  fun h' ↦ h.2 (domLe_antisymm h.1 h'.1)
theorem domLt_trans {X Y Z : NonemptyInterval ℝ} (h1 : X.domLt Y) (h2 : Y.domLt Z) :
    X.domLt Z := ⟨domLe_trans h1.1 h2.1, fun h ↦ h1.2 (domLe_antisymm h1.1 (h ▸ h2.1))⟩
theorem domLt_of_domLt_of_domLe {X Y Z : NonemptyInterval ℝ} (h1 : X.domLt Y) (h2 : Y.domLe Z) :
    X.domLt Z := ⟨domLe_trans h1.1 h2, fun h ↦ h1.2 (domLe_antisymm h1.1 (h ▸ h2))⟩
theorem domLt_of_domLe_of_domLt {X Y Z : NonemptyInterval ℝ} (h1 : X.domLe Y) (h2 : Y.domLt Z) :
    X.domLt Z := ⟨domLe_trans h1 h2.1, fun h ↦ h2.2 (domLe_antisymm h2.1 (h ▸ h1))⟩
theorem domLt_of_strongDomLt {X Y : NonemptyInterval ℝ} (h : X.strongDomLt Y) : X.domLt Y :=
  ⟨⟨h.1.le, h.2.le⟩, fun heq ↦ h.1.ne (congr_arg (fun I : NonemptyInterval ℝ ↦ I.fst) heq)⟩

theorem domLe_add (X : NonemptyInterval ℝ) {Y : NonemptyInterval ℝ}
    (hY : (0 : NonemptyInterval ℝ).domLe Y) : X.domLe (X + Y) :=
  ⟨le_add_of_nonneg_right hY.1, le_add_of_nonneg_right hY.2⟩
theorem add_domLe_add {X₁ Y₁ X₂ Y₂ : NonemptyInterval ℝ}
    (h1 : X₁.domLe Y₁) (h2 : X₂.domLe Y₂) : (X₁ + X₂).domLe (Y₁ + Y₂) :=
  ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩
theorem add_domLe_add_left (Z : NonemptyInterval ℝ) {X Y : NonemptyInterval ℝ}
    (h : X.domLe Y) : (Z + X).domLe (Z + Y) := add_domLe_add (domLe_refl Z) h
theorem add_domLe_add_right {X Y : NonemptyInterval ℝ} (h : X.domLe Y)
    (Z : NonemptyInterval ℝ) : (X + Z).domLe (Y + Z) := add_domLe_add h (domLe_refl Z)
theorem add_domLe_add_iff_left (Z X Y : NonemptyInterval ℝ) :
    (Z + X).domLe (Z + Y) ↔ X.domLe Y := by simp [domLe_iff]
theorem add_domLe_add_iff_right (X Y Z : NonemptyInterval ℝ) :
    (X + Z).domLe (Y + Z) ↔ X.domLe Y := by simp [domLe_iff]

theorem sum_domLe_sum {ι : Type*} (s : Finset ι) {f g : ι → NonemptyInterval ℝ}
    (h : ∀ i ∈ s, (f i).domLe (g i)) : (∑ i ∈ s, f i).domLe (∑ i ∈ s, g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_domLe_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem smulReal_domLe_of_nonneg {r : ℝ} (hr : 0 ≤ r) {X Y : NonemptyInterval ℝ}
    (h : X.domLe Y) : (X.smulReal r).domLe (Y.smulReal r) :=
  ⟨by rw [fst_smulReal_of_nonneg hr, fst_smulReal_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left h.1 hr,
   by rw [snd_smulReal_of_nonneg hr, snd_smulReal_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left h.2 hr⟩
theorem smulReal_domLe_of_nonpos {r : ℝ} (hr : r ≤ 0) {X Y : NonemptyInterval ℝ}
    (h : X.domLe Y) : (Y.smulReal r).domLe (X.smulReal r) :=
  ⟨by rw [fst_smulReal_of_nonpos hr, fst_smulReal_of_nonpos hr]
      exact mul_le_mul_of_nonpos_left h.2 hr,
   by rw [snd_smulReal_of_nonpos hr, snd_smulReal_of_nonpos hr]
      exact mul_le_mul_of_nonpos_left h.1 hr⟩

theorem neg_domLe_neg_iff (X Y : NonemptyInterval ℝ) :
    (-X).domLe (-Y) ↔ Y.domLe X := by simp [domLe_iff, and_comm]
theorem zero_domLe_ghSub_iff (X Y : NonemptyInterval ℝ) :
    (0 : NonemptyInterval ℝ).domLe (X.ghSub Y) ↔ Y.domLe X := by
  simp only [domLe_iff, fst_zero, snd_zero, fst_ghSub, snd_ghSub, le_min_iff, le_max_iff,
    sub_nonneg]; exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, Or.inl h1⟩⟩
theorem ghSub_domLe_zero_iff (X Y : NonemptyInterval ℝ) :
    (X.ghSub Y).domLe 0 ↔ X.domLe Y := by
  simp only [domLe_iff, fst_zero, snd_zero, fst_ghSub, snd_ghSub, min_le_iff, max_le_iff,
    sub_nonpos]; exact ⟨fun ⟨_, ⟨h1, h2⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, ⟨h1, h2⟩⟩⟩

theorem domLe_ghSub_of_add_domLe {X Y C : NonemptyInterval ℝ} (h : (Y + C).domLe X) :
    C.domLe (X.ghSub Y) := by
  simp only [domLe_iff, fst_add, snd_add, fst_ghSub, snd_ghSub] at h ⊢
  exact ⟨le_min (by linarith) (by linarith [C.fst_le_snd]), le_max_iff.2 (Or.inr (by linarith))⟩
theorem domLe_ghSub_of_add_domLe_add {A B C D : NonemptyInterval ℝ}
    (h : (A + B).domLe (C + D)) : A.domLe ((C + D).ghSub B) :=
  domLe_ghSub_of_add_domLe (by simpa [add_comm] using h)
theorem ghSub_domLe_ghSub_of_add_domLe_add {A B C D : NonemptyInterval ℝ}
    (h : (A + B).domLe (C + D)) : (A.ghSub C).domLe (D.ghSub B) := by
  simp only [domLe_iff, fst_add, snd_add, fst_ghSub, snd_ghSub] at h ⊢
  exact ⟨min_le_min (by linarith) (by linarith), max_le_max (by linarith) (by linarith)⟩
theorem ghSub_domLe_of_domLe_add {X Y C : NonemptyInterval ℝ} (h : X.domLe (Y + C)) :
    (X.ghSub Y).domLe C := by
  simp only [domLe_iff, fst_add, snd_add, fst_ghSub, snd_ghSub] at h ⊢
  exact ⟨min_le_iff.2 (Or.inl (by linarith)), max_le (by linarith [C.fst_le_snd]) (by linarith)⟩
theorem ghSub_domLe_ghSub_left {X₁ X₂ : NonemptyInterval ℝ} (h : X₁.domLe X₂)
    (Y : NonemptyInterval ℝ) : (X₁.ghSub Y).domLe (X₂.ghSub Y) :=
  ⟨min_le_min (sub_le_sub_right h.1 _) (sub_le_sub_right h.2 _),
   max_le_max (sub_le_sub_right h.1 _) (sub_le_sub_right h.2 _)⟩
theorem ghSub_domLe_ghSub_right (X : NonemptyInterval ℝ) {Y₁ Y₂ : NonemptyInterval ℝ}
    (h : Y₁.domLe Y₂) : (X.ghSub Y₂).domLe (X.ghSub Y₁) :=
  ⟨min_le_min (sub_le_sub_left h.1 _) (sub_le_sub_left h.2 _),
   max_le_max (sub_le_sub_left h.1 _) (sub_le_sub_left h.2 _)⟩

end Dominance

end NonemptyInterval

namespace IntervalDominance
/-- Interval dominance relation `X ≼ Y`. -/
scoped infixl:50 " ≼ " => NonemptyInterval.domLe
/-- Strict interval dominance relation `X ≺ Y`. -/
scoped infixl:50 " ≺ " => NonemptyInterval.domLt
end IntervalDominance

namespace NonemptyInterval

/-! ### 4. Order infima, suprema, and finite comparable extrema -/

section Extrema

/-- Finite dominance maximum `max_{a ∈ s} f a` over a nonempty `Finset α`. -/
def finsetMaxDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(s.sup' hs (fun a ↦ (f a).fst), s.sup' hs (fun a ↦ (f a).snd)),
    Finset.sup'_le hs _ fun a ha ↦ (f a).fst_le_snd.trans (Finset.le_sup' (fun b ↦ (f b).snd) ha)⟩

theorem finsetMaxDom_def {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → NonemptyInterval ℝ) :
    finsetMaxDom s hs f = ⟨(s.sup' hs (fun a ↦ (f a).fst), s.sup' hs (fun a ↦ (f a).snd)),
      Finset.sup'_le hs _ fun a ha ↦
        (f a).fst_le_snd.trans (Finset.le_sup' (fun b ↦ (f b).snd) ha)⟩ := rfl
@[simp, grind =] theorem fst_finsetMaxDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : (finsetMaxDom s hs f).fst = s.sup' hs (fun a ↦ (f a).fst) := rfl
@[simp, grind =] theorem snd_finsetMaxDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : (finsetMaxDom s hs f).snd = s.sup' hs (fun a ↦ (f a).snd) := rfl
theorem domLe_finsetMaxDom {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) {a : α} (ha : a ∈ s) : (f a).domLe (finsetMaxDom s hs f) :=
  ⟨Finset.le_sup' (fun b ↦ (f b).fst) ha, Finset.le_sup' (fun b ↦ (f b).snd) ha⟩
theorem finsetMaxDom_domLe {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → NonemptyInterval ℝ} {Z : NonemptyInterval ℝ} (h : ∀ a ∈ s, (f a).domLe Z) :
    (finsetMaxDom s hs f).domLe Z :=
  ⟨Finset.sup'_le hs _ fun a ha ↦ (h a ha).1, Finset.sup'_le hs _ fun a ha ↦ (h a ha).2⟩
theorem finsetMaxDom_domLe_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) (Z : NonemptyInterval ℝ) :
    (finsetMaxDom s hs f).domLe Z ↔ ∀ a ∈ s, (f a).domLe Z :=
  ⟨fun h _ ha ↦ domLe_trans (domLe_finsetMaxDom hs f ha) h, finsetMaxDom_domLe hs⟩

theorem finsetMaxDom_mem_image {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) (hcomp : ∀ a ∈ s, ∀ b ∈ s, Comparable (f a) (f b)) :
    finsetMaxDom s hs f ∈ f '' (s : Set α) := by
  classical induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, by ext <;> simp⟩
    · obtain ⟨b, hb_mem, hb_eq⟩ := ih ht fun x hx y hy ↦
        hcomp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hs' := Finset.insert_nonempty a t
      rcases hcomp a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb_mem) with
        hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb_mem, domLe_antisymm
          (domLe_finsetMaxDom hs' f (Finset.mem_insert_of_mem hb_mem))
          (finsetMaxDom_domLe hs' fun c hc ↦ ?_)⟩
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hab
        · exact hb_eq ▸ domLe_finsetMaxDom ht f hc'
      · refine ⟨a, Finset.mem_insert_self a t, domLe_antisymm
          (domLe_finsetMaxDom hs' f (Finset.mem_insert_self a t))
          (finsetMaxDom_domLe hs' fun c hc ↦ ?_)⟩
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact domLe_refl _
        · exact domLe_trans (domLe_finsetMaxDom ht f hc') (hb_eq.symm ▸ hba)

/-- Finite dominance minimum `min_{a ∈ s} f a` over a nonempty `Finset α`. -/
def finsetMinDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(s.inf' hs (fun a ↦ (f a).fst), s.inf' hs (fun a ↦ (f a).snd)),
    Finset.le_inf' hs _ fun a ha ↦ (Finset.inf'_le (fun b ↦ (f b).fst) ha).trans (f a).fst_le_snd⟩

theorem finsetMinDom_def {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → NonemptyInterval ℝ) :
    finsetMinDom s hs f = ⟨(s.inf' hs (fun a ↦ (f a).fst), s.inf' hs (fun a ↦ (f a).snd)),
      Finset.le_inf' hs _ fun a ha ↦
        (Finset.inf'_le (fun b ↦ (f b).fst) ha).trans (f a).fst_le_snd⟩ := rfl
@[simp, grind =] theorem fst_finsetMinDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : (finsetMinDom s hs f).fst = s.inf' hs (fun a ↦ (f a).fst) := rfl
@[simp, grind =] theorem snd_finsetMinDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : (finsetMinDom s hs f).snd = s.inf' hs (fun a ↦ (f a).snd) := rfl
theorem finsetMinDom_domLe {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) {a : α} (ha : a ∈ s) : (finsetMinDom s hs f).domLe (f a) :=
  ⟨Finset.inf'_le (fun b ↦ (f b).fst) ha, Finset.inf'_le (fun b ↦ (f b).snd) ha⟩
theorem domLe_finsetMinDom {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → NonemptyInterval ℝ} {Z : NonemptyInterval ℝ} (h : ∀ a ∈ s, Z.domLe (f a)) :
    Z.domLe (finsetMinDom s hs f) :=
  ⟨Finset.le_inf' hs _ fun a ha ↦ (h a ha).1, Finset.le_inf' hs _ fun a ha ↦ (h a ha).2⟩
theorem domLe_finsetMinDom_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) (Z : NonemptyInterval ℝ) :
    Z.domLe (finsetMinDom s hs f) ↔ ∀ a ∈ s, Z.domLe (f a) :=
  ⟨fun h _ ha ↦ domLe_trans h (finsetMinDom_domLe hs f ha), domLe_finsetMinDom hs⟩

private theorem finsetMinDom_eq_neg_finsetMaxDom_neg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : finsetMinDom s hs f = -finsetMaxDom s hs (fun a ↦ -f a) := by
  apply domLe_antisymm
  · rw [← neg_domLe_neg_iff, neg_neg]
    exact finsetMaxDom_domLe hs fun a ha ↦ (neg_domLe_neg_iff _ _).2 (finsetMinDom_domLe hs f ha)
  · exact domLe_finsetMinDom hs fun a ha ↦
      (neg_domLe_neg_iff _ _).1 (by rw [neg_neg]; exact domLe_finsetMaxDom hs (fun b ↦ -f b) ha)

theorem finsetMinDom_mem_image {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) (hcomp : ∀ a ∈ s, ∀ b ∈ s, Comparable (f a) (f b)) :
    finsetMinDom s hs f ∈ f '' (s : Set α) := by
  have hcomp' : ∀ a ∈ s, ∀ b ∈ s, Comparable (-f a) (-f b) := fun a ha b hb ↦ by
    rcases hcomp a ha b hb with h | h
    · exact Or.inr ((neg_domLe_neg_iff _ _).2 h)
    · exact Or.inl ((neg_domLe_neg_iff _ _).2 h)
  obtain ⟨a, ha, haeq⟩ := finsetMaxDom_mem_image s hs (fun x ↦ -f x) hcomp'
  exact ⟨a, ha, by rw [finsetMinDom_eq_neg_finsetMaxDom_neg, ← haeq, neg_neg]⟩

private theorem bddBelow_snd_of_bddBelow_fst {S : Set (NonemptyInterval ℝ)}
    (hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S)) :
    BddBelow ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) :=
  let ⟨m, hm⟩ := hbdd; ⟨m, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hm ⟨X, hX, rfl⟩).trans X.fst_le_snd⟩

private theorem bddAbove_fst_of_bddAbove_snd {S : Set (NonemptyInterval ℝ)}
    (hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)) :
    BddAbove ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) :=
  let ⟨M, hM⟩ := hbdd; ⟨M, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ X.fst_le_snd.trans (hM ⟨X, hX, rfl⟩)⟩

private theorem image_smulReal_endpoints (S : Set (NonemptyInterval ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fun X : NonemptyInterval ℝ ↦ X.fst) '' ((·.smulReal δ) '' S) =
        (δ • ·) '' ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) ∧
      (fun X : NonemptyInterval ℝ ↦ X.snd) '' ((·.smulReal δ) '' S) =
        (δ • ·) '' ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) := by
  refine ⟨?_, ?_⟩ <;> ext y <;> constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X.fst, ⟨X, hX, rfl⟩, (fst_smulReal_of_nonneg hδ X).symm⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X.smulReal δ, ⟨X, hX, rfl⟩, fst_smulReal_of_nonneg hδ X⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X.snd, ⟨X, hX, rfl⟩, (snd_smulReal_of_nonneg hδ X).symm⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X.smulReal δ, ⟨X, hX, rfl⟩, snd_smulReal_of_nonneg hδ X⟩

private theorem image2_add_endpoints (S T : Set (NonemptyInterval ℝ)) :
    (fun X : NonemptyInterval ℝ ↦ X.fst) '' Set.image2 (· + ·) S T =
        ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) +
          ((fun X : NonemptyInterval ℝ ↦ X.fst) '' T) ∧
      (fun X : NonemptyInterval ℝ ↦ X.snd) '' Set.image2 (· + ·) S T =
        ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) +
          ((fun X : NonemptyInterval ℝ ↦ X.snd) '' T) := by
  refine ⟨?_, ?_⟩ <;> ext y <;> simp [Set.mem_add]

/-- Order-theoretic infimum of `S : Set (NonemptyInterval ℝ)` under interval dominance. -/
noncomputable def sInfDom (S : Set (NonemptyInterval ℝ)) : NonemptyInterval ℝ :=
  ⟨(sInf ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S),
    max (sInf ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
      (sInf ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S))), le_max_left _ _⟩

theorem sInfDom_def (S : Set (NonemptyInterval ℝ)) : sInfDom S =
    ⟨(sInf ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S),
      max (sInf ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
        (sInf ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S))), le_max_left _ _⟩ := rfl
@[simp, grind =] theorem fst_sInfDom (S : Set (NonemptyInterval ℝ)) :
    (sInfDom S).fst = sInf ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) := rfl
theorem snd_sInfDom {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S)) :
    (sInfDom S).snd = sInf ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) :=
  max_eq_right (le_csInf (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦
    hXeq ▸ (csInf_le hbdd ⟨X, hX, rfl⟩).trans X.fst_le_snd)

theorem sInfDom_domLe {S : Set (NonemptyInterval ℝ)}
    (hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
    {X : NonemptyInterval ℝ} (hX : X ∈ S) : (sInfDom S).domLe X :=
  ⟨csInf_le hbdd ⟨X, hX, rfl⟩,
    (snd_sInfDom ⟨X, hX⟩ hbdd).symm ▸ csInf_le (bddBelow_snd_of_bddBelow_fst hbdd) ⟨X, hX, rfl⟩⟩

theorem domLe_sInfDom {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    {Z : NonemptyInterval ℝ} (hZ : ∀ X ∈ S, Z.domLe X) : Z.domLe (sInfDom S) := by
  have hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) :=
    ⟨Z.fst, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).1⟩
  refine ⟨le_csInf (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).1, ?_⟩
  rw [snd_sInfDom hS hbdd]; exact le_csInf (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).2

theorem sInfDom_anti {S T : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' T)) (hST : S ⊆ T) :
    (sInfDom T).domLe (sInfDom S) := domLe_sInfDom hS fun _ hX ↦ sInfDom_domLe hbdd (hST hX)

theorem smulReal_sInfDom_of_nonneg {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sInfDom S).smulReal δ = sInfDom ((·.smulReal δ) '' S) := by
  obtain ⟨hfst, hsnd⟩ := image_smulReal_endpoints S hδ
  have hbdd' : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' ((·.smulReal δ) '' S)) := by
    obtain ⟨m, hm⟩ := hbdd; rw [hfst]
    exact ⟨δ * m, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ mul_le_mul_of_nonneg_left (hm hx) hδ⟩
  ext
  · rw [fst_smulReal_of_nonneg hδ, fst_sInfDom, fst_sInfDom, hfst]
    exact (Real.sInf_smul_of_nonneg hδ _).symm
  · rw [snd_smulReal_of_nonneg hδ, snd_sInfDom hS hbdd, snd_sInfDom (hS.image _) hbdd', hsnd]
    exact (Real.sInf_smul_of_nonneg hδ _).symm

theorem add_sInfDom_domLe_sInfDom_add {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → NonemptyInterval ℝ}
    (hf : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' (f '' s)))
    (hg : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' (g '' s))) :
    (sInfDom (f '' s) + sInfDom (g '' s)).domLe (sInfDom ((fun a ↦ f a + g a) '' s)) :=
  domLe_sInfDom (hs.image _) fun _ ⟨a, ha, haeq⟩ ↦
    haeq ▸ add_domLe_add (sInfDom_domLe hf ⟨a, ha, rfl⟩) (sInfDom_domLe hg ⟨a, ha, rfl⟩)

theorem sInfDom_image2_add {S T : Set (NonemptyInterval ℝ)} (hS : S.Nonempty) (hT : T.Nonempty)
    (hbS : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
    (hbT : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' T)) :
    sInfDom (Set.image2 (· + ·) S T) = sInfDom S + sInfDom T := by
  obtain ⟨hfst, hsnd⟩ := image2_add_endpoints S T
  have hbST : BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' Set.image2 (· + ·) S T) :=
    hfst ▸ hbS.add hbT
  ext
  · rw [fst_sInfDom, fst_add, fst_sInfDom, fst_sInfDom, hfst]
    exact csInf_add (hS.image _) hbS (hT.image _) hbT
  · rw [snd_sInfDom (hS.image2 hT) hbST, snd_add, snd_sInfDom hS hbS, snd_sInfDom hT hbT, hsnd]
    exact csInf_add (hS.image _) (bddBelow_snd_of_bddBelow_fst hbS)
      (hT.image _) (bddBelow_snd_of_bddBelow_fst hbT)

/-- Order-theoretic supremum of `S : Set (NonemptyInterval ℝ)` under interval dominance. -/
noncomputable def sSupDom (S : Set (NonemptyInterval ℝ)) : NonemptyInterval ℝ :=
  ⟨(min (sSup ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
      (sSup ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)),
    sSup ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)), min_le_right _ _⟩

theorem sSupDom_def (S : Set (NonemptyInterval ℝ)) : sSupDom S =
    ⟨(min (sSup ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S))
        (sSup ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)),
      sSup ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)), min_le_right _ _⟩ := rfl
@[simp, grind =] theorem snd_sSupDom (S : Set (NonemptyInterval ℝ)) :
    (sSupDom S).snd = sSup ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) := rfl
theorem fst_sSupDom {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)) :
    (sSupDom S).fst = sSup ((fun X : NonemptyInterval ℝ ↦ X.fst) '' S) :=
  min_eq_left (csSup_le (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦
    hXeq ▸ X.fst_le_snd.trans (le_csSup hbdd ⟨X, hX, rfl⟩))

theorem domLe_sSupDom {S : Set (NonemptyInterval ℝ)}
    (hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S))
    {X : NonemptyInterval ℝ} (hX : X ∈ S) : X.domLe (sSupDom S) :=
  ⟨(fst_sSupDom ⟨X, hX⟩ hbdd).symm ▸ le_csSup (bddAbove_fst_of_bddAbove_snd hbdd) ⟨X, hX, rfl⟩,
    le_csSup hbdd ⟨X, hX, rfl⟩⟩

theorem sSupDom_domLe {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    {Z : NonemptyInterval ℝ} (hZ : ∀ X ∈ S, X.domLe Z) : (sSupDom S).domLe Z := by
  have hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S) :=
    ⟨Z.snd, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).2⟩
  refine ⟨?_, csSup_le (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).2⟩
  rw [fst_sSupDom hS hbdd]; exact csSup_le (hS.image _) fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hZ X hX).1

theorem sSupDom_mono {S T : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' T)) (hST : S ⊆ T) :
    (sSupDom S).domLe (sSupDom T) := sSupDom_domLe hS fun _ hX ↦ domLe_sSupDom hbdd (hST hX)

theorem smulReal_sSupDom_of_nonneg {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sSupDom S).smulReal δ = sSupDom ((·.smulReal δ) '' S) := by
  obtain ⟨hfst, hsnd⟩ := image_smulReal_endpoints S hδ
  have hbdd' : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' ((·.smulReal δ) '' S)) := by
    obtain ⟨M, hM⟩ := hbdd; rw [hsnd]
    exact ⟨δ * M, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ mul_le_mul_of_nonneg_left (hM hx) hδ⟩
  ext
  · rw [fst_smulReal_of_nonneg hδ, fst_sSupDom hS hbdd, fst_sSupDom (hS.image _) hbdd', hfst]
    exact (Real.sSup_smul_of_nonneg hδ _).symm
  · rw [snd_smulReal_of_nonneg hδ, snd_sSupDom, snd_sSupDom, hsnd]
    exact (Real.sSup_smul_of_nonneg hδ _).symm

theorem sSupDom_add_domLe_add_sSupDom {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → NonemptyInterval ℝ}
    (hf : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' (f '' s)))
    (hg : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' (g '' s))) :
    (sSupDom ((fun a ↦ f a + g a) '' s)).domLe (sSupDom (f '' s) + sSupDom (g '' s)) :=
  sSupDom_domLe (hs.image _) fun _ ⟨a, ha, haeq⟩ ↦
    haeq ▸ add_domLe_add (domLe_sSupDom hf ⟨a, ha, rfl⟩) (domLe_sSupDom hg ⟨a, ha, rfl⟩)

theorem sSupDom_image2_add {S T : Set (NonemptyInterval ℝ)} (hS : S.Nonempty) (hT : T.Nonempty)
    (hbS : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' S))
    (hbT : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' T)) :
    sSupDom (Set.image2 (· + ·) S T) = sSupDom S + sSupDom T := by
  obtain ⟨hfst, hsnd⟩ := image2_add_endpoints S T
  have hbST : BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' Set.image2 (· + ·) S T) :=
    hsnd ▸ hbS.add hbT
  ext
  · rw [fst_sSupDom (hS.image2 hT) hbST, fst_add, fst_sSupDom hS hbS, fst_sSupDom hT hbT, hfst]
    exact csSup_add (hS.image _) (bddAbove_fst_of_bddAbove_snd hbS)
      (hT.image _) (bddAbove_fst_of_bddAbove_snd hbT)
  · rw [snd_sSupDom, snd_add, snd_sSupDom, snd_sSupDom, hsnd]
    exact csSup_add (hS.image _) hbS (hT.image _) hbT

theorem sSupDom_finset_eq_finsetMaxDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : sSupDom (f '' (s : Set α)) = finsetMaxDom s hs f := by
  refine domLe_antisymm (sSupDom_domLe (hs.to_set.image f) ?_)
    (finsetMaxDom_domLe hs fun a ha ↦ ?_)
  · rintro _ ⟨a, ha, rfl⟩; exact domLe_finsetMaxDom hs f ha
  · refine domLe_sSupDom ⟨(finsetMaxDom s hs f).snd, ?_⟩ ⟨a, ha, rfl⟩
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact (domLe_finsetMaxDom hs f hb).2

theorem sInfDom_finset_eq_finsetMinDom {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → NonemptyInterval ℝ) : sInfDom (f '' (s : Set α)) = finsetMinDom s hs f := by
  refine domLe_antisymm (domLe_finsetMinDom hs fun a ha ↦ ?_)
    (domLe_sInfDom (hs.to_set.image f) ?_)
  · refine sInfDom_domLe ⟨(finsetMinDom s hs f).fst, ?_⟩ ⟨a, ha, rfl⟩
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact (finsetMinDom_domLe hs f hb).1
  · rintro _ ⟨a, ha, rfl⟩; exact finsetMinDom_domLe hs f ha

end Extrema

/-! ### 5. Extended intervals `WithTop (WithBot (NonemptyInterval ℝ))` -/

section Extended

/-- Extended closed bounded intervals `I(ℝ) ∪ {-∞, +∞}`. -/
abbrev ExtInterval := WithTop (WithBot (NonemptyInterval ℝ))

/-- Canonical inclusion `I(ℝ) → ExtInterval` (`WithTop.some ∘ WithBot.some`). -/
@[coe, match_pattern] def toExt (X : NonemptyInterval ℝ) : ExtInterval :=
  WithTop.some (WithBot.some X)

theorem toExt_def (X : NonemptyInterval ℝ) : toExt X = WithTop.some (WithBot.some X) := rfl
theorem toExt_injective : Function.Injective toExt :=
  WithTop.coe_injective.comp WithBot.coe_injective
@[simp, grind =] theorem toExt_inj {X Y : NonemptyInterval ℝ} : toExt X = toExt Y ↔ X = Y :=
  toExt_injective.eq_iff
@[simp] theorem toExt_ne_bot (X : NonemptyInterval ℝ) : toExt X ≠ ⊥ := by rintro ⟨⟩
@[simp] theorem toExt_ne_top (X : NonemptyInterval ℝ) : toExt X ≠ ⊤ := by rintro ⟨⟩
@[simp] theorem toExt_zero : toExt (0 : NonemptyInterval ℝ) = (0 : ExtInterval) := rfl

/-- Embedding from `WithTop (NonemptyInterval ℝ)` into `ExtInterval`. -/
def toExtOfWithTop : WithTop (NonemptyInterval ℝ) → ExtInterval := WithTop.map WithBot.some
theorem toExtOfWithTop_def (x : WithTop (NonemptyInterval ℝ)) :
    toExtOfWithTop x = WithTop.map WithBot.some x := rfl
@[simp, grind =] theorem toExtOfWithTop_top :
    toExtOfWithTop (⊤ : WithTop (NonemptyInterval ℝ)) = ⊤ := rfl
@[simp, grind =] theorem toExtOfWithTop_coe (X : NonemptyInterval ℝ) :
    toExtOfWithTop (X : WithTop (NonemptyInterval ℝ)) = toExt X := rfl
theorem toExtOfWithTop_injective : Function.Injective toExtOfWithTop :=
  WithTop.map_injective WithBot.coe_injective

/-- Canonical recursor on `ExtInterval` splitting into `⊥`, `toExt X`, and `⊤`. -/
@[elab_as_elim]
def extRec {motive : ExtInterval → Sort*} (bot : motive ⊥)
    (coe : ∀ X : NonemptyInterval ℝ, motive (toExt X)) (top : motive ⊤) :
    ∀ x : ExtInterval, motive x
  | ⊤ => top
  | toExt X => coe X
  | WithTop.some Option.none => bot

@[simp] theorem extRec_bot {motive : ExtInterval → Sort*} (bot : motive ⊥)
    (coe : ∀ X : NonemptyInterval ℝ, motive (toExt X)) (top : motive ⊤) :
    extRec bot coe top ⊥ = bot := rfl
@[simp] theorem extRec_coe {motive : ExtInterval → Sort*} (bot : motive ⊥)
    (coe : ∀ X : NonemptyInterval ℝ, motive (toExt X)) (top : motive ⊤)
    (X : NonemptyInterval ℝ) : extRec bot coe top (toExt X) = coe X := rfl
@[simp] theorem extRec_top {motive : ExtInterval → Sort*} (bot : motive ⊥)
    (coe : ∀ X : NonemptyInterval ℝ, motive (toExt X)) (top : motive ⊤) :
    extRec bot coe top ⊤ = top := rfl

/-- Dominance order on `ExtInterval` (`⊥` is `-∞`, `⊤` is `+∞`). -/
def extDomLe (x y : ExtInterval) : Prop :=
  extRec (fun _ ↦ True) (fun X ↦ extRec False (fun Y ↦ X.domLe Y) True)
    (extRec False (fun _ ↦ False) True) x y

private theorem bot_ne_toExt (X : NonemptyInterval ℝ) : (⊥ : ExtInterval) ≠ toExt X :=
  (toExt_ne_bot X).symm
private theorem top_ne_toExt (X : NonemptyInterval ℝ) : (⊤ : ExtInterval) ≠ toExt X :=
  (toExt_ne_top X).symm
private theorem ext_top_ne_bot : (⊤ : ExtInterval) ≠ ⊥ := by rintro ⟨⟩

theorem extDomLe_def (x y : ExtInterval) : extDomLe x y ↔ x = ⊥ ∨ y = ⊤ ∨
    ∃ X Y : NonemptyInterval ℝ, x = toExt X ∧ y = toExt Y ∧ X.domLe Y := by
  induction x using extRec <;> induction y using extRec <;>
    simp [extDomLe, bot_ne_toExt, top_ne_toExt]

@[simp] theorem bot_extDomLe (y : ExtInterval) : extDomLe ⊥ y := trivial
@[simp] theorem extDomLe_top (x : ExtInterval) : extDomLe x ⊤ := by
  induction x using extRec <;> simp [extDomLe]
@[simp, grind =] theorem top_extDomLe_iff {y : ExtInterval} : extDomLe ⊤ y ↔ y = ⊤ := by
  induction y using extRec <;> simp [extDomLe]
@[simp, grind =] theorem extDomLe_bot_iff {x : ExtInterval} : extDomLe x ⊥ ↔ x = ⊥ := by
  induction x using extRec <;> simp [extDomLe]
@[simp, grind =] theorem extDomLe_coe_coe (X Y : NonemptyInterval ℝ) :
    extDomLe (toExt X) (toExt Y) ↔ X.domLe Y := Iff.rfl
theorem extDomLe_refl (x : ExtInterval) : extDomLe x x := by induction x using extRec <;> simp

theorem extDomLe_trans {x y z : ExtInterval} (h1 : extDomLe x y) (h2 : extDomLe y z) :
    extDomLe x z := by
  induction x using extRec <;> induction y using extRec <;> induction z using extRec <;>
    simp only [bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
      extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h1 h2 ⊢
  exact domLe_trans h1 h2

theorem extDomLe_antisymm {x y : ExtInterval} (h1 : extDomLe x y) (h2 : extDomLe y x) :
    x = y := by
  induction x using extRec <;> induction y using extRec <;>
    simp only [bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
      extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h1 h2 ⊢
  exact congr_arg toExt (domLe_antisymm h1 h2)

/-- Strict dominance order on `ExtInterval`. -/
def extDomLt (x y : ExtInterval) : Prop := extDomLe x y ∧ x ≠ y
theorem extDomLt_def (x y : ExtInterval) : extDomLt x y ↔ extDomLe x y ∧ x ≠ y := Iff.rfl
@[simp, grind =] theorem extDomLt_iff_extDomLe_and_ne (x y : ExtInterval) :
    extDomLt x y ↔ extDomLe x y ∧ x ≠ y := Iff.rfl
theorem extDomLt_irrefl (x : ExtInterval) : ¬extDomLt x x := fun h ↦ h.2 rfl
theorem extDomLt_asymm {x y : ExtInterval} (h : extDomLt x y) : ¬extDomLt y x :=
  fun h' ↦ h.2 (extDomLe_antisymm h.1 h'.1)
theorem extDomLt_trans {x y z : ExtInterval} (h1 : extDomLt x y) (h2 : extDomLt y z) :
    extDomLt x z := ⟨extDomLe_trans h1.1 h2.1, fun h ↦ h1.2 (extDomLe_antisymm h1.1 (h ▸ h2.1))⟩
theorem extDomLt_coe_coe (X Y : NonemptyInterval ℝ) :
    extDomLt (toExt X) (toExt Y) ↔ X.domLt Y := by simp [domLt_iff_domLe_and_ne]

/-- Extended addition on `ExtInterval` (`⊥` absorbing `⊤`). -/
def extAdd (x y : ExtInterval) : ExtInterval :=
  extRec (fun _ ↦ ⊥) (fun X ↦ extRec ⊥ (fun Y ↦ toExt (X + Y)) ⊤) (extRec ⊥ (fun _ ↦ ⊤) ⊤) x y
theorem extAdd_def (x y : ExtInterval) : extAdd x y = extRec (fun _ ↦ ⊥)
    (fun X ↦ extRec ⊥ (fun Y ↦ toExt (X + Y)) ⊤) (extRec ⊥ (fun _ ↦ ⊤) ⊤) x y := rfl

@[simp, grind =] theorem bot_extAdd (y : ExtInterval) : extAdd ⊥ y = ⊥ := rfl
@[simp, grind =] theorem extAdd_bot (x : ExtInterval) : extAdd x ⊥ = ⊥ := by
  induction x using extRec <;> rfl
@[simp, grind =] theorem top_extAdd_coe (Y : NonemptyInterval ℝ) : extAdd ⊤ (toExt Y) = ⊤ := rfl
@[simp, grind =] theorem coe_extAdd_top (X : NonemptyInterval ℝ) : extAdd (toExt X) ⊤ = ⊤ := rfl
@[simp, grind =] theorem top_extAdd_top : extAdd (⊤ : ExtInterval) ⊤ = ⊤ := rfl
@[simp, grind =] theorem extAdd_coe_coe (X Y : NonemptyInterval ℝ) :
    extAdd (toExt X) (toExt Y) = toExt (X + Y) := rfl
theorem top_extAdd_of_ne_bot {y : ExtInterval} (hy : y ≠ ⊥) : extAdd ⊤ y = ⊤ := by
  induction y using extRec with | bot => exact (hy rfl).elim | coe _ => rfl | top => rfl
theorem extAdd_top_of_ne_bot {x : ExtInterval} (hx : x ≠ ⊥) : extAdd x ⊤ = ⊤ := by
  induction x using extRec with | bot => exact (hx rfl).elim | coe _ => rfl | top => rfl
theorem extAdd_comm (x y : ExtInterval) : extAdd x y = extAdd y x := by
  induction x using extRec <;> induction y using extRec <;> simp [add_comm]
theorem extAdd_assoc (x y z : ExtInterval) : extAdd (extAdd x y) z = extAdd x (extAdd y z) := by
  induction x using extRec <;> induction y using extRec <;> induction z using extRec <;>
    simp [add_assoc]
@[simp, grind =] theorem extAdd_zero (x : ExtInterval) : extAdd x (0 : ExtInterval) = x := by
  induction x using extRec <;> simp [← toExt_zero]
@[simp, grind =] theorem zero_extAdd (x : ExtInterval) : extAdd (0 : ExtInterval) x = x := by
  rw [extAdd_comm, extAdd_zero]

theorem extAdd_domLe_extAdd {x₁ y₁ x₂ y₂ : ExtInterval}
    (h1 : extDomLe x₁ y₁) (h2 : extDomLe x₂ y₂) : extDomLe (extAdd x₁ x₂) (extAdd y₁ y₂) := by
  induction x₁ using extRec <;> induction y₁ using extRec <;>
    induction x₂ using extRec <;> induction y₂ using extRec <;>
    simp only [bot_extAdd, extAdd_bot, top_extAdd_coe, coe_extAdd_top, top_extAdd_top,
      extAdd_coe_coe, bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
      extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h1 h2 ⊢
  exact add_domLe_add h1 h2

/-- Real scalar multiplication on `ExtInterval`. -/
noncomputable def extSmulReal (r : ℝ) (x : ExtInterval) : ExtInterval :=
  if r = 0 then (0 : ExtInterval)
  else extRec (if 0 < r then ⊥ else ⊤) (fun X ↦ toExt (X.smulReal r))
    (if 0 < r then ⊤ else ⊥) x
theorem extSmulReal_def (r : ℝ) (x : ExtInterval) :
    extSmulReal r x = if r = 0 then (0 : ExtInterval)
      else extRec (if 0 < r then ⊥ else ⊤) (fun X ↦ toExt (X.smulReal r))
        (if 0 < r then ⊤ else ⊥) x := rfl

@[simp, grind =] theorem zero_extSmulReal (x : ExtInterval) :
    extSmulReal 0 x = (0 : ExtInterval) := ite_eq_left rfl
@[simp, grind =] theorem extSmulReal_zero (r : ℝ) : extSmulReal r (0 : ExtInterval) = 0 := by
  by_cases hr : r = 0 <;> simp [← toExt_zero, extSmulReal, hr]
@[simp, grind =] theorem extSmulReal_coe (r : ℝ) (X : NonemptyInterval ℝ) :
    extSmulReal r (toExt X) = toExt (X.smulReal r) := by
  by_cases hr : r = 0 <;> simp [extSmulReal, hr]
@[simp, grind =] theorem extSmulReal_top_of_pos {r : ℝ} (hr : 0 < r) :
    extSmulReal r (⊤ : ExtInterval) = ⊤ := by simp [extSmulReal, hr.ne', hr]
@[simp, grind =] theorem extSmulReal_bot_of_pos {r : ℝ} (hr : 0 < r) :
    extSmulReal r (⊥ : ExtInterval) = ⊥ := by simp [extSmulReal, hr.ne', hr]
@[simp, grind =] theorem one_extSmulReal (x : ExtInterval) : extSmulReal 1 x = x := by
  induction x using extRec <;> simp

theorem extSmulReal_extSmulReal (r₁ r₂ : ℝ) (x : ExtInterval) :
    extSmulReal r₁ (extSmulReal r₂ x) = extSmulReal (r₁ * r₂) x := by
  by_cases h₁ : r₁ = 0; · subst h₁; simp
  by_cases h₂ : r₂ = 0; · subst h₂; simp
  have h₁₂ := mul_ne_zero h₁ h₂
  induction x using extRec with
  | coe X => simp [smulReal_smulReal]
  | bot | top =>
    rcases lt_or_gt_of_ne h₁ with h1 | h1 <;> rcases lt_or_gt_of_ne h₂ with h2 | h2
    · have h12 := mul_pos_of_neg_of_neg h1 h2
      simp [extSmulReal, h₁, h₂, h₁₂, h1.not_gt, h2.not_gt, h12]
    · have h12 := (mul_neg_of_neg_of_pos h1 h2).not_gt
      simp [extSmulReal, h₁, h₂, h₁₂, h1.not_gt, h2, h12]
    · have h12 := (mul_neg_of_pos_of_neg h1 h2).not_gt
      simp [extSmulReal, h₁, h₂, h₁₂, h1, h2.not_gt, h12]
    · have h12 := mul_pos h1 h2
      simp [extSmulReal, h₁, h₂, h₁₂, h1, h2, h12]

theorem extSmulReal_extAdd_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x y : ExtInterval) :
    extSmulReal r (extAdd x y) = extAdd (extSmulReal r x) (extSmulReal r y) := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  · induction x using extRec <;> induction y using extRec <;>
      simp [extSmulReal_top_of_pos hr0, extSmulReal_bot_of_pos hr0, smulReal_add]

theorem extSmulReal_domLe_of_nonneg {r : ℝ} (hr : 0 ≤ r) {x y : ExtInterval}
    (h : extDomLe x y) : extDomLe (extSmulReal r x) (extSmulReal r y) := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp [extDomLe_refl]
  · induction x using extRec <;> induction y using extRec <;>
      simp only [extSmulReal_top_of_pos hr0, extSmulReal_bot_of_pos hr0, extSmulReal_coe,
        bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
        extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h ⊢
    exact smulReal_domLe_of_nonneg hr h

/-- Extended generalized Hukuhara difference on `ExtInterval`. -/
def extGhSub (x y : ExtInterval) : ExtInterval :=
  extRec (fun _ ↦ ⊥) (fun X ↦ extRec ⊤ (fun Y ↦ toExt (X.ghSub Y)) ⊥)
    (extRec ⊤ (fun _ ↦ ⊤) ⊥) x y
theorem extGhSub_def (x y : ExtInterval) : extGhSub x y = extRec (fun _ ↦ ⊥)
    (fun X ↦ extRec ⊤ (fun Y ↦ toExt (X.ghSub Y)) ⊥) (extRec ⊤ (fun _ ↦ ⊤) ⊥) x y := rfl

@[simp, grind =] theorem extGhSub_coe_coe (X Y : NonemptyInterval ℝ) :
    extGhSub (toExt X) (toExt Y) = toExt (X.ghSub Y) := rfl
@[simp, grind =] theorem bot_extGhSub (y : ExtInterval) : extGhSub ⊥ y = ⊥ := rfl
@[simp, grind =] theorem extGhSub_top (x : ExtInterval) : extGhSub x ⊤ = ⊥ := by
  induction x using extRec <;> rfl
@[simp, grind =] theorem top_extGhSub_coe (Y : NonemptyInterval ℝ) :
    extGhSub ⊤ (toExt Y) = ⊤ := rfl
@[simp, grind =] theorem coe_extGhSub_bot (X : NonemptyInterval ℝ) :
    extGhSub (toExt X) ⊥ = ⊤ := rfl
@[simp, grind =] theorem top_extGhSub_bot : extGhSub (⊤ : ExtInterval) ⊥ = ⊤ := rfl

theorem extGhSub_domLe_extGhSub_left {x₁ x₂ : ExtInterval} (h : extDomLe x₁ x₂) (y : ExtInterval) :
    extDomLe (extGhSub x₁ y) (extGhSub x₂ y) := by
  induction x₁ using extRec <;> induction x₂ using extRec <;> induction y using extRec <;>
    simp only [bot_extGhSub, extGhSub_top, top_extGhSub_coe, coe_extGhSub_bot, top_extGhSub_bot,
      extGhSub_coe_coe, bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
      extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h ⊢
  exact ghSub_domLe_ghSub_left h _

theorem extGhSub_domLe_extGhSub_right (x : ExtInterval) {y₁ y₂ : ExtInterval} (h : extDomLe y₁ y₂) :
    extDomLe (extGhSub x y₂) (extGhSub x y₁) := by
  induction x using extRec <;> induction y₁ using extRec <;> induction y₂ using extRec <;>
    simp only [bot_extGhSub, extGhSub_top, top_extGhSub_coe, coe_extGhSub_bot, top_extGhSub_bot,
      extGhSub_coe_coe, bot_extDomLe, extDomLe_top, extDomLe_coe_coe, top_extDomLe_iff,
      extDomLe_bot_iff, toExt_ne_bot, toExt_ne_top, ext_top_ne_bot] at h ⊢
  exact ghSub_domLe_ghSub_right _ h

theorem extSmulReal_extGhSub_of_pos {r : ℝ} (hr : 0 < r) (x y : ExtInterval) :
    extSmulReal r (extGhSub x y) = extGhSub (extSmulReal r x) (extSmulReal r y) := by
  induction x using extRec <;> induction y using extRec <;>
    simp [extSmulReal_top_of_pos hr, extSmulReal_bot_of_pos hr, smulReal_ghSub]

/-- Finite intervals contained in `S : Set ExtInterval`. -/
def extFinSet (S : Set ExtInterval) : Set (NonemptyInterval ℝ) :=
  {X : NonemptyInterval ℝ | toExt X ∈ S}

/-- Extended dominance infimum on `ExtInterval`. -/
noncomputable def extInf (S : Set ExtInterval) : ExtInterval := by
  classical
  exact if (⊥ : ExtInterval) ∈ S then ⊥
  else if (extFinSet S).Nonempty then
    if BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' extFinSet S) then
      toExt (sInfDom (extFinSet S))
    else ⊥
  else ⊤

theorem extInf_def (S : Set ExtInterval) : extInf S =
    @ite _ ((⊥ : ExtInterval) ∈ S) (Classical.propDecidable _) ⊥
      (@ite _ (extFinSet S).Nonempty (Classical.propDecidable _)
        (@ite _ (BddBelow ((fun X : NonemptyInterval ℝ ↦ X.fst) '' extFinSet S))
          (Classical.propDecidable _) (toExt (sInfDom (extFinSet S))) ⊥) ⊤) := by
  classical rfl

@[simp, grind =] theorem extInf_empty : extInf (∅ : Set ExtInterval) = ⊤ := by
  classical have h : extFinSet ∅ = ∅ := by ext; simp [extFinSet]
  rw [extInf_def, h]; simp

theorem extInf_domLe {S : Set ExtInterval} {x : ExtInterval} (hx : x ∈ S) :
    extDomLe (extInf S) x := by
  classical rw [extInf_def]; split_ifs with hbot hfin hbdd
  · exact bot_extDomLe x
  · induction x using extRec with
    | bot => exact (hbot hx).elim
    | coe X => exact (extDomLe_coe_coe _ _).2 (sInfDom_domLe hbdd hx)
    | top => exact extDomLe_top _
  · exact bot_extDomLe x
  · induction x using extRec with
    | bot => exact (hbot hx).elim
    | coe X => exact (hfin ⟨X, hx⟩).elim
    | top => exact extDomLe_top _

theorem domLe_extInf {S : Set ExtInterval} {z : ExtInterval} (hz : ∀ x ∈ S, extDomLe z x) :
    extDomLe z (extInf S) := by
  classical rw [extInf_def]; split_ifs with hbot hfin hbdd
  · exact hz ⊥ hbot
  · induction z using extRec with
    | bot => exact bot_extDomLe _
    | coe Z => exact (extDomLe_coe_coe _ _).2 (domLe_sInfDom hfin fun X hX ↦
        (extDomLe_coe_coe _ _).1 (hz _ hX))
    | top => obtain ⟨X, hX⟩ := hfin; exact absurd (hz _ hX) (by simp)
  · induction z using extRec with
    | bot => exact bot_extDomLe _
    | coe Z => exact absurd ⟨Z.fst, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hz _ hX).1⟩ hbdd
    | top => obtain ⟨X, hX⟩ := hfin; exact absurd (hz _ hX) (by simp)
  · exact extDomLe_top _

theorem domLe_extInf_iff {S : Set ExtInterval} {z : ExtInterval} :
    extDomLe z (extInf S) ↔ ∀ x ∈ S, extDomLe z x :=
  ⟨fun h _ hx ↦ extDomLe_trans h (extInf_domLe hx), domLe_extInf⟩
theorem extInf_anti {S T : Set ExtInterval} (hST : S ⊆ T) : extDomLe (extInf T) (extInf S) :=
  domLe_extInf fun _ hx ↦ extInf_domLe (hST hx)

/-- Extended dominance supremum on `ExtInterval`. -/
noncomputable def extSup (S : Set ExtInterval) : ExtInterval := by
  classical
  exact if (⊤ : ExtInterval) ∈ S then ⊤
  else if (extFinSet S).Nonempty then
    if BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' extFinSet S) then
      toExt (sSupDom (extFinSet S))
    else ⊤
  else ⊥

theorem extSup_def (S : Set ExtInterval) : extSup S =
    @ite _ ((⊤ : ExtInterval) ∈ S) (Classical.propDecidable _) ⊤
      (@ite _ (extFinSet S).Nonempty (Classical.propDecidable _)
        (@ite _ (BddAbove ((fun X : NonemptyInterval ℝ ↦ X.snd) '' extFinSet S))
          (Classical.propDecidable _) (toExt (sSupDom (extFinSet S))) ⊤) ⊥) := by
  classical rfl

@[simp, grind =] theorem extSup_empty : extSup (∅ : Set ExtInterval) = ⊥ := by
  classical have h : extFinSet ∅ = ∅ := by ext; simp [extFinSet]
  rw [extSup_def, h]; simp

theorem domLe_extSup {S : Set ExtInterval} {x : ExtInterval} (hx : x ∈ S) :
    extDomLe x (extSup S) := by
  classical rw [extSup_def]; split_ifs with htop hfin hbdd
  · exact extDomLe_top x
  · induction x using extRec with
    | bot => exact bot_extDomLe _
    | coe X => exact (extDomLe_coe_coe _ _).2 (domLe_sSupDom hbdd hx)
    | top => exact (htop hx).elim
  · exact extDomLe_top x
  · induction x using extRec with
    | bot => exact bot_extDomLe _
    | coe X => exact (hfin ⟨X, hx⟩).elim
    | top => exact (htop hx).elim

theorem extSup_domLe {S : Set ExtInterval} {z : ExtInterval} (hz : ∀ x ∈ S, extDomLe x z) :
    extDomLe (extSup S) z := by
  classical rw [extSup_def]; split_ifs with htop hfin hbdd
  · exact hz ⊤ htop
  · induction z using extRec with
    | bot => obtain ⟨X, hX⟩ := hfin; exact absurd (hz _ hX) (by simp)
    | coe Z => exact (extDomLe_coe_coe _ _).2 (sSupDom_domLe hfin fun X hX ↦
        (extDomLe_coe_coe _ _).1 (hz _ hX))
    | top => exact extDomLe_top _
  · induction z using extRec with
    | bot => obtain ⟨X, hX⟩ := hfin; exact absurd (hz _ hX) (by simp)
    | coe Z => exact absurd ⟨Z.snd, fun _ ⟨X, hX, hXeq⟩ ↦ hXeq ▸ (hz _ hX).2⟩ hbdd
    | top => exact extDomLe_top _
  · exact bot_extDomLe _

theorem extSup_domLe_iff {S : Set ExtInterval} {z : ExtInterval} :
    extDomLe (extSup S) z ↔ ∀ x ∈ S, extDomLe x z :=
  ⟨fun h _ hx ↦ extDomLe_trans (domLe_extSup hx) h, extSup_domLe⟩
theorem extSup_mono {S T : Set ExtInterval} (hST : S ⊆ T) : extDomLe (extSup S) (extSup T) :=
  extSup_domLe fun _ hx ↦ domLe_extSup (hST hx)

private theorem extSmulReal_zero_image {S : Set ExtInterval} (hS : S.Nonempty) :
    (extSmulReal 0) '' S = {(0 : ExtInterval)} := by
  obtain ⟨x₀, hx₀⟩ := hS; ext y; simp only [Set.mem_image, Set.mem_singleton_iff, zero_extSmulReal]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩

theorem extSmulReal_extInf_of_pos (S : Set ExtInterval) {δ : ℝ} (hδ : 0 < δ) :
    extSmulReal δ (extInf S) = extInf ((extSmulReal δ) '' S) := by
  have hinv := inv_pos.2 hδ
  refine extDomLe_antisymm
    (domLe_extInf fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ extSmulReal_domLe_of_nonneg hδ.le (extInf_domLe hx))
    ?_
  have hback : extDomLe (extSmulReal δ⁻¹ (extInf ((extSmulReal δ) '' S))) (extInf S) :=
    domLe_extInf fun x hx ↦ by
      simpa [extSmulReal_extSmulReal, inv_mul_cancel₀ hδ.ne'] using
        extSmulReal_domLe_of_nonneg hinv.le (extInf_domLe (Set.mem_image_of_mem (extSmulReal δ) hx))
  simpa [extSmulReal_extSmulReal, mul_inv_cancel₀ hδ.ne'] using
    extSmulReal_domLe_of_nonneg hδ.le hback

theorem extSmulReal_extInf_of_nonneg {S : Set ExtInterval} (hS : S.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    extSmulReal δ (extInf S) = extInf ((extSmulReal δ) '' S) := by
  rcases hδ.eq_or_lt with rfl | hδ0
  · rw [zero_extSmulReal, extSmulReal_zero_image hS]
    exact extDomLe_antisymm
      (domLe_extInf fun _ hy ↦ (Set.mem_singleton_iff.1 hy) ▸ extDomLe_refl _)
      (extInf_domLe (Set.mem_singleton _))
  · exact extSmulReal_extInf_of_pos S hδ0

theorem extSmulReal_extSup_of_pos (S : Set ExtInterval) {δ : ℝ} (hδ : 0 < δ) :
    extSmulReal δ (extSup S) = extSup ((extSmulReal δ) '' S) := by
  have hinv := inv_pos.2 hδ
  refine extDomLe_antisymm ?_
    (extSup_domLe fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ extSmulReal_domLe_of_nonneg hδ.le (domLe_extSup hx))
  have hback : extDomLe (extSup S) (extSmulReal δ⁻¹ (extSup ((extSmulReal δ) '' S))) :=
    extSup_domLe fun x hx ↦ by
      simpa [extSmulReal_extSmulReal, inv_mul_cancel₀ hδ.ne'] using
        extSmulReal_domLe_of_nonneg hinv.le (domLe_extSup (Set.mem_image_of_mem (extSmulReal δ) hx))
  simpa [extSmulReal_extSmulReal, mul_inv_cancel₀ hδ.ne'] using
    extSmulReal_domLe_of_nonneg hδ.le hback

theorem extSmulReal_extSup_of_nonneg {S : Set ExtInterval} (hS : S.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    extSmulReal δ (extSup S) = extSup ((extSmulReal δ) '' S) := by
  rcases hδ.eq_or_lt with rfl | hδ0
  · rw [zero_extSmulReal, extSmulReal_zero_image hS]
    exact extDomLe_antisymm (domLe_extSup (Set.mem_singleton _))
      (extSup_domLe fun _ hy ↦ (Set.mem_singleton_iff.1 hy) ▸ extDomLe_refl _)
  · exact extSmulReal_extSup_of_pos S hδ0

theorem extAdd_extInf_domLe_extInf_add {α : Type*} (s : Set α) (f g : α → ExtInterval) :
    extDomLe (extAdd (extInf (f '' s)) (extInf (g '' s)))
      (extInf ((fun a ↦ extAdd (f a) (g a)) '' s)) := by
  rcases eq_empty_or_nonempty s with rfl | hs; · simp
  rcases eq_or_ne (extInf (f '' s)) ⊥ with hf_bot | hf_bot; · simp [hf_bot]
  rcases eq_or_ne (extInf (g '' s)) ⊥ with hg_bot | hg_bot; · simp [hg_bot]
  have hf_ne : ∀ a ∈ s, f a ≠ ⊥ := fun a ha hbot ↦
    hf_bot (extDomLe_antisymm (hbot ▸ extInf_domLe ⟨a, ha, rfl⟩) (bot_extDomLe _))
  have hg_ne : ∀ a ∈ s, g a ≠ ⊥ := fun a ha hbot ↦
    hg_bot (extDomLe_antisymm (hbot ▸ extInf_domLe ⟨a, ha, rfl⟩) (bot_extDomLe _))
  induction h1 : extInf (f '' s) using extRec with
  | bot => exact (hf_bot h1).elim
  | top =>
    have hf_top : ∀ a ∈ s, f a = ⊤ := fun a ha ↦ top_extDomLe_iff.1 (h1 ▸ extInf_domLe ⟨a, ha, rfl⟩)
    rw [top_extAdd_of_ne_bot hg_bot]; refine domLe_extInf fun _ ⟨a, ha, haeq⟩ ↦ ?_
    dsimp only at haeq; rw [← haeq, hf_top a ha, top_extAdd_of_ne_bot (hg_ne a ha)]
    exact extDomLe_refl _
  | coe F =>
    induction h2 : extInf (g '' s) using extRec with
    | bot => exact (hg_bot h2).elim
    | top =>
      have hg_top : ∀ a ∈ s, g a = ⊤ := fun a ha ↦
        top_extDomLe_iff.1 (h2 ▸ extInf_domLe ⟨a, ha, rfl⟩)
      rw [coe_extAdd_top]; refine domLe_extInf fun _ ⟨a, ha, haeq⟩ ↦ ?_
      dsimp only at haeq; rw [← haeq, hg_top a ha, extAdd_top_of_ne_bot (hf_ne a ha)]
      exact extDomLe_refl _
    | coe G =>
      refine domLe_extInf fun _ ⟨a, ha, haeq⟩ ↦ haeq ▸
        extAdd_domLe_extAdd (h1 ▸ extInf_domLe ⟨a, ha, rfl⟩) (h2 ▸ extInf_domLe ⟨a, ha, rfl⟩)

theorem extSup_add_domLe_extAdd_extSup {α : Type*} (s : Set α) (f g : α → ExtInterval) :
    extDomLe (extSup ((fun a ↦ extAdd (f a) (g a)) '' s))
      (extAdd (extSup (f '' s)) (extSup (g '' s))) := by
  rcases eq_empty_or_nonempty s with rfl | hs; · simp
  induction h1 : extSup (f '' s) using extRec with
  | bot =>
    have hf_bot : ∀ a ∈ s, f a = ⊥ := fun a ha ↦ extDomLe_bot_iff.1 (h1 ▸ domLe_extSup ⟨a, ha, rfl⟩)
    rw [bot_extAdd]; refine extSup_domLe fun _ ⟨a, ha, haeq⟩ ↦ ?_
    dsimp only at haeq; rw [← haeq, hf_bot a ha, bot_extAdd]; exact extDomLe_refl _
  | top =>
    rcases eq_or_ne (extSup (g '' s)) ⊥ with hg_bot | hg_bot
    · have hg_b : ∀ a ∈ s, g a = ⊥ := fun a ha ↦
        extDomLe_bot_iff.1 (hg_bot ▸ domLe_extSup ⟨a, ha, rfl⟩)
      rw [hg_bot, extAdd_bot]; refine extSup_domLe fun _ ⟨a, ha, haeq⟩ ↦ ?_
      dsimp only at haeq; rw [← haeq, hg_b a ha, extAdd_bot]; exact extDomLe_refl _
    · rw [top_extAdd_of_ne_bot hg_bot]; simp
  | coe F =>
    induction h2 : extSup (g '' s) using extRec with
    | bot =>
      have hg_bot : ∀ a ∈ s, g a = ⊥ := fun a ha ↦
        extDomLe_bot_iff.1 (h2 ▸ domLe_extSup ⟨a, ha, rfl⟩)
      rw [extAdd_bot]; refine extSup_domLe fun _ ⟨a, ha, haeq⟩ ↦ ?_
      dsimp only at haeq; rw [← haeq, hg_bot a ha, extAdd_bot]; exact extDomLe_refl _
    | top => rw [coe_extAdd_top]; simp
    | coe G =>
      refine extSup_domLe fun _ ⟨a, ha, haeq⟩ ↦ haeq ▸
        extAdd_domLe_extAdd (h1 ▸ domLe_extSup ⟨a, ha, rfl⟩) (h2 ▸ domLe_extSup ⟨a, ha, rfl⟩)

private theorem prod_image_extAdd (S T : Set ExtInterval) (hS : S.Nonempty) (hT : T.Nonempty) :
    (fun p : ExtInterval × ExtInterval ↦ p.1) '' (S ×ˢ T) = S ∧
      (fun p : ExtInterval × ExtInterval ↦ p.2) '' (S ×ˢ T) = T ∧
      (fun p : ExtInterval × ExtInterval ↦ extAdd p.1 p.2) '' (S ×ˢ T) =
        Set.image2 extAdd S T := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; exact ⟨fun ⟨_, hp, hpx⟩ ↦ hpx ▸ hp.1, fun hx ↦
      let ⟨y, hy⟩ := hT; ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
  · ext y; exact ⟨fun ⟨_, hp, hpy⟩ ↦ hpy ▸ hp.2, fun hy ↦
      let ⟨x, hx⟩ := hS; ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
  · ext z; simp [Set.mem_image2]

theorem extAdd_extInf_domLe_extInf_image2 (S T : Set ExtInterval) :
    extDomLe (extAdd (extInf S) (extInf T)) (extInf (Set.image2 extAdd S T)) := by
  by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
  · obtain ⟨hf, hs, him2⟩ := prod_image_extAdd S T hS hT
    have h := extAdd_extInf_domLe_extInf_add (S ×ˢ T) (fun p ↦ p.1) (fun p ↦ p.2)
    rwa [hf, hs, him2] at h
  · rw [Set.not_nonempty_iff_eq_empty] at hT; subst hT; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; simp

theorem extSup_image2_domLe_extAdd_extSup (S T : Set ExtInterval) :
    extDomLe (extSup (Set.image2 extAdd S T)) (extAdd (extSup S) (extSup T)) := by
  by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
  · obtain ⟨hf, hs, him2⟩ := prod_image_extAdd S T hS hT
    have h := extSup_add_domLe_extAdd_extSup (S ×ˢ T) (fun p ↦ p.1) (fun p ↦ p.2)
    rwa [hf, hs, him2] at h
  · rw [Set.not_nonempty_iff_eq_empty] at hT; subst hT; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; simp

end Extended

/-! ### 6. Vector-valued intervals `ι → NonemptyInterval ℝ` and interval dot pairing -/

section VectorIntervals

/-- Componentwise interval dominance on `ι → NonemptyInterval ℝ`. -/
def piDomLe {ι : Type*} (X Y : ι → NonemptyInterval ℝ) : Prop := ∀ i, (X i).domLe (Y i)
theorem piDomLe_def {ι : Type*} (X Y : ι → NonemptyInterval ℝ) :
    piDomLe X Y ↔ ∀ i, (X i).domLe (Y i) := Iff.rfl
@[simp, grind =] theorem piDomLe_iff {ι : Type*} (X Y : ι → NonemptyInterval ℝ) :
    piDomLe X Y ↔ ∀ i, (X i).domLe (Y i) := Iff.rfl

/-- Strict componentwise interval dominance on `ι → NonemptyInterval ℝ`. -/
def piDomLt {ι : Type*} (X Y : ι → NonemptyInterval ℝ) : Prop := piDomLe X Y ∧ X ≠ Y
theorem piDomLt_def {ι : Type*} (X Y : ι → NonemptyInterval ℝ) :
    piDomLt X Y ↔ piDomLe X Y ∧ X ≠ Y := Iff.rfl
@[simp, grind =] theorem piDomLt_iff {ι : Type*} (X Y : ι → NonemptyInterval ℝ) :
    piDomLt X Y ↔ piDomLe X Y ∧ X ≠ Y := Iff.rfl

theorem piDomLe_refl {ι : Type*} (X : ι → NonemptyInterval ℝ) : piDomLe X X :=
  fun i ↦ domLe_refl (X i)
theorem piDomLe_trans {ι : Type*} {X Y Z : ι → NonemptyInterval ℝ}
    (h1 : piDomLe X Y) (h2 : piDomLe Y Z) : piDomLe X Z := fun i ↦ domLe_trans (h1 i) (h2 i)
theorem piDomLe_antisymm {ι : Type*} {X Y : ι → NonemptyInterval ℝ}
    (h1 : piDomLe X Y) (h2 : piDomLe Y X) : X = Y := funext fun i ↦ domLe_antisymm (h1 i) (h2 i)

/-- Componentwise generalized Hukuhara difference on `ι → NonemptyInterval ℝ`. -/
def piGhSub {ι : Type*} (X Y : ι → NonemptyInterval ℝ) : ι → NonemptyInterval ℝ :=
  fun i ↦ (X i).ghSub (Y i)
theorem piGhSub_def {ι : Type*} (X Y : ι → NonemptyInterval ℝ) :
    piGhSub X Y = fun i ↦ (X i).ghSub (Y i) := rfl
@[simp, grind =] theorem piGhSub_apply {ι : Type*} (X Y : ι → NonemptyInterval ℝ) (i : ι) :
    piGhSub X Y i = (X i).ghSub (Y i) := rfl

/-- Componentwise real scalar multiplication on `ι → NonemptyInterval ℝ`. -/
def piSmulReal {ι : Type*} (r : ℝ) (X : ι → NonemptyInterval ℝ) : ι → NonemptyInterval ℝ :=
  fun i ↦ (X i).smulReal r
theorem piSmulReal_def {ι : Type*} (r : ℝ) (X : ι → NonemptyInterval ℝ) :
    piSmulReal r X = fun i ↦ (X i).smulReal r := rfl
@[simp, grind =] theorem piSmulReal_apply {ι : Type*} (r : ℝ) (X : ι → NonemptyInterval ℝ)
    (i : ι) : piSmulReal r X i = (X i).smulReal r := rfl

/-- Interval dot pairing `vᵀ ⊙ G = ∑ i, (G i).smulReal (v i)` for finite index type `ι`. -/
def piDotInterval {ι : Type*} [Fintype ι] (v : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    NonemptyInterval ℝ := ∑ i : ι, (G i).smulReal (v i)
theorem piDotInterval_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    piDotInterval v G = ∑ i : ι, (G i).smulReal (v i) := rfl

private theorem fst_finset_sum_interval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem snd_finset_sum_interval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =] theorem fst_piDotInterval {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).fst = ∑ i : ι, min (v i * (G i).fst) (v i * (G i).snd) := by
  simp [piDotInterval, fst_finset_sum_interval]
@[simp, grind =] theorem snd_piDotInterval {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).snd = ∑ i : ι, max (v i * (G i).fst) (v i * (G i).snd) := by
  simp [piDotInterval, snd_finset_sum_interval]

theorem fst_piDotInterval_of_nonneg {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (G : ι → NonemptyInterval ℝ) : (piDotInterval v G).fst = ∑ i : ι, v i * (G i).fst := by
  rw [fst_piDotInterval]
  exact Finset.sum_congr rfl fun i _ ↦
    min_eq_left (mul_le_mul_of_nonneg_left (G i).fst_le_snd (hv i))
theorem snd_piDotInterval_of_nonneg {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (G : ι → NonemptyInterval ℝ) : (piDotInterval v G).snd = ∑ i : ι, v i * (G i).snd := by
  rw [snd_piDotInterval]
  exact Finset.sum_congr rfl fun i _ ↦
    max_eq_right (mul_le_mul_of_nonneg_left (G i).fst_le_snd (hv i))

@[simp, grind =] theorem piDotInterval_zero_left {ι : Type*} [Fintype ι]
    (G : ι → NonemptyInterval ℝ) : piDotInterval (0 : ι → ℝ) G = 0 := by simp [piDotInterval]
@[simp, grind =] theorem piDotInterval_zero_right {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    piDotInterval v (0 : ι → NonemptyInterval ℝ) = 0 := by simp [piDotInterval]

theorem piDotInterval_add_right {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G₁ G₂ : ι → NonemptyInterval ℝ) :
    piDotInterval v (G₁ + G₂) = piDotInterval v G₁ + piDotInterval v G₂ := by
  simp [piDotInterval, Pi.add_apply, smulReal_add, Finset.sum_add_distrib]

theorem smulReal_neg_one_piDotInterval {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) :
    (piDotInterval v G).smulReal (-1) = piDotInterval (-v) G := by
  simp [piDotInterval, smulReal_sum, smulReal_smulReal]
theorem piDotInterval_neg_left {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) : piDotInterval (-v) G = -(piDotInterval v G) := by
  rw [← smulReal_neg_one_piDotInterval, smulReal_neg_one]
theorem piDotInterval_neg_right {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) : piDotInterval v (-G) = -(piDotInterval v G) := by
  ext <;> simp only [fst_piDotInterval, snd_piDotInterval, fst_neg, snd_neg, Pi.neg_apply,
    mul_neg, min_neg_neg, max_neg_neg, Finset.sum_neg_distrib] <;>
    simp only [min_comm, max_comm]

theorem piDotInterval_smulReal {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) : piDotInterval (r • v) G = (piDotInterval v G).smulReal r := by
  simp [piDotInterval, smulReal_sum, smulReal_smulReal]
theorem piDotInterval_piSmulReal {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ)
    (G : ι → NonemptyInterval ℝ) :
    piDotInterval v (piSmulReal r G) = (piDotInterval v G).smulReal r := by
  simp [piDotInterval, smulReal_sum, smulReal_smulReal, mul_comm]

@[simp, grind =] theorem piDotInterval_single {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (r : ℝ) (G : ι → NonemptyInterval ℝ) :
    piDotInterval (Pi.single j r) G = (G j).smulReal r := by
  simp only [piDotInterval, Pi.single_apply]
  refine (Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (fun hj ↦ ?_)).trans (by simp)
  exact (hj (Finset.mem_univ j)).elim

theorem domLe_piDotInterval_of_piDomLe {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    {G₁ G₂ : ι → NonemptyInterval ℝ} (hG : piDomLe G₁ G₂) :
    (piDotInterval v G₁).domLe (piDotInterval v G₂) :=
  sum_domLe_sum Finset.univ fun i _ ↦ smulReal_domLe_of_nonneg (hv i) (hG i)
theorem domLe_piDotInterval_of_nonpos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, v i ≤ 0)
    {G₁ G₂ : ι → NonemptyInterval ℝ} (hG : piDomLe G₁ G₂) :
    (piDotInterval v G₂).domLe (piDotInterval v G₁) :=
  sum_domLe_sum Finset.univ fun i _ ↦ smulReal_domLe_of_nonpos (hv i) (hG i)

end VectorIntervals

end NonemptyInterval
