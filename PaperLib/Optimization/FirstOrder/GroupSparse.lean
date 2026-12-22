/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Coordinate $\ell_1$ and Group $\ell_{2,1}$ Convex Regularizers and Proximal Maps

This module develops finite-dimensional coordinate $\ell_1$ (`Optimization.weightedL1`) and
block-product group $\ell_{2,1}$ (`Optimization.weightedGroupL21`) convex regularization theory on
`EuclideanSpace ℝ ι` and `PiLp 2 H` using `TauCeti.subdifferential` and `TauCeti.proximalMap`:
convexity, continuity, properness, lower semicontinuity, exact subdifferential characterizations,
uniform subgradient norm bounds, same-sign support stability and inactive-coordinate confinement,
the universal radial unit-normalization Lipschitz bound `2 / δ`, active-group subgradient
Lipschitz stability and transport, scalar and block soft-thresholding proximal optimality, and
nontrivial positive, negative, and sharpness witnesses.

## Main declarations

- `Optimization.weightedL1`, `Optimization.convexOn_weightedL1`,
  `Optimization.continuous_weightedL1`, `Optimization.isProper_weightedL1_ereal`,
  `Optimization.lowerSemicontinuous_weightedL1_ereal`,
  `Optimization.convex_epigraph_weightedL1_ereal`: weighted coordinate $\ell_1$ regularizer.
- `Optimization.mem_subdifferential_weightedL1_iff_mul`,
  `Optimization.mem_subdifferential_weightedL1_iff`,
  `Optimization.norm_sq_le_of_mem_subdifferential_weightedL1`,
  `Optimization.norm_le_of_mem_subdifferential_weightedL1`,
  `Optimization.exists_mem_subdifferential_weightedL1`,
  `Optimization.mem_subdifferential_weightedL1_of_sign_le`,
  `Optimization.eq_on_of_mem_subdifferential_weightedL1_same_sign`,
  `Optimization.norm_sub_sq_eq_sum_compl_of_mem_subdifferential_weightedL1`: $\ell_1$
  subdifferential characterization, uniform norm bounds, existence, and sign-support stability.
- `Optimization.sub_softThreshold_mem_subdifferential`,
  `Optimization.isMinOn_softThreshold`, `Optimization.proximalMap_weightedL1`: scalar
  `Real.softThreshold` subdifferential inclusion and `TauCeti.proximalMap` identification for
  `weightedL1`.
- `Optimization.weightedGroupL21`, `Optimization.convexOn_weightedGroupL21`,
  `Optimization.continuous_weightedGroupL21`, `Optimization.isProper_weightedGroupL21_ereal`,
  `Optimization.lowerSemicontinuous_weightedGroupL21_ereal`,
  `Optimization.convex_epigraph_weightedGroupL21_ereal`,
  `Optimization.mem_subdifferential_weightedGroupL21_iff_inner`,
  `Optimization.mem_subdifferential_weightedGroupL21_iff`,
  `Optimization.norm_sq_le_of_mem_subdifferential_weightedGroupL21`,
  `Optimization.norm_le_of_mem_subdifferential_weightedGroupL21`,
  `Optimization.exists_mem_subdifferential_weightedGroupL21`: weighted group $\ell_{2,1}$
  regularizer, subdifferential, norm bounds, and existence on `PiLp 2 H`.
- `Optimization.norm_inv_norm_smul_sub_le`,
  `Optimization.sum_norm_sub_sq_le_of_mem_subdifferential_weightedGroupL21`,
  `Optimization.exists_mem_subdifferential_weightedGroupL21_norm_sub_sq_le`: radial normalization
  Lipschitz bound `2 / δ`, active-group Lipschitz stability, and subgradient transport.
- `Optimization.blockSoftThreshold`, `Optimization.prox_gap_blockSoftThreshold`,
  `Optimization.sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21`,
  `Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold`,
  `Optimization.proximalMap_weightedGroupL21`: block soft-thresholding and proximal optimality.
- `Optimization.exists_weightedL1_subdifferential_witnesses`,
  `Optimization.exists_weightedGroupL21_subdifferential_witnesses`,
  `Optimization.exists_unit_normalization_jump_two`: nontrivial positive, negative, and sharpness
  witnesses.

## References

* Yandong Shi, Hayoung Choi, Yuanming Shi, Yong Zhou, *Algorithm Unrolling for Massive Access
  via Deep Neural Network with Theoretical Guarantee*, arXiv:2106.10426 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Weighted coordinate $\ell_1$ regularizer on `EuclideanSpace ℝ ι` -/

section WeightedL1

variable {ι : Type*} [Fintype ι]

/-- The weighted coordinate $\ell_1$ regularizer $\omega \sum_{k \in \iota} |x_k|$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def weightedL1 (ω : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ω * ∑ k : ι, |x k|

/-- Definitional formula for `Optimization.weightedL1`. -/
lemma weightedL1_def (ω : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedL1 ω x = ω * ∑ k : ι, |x k| := rfl

/-- Evaluating `weightedL1 ω` at `0` gives `0`. -/
@[simp, grind =]
lemma weightedL1_zero (ω : ℝ) : weightedL1 ω (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [weightedL1_def]

/-- `weightedL1 ω` is even in its vector argument. -/
@[simp, grind =]
lemma weightedL1_neg (ω : ℝ) (x : EuclideanSpace ℝ ι) : weightedL1 ω (-x) = weightedL1 ω x := by
  simp [weightedL1_def]

/-- `weightedL1` vanishes identically when the weight is `0`. -/
@[simp, grind =]
lemma weightedL1_zero_weight (x : EuclideanSpace ℝ ι) : weightedL1 0 x = 0 := by
  simp [weightedL1_def]

/-- For `0 ≤ ω`, `weightedL1 ω x` is nonnegative. -/
lemma weightedL1_nonneg {ω : ℝ} (hω : 0 ≤ ω) (x : EuclideanSpace ℝ ι) :
    0 ≤ weightedL1 ω x :=
  mul_nonneg hω (Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k))

/-- For `0 ≤ ω`, `weightedL1 ω` is convex on `Set.univ`. -/
theorem convexOn_weightedL1 {ω : ℝ} (hω : 0 ≤ ω) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ ι)) (weightedL1 ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [weightedL1_def, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply]
  have hsum :
      ∑ k : ι, |a * x k + b * y k| ≤ a * (∑ k : ι, |x k|) + b * (∑ k : ι, |y k|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hsum hω]

/-- `weightedL1 ω` is continuous on `EuclideanSpace ℝ ι` for every `ω : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_weightedL1 (ω : ℝ) : Continuous (weightedL1 ω : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (weightedL1 ω : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ω * ∑ k : ι, |x k| from
    funext (weightedL1_def ω)]
  have hcoord : ∀ k : ι, Continuous fun x : EuclideanSpace ℝ ι ↦ |x k| := fun k ↦
    continuous_abs.comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))
  fun_prop

/-- The extended-real coercion of `weightedL1 ω` is proper. -/
theorem isProper_weightedL1_ereal (ω : ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) :=
  TauCeti.isProper_coe (weightedL1 ω)

/-- The extended-real coercion of `weightedL1 ω` is lower semicontinuous. -/
theorem lowerSemicontinuous_weightedL1_ereal (ω : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ ι ↦ (weightedL1 ω x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_weightedL1 ω)).lowerSemicontinuous

/-- For `0 ≤ ω`, the extended-real coercion of `weightedL1 ω` has convex real epigraph. -/
theorem convex_epigraph_weightedL1_ereal {ω : ℝ} (hω : 0 ≤ ω) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (weightedL1 ω p.1 : EReal) ≤ p.2} :=
  (convexOn_weightedL1 hω).convex_epigraph_coe

/-- **Product-form subdifferential characterization for `weightedL1`**: for `0 ≤ ω`, `ξ` belongs to
the convex subdifferential of `weightedL1 ω` at `x` if and only if every coordinate satisfies
`|ξ k| ≤ ω` and `ξ k * x k = ω * |x k|`. -/
theorem mem_subdifferential_weightedL1_iff_mul {ω : ℝ} (hω : 0 ≤ ω)
    (x ξ : EuclideanSpace ℝ ι) :
    ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (weightedL1 ω z : EReal)) x ↔
      ∀ k : ι, |ξ k| ≤ ω ∧ ξ k * x k = ω * |x k| := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    WithLp.ofLp_sub, Pi.sub_apply, weightedL1_def]
  constructor
  · intro h
    have hcoord : ∀ k : ι, ∀ t : ℝ, ω * |x k| + ξ k * (t - x k) ≤ ω * |t| := by
      intro k t
      let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update (fun j ↦ x j) k t)
      have hz := h z
      have hinner : ∑ j : ι, ξ j * (z j - x j) = ξ k * (t - x k) := by
        rw [Finset.sum_eq_single k]
        · simp [z]
        · intro j _ hjk; simp [z, Function.update_of_ne hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hdiff : ∑ j : ι, |z j| - ∑ j : ι, |x j| = |t| - |x k| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [z]
        · intro j _ hjk; simp [z, Function.update_of_ne hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hinner] at hz
      have hmul : ω * ∑ j : ι, |z j| - ω * ∑ j : ι, |x j| = ω * |t| - ω * |x k| := by
        rw [← mul_sub, hdiff, mul_sub]
      linarith
    intro k
    have habs : |ξ k| ≤ ω := by
      rw [abs_le]
      have hpos := hcoord k (x k + 1)
      have hneg := hcoord k (x k - 1)
      have hm1 := mul_le_mul_of_nonneg_left (by simpa only [abs_one] using abs_add_le (x k) 1) hω
      have hm2 := mul_le_mul_of_nonneg_left (by simpa only [abs_one] using abs_sub (x k) 1) hω
      constructor <;> linarith
    have h0 := hcoord k 0
    simp only [abs_zero, mul_zero, zero_sub, mul_neg] at h0
    have hupper : ξ k * x k ≤ ω * |x k| :=
      (le_abs_self _).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right habs (abs_nonneg _)))
    exact ⟨habs, le_antisymm hupper (by linarith)⟩
  · intro h z
    have hsum : ∑ k : ι, ξ k * (z k - x k) ≤ ω * ∑ k : ι, |z k| - ω * ∑ k : ι, |x k| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨habs, hmul⟩ := h k
      have hz_le : ξ k * z k ≤ ω * |z k| :=
        (le_abs_self _).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right habs (abs_nonneg _)))
      linarith [show ξ k * (z k - x k) = ξ k * z k - ξ k * x k by ring]
    linarith

/-- **Signed-support subdifferential characterization for `weightedL1`**: for `0 ≤ ω`,
`ξ ∈ ∂(weightedL1 ω)(x)` if and only if `|ξ k| ≤ ω` for all `k`, `ξ k = ω` wherever `0 < x k`,
and `ξ k = -ω` wherever `x k < 0`. -/
theorem mem_subdifferential_weightedL1_iff {ω : ℝ} (hω : 0 ≤ ω) (x ξ : EuclideanSpace ℝ ι) :
    ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (weightedL1 ω z : EReal)) x ↔
      (∀ k : ι, |ξ k| ≤ ω) ∧ (∀ k : ι, 0 < x k → ξ k = ω) ∧ (∀ k : ι, x k < 0 → ξ k = -ω) := by
  rw [mem_subdifferential_weightedL1_iff_mul hω]
  constructor
  · intro h
    refine ⟨fun k ↦ (h k).1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hmul := (h k).2; rw [abs_of_pos hk] at hmul; exact mul_right_cancel₀ hk.ne' hmul
    · have hmul := (h k).2; rw [abs_of_neg hk] at hmul; exact mul_right_cancel₀ hk.ne (by linarith)
  · rintro ⟨habs, hpos, hneg⟩ k
    refine ⟨habs k, ?_⟩
    rcases lt_trichotomy (x k) 0 with hk | hk | hk
    · rw [hneg k hk, abs_of_neg hk]; ring
    · simp [hk]
    · rw [hpos k hk, abs_of_pos hk]

/-- **Uniform squared $\ell_2$ norm bound on $\ell_1$ subgradients**: for `0 ≤ ω`, every
`ξ ∈ ∂(weightedL1 ω)(x)` satisfies `‖ξ‖ ^ 2 ≤ ω ^ 2 * Fintype.card ι`. -/
theorem norm_sq_le_of_mem_subdifferential_weightedL1 {ω : ℝ} (hω : 0 ≤ ω)
    {x ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x) :
    ‖ξ‖ ^ 2 ≤ ω ^ 2 * (Fintype.card ι : ℝ) := by
  have hbound := ((mem_subdifferential_weightedL1_iff hω x ξ).mp hξ).1
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ k : ι, ξ k ^ 2 ≤ ∑ _k : ι, ω ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      rw [← sq_abs (ξ k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound k) 2
    _ = ω ^ 2 * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- **Uniform $\ell_2$ norm bound on $\ell_1$ subgradients**: for `0 ≤ ω`, every
`ξ ∈ ∂(weightedL1 ω)(x)` satisfies `‖ξ‖ ≤ ω * √|ι|`. -/
theorem norm_le_of_mem_subdifferential_weightedL1 {ω : ℝ} (hω : 0 ≤ ω)
    {x ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x) :
    ‖ξ‖ ≤ ω * Real.sqrt (Fintype.card ι : ℝ) := by
  have hsq := norm_sq_le_of_mem_subdifferential_weightedL1 hω hξ
  rw [← sq_le_sq₀ (norm_nonneg ξ) (mul_nonneg hω (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsq

/-- **Existence of $\ell_1$ subgradients**: for `0 ≤ ω` and every `x : EuclideanSpace ℝ ι`, the
subdifferential `∂(weightedL1 ω)(x)` is nonempty. -/
theorem exists_mem_subdifferential_weightedL1 {ω : ℝ} (hω : 0 ≤ ω) (x : EuclideanSpace ℝ ι) :
    ∃ ξ : EuclideanSpace ℝ ι,
      ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (weightedL1 ω z : EReal)) x := by
  let ξ : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun k ↦ if 0 < x k then ω else if x k < 0 then -ω else 0)
  refine ⟨ξ, (mem_subdifferential_weightedL1_iff hω x ξ).mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_⟩⟩
  · by_cases hpos : 0 < x k
    · simp [ξ, hpos, abs_of_nonneg hω]
    · by_cases hneg : x k < 0
      · simp [ξ, hpos, hneg, abs_of_nonneg hω]
      · simp [ξ, hpos, hneg, hω]
  · simp [ξ, hk]
  · simp [ξ, hk, not_lt.mpr hk.le]

/-- **Same-sign support stability for `weightedL1`**: if `ξ ∈ ∂(weightedL1 ω)(x)` and every active
signed coordinate of `y` has the same strict sign in `x`, then `ξ ∈ ∂(weightedL1 ω)(y)`. -/
theorem mem_subdifferential_weightedL1_of_sign_le {ω : ℝ} (hω : 0 ≤ ω)
    {x y ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x)
    (hsign : ∀ k : ι, (0 < y k → 0 < x k) ∧ (y k < 0 → x k < 0)) :
    ξ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) y := by
  obtain ⟨habs, hpos, hneg⟩ := (mem_subdifferential_weightedL1_iff hω x ξ).mp hξ
  exact (mem_subdifferential_weightedL1_iff hω y ξ).mpr
    ⟨habs, fun k hk ↦ hpos k ((hsign k).1 hk), fun k hk ↦ hneg k ((hsign k).2 hk)⟩

/-- On any set `A` where `x₁` and `x₂` share the exact same nonzero sign pattern, any two
subgradients `ξ₁ ∈ ∂(weightedL1 ω)(x₁)` and `ξ₂ ∈ ∂(weightedL1 ω)(x₂)` agree coordinatewise on
`A`. -/
theorem eq_on_of_mem_subdifferential_weightedL1_same_sign {ω : ℝ} (hω : 0 ≤ ω)
    {x₁ x₂ ξ₁ ξ₂ : EuclideanSpace ℝ ι} {A : Set ι}
    (hξ₁ : ξ₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x₁)
    (hξ₂ : ξ₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x₂)
    (hsame : ∀ k ∈ A, (0 < x₁ k ∧ 0 < x₂ k) ∨ (x₁ k < 0 ∧ x₂ k < 0)) :
    ∀ k ∈ A, ξ₁ k = ξ₂ k := by
  obtain ⟨_, hpos₁, hneg₁⟩ := (mem_subdifferential_weightedL1_iff hω x₁ ξ₁).mp hξ₁
  obtain ⟨_, hpos₂, hneg₂⟩ := (mem_subdifferential_weightedL1_iff hω x₂ ξ₂).mp hξ₂
  intro k hk
  rcases hsame k hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hpos₁ k h₁, hpos₂ k h₂]
  · rw [hneg₁ k h₁, hneg₂ k h₂]

/-- **Inactive-coordinate confinement of $\ell_1$ subgradient differences**: when `x₁` and `x₂`
share the exact same nonzero sign pattern on `A : Finset ι`, the squared Euclidean norm
`‖ξ₁ - ξ₂‖ ^ 2` sums strictly over the inactive complement `Aᶜ`. -/
theorem norm_sub_sq_eq_sum_compl_of_mem_subdifferential_weightedL1 [DecidableEq ι] {ω : ℝ}
    (hω : 0 ≤ ω) {x₁ x₂ ξ₁ ξ₂ : EuclideanSpace ℝ ι} (A : Finset ι)
    (hξ₁ : ξ₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x₁)
    (hξ₂ : ξ₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (weightedL1 ω z : EReal)) x₂)
    (hsame : ∀ k ∈ A, (0 < x₁ k ∧ 0 < x₂ k) ∨ (x₁ k < 0 ∧ x₂ k < 0)) :
    ‖ξ₁ - ξ₂‖ ^ 2 = ∑ k ∈ Aᶜ, (ξ₁ k - ξ₂ k) ^ 2 := by
  have heq := eq_on_of_mem_subdifferential_weightedL1_same_sign hω (A := (A : Set ι)) hξ₁ hξ₂
    (fun k hk ↦ hsame k hk)
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_sum_compl A]
  have hzero : ∑ k ∈ A, (ξ₁ - ξ₂) k ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [heq k hk]
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-! ### 2. Scalar soft-thresholding and $\ell_1$ proximal operator identification -/

/-- **Exact 1D $\ell_1$ proximal subgradient inclusion**: for `0 ≤ θ` and `t : ℝ`,
`t - Real.softThreshold θ t` belongs to the convex subdifferential of `u ↦ θ * |u|` at
`Real.softThreshold θ t`. -/
theorem sub_softThreshold_mem_subdifferential {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    (t - Real.softThreshold θ t) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun u : ℝ ↦ ((θ * |u| : ℝ) : EReal))
        (Real.softThreshold θ t) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro u
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have hgap := Real.proximal_gap_softThreshold hθ t u
  nlinarith

/-- **Exact 1D proximal minimization**: for `0 ≤ θ` and `t : ℝ`, `Real.softThreshold θ t` is a
global minimizer of `u ↦ θ * |u| + (1 / 2) * (u - t) ^ 2` on `Set.univ`. -/
theorem isMinOn_softThreshold {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    IsMinOn (fun u : ℝ ↦ θ * |u| + (1 / 2) * (u - t) ^ 2) Set.univ (Real.softThreshold θ t) := by
  intro u _
  have hmin : (1 / 2) * (t - Real.softThreshold θ t) ^ 2 + θ * |Real.softThreshold θ t| ≤
      (1 / 2) * (t - u) ^ 2 + θ * |u| :=
    Real.isMinOn_proximal_softThreshold hθ t (Set.mem_univ u)
  change θ * |Real.softThreshold θ t| + (1 / 2) * (Real.softThreshold θ t - t) ^ 2 ≤
    θ * |u| + (1 / 2) * (u - t) ^ 2
  nlinarith

/-- **Exact `TauCeti.proximalMap` formula for `weightedL1`**: for `0 ≤ ω` and `0 < τ`, the Hilbert
proximal operator of `weightedL1 ω` with step `τ` is coordinatewise soft thresholding with
threshold `τ * ω`. -/
theorem proximalMap_weightedL1 {ω : ℝ} (hω : 0 ≤ ω) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap (fun z : EuclideanSpace ℝ ι ↦ (weightedL1 ω z : EReal)) τ x =
      EuclideanSpace.softThreshold ((τ : ℝ) * ω) x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let φ : EuclideanSpace ℝ ι → EReal := fun z ↦ (weightedL1 ω z : EReal)
  let p : EuclideanSpace ℝ ι := EuclideanSpace.softThreshold ((τ : ℝ) * ω) x
  have hmem :
      ((τ : ℝ)⁻¹ • (x - p)) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ p := by
    rw [mem_subdifferential_weightedL1_iff hω]
    have htw : 0 ≤ (τ : ℝ) * ω := mul_nonneg hτ_pos.le hω
    have hne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    simp only [p, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      EuclideanSpace.softThreshold_apply]
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
      have hshrink : |x k - Real.softThreshold ((τ : ℝ) * ω) (x k)| ≤ (τ : ℝ) * ω := by
        rw [abs_sub_comm]
        exact Real.abs_softThreshold_sub_self_le htw (x k)
      calc
        (τ : ℝ)⁻¹ * |x k - Real.softThreshold ((τ : ℝ) * ω) (x k)|
            ≤ (τ : ℝ)⁻¹ * ((τ : ℝ) * ω) :=
          mul_le_mul_of_nonneg_left hshrink (inv_nonneg.mpr hτ_pos.le)
        _ = ω := by field_simp [hne]
    · have hgt : (τ : ℝ) * ω < x k := (Real.softThreshold_pos_iff htw).mp hk
      rw [Real.softThreshold_of_ge htw hgt.le, sub_sub_cancel]
      field_simp [hne]
    · have hlt : x k < -((τ : ℝ) * ω) := (Real.softThreshold_neg_iff htw).mp hk
      rw [Real.softThreshold_of_le_neg htw hlt.le, sub_add_cancel_left]
      field_simp [hne]
  have hres : p ∈ TauCeti.moreauYosidaResolvent φ τ x :=
    (@TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (EuclideanSpace ℝ ι) _ _ φ τ
      (isProper_weightedL1_ereal ω) (convex_epigraph_weightedL1_ereal hω) hτ x p).mpr hmem
  have hsub := @TauCeti.subsingleton_moreauYosidaResolvent (EuclideanSpace ℝ ι) _ _ φ τ
    (isProper_weightedL1_ereal ω) (convex_epigraph_weightedL1_ereal hω) hτ x
  exact hsub (TauCeti.proximalMap_mem_of_nonempty ⟨p, hres⟩) hres

end WeightedL1

/-! ### 3. Weighted group $\ell_{2,1}$ regularizer on block Hilbert products `PiLp 2 H` -/

section WeightedGroupL21Basic

variable {γ : Type*} [Fintype γ] {H : γ → Type*} [∀ g, NormedAddCommGroup (H g)]

/-- The weighted group $\ell_{2,1}$ regularizer $\omega \sum_{g \in \gamma} \|x_g\|_2$ on the
Hilbert direct sum `PiLp 2 H`. -/
noncomputable def weightedGroupL21 (ω : ℝ) (x : PiLp 2 H) : ℝ :=
  ω * ∑ g : γ, ‖x g‖

/-- Definitional formula for `Optimization.weightedGroupL21`. -/
lemma weightedGroupL21_def (ω : ℝ) (x : PiLp 2 H) :
    weightedGroupL21 ω x = ω * ∑ g : γ, ‖x g‖ := rfl

/-- Evaluating `weightedGroupL21 ω` at `0` gives `0`. -/
@[simp, grind =]
lemma weightedGroupL21_zero (ω : ℝ) : weightedGroupL21 ω (0 : PiLp 2 H) = 0 := by
  simp [weightedGroupL21_def]

/-- `weightedGroupL21 ω` is even in its vector argument. -/
@[simp, grind =]
lemma weightedGroupL21_neg (ω : ℝ) (x : PiLp 2 H) :
    weightedGroupL21 ω (-x) = weightedGroupL21 ω x := by
  simp [weightedGroupL21_def]

/-- `weightedGroupL21` vanishes identically when the weight is `0`. -/
@[simp, grind =]
lemma weightedGroupL21_zero_weight (x : PiLp 2 H) : weightedGroupL21 0 x = 0 := by
  simp [weightedGroupL21_def]

/-- For `0 ≤ ω`, `weightedGroupL21 ω x` is nonnegative. -/
lemma weightedGroupL21_nonneg {ω : ℝ} (hω : 0 ≤ ω) (x : PiLp 2 H) :
    0 ≤ weightedGroupL21 ω x :=
  mul_nonneg hω (Finset.sum_nonneg fun g _ ↦ norm_nonneg (x g))

/-- `weightedGroupL21 ω` is continuous on `PiLp 2 H` for every `ω : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_weightedGroupL21 (ω : ℝ) :
    Continuous (weightedGroupL21 ω : PiLp 2 H → ℝ) := by
  rw [show (weightedGroupL21 ω : PiLp 2 H → ℝ) = fun x ↦ ω * ∑ g : γ, ‖x g‖ from
    funext (weightedGroupL21_def ω)]
  have hblock : ∀ g : γ, Continuous fun x : PiLp 2 H ↦ ‖x g‖ := fun g ↦
    continuous_norm.comp ((continuous_apply g).comp (PiLp.continuous_ofLp 2 H))
  fun_prop

/-- The extended-real coercion of `weightedGroupL21 ω` is proper. -/
theorem isProper_weightedGroupL21_ereal (ω : ℝ) :
    TauCeti.IsProper (fun x : PiLp 2 H ↦ (weightedGroupL21 ω x : EReal)) :=
  TauCeti.isProper_coe (weightedGroupL21 ω)

/-- The extended-real coercion of `weightedGroupL21 ω` is lower semicontinuous. -/
theorem lowerSemicontinuous_weightedGroupL21_ereal (ω : ℝ) :
    LowerSemicontinuous (fun x : PiLp 2 H ↦ (weightedGroupL21 ω x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_weightedGroupL21 ω)).lowerSemicontinuous

end WeightedGroupL21Basic

section WeightedGroupL21

variable {γ : Type*} [Fintype γ] {H : γ → Type*}
  [∀ g, NormedAddCommGroup (H g)] [∀ g, InnerProductSpace ℝ (H g)]

/-- For `0 ≤ ω`, `weightedGroupL21 ω` is convex on `Set.univ`. -/
theorem convexOn_weightedGroupL21 {ω : ℝ} (hω : 0 ≤ ω) :
    ConvexOn ℝ (Set.univ : Set (PiLp 2 H)) (weightedGroupL21 ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [weightedGroupL21_def, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply]
  have hsum :
      ∑ g : γ, ‖a • x g + b • y g‖ ≤ a * (∑ g : γ, ‖x g‖) + b * (∑ g : γ, ‖y g‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ ↦ (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hsum hω]

/-- For `0 ≤ ω`, the extended-real coercion of `weightedGroupL21 ω` has convex real epigraph. -/
theorem convex_epigraph_weightedGroupL21_ereal {ω : ℝ} (hω : 0 ≤ ω) :
    Convex ℝ {p : PiLp 2 H × ℝ | (weightedGroupL21 ω p.1 : EReal) ≤ p.2} :=
  (convexOn_weightedGroupL21 hω).convex_epigraph_coe

/-- **Cauchy–Schwarz equality subdifferential characterization for `weightedGroupL21`**: for
`0 ≤ ω`, `ξ ∈ ∂(weightedGroupL21 ω)(x)` if and only if every block `g` satisfies `‖ξ g‖ ≤ ω` and
`⟪ξ g, x g⟫ = ω * ‖x g‖`. -/
theorem mem_subdifferential_weightedGroupL21_iff_inner {ω : ℝ} (hω : 0 ≤ ω)
    (x ξ : PiLp 2 H) :
    ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
        (fun z ↦ (weightedGroupL21 ω z : EReal)) x ↔
      ∀ g : γ, ‖ξ g‖ ≤ ω ∧ ⟪ξ g, x g⟫ = ω * ‖x g‖ := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply,
    weightedGroupL21_def]
  constructor
  · intro h
    have hblock : ∀ g : γ, ∀ v : H g, ω * ‖x g‖ + ⟪v - x g, ξ g⟫ ≤ ω * ‖v‖ := by
      intro g v
      let z : PiLp 2 H := WithLp.toLp 2 (Function.update (fun j ↦ x j) g v)
      have hz := h z
      have hinner : ∑ j : γ, ⟪z j - x j, ξ j⟫ = ⟪v - x g, ξ g⟫ := by
        rw [Finset.sum_eq_single g (fun j _ hjg ↦ by simp [z, Function.update_of_ne hjg])
          (fun hg ↦ absurd (Finset.mem_univ g) hg)]; simp [z]
      have hdiff : ∑ j : γ, ‖z j‖ - ∑ j : γ, ‖x j‖ = ‖v‖ - ‖x g‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single g
          (fun j _ hjg ↦ by simp [z, Function.update_of_ne hjg])
          (fun hg ↦ absurd (Finset.mem_univ g) hg)]; simp [z]
      rw [hinner] at hz
      linarith [show ω * ∑ j : γ, ‖z j‖ - ω * ∑ j : γ, ‖x j‖ = ω * ‖v‖ - ω * ‖x g‖ by
        rw [← mul_sub, hdiff, mul_sub]]
    intro g
    have hnorm : ‖ξ g‖ ≤ ω := by
      have h1 := hblock g (x g + ξ g)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
      nlinarith [norm_nonneg (ξ g), mul_le_mul_of_nonneg_left (norm_add_le (x g) (ξ g)) hω]
    have h0 := hblock g 0
    rw [norm_zero, mul_zero, zero_sub, inner_neg_left, real_inner_comm (ξ g) (x g)] at h0
    exact ⟨hnorm, le_antisymm
      ((real_inner_le_norm (ξ g) (x g)).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (x g)))) (by linarith)⟩
  · intro h z
    have hsum :
        ∑ g : γ, ⟪z g - x g, ξ g⟫ ≤ ω * ∑ g : γ, ‖z g‖ - ω * ∑ g : γ, ‖x g‖ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      obtain ⟨hnorm, hinner⟩ := h g
      have hcs : ⟪z g, ξ g⟫ ≤ ω * ‖z g‖ := by
        rw [real_inner_comm]
        exact (real_inner_le_norm (ξ g) (z g)).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (z g)))
      rw [inner_sub_left, real_inner_comm (ξ g) (x g), hinner]
      linarith
    linarith

/-- **Active-block subdifferential characterization for `weightedGroupL21`**: for `0 ≤ ω`,
`ξ ∈ ∂(weightedGroupL21 ω)(x)` if and only if `‖ξ g‖ ≤ ω` for all `g` and
`ξ g = (ω / ‖x g‖) • x g` on every active block `x g ≠ 0`. -/
theorem mem_subdifferential_weightedGroupL21_iff {ω : ℝ} (hω : 0 ≤ ω) (x ξ : PiLp 2 H) :
    ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
        (fun z ↦ (weightedGroupL21 ω z : EReal)) x ↔
      (∀ g : γ, ‖ξ g‖ ≤ ω) ∧ (∀ g : γ, x g ≠ 0 → ξ g = (ω / ‖x g‖) • x g) := by
  rw [mem_subdifferential_weightedGroupL21_iff_inner hω]
  constructor
  · intro h
    refine ⟨fun g ↦ (h g).1, fun g hxg ↦ ?_⟩
    obtain ⟨hnorm, hinner⟩ := h g
    have hpos : 0 < ‖x g‖ := norm_pos_iff.mpr hxg
    have hcs := real_inner_le_norm (ξ g) (x g)
    have hnorm_eq : ‖ξ g‖ = ω :=
      le_antisymm hnorm (le_of_mul_le_mul_right (by linarith) hpos)
    have heq := inner_eq_norm_mul_iff_real.mp (hinner.trans (by rw [hnorm_eq]))
    rw [hnorm_eq] at heq
    have hsmul := congr_arg (fun v : H g ↦ (‖x g‖⁻¹ : ℝ) • v) heq
    simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hsmul
    simpa only [div_eq_inv_mul] using hsmul
  · rintro ⟨hnorm, hact⟩ g
    refine ⟨hnorm g, ?_⟩
    by_cases hxg : x g = 0
    · simp [hxg]
    · have hpos : 0 < ‖x g‖ := norm_pos_iff.mpr hxg
      rw [hact g hxg, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']

/-- **Uniform squared norm bound on group $\ell_{2,1}$ subgradients**: for `0 ≤ ω`, every
`ξ ∈ ∂(weightedGroupL21 ω)(x)` satisfies `‖ξ‖ ^ 2 ≤ ω ^ 2 * Fintype.card γ`. -/
theorem norm_sq_le_of_mem_subdifferential_weightedGroupL21 {ω : ℝ} (hω : 0 ≤ ω)
    {x ξ : PiLp 2 H}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) x) :
    ‖ξ‖ ^ 2 ≤ ω ^ 2 * (Fintype.card γ : ℝ) := by
  have hbound := ((mem_subdifferential_weightedGroupL21_iff hω x ξ).mp hξ).1
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ g : γ, ‖ξ g‖ ^ 2 ≤ ∑ _g : γ, ω ^ 2 :=
      Finset.sum_le_sum fun g _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound g) 2
    _ = ω ^ 2 * (Fintype.card γ : ℝ) := by simp [mul_comm]

/-- **Uniform norm bound on group $\ell_{2,1}$ subgradients**: for `0 ≤ ω`, every
`ξ ∈ ∂(weightedGroupL21 ω)(x)` satisfies `‖ξ‖ ≤ ω * √|γ|`. -/
theorem norm_le_of_mem_subdifferential_weightedGroupL21 {ω : ℝ} (hω : 0 ≤ ω)
    {x ξ : PiLp 2 H}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) x) :
    ‖ξ‖ ≤ ω * Real.sqrt (Fintype.card γ : ℝ) := by
  have hsq := norm_sq_le_of_mem_subdifferential_weightedGroupL21 hω hξ
  rw [← sq_le_sq₀ (norm_nonneg ξ) (mul_nonneg hω (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsq

/-- **Existence of group $\ell_{2,1}$ subgradients**: for `0 ≤ ω` and every `x : PiLp 2 H`, the
subdifferential `∂(weightedGroupL21 ω)(x)` is nonempty. -/
theorem exists_mem_subdifferential_weightedGroupL21 {ω : ℝ} (hω : 0 ≤ ω) (x : PiLp 2 H) :
    ∃ ξ : PiLp 2 H,
      ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
        (fun z ↦ (weightedGroupL21 ω z : EReal)) x := by
  classical
  let ξ : PiLp 2 H := WithLp.toLp 2 (fun g ↦ if x g = 0 then 0 else (ω / ‖x g‖) • x g)
  refine ⟨ξ, (mem_subdifferential_weightedGroupL21_iff hω x ξ).mpr ⟨fun g ↦ ?_, fun g hxg ↦ ?_⟩⟩
  · by_cases hxg : x g = 0
    · simp [ξ, hxg, hω]
    · have hpos : 0 < ‖x g‖ := norm_pos_iff.mpr hxg
      simp only [ξ, hxg, ↓reduceIte, norm_smul, Real.norm_of_nonneg (div_nonneg hω hpos.le),
        div_mul_cancel₀ _ hpos.ne', le_rfl]
  · simp [ξ, hxg]

end WeightedGroupL21

/-! ### 4. Radial normalization Lipschitz bound and active-group stability -/

section ActiveGroupStability

/-- **Lipschitz continuity of radial unit normalization away from `0`**: on any real inner product
space `E`, if `0 < δ`, `δ ≤ ‖u‖`, and `δ ≤ ‖v‖`, then
`‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / δ) * ‖u - v‖`. -/
theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {u v : E} (hu : δ ≤ ‖u‖) (hv : δ ≤ ‖v‖) :
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ (2 / δ) * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := hδ.trans_le hu
  have hv_pos : 0 < ‖v‖ := hδ.trans_le hv
  have hdecomp :
      (‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v = (‖u‖⁻¹ : ℝ) • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have hterm1 : ‖(‖u‖⁻¹ : ℝ) • (u - v)‖ ≤ (1 / δ) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hu) (norm_nonneg _)
  have hterm2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ (1 / δ) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp [hu_pos.ne', hv_pos.ne'],
      abs_div, abs_of_pos (mul_pos hu_pos hv_pos), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hv_pos.ne', div_eq_inv_mul, one_div]
    calc
      ‖u‖⁻¹ * |‖v‖ - ‖u‖| ≤ δ⁻¹ * |‖v‖ - ‖u‖| :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hδ hu) (abs_nonneg _)
      _ ≤ δ⁻¹ * ‖u - v‖ := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (inv_nonneg.mpr hδ.le)
  rw [hdecomp]
  calc
    ‖(‖u‖⁻¹ : ℝ) • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
        ≤ ‖(‖u‖⁻¹ : ℝ) • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ (1 / δ) * ‖u - v‖ + (1 / δ) * ‖u - v‖ := add_le_add hterm1 hterm2
    _ = (2 / δ) * ‖u - v‖ := by ring

variable {γ : Type*} [Fintype γ] {H : γ → Type*}
  [∀ g, NormedAddCommGroup (H g)] [∀ g, InnerProductSpace ℝ (H g)]

/-- **Active-group subgradient Lipschitz stability**: if `0 ≤ ω`, `0 < δ`, and both `x₁, x₂` have
block norms at least `δ` on `A : Finset γ`, then any `ξ₁ ∈ ∂(weightedGroupL21 ω)(x₁)` and
`ξ₂ ∈ ∂(weightedGroupL21 ω)(x₂)` satisfy
`∑ g ∈ A, ‖ξ₁ g - ξ₂ g‖ ^ 2 ≤ (2 * ω / δ) ^ 2 * ∑ g ∈ A, ‖x₁ g - x₂ g‖ ^ 2`. -/
theorem sum_norm_sub_sq_le_of_mem_subdifferential_weightedGroupL21 {ω δ : ℝ}
    (hω : 0 ≤ ω) (hδ : 0 < δ) (A : Finset γ) {x₁ x₂ ξ₁ ξ₂ : PiLp 2 H}
    (hξ₁ : ξ₁ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) x₁)
    (hξ₂ : ξ₂ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) x₂)
    (hmargin : ∀ g ∈ A, δ ≤ ‖x₁ g‖ ∧ δ ≤ ‖x₂ g‖) :
    ∑ g ∈ A, ‖ξ₁ g - ξ₂ g‖ ^ 2 ≤ (2 * ω / δ) ^ 2 * ∑ g ∈ A, ‖x₁ g - x₂ g‖ ^ 2 := by
  have hact₁ := ((mem_subdifferential_weightedGroupL21_iff hω x₁ ξ₁).mp hξ₁).2
  have hact₂ := ((mem_subdifferential_weightedGroupL21_iff hω x₂ ξ₂).mp hξ₂).2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  obtain ⟨h₁, h₂⟩ := hmargin g hg
  have hdiff :
      ξ₁ g - ξ₂ g = ω • ((‖x₁ g‖⁻¹ : ℝ) • x₁ g - (‖x₂ g‖⁻¹ : ℝ) • x₂ g) := by
    rw [hact₁ g (norm_pos_iff.mp (hδ.trans_le h₁)), hact₂ g (norm_pos_iff.mp (hδ.trans_le h₂)),
      smul_sub, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
  have hstep : ‖ξ₁ g - ξ₂ g‖ ≤ (2 * ω / δ) * ‖x₁ g - x₂ g‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hω]
    exact (mul_le_mul_of_nonneg_left (norm_inv_norm_smul_sub_le hδ h₁ h₂) hω).trans_eq (by ring)
  exact (pow_le_pow_left₀ (norm_nonneg _) hstep 2).trans_eq (mul_pow _ _ 2)

/-- **Subgradient transport onto a shared active block pattern**: if `ξ ∈ ∂(weightedGroupL21 ω)(x)`
and both `x` and `xbar` have block norms at least `δ > 0` on `A` while `xbar` vanishes outside `A`,
then there exists `ξbar ∈ ∂(weightedGroupL21 ω)(xbar)` matching `ξ` off `A` and satisfying
`‖ξ - ξbar‖ ^ 2 ≤ (2 * ω / δ) ^ 2 * ‖x - xbar‖ ^ 2`. -/
theorem exists_mem_subdifferential_weightedGroupL21_norm_sub_sq_le {ω δ : ℝ}
    (hω : 0 ≤ ω) (hδ : 0 < δ) (A : Finset γ) {x xbar ξ : PiLp 2 H}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) x)
    (hx_act : ∀ g ∈ A, δ ≤ ‖x g‖) (hxbar_act : ∀ g ∈ A, δ ≤ ‖xbar g‖)
    (hxbar_zero : ∀ g, g ∉ A → xbar g = 0) :
    ∃ ξbar : PiLp 2 H,
      ξbar ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
        (fun z ↦ (weightedGroupL21 ω z : EReal)) xbar ∧
      ‖ξ - ξbar‖ ^ 2 ≤ (2 * ω / δ) ^ 2 * ‖x - xbar‖ ^ 2 := by
  classical
  have hnorm_ξ := ((mem_subdifferential_weightedGroupL21_iff hω x ξ).mp hξ).1
  let ξbar : PiLp 2 H :=
    WithLp.toLp 2 (fun g ↦ if g ∈ A then (ω / ‖xbar g‖) • xbar g else ξ g)
  have hξbar : ξbar ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun z ↦ (weightedGroupL21 ω z : EReal)) xbar := by
    refine (mem_subdifferential_weightedGroupL21_iff hω xbar ξbar).mpr ⟨fun g ↦ ?_, fun g hg ↦ ?_⟩
    · by_cases hga : g ∈ A
      · have hpos : 0 < ‖xbar g‖ := hδ.trans_le (hxbar_act g hga)
        simp only [ξbar, hga, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (div_nonneg hω hpos.le), div_mul_cancel₀ _ hpos.ne', le_rfl]
      · simp only [ξbar, hga, ↓reduceIte]; exact hnorm_ξ g
    · have hga : g ∈ A := by by_contra hnot; exact hg (hxbar_zero g hnot)
      simp [ξbar, hga]
  refine ⟨ξbar, hξbar, ?_⟩
  have hactive := sum_norm_sub_sq_le_of_mem_subdifferential_weightedGroupL21 hω hδ A hξ hξbar
    (fun g hg ↦ ⟨hx_act g hg, hxbar_act g hg⟩)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_sum_compl A]
  have hcompl : ∑ g ∈ Aᶜ, ‖(ξ - ξbar) g‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun g hg ↦ by simp [ξbar, Finset.mem_compl.mp hg]
  rw [hcompl, add_zero]
  have hrhs_sub : ∑ g ∈ A, ‖x g - xbar g‖ ^ 2 ≤ ∑ g : γ, ‖(x - xbar) g‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun g ↦ sq_nonneg _
  exact hactive.trans (mul_le_mul_of_nonneg_left hrhs_sub (sq_nonneg _))

end ActiveGroupStability

/-! ### 5. Block soft-thresholding operator and group $\ell_{2,1}$ proximal optimality -/

section BlockSoftThreshold

variable {γ : Type*} {H : γ → Type*}
  [∀ g, NormedAddCommGroup (H g)] [∀ g, InnerProductSpace ℝ (H g)]

/-- Block soft-thresholding operator on `PiLp 2 H`: shrinks each group block `x g` radially by
`max (1 - θ / ‖x g‖) 0`. -/
noncomputable def blockSoftThreshold (θ : ℝ) (x : PiLp 2 H) : PiLp 2 H :=
  WithLp.toLp 2 (fun g ↦ max (1 - θ / ‖x g‖) 0 • x g)

/-- Definitional formula for `Optimization.blockSoftThreshold`. -/
lemma blockSoftThreshold_def (θ : ℝ) (x : PiLp 2 H) :
    blockSoftThreshold θ x = WithLp.toLp 2 (fun g ↦ max (1 - θ / ‖x g‖) 0 • x g) := rfl

/-- Block coordinate evaluation of `Optimization.blockSoftThreshold`. -/
@[simp, grind =]
lemma blockSoftThreshold_apply (θ : ℝ) (x : PiLp 2 H) (g : γ) :
    (blockSoftThreshold θ x) g = max (1 - θ / ‖x g‖) 0 • x g := rfl

/-- At threshold `0`, `blockSoftThreshold` is the identity on `PiLp 2 H`. -/
@[simp, grind =]
lemma blockSoftThreshold_zero_thresh (x : PiLp 2 H) : blockSoftThreshold 0 x = x := by
  ext g; simp [blockSoftThreshold_apply]

/-- Deadzone property of `blockSoftThreshold`: if `‖x g‖ ≤ θ`, then block `g` is annihilated. -/
lemma blockSoftThreshold_apply_of_norm_le {θ : ℝ} (x : PiLp 2 H) {g : γ}
    (hg : ‖x g‖ ≤ θ) : (blockSoftThreshold θ x) g = 0 := by
  rw [blockSoftThreshold_apply]
  by_cases hx : x g = 0
  · simp [hx]
  · have hdiv : 1 ≤ θ / ‖x g‖ := (one_le_div (norm_pos_iff.mpr hx)).mpr hg
    rw [max_eq_right (by linarith), zero_smul]

/-- Active-block formula for `blockSoftThreshold`: when `0 < ‖x g‖` and `θ < ‖x g‖`,
`(blockSoftThreshold θ x) g = (1 - θ / ‖x g‖) • x g`. -/
lemma blockSoftThreshold_apply_of_lt_norm {θ : ℝ} (x : PiLp 2 H) {g : γ}
    (hg : θ < ‖x g‖) (hpos : 0 < ‖x g‖) :
    (blockSoftThreshold θ x) g = (1 - θ / ‖x g‖) • x g := by
  rw [blockSoftThreshold_apply, max_eq_left]
  linarith [(div_lt_one hpos).mpr hg]

variable [Fintype γ]

/-- **Subdifferential inclusion for `blockSoftThreshold`**: for `0 ≤ θ` and `x : PiLp 2 H`,
`x - blockSoftThreshold θ x` lies in `∂(weightedGroupL21 θ)(blockSoftThreshold θ x)`. -/
theorem sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21 {θ : ℝ} (hθ : 0 ≤ θ)
    (x : PiLp 2 H) :
    (x - blockSoftThreshold θ x) ∈
      TauCeti.subdifferential (innerₗ (PiLp 2 H))
        (fun z ↦ (weightedGroupL21 θ z : EReal)) (blockSoftThreshold θ x) := by
  rw [mem_subdifferential_weightedGroupL21_iff_inner hθ]
  intro g
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rcases le_or_gt ‖x g‖ θ with hle | hgt
  · rw [blockSoftThreshold_apply_of_norm_le x hle]; simp [hle]
  · have hpos : 0 < ‖x g‖ := hθ.trans_lt hgt
    have hpos_scale : 0 < 1 - θ / ‖x g‖ := sub_pos.mpr ((div_lt_one hpos).mpr hgt)
    rw [blockSoftThreshold_apply_of_lt_norm x hgt hpos]
    rw [show x g - (1 - θ / ‖x g‖) • x g = (θ / ‖x g‖) • x g by rw [sub_smul, one_smul]; abel]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hθ hpos.le), div_mul_cancel₀ _ hpos.ne']
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg hpos_scale.le]
      field_simp [hpos.ne']

/-- **Group $\ell_{2,1}$ proximal strong-convexity gap**: for `0 ≤ θ` and all `x, z : PiLp 2 H`,
`(1 / 2) * ‖x - blockSoftThreshold θ x‖ ^ 2 + weightedGroupL21 θ (blockSoftThreshold θ x) +
(1 / 2) * ‖z - blockSoftThreshold θ x‖ ^ 2 ≤ (1 / 2) * ‖x - z‖ ^ 2 + weightedGroupL21 θ z`. -/
theorem prox_gap_blockSoftThreshold {θ : ℝ} (hθ : 0 ≤ θ) (x z : PiLp 2 H) :
    (1 / 2) * ‖x - blockSoftThreshold θ x‖ ^ 2 + weightedGroupL21 θ (blockSoftThreshold θ x) +
        (1 / 2) * ‖z - blockSoftThreshold θ x‖ ^ 2 ≤
      (1 / 2) * ‖x - z‖ ^ 2 + weightedGroupL21 θ z := by
  set p := blockSoftThreshold θ x
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (PiLp 2 H))
    (weightedGroupL21 θ)).mp (sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21 hθ x) z
  simp only [innerₗ_apply_apply] at hsub
  have hid : ‖x - z‖ ^ 2 = ‖x - p‖ ^ 2 + ‖z - p‖ ^ 2 - 2 * ⟪z - p, x - p⟫ := by
    rw [show x - z = (x - p) - (z - p) by abel, norm_sub_sq_real, real_inner_comm (x - p) (z - p)]
    ring
  linarith

/-- **Exact unconstrained proximal minimization for `weightedGroupL21`**: for `0 < η`, `0 ≤ ω`,
`z` minimizes `u ↦ (1 / (2 * η)) * ‖u - x‖ ^ 2 + weightedGroupL21 ω u` on `Set.univ` if and only
if `z = blockSoftThreshold (η * ω) x`. -/
theorem isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold {η ω : ℝ} (hη : 0 < η)
    (hω : 0 ≤ ω) (x z : PiLp 2 H) :
    IsMinOn (fun u : PiLp 2 H ↦ (1 / (2 * η)) * ‖u - x‖ ^ 2 + weightedGroupL21 ω u) Set.univ z ↔
      z = blockSoftThreshold (η * ω) x := by
  set p := blockSoftThreshold (η * ω) x
  have hscaled_gap : ∀ u : PiLp 2 H,
      (1 / (2 * η)) * ‖p - x‖ ^ 2 + weightedGroupL21 ω p + (1 / (2 * η)) * ‖u - p‖ ^ 2 ≤
        (1 / (2 * η)) * ‖u - x‖ ^ 2 + weightedGroupL21 ω u := by
    intro u
    have hmul := mul_le_mul_of_nonneg_left
      (prox_gap_blockSoftThreshold (mul_nonneg hη.le hω) x u) (inv_nonneg.mpr hη.le)
    simp only [weightedGroupL21_def] at hmul ⊢
    rw [norm_sub_rev x p, norm_sub_rev x u] at hmul
    have hne : η ≠ 0 := hη.ne'
    have hlhs : η⁻¹ * ((1 / 2) * ‖p - x‖ ^ 2 + η * ω * ∑ g : γ, ‖p g‖ + (1 / 2) * ‖u - p‖ ^ 2) =
        (1 / (2 * η)) * ‖p - x‖ ^ 2 + ω * ∑ g : γ, ‖p g‖ + (1 / (2 * η)) * ‖u - p‖ ^ 2 := by
      field_simp [hne]
    have hrhs : η⁻¹ * ((1 / 2) * ‖u - x‖ ^ 2 + η * ω * ∑ g : γ, ‖u g‖) =
        (1 / (2 * η)) * ‖u - x‖ ^ 2 + ω * ∑ g : γ, ‖u g‖ := by
      field_simp [hne]
    linarith
  constructor
  · intro hmin
    have hle : (1 / (2 * η)) * ‖z - x‖ ^ 2 + weightedGroupL21 ω z ≤
        (1 / (2 * η)) * ‖p - x‖ ^ 2 + weightedGroupL21 ω p := hmin (Set.mem_univ p)
    have hsq : ‖z - p‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hscaled_gap z]) (by positivity : 0 < 1 / (2 * η))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl u _
    have hnn : 0 ≤ (1 / (2 * η)) * ‖u - p‖ ^ 2 := by positivity
    change (1 / (2 * η)) * ‖p - x‖ ^ 2 + weightedGroupL21 ω p ≤
      (1 / (2 * η)) * ‖u - x‖ ^ 2 + weightedGroupL21 ω u
    linarith [hscaled_gap u]

/-- **Exact `TauCeti.proximalMap` formula for `weightedGroupL21`**: for `0 ≤ ω` and `0 < τ`,
`TauCeti.proximalMap (weightedGroupL21 ω) τ` coincides with `blockSoftThreshold (τ * ω)`. -/
theorem proximalMap_weightedGroupL21 {ω : ℝ} (hω : 0 ≤ ω) {τ : ℝ≥0} (hτ : 0 < τ) (x : PiLp 2 H) :
    TauCeti.proximalMap (fun z : PiLp 2 H ↦ (weightedGroupL21 ω z : EReal)) τ x =
      blockSoftThreshold ((τ : ℝ) * ω) x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let φ : PiLp 2 H → EReal := fun z ↦ (weightedGroupL21 ω z : EReal)
  let p : PiLp 2 H := blockSoftThreshold ((τ : ℝ) * ω) x
  have hmem : ((τ : ℝ)⁻¹ • (x - p)) ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H)) φ p := by
    have hsub := sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21
      (mul_nonneg hτ_pos.le hω) x
    rw [mem_subdifferential_weightedGroupL21_iff_inner hω]
    rw [mem_subdifferential_weightedGroupL21_iff_inner (mul_nonneg hτ_pos.le hω)] at hsub
    intro g
    obtain ⟨hnorm, hinner⟩ := hsub g
    simp only [p, WithLp.ofLp_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hτ_pos.le), real_inner_smul_left]
    have hne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    refine ⟨?_, ?_⟩
    · calc
        (τ : ℝ)⁻¹ * ‖(x - blockSoftThreshold ((τ : ℝ) * ω) x) g‖
            ≤ (τ : ℝ)⁻¹ * ((τ : ℝ) * ω) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hτ_pos.le)
        _ = ω := by field_simp [hne]
    · rw [hinner]; field_simp [hne]
  have hres : p ∈ TauCeti.moreauYosidaResolvent φ τ x :=
    (@TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (PiLp 2 H) _ _ φ τ
      (isProper_weightedGroupL21_ereal ω) (convex_epigraph_weightedGroupL21_ereal hω) hτ x p).mpr
      hmem
  have hsub := @TauCeti.subsingleton_moreauYosidaResolvent (PiLp 2 H) _ _ φ τ
    (isProper_weightedGroupL21_ereal ω) (convex_epigraph_weightedGroupL21_ereal hω) hτ x
  exact hsub (TauCeti.proximalMap_mem_of_nonempty ⟨p, hres⟩) hres

end BlockSoftThreshold

/-! ### 6. Nontrivial positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive and negative subdifferential witnesses for `weightedL1` on the nontrivial carrier
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_weightedL1_subdifferential_witnesses :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ x ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2),
        ξ₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (weightedL1 1 z : EReal)) x ∧
        ξ₂ ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (weightedL1 1 z : EReal)) x := by
  refine ⟨inferInstance, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, (1 / 2 : ℝ)],
    WithLp.toLp 2 ![1, 2], ?_, ?_⟩
  · rw [mem_subdifferential_weightedL1_iff zero_le_one]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num,
      fun k hk ↦ by fin_cases k <;> first | (norm_num; done) | norm_num at hk,
      fun k hk ↦ by fin_cases k <;> norm_num at hk⟩
  · rw [mem_subdifferential_weightedL1_iff zero_le_one]
    intro h; have h1 := h.1 (1 : Fin 2); norm_num at h1

/-- Positive and negative subdifferential witnesses for `weightedGroupL21` on the nontrivial block
product `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_weightedGroupL21_subdifferential_witnesses :
    Nontrivial (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) ∧
      ∃ x ξ₁ ξ₂ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)),
        ξ₁ ∈ TauCeti.subdifferential
          (innerₗ (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))))
          (fun z ↦ (weightedGroupL21 1 z : EReal)) x ∧
        ξ₂ ∉ TauCeti.subdifferential
          (innerₗ (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))))
          (fun z ↦ (weightedGroupL21 1 z : EReal)) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; norm_num [e₀, Fin.sum_univ_two]
  let x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ![e₀, 0]
  let ξ₁ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ![e₀, 0]
  let ξ₂ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ![e₀, (2 : ℝ) • e₀]
  refine ⟨inferInstance, x, ξ₁, ξ₂, ?_, ?_⟩
  · rw [mem_subdifferential_weightedGroupL21_iff zero_le_one]
    refine ⟨fun g ↦ by fin_cases g <;> simp [ξ₁, he₀_norm],
      fun g hg ↦ by fin_cases g <;> simp [x, ξ₁, he₀_norm] at hg ⊢⟩
  · rw [mem_subdifferential_weightedGroupL21_iff zero_le_one]
    intro h
    have h1 : ‖(2 : ℝ) • e₀‖ ≤ 1 := h.1 (1 : Fin 2)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one] at h1
    norm_num at h1

/-- **Sharpness witness for the `δ > 0` margin in radial unit normalization**: on
`EuclideanSpace ℝ (Fin 2)`, for every `ε > 0` there exist nonzero vectors `u, v` at distance `2ε`
whose unit directions jump by norm `2`, showing that no uniform Lipschitz constant exists without a
positive lower norm margin `δ > 0`. -/
theorem exists_unit_normalization_jump_two {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ v ≠ 0 ∧ ‖u - v‖ = 2 * ε ∧
        ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; norm_num [e₀, Fin.sum_univ_two]
  have hnu : ‖ε • e₀‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, he₀_norm, mul_one]
  have hnv : ‖(-ε) • e₀‖ = ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε, he₀_norm, mul_one]
  refine ⟨ε • e₀, (-ε) • e₀, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_arg norm h; rw [hnu, norm_zero] at h0; linarith
  · intro h; have h0 := congr_arg norm h; rw [hnv, norm_zero] at h0; linarith
  · rw [show ε • e₀ - (-ε) • e₀ = (2 * ε) • e₀ by module, norm_smul,
      Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
  · rw [hnu, hnv, smul_smul, smul_smul, inv_mul_cancel₀ hε.ne', mul_neg,
      inv_mul_cancel₀ hε.ne', one_smul, neg_smul, one_smul, sub_neg_eq_add,
      show e₀ + e₀ = (2 : ℝ) • e₀ by module, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one]

end Witnesses

end Optimization
