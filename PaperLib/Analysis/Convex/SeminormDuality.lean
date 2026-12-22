/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Basic.ENNReal.Holder
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases

/-!
# Positive-Definite Seminorms, Inner-Product Duality, and Finite-Dimensional `ℓ_q` Norms

This module develops positive-definite real seminorms (`Seminorm.IsNorm`), Riesz-represented dual
norms on finite-dimensional real inner product spaces (`Seminorm.dualInner`), Rockafellar's
characterization of the convex subdifferential of a norm, and the Hölder duality and quantitative
comparison theory of `ℓ_q` seminorms (`EuclideanSpace.lpSeminorm`) on `EuclideanSpace ℝ ι`:

1. **Positive-definite seminorms and finite-dimensional norm equivalence**:
   introduces `Seminorm.IsNorm`, invariance under linear equivalences, upper and lower comparison
   with the ambient norm in finite dimensions, and boundedness, closedness, and compactness of
   seminorm closed balls.
2. **Inner-product dual seminorm**:
   defines `Seminorm.dualInner` on a finite-dimensional real inner product space `E` via the unit
   closed-ball supremum `sup { ⟪v, x⟫_ℝ | N x ≤ 1 }` (guarded by `N.IsNorm`), establishes the
   generalized Cauchy–Schwarz inequality, attainment on the closed unit ball and unit sphere,
   positive definiteness of `N.dualInner`, order-reversing monotonicity, closed-ball support
   functions, and self-duality of `normSeminorm ℝ E`.
3. **Subdifferential of a positive-definite seminorm**:
   proves `v ∈ subdifferential (innerₗ E) (fun x ↦ (N x : EReal)) x₀ ↔ ⟪v, x₀⟫_ℝ = N x₀ ∧
   N.dualInner v ≤ 1`.
4. **Finite-dimensional `ℓ_q` seminorms on `EuclideanSpace ℝ ι`**:
   defines `EuclideanSpace.lpSeminorm ι q` for `1 ≤ q ≤ ∞`, proves Hölder duality
   `(lpSeminorm ι p).dualInner = lpSeminorm ι q` for conjugate exponents `p⁻¹ + q⁻¹ = 1`, and
   derives sharp dimension-dependent primal and dual norm comparison bounds.
5. **Planar benchmark witnesses**:
   evaluates `(lpSeminorm (Fin 2) 1).dualInner` and characterizes the multi-valued corner
   subdifferential versus singleton smooth-point subdifferential of `lpSeminorm (Fin 2) 1` on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Seminorm.IsNorm`, `Seminorm.isNorm_def`, `Seminorm.isNorm_iff`, `Seminorm.IsNorm.eq_zero_iff`,
  `Seminorm.IsNorm.pos_of_ne_zero`, `Seminorm.IsNorm.ne_zero_of_ne_zero`,
  `Seminorm.isNorm_normSeminorm`, `Seminorm.IsNorm.comp_linearEquiv`.
* `Seminorm.exists_nonneg_mul_norm_le_of_finiteDimensional`,
  `Seminorm.IsNorm.exists_pos_mul_norm_le`, `Seminorm.IsNorm.isBounded_closedBall`,
  `Seminorm.IsNorm.isClosed_closedBall`, `Seminorm.IsNorm.isCompact_closedBall`.
* `Seminorm.dualInner`, `Seminorm.dualInner_of_not_isNorm`, `Seminorm.IsNorm.dualInner_apply`,
  `Seminorm.IsNorm.inner_le_dualInner_of_mem_closedBall`, `Seminorm.IsNorm.dualInner_le_iff`,
  `Seminorm.IsNorm.inner_le_dualInner_mul`, `Seminorm.IsNorm.abs_inner_le_dualInner_mul`,
  `Seminorm.IsNorm.exists_mem_closedBall_inner_eq_dualInner`,
  `Seminorm.IsNorm.exists_norm_one_inner_eq_dualInner`, `Seminorm.IsNorm.dualInner_isNorm`,
  `Seminorm.IsNorm.dualInner_le_mul_of_le_mul`, `Seminorm.IsNorm.sSup_inner_closedBall`,
  `Seminorm.IsNorm.forall_mem_closedBall_inner_le_iff`, `Seminorm.dualInner_normSeminorm`.
* `Seminorm.IsNorm.mem_subdifferential_innerₗ_iff`.
* `EuclideanSpace.lpSeminorm`, `EuclideanSpace.lpSeminorm_def`,
  `EuclideanSpace.lpSeminorm_apply`, `EuclideanSpace.lpSeminorm_one_apply`,
  `EuclideanSpace.lpSeminorm_two_eq_normSeminorm`, `EuclideanSpace.lpSeminorm_top_apply`,
  `EuclideanSpace.lpSeminorm_top_eq_sup'`, `EuclideanSpace.isNorm_lpSeminorm`,
  `EuclideanSpace.dualInner_lpSeminorm`, `EuclideanSpace.dualInner_lpSeminorm_one`,
  `EuclideanSpace.dualInner_lpSeminorm_top`, `EuclideanSpace.lpSeminorm_top_le_lpSeminorm`,
  `EuclideanSpace.lpSeminorm_le_lpSeminorm_one`,
  `EuclideanSpace.lpSeminorm_le_card_rpow_mul_lpSeminorm_top`,
  `EuclideanSpace.dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one`,
  `EuclideanSpace.dualInner_lpSeminorm_top_le_card_mul_dualInner_one`,
  `EuclideanSpace.dualInner_lpSeminorm_le_dualInner_top`.
* `EuclideanSpace.dualInner_lpSeminorm_one_fin2_witness`,
  `EuclideanSpace.mem_subdifferential_lpSeminorm_one_corner_iff`,
  `EuclideanSpace.mem_subdifferential_lpSeminorm_one_smooth_iff`.

## References

* Daan Otto, Jannis Kurtz, Dick den Hertog, Ilker Birbil, *Linear Model Extraction via Factual
  and Counterfactual Queries*, arXiv:2602.09748 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace Seminorm

/-! ### 1. Positive-Definite Seminorms and Finite-Dimensional Bounds -/

section IsNormBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real seminorm `N` on `E` is positive-definite (`IsNorm`) if `N x = 0` implies `x = 0`. -/
def IsNorm (N : Seminorm ℝ E) : Prop := ∀ x, N x = 0 → x = 0

/-- Definitional expansion of `Seminorm.IsNorm`. -/
theorem isNorm_def (N : Seminorm ℝ E) : N.IsNorm = ∀ x, N x = 0 → x = 0 := by rfl

@[simp, grind =]
theorem isNorm_iff {N : Seminorm ℝ E} : N.IsNorm ↔ ∀ x, N x = 0 → x = 0 := by rfl

/-- For a positive-definite seminorm `N`, `N x = 0` holds if and only if `x = 0`. -/
theorem IsNorm.eq_zero_iff {N : Seminorm ℝ E} (hN : N.IsNorm) {x : E} : N x = 0 ↔ x = 0 :=
  ⟨hN x, fun hx ↦ hx ▸ map_zero N⟩

/-- A positive-definite seminorm is strictly positive on every nonzero vector. -/
theorem IsNorm.pos_of_ne_zero {N : Seminorm ℝ E} (hN : N.IsNorm) {x : E} (hx : x ≠ 0) :
    0 < N x :=
  (apply_nonneg N x).lt_of_ne' fun h ↦ hx (hN x h)

/-- A positive-definite seminorm is nonzero on every nonzero vector. -/
theorem IsNorm.ne_zero_of_ne_zero {N : Seminorm ℝ E} (hN : N.IsNorm) {x : E} (hx : x ≠ 0) :
    N x ≠ 0 :=
  (hN.pos_of_ne_zero hx).ne'

/-- Pulling back a positive-definite seminorm along a linear equivalence preserves `IsNorm`. -/
theorem IsNorm.comp_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {N : Seminorm ℝ E} (hN : N.IsNorm) (e : F ≃ₗ[ℝ] E) : (N.comp e.toLinearMap).IsNorm :=
  fun x hx ↦ e.map_eq_zero_iff.mp (hN (e x) (by simpa using hx))

end IsNormBasic

section NormSeminormIsNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical norm seminorm `normSeminorm ℝ E` on a normed space is positive-definite. -/
theorem isNorm_normSeminorm : (normSeminorm ℝ E).IsNorm :=
  fun _ hx ↦ norm_eq_zero.mp (by simpa using hx)

end NormSeminormIsNorm

section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isGauge_of_seminorm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (N : Seminorm ℝ F) : Convex.IsGauge N := by
  refine Convex.isGauge_iff.mpr
    ⟨N.convexOn, apply_nonneg N, Convex.isPositivelyHomogeneous_iff.mpr ?_⟩
  intro x t ht; rw [map_smul_eq_mul, Real.norm_of_nonneg ht]

/-- Every real seminorm on a finite-dimensional normed space is linearly bounded by the norm. -/
theorem exists_nonneg_mul_norm_le_of_finiteDimensional (N : Seminorm ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, N x ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := (isGauge_of_seminorm N).exists_le_mul_norm_of_finiteDimensional
  exact ⟨C, C.coe_nonneg, hC⟩

/-- Every positive-definite seminorm on a finite-dimensional real normed space dominates a
strictly positive multiple of the ambient norm. -/
theorem IsNorm.exists_pos_mul_norm_le {N : Seminorm ℝ E} (hN : N.IsNorm) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ N x := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero, map_zero]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hs_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hvn]⟩
    obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne
      N.continuous_of_finiteDimensional.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    refine ⟨N u, hN.pos_of_ne_zero hu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hxn.ne']
      have hmin := isMinOn_iff.mp hu_min (‖x‖⁻¹ • x) hx_mem
      rw [map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hxn] at hmin
      rw [mul_comm]; exact (le_inv_mul_iff₀ hxn).mp hmin

/-- Every closed ball of a positive-definite seminorm on a finite-dimensional real normed space
is metrically bounded. -/
theorem IsNorm.isBounded_closedBall {N : Seminorm ℝ E} (hN : N.IsNorm) (x : E) (r : ℝ) :
    Bornology.IsBounded (N.closedBall x r) := by
  obtain ⟨c, hc, hle⟩ := hN.exists_pos_mul_norm_le
  refine Metric.isBounded_closedBall (x := x) (r := max r 0 / c) |>.subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hc, mul_comm]
  exact (hle (y - x)).trans ((N.mem_closedBall.mp hy).trans (le_max_left r 0))

/-- Every closed ball of a seminorm on a finite-dimensional real normed space is closed. -/
theorem IsNorm.isClosed_closedBall (N : Seminorm ℝ E) (x : E) (r : ℝ) :
    IsClosed (N.closedBall x r) := by
  change IsClosed ((fun y : E ↦ N (y - x)) ⁻¹' Set.Iic r)
  exact isClosed_Iic.preimage (N.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const))

/-- Every closed ball of a positive-definite seminorm on a finite-dimensional real normed space
is compact. -/
theorem IsNorm.isCompact_closedBall {N : Seminorm ℝ E} (hN : N.IsNorm) (x : E) (r : ℝ) :
    IsCompact (N.closedBall x r) :=
  Metric.isCompact_of_isClosed_isBounded (IsNorm.isClosed_closedBall N x r)
    (hN.isBounded_closedBall x r)

end FiniteDimensional

/-! ### 2. Dual Seminorm on Finite-Dimensional Inner Product Spaces -/

section DualInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bddAbove_inner_image_closedBall {N : Seminorm ℝ E} (hN : N.IsNorm) (r : ℝ) (v : E) :
    BddAbove ((fun x : E ↦ ⟪v, x⟫_ℝ) '' N.closedBall 0 r) :=
  ((hN.isCompact_closedBall 0 r).image
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).bddAbove

omit [FiniteDimensional ℝ E] in
private lemma nonempty_inner_image_closedBall (N : Seminorm ℝ E) {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ((fun x : E ↦ ⟪v, x⟫_ℝ) '' N.closedBall 0 r).Nonempty :=
  ⟨0, ⟨0, N.mem_closedBall_self hr, inner_zero_right v⟩⟩

private noncomputable def dualInnerOfIsNorm {N : Seminorm ℝ E} (hN : N.IsNorm) : Seminorm ℝ E :=
  Seminorm.ofSMulLE
    (fun v ↦ sSup ((fun x : E ↦ ⟪v, x⟫_ℝ) '' N.closedBall 0 1))
    (by
      have hset : ((fun x : E ↦ ⟪(0 : E), x⟫_ℝ) '' N.closedBall 0 1) = {0} := by
        ext t; constructor
        · rintro ⟨x, _, rfl⟩; simp
        · rintro rfl; exact ⟨0, N.mem_closedBall_self zero_le_one, by simp⟩
      rw [hset, csSup_singleton])
    (fun v w ↦ by
      refine csSup_le (nonempty_inner_image_closedBall N zero_le_one (v + w)) ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [inner_add_left]
      exact add_le_add
        (le_csSup (bddAbove_inner_image_closedBall hN 1 v) ⟨x, hx, rfl⟩)
        (le_csSup (bddAbove_inner_image_closedBall hN 1 w) ⟨x, hx, rfl⟩))
    (fun r v ↦ by
      refine csSup_le (nonempty_inner_image_closedBall N zero_le_one (r • v)) ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [real_inner_smul_left, Real.norm_eq_abs]
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_inner_image_closedBall hN 1 v) ⟨x, hx, rfl⟩) hr
      · rw [abs_of_neg hr]
        have hnx : -x ∈ N.closedBall 0 1 := by
          rw [mem_closedBall_zero] at hx ⊢; simpa [map_neg_eq_map] using hx
        have hle := le_csSup (bddAbove_inner_image_closedBall hN 1 v) ⟨-x, hnx, rfl⟩
        simpa [inner_neg_right] using mul_le_mul_of_nonneg_left hle (neg_nonneg.mpr hr.le))

/-- The inner-product dual seminorm of `N : Seminorm ℝ E` on a finite-dimensional real inner
product space `E`: equal to `sup { ⟪v, x⟫_ℝ | N x ≤ 1 }` when `N.IsNorm`, and `0` otherwise. -/
noncomputable def dualInner (N : Seminorm ℝ E) : Seminorm ℝ E := by
  classical exact if hN : N.IsNorm then dualInnerOfIsNorm hN else 0

/-- When `N` is not positive-definite, `N.dualInner` takes the guarded value `0`. -/
theorem dualInner_of_not_isNorm {N : Seminorm ℝ E} (hN : ¬ N.IsNorm) : N.dualInner = 0 := by
  unfold dualInner; split_ifs; rfl

/-- Pointwise evaluation of `N.dualInner` for a positive-definite seminorm `N`. -/
theorem IsNorm.dualInner_apply {N : Seminorm ℝ E} (hN : N.IsNorm) (v : E) :
    N.dualInner v = sSup ((fun x : E ↦ ⟪v, x⟫_ℝ) '' N.closedBall 0 1) := by
  unfold dualInner; split_ifs; rfl

/-- For `N.IsNorm` and `N x ≤ 1`, the inner product `⟪v, x⟫_ℝ` is bounded by `N.dualInner v`. -/
theorem IsNorm.inner_le_dualInner_of_mem_closedBall {N : Seminorm ℝ E} (hN : N.IsNorm)
    (v : E) {x : E} (hx : N x ≤ 1) : ⟪v, x⟫_ℝ ≤ N.dualInner v := by
  rw [hN.dualInner_apply]
  exact le_csSup (bddAbove_inner_image_closedBall hN 1 v) ⟨x, (mem_closedBall_zero N).mpr hx, rfl⟩

/-- Upper-bound characterization of `N.dualInner v ≤ C` for `0 ≤ C`. -/
theorem IsNorm.dualInner_le_iff {N : Seminorm ℝ E} (hN : N.IsNorm) {v : E} {C : ℝ} (hC : 0 ≤ C) :
    N.dualInner v ≤ C ↔ ∀ x : E, N x ≤ 1 → ⟪v, x⟫_ℝ ≤ C := by
  refine ⟨fun hle x hx ↦ (hN.inner_le_dualInner_of_mem_closedBall v hx).trans hle, fun h ↦ ?_⟩
  rw [hN.dualInner_apply]; refine Real.sSup_le ?_ hC
  rintro _ ⟨x, hx, rfl⟩; exact h x ((mem_closedBall_zero N).mp hx)

/-- Generalized Cauchy–Schwarz inequality for `N` and its inner-product dual `N.dualInner`. -/
theorem IsNorm.inner_le_dualInner_mul {N : Seminorm ℝ E} (hN : N.IsNorm) (v x : E) :
    ⟪v, x⟫_ℝ ≤ N.dualInner v * N x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < N x := hN.pos_of_ne_zero hx
    have hu : N ((N x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hle := hN.inner_le_dualInner_of_mem_closedBall v hu
    rw [real_inner_smul_right] at hle; rw [mul_comm]; exact (inv_mul_le_iff₀ hpos).mp hle

/-- Two-sided generalized Cauchy–Schwarz inequality `|⟪v, x⟫_ℝ| ≤ N.dualInner v * N x`. -/
theorem IsNorm.abs_inner_le_dualInner_mul {N : Seminorm ℝ E} (hN : N.IsNorm) (v x : E) :
    |⟪v, x⟫_ℝ| ≤ N.dualInner v * N x := by
  refine abs_le.mpr ⟨?_, hN.inner_le_dualInner_mul v x⟩
  have hneg := hN.inner_le_dualInner_mul v (-x)
  rw [inner_neg_right, map_neg_eq_map] at hneg; linarith

/-- Attainment of `N.dualInner v` on the compact unit ball `{ u | N u ≤ 1 }`. -/
theorem IsNorm.exists_mem_closedBall_inner_eq_dualInner {N : Seminorm ℝ E} (hN : N.IsNorm)
    (v : E) : ∃ u : E, N u ≤ 1 ∧ ⟪v, u⟫_ℝ = N.dualInner v := by
  obtain ⟨u, hu_mem, hu_max⟩ := (hN.isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0, N.mem_closedBall_self zero_le_one⟩
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  have hu_le : N u ≤ 1 := (mem_closedBall_zero N).mp hu_mem
  refine ⟨u, hu_le, le_antisymm (hN.inner_le_dualInner_of_mem_closedBall v hu_le) ?_⟩
  have h0 : 0 ≤ ⟪v, u⟫_ℝ := by
    simpa using isMaxOn_iff.mp hu_max 0 (N.mem_closedBall_self zero_le_one)
  exact (hN.dualInner_le_iff h0).mpr fun x hx ↦
    isMaxOn_iff.mp hu_max x ((mem_closedBall_zero N).mpr hx)

/-- Attainment of `N.dualInner v` on the unit sphere `{ u | N u = 1 }` of a nontrivial space. -/
theorem IsNorm.exists_norm_one_inner_eq_dualInner {N : Seminorm ℝ E} [Nontrivial E]
    (hN : N.IsNorm) (v : E) : ∃ u : E, N u = 1 ∧ ⟪v, u⟫_ℝ = N.dualInner v := by
  obtain ⟨u, hu_le, hu_eq⟩ := hN.exists_mem_closedBall_inner_eq_dualInner v
  by_cases hu0 : u = 0
  · subst hu0
    have hdv0 : N.dualInner v = 0 := by simpa using hu_eq.symm
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hnw : 0 < N w := hN.pos_of_ne_zero hw
    refine ⟨(N w)⁻¹ • w, ?_, ?_⟩
    · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw),
        inv_mul_cancel₀ hnw.ne']
    · have hle := hN.abs_inner_le_dualInner_mul v ((N w)⁻¹ • w)
      rw [hdv0, zero_mul, abs_nonpos_iff] at hle; exact hle.trans hdv0.symm
  · have hnu : 0 < N u := hN.pos_of_ne_zero hu0
    have hunorm : N ((N u)⁻¹ • u) = 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu),
        inv_mul_cancel₀ hnu.ne']
    refine ⟨(N u)⁻¹ • u, hunorm, le_antisymm
      (hN.inner_le_dualInner_of_mem_closedBall v hunorm.le) ?_⟩
    rw [real_inner_smul_right, hu_eq]
    simpa using mul_le_mul_of_nonneg_right (one_le_inv₀ hnu |>.mpr hu_le)
      (apply_nonneg N.dualInner v)

/-- The inner-product dual of a positive-definite seminorm is again positive-definite. -/
theorem IsNorm.dualInner_isNorm {N : Seminorm ℝ E} (hN : N.IsNorm) : N.dualInner.IsNorm := by
  intro v hv
  have h := hN.abs_inner_le_dualInner_mul v v
  rw [hv, zero_mul, abs_nonpos_iff, inner_self_eq_zero] at h; exact h

/-- Order-reversing monotonicity of `dualInner`: if `N₁ ≤ C • N₂` (`0 ≤ C`), then
`N₂.dualInner ≤ C • N₁.dualInner`. -/
theorem IsNorm.dualInner_le_mul_of_le_mul {N₁ N₂ : Seminorm ℝ E}
    (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x : E, N₁ x ≤ C * N₂ x) (v : E) : N₂.dualInner v ≤ C * N₁.dualInner v := by
  refine (hN₂.dualInner_le_iff (mul_nonneg hC (apply_nonneg N₁.dualInner v))).mpr fun x hx ↦ ?_
  have hx₁ : N₁ x ≤ C := (hle x).trans (by simpa using mul_le_mul_of_nonneg_left hx hC)
  calc
    ⟪v, x⟫_ℝ ≤ N₁.dualInner v * N₁ x := hN₁.inner_le_dualInner_mul v x
    _ ≤ N₁.dualInner v * C := mul_le_mul_of_nonneg_left hx₁ (apply_nonneg N₁.dualInner v)
    _ = C * N₁.dualInner v := mul_comm _ _

/-- Support function of the closed ball `N.closedBall 0 ρ` (`0 ≤ ρ`). -/
theorem IsNorm.sSup_inner_closedBall {N : Seminorm ℝ E} (hN : N.IsNorm) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (v : E) :
    sSup ((fun s : E ↦ ⟪v, s⟫_ℝ) '' N.closedBall 0 ρ) = ρ * N.dualInner v := by
  apply le_antisymm
  · refine csSup_le (nonempty_inner_image_closedBall N hρ v) ?_
    rintro _ ⟨s, hs, rfl⟩
    calc
      ⟪v, s⟫_ℝ ≤ N.dualInner v * N s := hN.inner_le_dualInner_mul v s
      _ ≤ N.dualInner v * ρ :=
        mul_le_mul_of_nonneg_left ((mem_closedBall_zero N).mp hs) (apply_nonneg N.dualInner v)
      _ = ρ * N.dualInner v := mul_comm _ _
  · obtain ⟨u, hu_le, hu_eq⟩ := hN.exists_mem_closedBall_inner_eq_dualInner v
    have hρu : ρ • u ∈ N.closedBall 0 ρ := by
      rw [mem_closedBall_zero, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hρ]
      exact mul_le_of_le_one_right hρ hu_le
    calc
      ρ * N.dualInner v = ⟪v, ρ • u⟫_ℝ := by rw [real_inner_smul_right, hu_eq]
      _ ≤ sSup ((fun s : E ↦ ⟪v, s⟫_ℝ) '' N.closedBall 0 ρ) :=
        le_csSup (bddAbove_inner_image_closedBall hN ρ v) ⟨ρ • u, hρu, rfl⟩

/-- Robust linear-inequality reformulation over `N.closedBall 0 ρ` (`0 ≤ ρ`). -/
theorem IsNorm.forall_mem_closedBall_inner_le_iff {N : Seminorm ℝ E} (hN : N.IsNorm)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : E) (c : ℝ) :
    (∀ s : E, N s ≤ ρ → ⟪a, s⟫_ℝ ≤ c) ↔ ρ * N.dualInner a ≤ c := by
  constructor
  · intro h
    obtain ⟨u, hu_le, hu_eq⟩ := hN.exists_mem_closedBall_inner_eq_dualInner a
    have hρu : N (ρ • u) ≤ ρ := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hρ]
      exact mul_le_of_le_one_right hρ hu_le
    simpa [real_inner_smul_right, hu_eq] using h (ρ • u) hρu
  · intro hc s hs
    calc
      ⟪a, s⟫_ℝ ≤ N.dualInner a * N s := hN.inner_le_dualInner_mul a s
      _ ≤ N.dualInner a * ρ := mul_le_mul_of_nonneg_left hs (apply_nonneg N.dualInner a)
      _ = ρ * N.dualInner a := mul_comm _ _
      _ ≤ c := hc

/-- Self-duality of the Euclidean Hilbert norm seminorm `normSeminorm ℝ E`. -/
theorem dualInner_normSeminorm : (normSeminorm ℝ E).dualInner = normSeminorm ℝ E := by
  ext v
  have hN : (normSeminorm ℝ E).IsNorm := isNorm_normSeminorm
  simp only [coe_normSeminorm]
  apply le_antisymm
  · refine (hN.dualInner_le_iff (norm_nonneg v)).mpr fun x hx ↦ ?_
    exact (real_inner_le_norm v x).trans
      (mul_le_of_le_one_right (norm_nonneg v) (by simpa using hx))
  · by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : normSeminorm ℝ E (‖v‖⁻¹ • v) ≤ 1 := by simp [norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle := hN.inner_le_dualInner_of_mem_closedBall v hu
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hvn.ne', one_mul] at hle
      exact hle

/-! ### 3. Rockafellar's Norm Subdifferential Characterization -/

/-- Characterization of the convex subdifferential of a positive-definite seminorm `N` at `x₀`
with respect to the inner-product pairing `innerₗ E`. -/
theorem IsNorm.mem_subdifferential_innerₗ_iff {N : Seminorm ℝ E} (hN : N.IsNorm) (x₀ v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun x : E ↦ (N x : EReal)) x₀ ↔
      ⟪v, x₀⟫_ℝ = N x₀ ∧ N.dualInner v ≤ 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp_rw [innerₗ_apply_apply, real_inner_comm v]
  constructor
  · intro h
    have h0 := h 0; simp only [zero_sub, inner_neg_right, map_zero] at h0
    have h2 := h ((2 : ℝ) • x₀)
    have h2sub : (2 : ℝ) • x₀ - x₀ = x₀ := by rw [two_smul, add_sub_cancel_right]
    rw [h2sub, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have heq : ⟪v, x₀⟫_ℝ = N x₀ := by linarith
    refine ⟨heq, (hN.dualInner_le_iff zero_le_one).mpr fun y hy ↦ ?_⟩
    have hy' := h y; rw [inner_sub_right, heq] at hy'; linarith
  · rintro ⟨heq, hdual⟩ y
    rw [inner_sub_right, heq]
    have hy : ⟪v, y⟫_ℝ ≤ N y :=
      (hN.inner_le_dualInner_mul v y).trans
        (by simpa using mul_le_mul_of_nonneg_right hdual (apply_nonneg N y))
    linarith

end DualInner
end Seminorm

namespace EuclideanSpace

/-! ### 4. Finite-Dimensional `ℓ_q` Seminorms and Hölder Duality -/

section LpSeminorm

/-- The `ℓ_q` norm (`1 ≤ q ≤ ∞`) transported as a real `Seminorm` onto `EuclideanSpace ℝ ι`. -/
noncomputable def lpSeminorm (ι : Type*) [Fintype ι] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Seminorm ℝ (EuclideanSpace ℝ ι) :=
  (normSeminorm ℝ (PiLp q (fun _ : ι ↦ ℝ))).comp
    ((WithLp.linearEquiv q ℝ (ι → ℝ)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)

/-- Definitional expansion of `EuclideanSpace.lpSeminorm`. -/
theorem lpSeminorm_def (ι : Type*) [Fintype ι] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpSeminorm ι q =
      (normSeminorm ℝ (PiLp q (fun _ : ι ↦ ℝ))).comp
        ((WithLp.linearEquiv q ℝ (ι → ℝ)).symm.toLinearMap.comp
          (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap) := by rfl

variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem lpSeminorm_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι q x = ‖WithLp.toLp q x.ofLp‖ := by rfl

/-- Evaluation of `lpSeminorm ι 1` as the sum of absolute coordinate values. -/
theorem lpSeminorm_one_apply (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι 1 x = ∑ i : ι, |x.ofLp i| := by
  rw [lpSeminorm_apply, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- For `q = 2`, `lpSeminorm ι 2` coincides with `normSeminorm ℝ (EuclideanSpace ℝ ι)`. -/
theorem lpSeminorm_two_eq_normSeminorm :
    lpSeminorm ι 2 = normSeminorm ℝ (EuclideanSpace ℝ ι) := by ext x; simp

/-- Evaluation of `lpSeminorm ι ∞` as the indexed supremum of absolute coordinate values. -/
theorem lpSeminorm_top_apply (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι ∞ x = ⨆ i : ι, |x.ofLp i| := by
  rw [lpSeminorm_apply, PiLp.norm_eq_ciSup]; simp [Real.norm_eq_abs]

/-- Evaluation of `lpSeminorm ι ∞` on a nonempty index type via `Finset.sup'`. -/
theorem lpSeminorm_top_eq_sup' [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι ∞ x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x.ofLp i|) := by
  rw [lpSeminorm_top_apply, ← Finset.sup'_univ_eq_ciSup]

/-- Every `lpSeminorm ι q` (`1 ≤ q`) is positive-definite. -/
theorem isNorm_lpSeminorm (q : ℝ≥0∞) [Fact (1 ≤ q)] : (lpSeminorm ι q).IsNorm := by
  intro x hx; rw [lpSeminorm_apply, norm_eq_zero] at hx
  exact WithLp.ofLp_injective 2 (WithLp.toLp_injective q hx)

private lemma dualInner_lpSeminorm_one_aux : (lpSeminorm ι 1).dualInner = lpSeminorm ι ∞ := by
  classical
  ext v
  have h1 : (lpSeminorm ι 1).IsNorm := isNorm_lpSeminorm 1
  apply le_antisymm
  · refine (h1.dualInner_le_iff (apply_nonneg (lpSeminorm ι ∞) v)).mpr fun x hx ↦ ?_
    rw [lpSeminorm_one_apply] at hx; rw [PiLp.inner_apply]
    calc
      ∑ i : ι, ⟪v i, x i⟫_ℝ = ∑ i : ι, x.ofLp i * v.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      _ ≤ ∑ i : ι, |v.ofLp i| * |x.ofLp i| := Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm, ← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i : ι, lpSeminorm ι ∞ v * |x.ofLp i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by simpa [lpSeminorm_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp ∞ v.ofLp) i) (abs_nonneg _)
      _ = lpSeminorm ι ∞ v * ∑ i : ι, |x.ofLp i| := (Finset.mul_sum _ _ _).symm
      _ ≤ lpSeminorm ι ∞ v := mul_le_of_le_one_right (apply_nonneg (lpSeminorm ι ∞) v) hx
  · cases isEmpty_or_nonempty ι
    · rw [Subsingleton.elim v 0, map_zero, map_zero]
    · rw [lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_
      let s : ℝ := if 0 ≤ v.ofLp i then 1 else -1
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hs_mul : s * v.ofLp i = |v.ofLp i| := by
        dsimp only [s]; split_ifs with hv
        · simp [abs_of_nonneg hv]
        · push Not at hv; rw [abs_of_neg hv]; ring
      let u : EuclideanSpace ℝ ι := EuclideanSpace.single i s
      have hu_norm : lpSeminorm ι 1 u ≤ 1 := by
        rw [lpSeminorm_apply]
        change ‖WithLp.toLp 1 (Pi.single (M := fun _ : ι ↦ ℝ) i s)‖ ≤ 1
        rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, hs_abs]
      have hinner : ⟪v, u⟫_ℝ = |v.ofLp i| := by
        rw [PiLp.inner_apply, Fintype.sum_eq_single i]
        · simp [u, hs_mul]
        · intro j hj; simp [u, hj]
      exact hinner ▸ h1.inner_le_dualInner_of_mem_closedBall v hu_norm

private lemma dualInner_lpSeminorm_top_aux : (lpSeminorm ι ∞).dualInner = lpSeminorm ι 1 := by
  ext v
  have htop : (lpSeminorm ι ∞).IsNorm := isNorm_lpSeminorm ∞
  apply le_antisymm
  · refine (htop.dualInner_le_iff (apply_nonneg (lpSeminorm ι 1) v)).mpr fun x hx ↦ ?_
    rw [lpSeminorm_one_apply, PiLp.inner_apply]
    calc
      ∑ i : ι, ⟪v i, x i⟫_ℝ = ∑ i : ι, x.ofLp i * v.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      _ ≤ ∑ i : ι, |x.ofLp i| * |v.ofLp i| := Finset.sum_le_sum fun i _ ↦ by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i : ι, 1 * |v.ofLp i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          ((by simpa [lpSeminorm_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp ∞ x.ofLp) i : |x.ofLp i| ≤ _).trans hx) (abs_nonneg _)
      _ = ∑ i : ι, |v.ofLp i| := by simp
  · let u : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun i : ι ↦ if 0 ≤ v.ofLp i then (1 : ℝ) else -1)
    have hu_norm : lpSeminorm ι ∞ u ≤ 1 := by
      cases isEmpty_or_nonempty ι
      · rw [Subsingleton.elim u 0, map_zero]; exact zero_le_one
      · rw [lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_
        change |if 0 ≤ v.ofLp i then (1 : ℝ) else -1| ≤ 1; split_ifs <;> norm_num
    have hinner : ⟪v, u⟫_ℝ = lpSeminorm ι 1 v := by
      rw [lpSeminorm_one_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.inner_apply]
      change v.ofLp i * (if 0 ≤ v.ofLp i then (1 : ℝ) else -1) = |v.ofLp i|
      split_ifs with hv
      · simp [abs_of_nonneg hv]
      · push Not at hv; rw [abs_of_neg hv]; ring
    exact hinner ▸ htop.inner_le_dualInner_of_mem_closedBall v hu_norm

/-- **Hölder duality** on `EuclideanSpace ℝ ι`: for conjugate exponents `p, q : ℝ≥0∞` satisfying
`p⁻¹ + q⁻¹ = 1`, the inner-product dual of `lpSeminorm ι p` is `lpSeminorm ι q`. -/
theorem dualInner_lpSeminorm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) : (lpSeminorm ι p).dualInner = lpSeminorm ι q := by
  have : p.HolderConjugate q := hpq
  by_cases hp1 : p = 1
  · subst hp1
    have hq_top : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    subst hq_top; exact dualInner_lpSeminorm_one_aux
  by_cases hp_top : p = ∞
  · subst hp_top
    have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    subst hq1; exact dualInner_lpSeminorm_top_aux
  have hp_gt1 : 1 < p := lt_of_le_of_ne (Fact.out : 1 ≤ p) (Ne.symm hp1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hp_real_gt1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp_gt1
  have hinv_sum : (p.toReal)⁻¹ + (q.toReal)⁻¹ = 1 := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.HolderConjugate.inv_add_inv_eq_one p q, ENNReal.toReal_one]
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    Real.holderConjugate_iff.mpr ⟨hp_real_gt1, hinv_sum⟩
  have hP_pos : 0 < p.toReal := hpq_real.pos
  have hQ_pos : 0 < q.toReal := hpq_real.symm.pos
  ext v
  have hp_norm : (lpSeminorm ι p).IsNorm := isNorm_lpSeminorm p
  have hq_norm : (lpSeminorm ι q).IsNorm := isNorm_lpSeminorm q
  apply le_antisymm
  · refine (hp_norm.dualInner_le_iff (apply_nonneg (lpSeminorm ι q) v)).mpr fun x hx ↦ ?_
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ x.ofLp v.ofLp hpq_real
    have hinner : ⟪v, x⟫_ℝ = ∑ i : ι, x.ofLp i * v.ofLp i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hxp : (∑ i : ι, |x.ofLp i| ^ p.toReal) ^ (1 / p.toReal) = lpSeminorm ι p x := by
      rw [lpSeminorm_apply, PiLp.norm_eq_sum hP_pos]; simp only [Real.norm_eq_abs]
    have hvq : (∑ i : ι, |v.ofLp i| ^ q.toReal) ^ (1 / q.toReal) = lpSeminorm ι q v := by
      rw [lpSeminorm_apply, PiLp.norm_eq_sum hQ_pos]; simp only [Real.norm_eq_abs]
    rw [hinner]
    calc
      ∑ i : ι, x.ofLp i * v.ofLp i ≤ lpSeminorm ι p x * lpSeminorm ι q v := by
        rw [← hxp, ← hvq]; exact hholder
      _ ≤ 1 * lpSeminorm ι q v :=
        mul_le_mul_of_nonneg_right hx (apply_nonneg (lpSeminorm ι q) v)
      _ = lpSeminorm ι q v := one_mul _
  · by_cases hv0 : v = 0
    · simp [hv0]
    · set S : ℝ := ∑ i : ι, |v.ofLp i| ^ q.toReal
      have hvq_eq : lpSeminorm ι q v = S ^ (1 / q.toReal) := by
        rw [lpSeminorm_apply, PiLp.norm_eq_sum hQ_pos]; simp only [S, Real.norm_eq_abs]
      have hvq_pos : 0 < lpSeminorm ι q v := hq_norm.pos_of_ne_zero hv0
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hS_pos : 0 < S := hS_nonneg.lt_of_ne' fun h0 ↦ by
        rw [h0, Real.zero_rpow (one_div_ne_zero hQ_pos.ne')] at hvq_eq; exact hvq_pos.ne' hvq_eq
      have hSP_pos : 0 < S ^ (1 / p.toReal) := Real.rpow_pos_of_pos hS_pos _
      have hQP : (q.toReal - 1) * p.toReal = q.toReal := by
        have hP_ne : p.toReal ≠ 0 := hP_pos.ne'
        have hQ_ne : q.toReal ≠ 0 := hQ_pos.ne'
        have hsum := hinv_sum; field_simp at hsum; linarith
      let u : EuclideanSpace ℝ ι :=
        WithLp.toLp 2 fun i : ι ↦
          (if 0 ≤ v.ofLp i then (1 : ℝ) else -1) *
            |v.ofLp i| ^ (q.toReal - 1) / S ^ (1 / p.toReal)
      have hu_norm : lpSeminorm ι p u ≤ 1 := by
        rw [lpSeminorm_apply, PiLp.norm_eq_sum hP_pos]
        have hterm : ∀ i : ι, ‖(WithLp.toLp p u.ofLp) i‖ ^ p.toReal =
            |v.ofLp i| ^ q.toReal / S := fun i ↦ by
          have habs : ‖(WithLp.toLp p u.ofLp) i‖ =
              |v.ofLp i| ^ (q.toReal - 1) / S ^ (1 / p.toReal) := by
            change |(if 0 ≤ v.ofLp i then (1 : ℝ) else -1) *
              |v.ofLp i| ^ (q.toReal - 1) / S ^ (1 / p.toReal)| = _
            rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_pos hSP_pos]
            have hsign : |if 0 ≤ v.ofLp i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
            rw [hsign, one_mul]
          rw [habs, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hSP_pos.le,
            ← Real.rpow_mul (abs_nonneg _), hQP, ← Real.rpow_mul hS_pos.le,
            one_div_mul_cancel hP_pos.ne', Real.rpow_one]
        simp_rw [hterm, ← Finset.sum_div, show (∑ i : ι, |v.ofLp i| ^ q.toReal) = S from rfl,
          div_self hS_pos.ne', Real.one_rpow]
        exact le_rfl
      have hinner : ⟪v, u⟫_ℝ = lpSeminorm ι q v := by
        rw [PiLp.inner_apply, hvq_eq]
        have hterm : ∀ i : ι, ⟪v i, u i⟫_ℝ = |v.ofLp i| ^ q.toReal / S ^ (1 / p.toReal) := by
          intro i; rw [Real.inner_apply]
          change v.ofLp i * ((if 0 ≤ v.ofLp i then (1 : ℝ) else -1) *
            |v.ofLp i| ^ (q.toReal - 1) / S ^ (1 / p.toReal)) = _
          rw [← mul_div_assoc]; congr 1
          have hsign_v : v.ofLp i * (if 0 ≤ v.ofLp i then (1 : ℝ) else -1) = |v.ofLp i| := by
            split_ifs with hv
            · simp [abs_of_nonneg hv]
            · push Not at hv; rw [abs_of_neg hv]; ring
          rw [← mul_assoc, hsign_v]
          by_cases hvi : |v.ofLp i| = 0
          · rw [hvi, zero_mul, Real.zero_rpow hQ_pos.ne']
          · have hv_pos : 0 < |v.ofLp i| := (abs_nonneg _).lt_of_ne' hvi
            nth_rw 1 [← Real.rpow_one |v.ofLp i|]
            rw [← Real.rpow_add hv_pos]; congr 1; ring
        simp_rw [hterm, ← Finset.sum_div, show (∑ i : ι, |v.ofLp i| ^ q.toReal) = S from rfl]
        nth_rw 1 [← Real.rpow_one S]
        rw [← Real.rpow_sub hS_pos]; congr 1; simp only [one_div]; linarith [hinv_sum]
      exact hinner ▸ hp_norm.inner_le_dualInner_of_mem_closedBall v hu_norm

/-- The inner-product dual of the `ℓ₁` seminorm on `EuclideanSpace ℝ ι` is the `ℓ_∞` seminorm. -/
theorem dualInner_lpSeminorm_one : (lpSeminorm ι 1).dualInner = lpSeminorm ι ∞ :=
  dualInner_lpSeminorm inferInstance

/-- The inner-product dual of the `ℓ_∞` seminorm on `EuclideanSpace ℝ ι` is the `ℓ₁` seminorm. -/
theorem dualInner_lpSeminorm_top : (lpSeminorm ι ∞).dualInner = lpSeminorm ι 1 :=
  dualInner_lpSeminorm inferInstance

/-- Every `ℓ_q` seminorm (`1 ≤ q`) dominates the `ℓ_∞` seminorm on `EuclideanSpace ℝ ι`. -/
theorem lpSeminorm_top_le_lpSeminorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι ∞ x ≤ lpSeminorm ι q x := by
  rw [lpSeminorm_apply, PiLp.norm_toLp]
  refine (pi_norm_le_iff_of_nonneg (apply_nonneg (lpSeminorm ι q) x)).mpr fun i ↦ ?_
  simpa [lpSeminorm_apply, PiLp.toLp_apply] using PiLp.norm_apply_le (WithLp.toLp q x.ofLp) i

/-- Every `ℓ_q` seminorm (`1 ≤ q`) is bounded above by the `ℓ₁` seminorm on
`EuclideanSpace ℝ ι`. -/
theorem lpSeminorm_le_lpSeminorm_one (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι q x ≤ lpSeminorm ι 1 x := by
  classical
  have hx : x = ∑ i : ι, x.ofLp i • EuclideanSpace.single i 1 := by ext j; simp [Pi.single_apply]
  calc
    lpSeminorm ι q x = lpSeminorm ι q (∑ i : ι, x.ofLp i • EuclideanSpace.single i 1) := by
      rw [← hx]
    _ ≤ ∑ i : ι, lpSeminorm ι q (x.ofLp i • EuclideanSpace.single i 1) :=
      Finset.le_sum_of_subadditive (lpSeminorm ι q) (map_zero _).le (map_add_le_add _) _ _
    _ = ∑ i : ι, |x.ofLp i| * lpSeminorm ι q (EuclideanSpace.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ = ∑ i : ι, |x.ofLp i| := Finset.sum_congr rfl fun i _ ↦ by
      have hsingle : lpSeminorm ι q (EuclideanSpace.single i 1) = 1 := by
        rw [lpSeminorm_apply]
        change ‖WithLp.toLp q (Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ))‖ = 1
        rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
      rw [hsingle, mul_one]
    _ = lpSeminorm ι 1 x := (lpSeminorm_one_apply x).symm

/-- Upper bound comparing `lpSeminorm ι r` against `(Fintype.card ι) ^ (1 / r.toReal)` times
`lpSeminorm ι ∞`. -/
theorem lpSeminorm_le_card_rpow_mul_lpSeminorm_top (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι r x ≤ (Fintype.card ι : ℝ) ^ (1 / r.toReal) * lpSeminorm ι ∞ x := by
  have hlip := (PiLp.lipschitzWith_toLp r (fun _ : ι ↦ ℝ)).dist_le_mul x.ofLp 0
  simp only [WithLp.toLp_zero, dist_zero_right] at hlip
  rw [ENNReal.toReal_div, ENNReal.toReal_one] at hlip
  simpa [lpSeminorm_apply, PiLp.norm_toLp] using hlip

private lemma lpSeminorm_one_le_card_rpow_mul_lpSeminorm {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι 1 x ≤
      (Fintype.card ι : ℝ) ^ (1 - 1 / q) * lpSeminorm ι (ENNReal.ofReal q) x := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hrpow := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ x.ofLp hq
  rw [Finset.card_univ] at hrpow
  have hsum_nonneg : 0 ≤ ∑ i : ι, |x.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpow_nonneg : 0 ≤ ∑ i : ι, |x.ofLp i| ^ q :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hcard_nonneg : 0 ≤ (Fintype.card ι : ℝ) ^ (q - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle :=
    Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg q) hrpow (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.mul_rpow hcard_nonneg hpow_nonneg, ← Real.rpow_mul (Nat.cast_nonneg _)] at hle
  have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by field_simp
  have hnorm : (∑ i : ι, |x.ofLp i| ^ q) ^ (1 / q) = lpSeminorm ι (ENNReal.ofReal q) x := by
    rw [lpSeminorm_apply, PiLp.norm_eq_sum (by simpa [htoReal] using hq_pos)]
    simp [htoReal, Real.norm_eq_abs]
  rw [hexp, hnorm, ← lpSeminorm_one_apply] at hle; exact hle

/-- Dual comparison bound: `(lpSeminorm ι (ENNReal.ofReal q)).dualInner a ≤
(Fintype.card ι) ^ (1 - 1 / q) * (lpSeminorm ι 1).dualInner a` for `1 ≤ q < ∞`. -/
theorem dualInner_lpSeminorm_le_card_rpow_mul_dualInner_one {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] (a : EuclideanSpace ℝ ι) :
    (lpSeminorm ι (ENNReal.ofReal q)).dualInner a ≤
      (Fintype.card ι : ℝ) ^ (1 - 1 / q) * (lpSeminorm ι 1).dualInner a :=
  (isNorm_lpSeminorm 1).dualInner_le_mul_of_le_mul (isNorm_lpSeminorm (ENNReal.ofReal q))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (lpSeminorm_one_le_card_rpow_mul_lpSeminorm hq) a

/-- Endpoint `q = ∞` dual comparison bound:
`(lpSeminorm ι ∞).dualInner a ≤ Fintype.card ι * (lpSeminorm ι 1).dualInner a`. -/
theorem dualInner_lpSeminorm_top_le_card_mul_dualInner_one (a : EuclideanSpace ℝ ι) :
    (lpSeminorm ι ∞).dualInner a ≤ (Fintype.card ι : ℝ) * (lpSeminorm ι 1).dualInner a :=
  (isNorm_lpSeminorm 1).dualInner_le_mul_of_le_mul (isNorm_lpSeminorm ∞) (Nat.cast_nonneg _)
    (fun x ↦ by simpa using lpSeminorm_le_card_rpow_mul_lpSeminorm_top 1 x) a

/-- Dual monotonicity bound: `(lpSeminorm ι q).dualInner a ≤ (lpSeminorm ι ∞).dualInner a` for all
`1 ≤ q ≤ ∞`. -/
theorem dualInner_lpSeminorm_le_dualInner_top (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (a : EuclideanSpace ℝ ι) :
    (lpSeminorm ι q).dualInner a ≤ (lpSeminorm ι ∞).dualInner a := by
  simpa using (isNorm_lpSeminorm ∞).dualInner_le_mul_of_le_mul (isNorm_lpSeminorm q)
    zero_le_one (fun x ↦ by simpa using lpSeminorm_top_le_lpSeminorm q x) a

end LpSeminorm

/-! ### 5. Planar Benchmark Witnesses (`Fin 2`) -/

section Fin2Witnesses

private lemma lpSeminorm_top_fin2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    lpSeminorm (Fin 2) ∞ v = max |v.ofLp 0| |v.ofLp 1| := by
  apply le_antisymm
  · rw [lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_ <;>
      simpa [lpSeminorm_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ v.ofLp) _

/-- Exact evaluation of `lpSeminorm (Fin 2) 1`, `(lpSeminorm (Fin 2) 1).dualInner`, and
`(lpSeminorm (Fin 2) ∞).dualInner` on `!₂[2, -3] : EuclideanSpace ℝ (Fin 2)`. -/
theorem dualInner_lpSeminorm_one_fin2_witness :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), -3]
    lpSeminorm (Fin 2) 1 v = 5 ∧
      (lpSeminorm (Fin 2) 1).dualInner v = 3 ∧
      (lpSeminorm (Fin 2) ∞).dualInner v = 5 := by
  have hl1 : lpSeminorm (Fin 2) 1 !₂[(2 : ℝ), -3] = 5 := by
    rw [lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hl1, ?_, ?_⟩
  · rw [dualInner_lpSeminorm_one, lpSeminorm_top_fin2_apply]; norm_num
  · rw [dualInner_lpSeminorm_top]; exact hl1

/-- At the non-differentiable corner `!₂[1, 0]` of the planar `ℓ₁` norm, the subdifferential is
the non-singleton vertical segment `{ v | v 0 = 1 ∧ |v 1| ≤ 1 }`. -/
theorem mem_subdifferential_lpSeminorm_one_corner_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (lpSeminorm (Fin 2) 1 x : EReal)) !₂[(1 : ℝ), 0] ↔
      v 0 = 1 ∧ |v 1| ≤ 1 := by
  rw [(isNorm_lpSeminorm (ι := Fin 2) 1).mem_subdifferential_innerₗ_iff, dualInner_lpSeminorm_one]
  have hx0 : lpSeminorm (Fin 2) 1 !₂[(1 : ℝ), 0] = 1 := by
    rw [lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
  have hinner : ⟪v, !₂[(1 : ℝ), 0]⟫_ℝ = v 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hsup : lpSeminorm (Fin 2) ∞ v ≤ 1 ↔ |v 0| ≤ 1 ∧ |v 1| ≤ 1 := by
    rw [lpSeminorm_top_fin2_apply]; exact max_le_iff
  rw [hx0, hinner, hsup]
  exact ⟨fun ⟨hv0, _, hv1⟩ ↦ ⟨hv0, hv1⟩, fun ⟨hv0, hv1⟩ ↦ ⟨hv0, by simp [hv0], hv1⟩⟩

/-- At the smooth point `!₂[1, -1]` of the planar `ℓ₁` norm, the subdifferential collapses to the
singleton `{!₂[1, -1]}`. -/
theorem mem_subdifferential_lpSeminorm_one_smooth_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (lpSeminorm (Fin 2) 1 x : EReal)) !₂[(1 : ℝ), -1] ↔
      v = !₂[(1 : ℝ), -1] := by
  rw [(isNorm_lpSeminorm (ι := Fin 2) 1).mem_subdifferential_innerₗ_iff, dualInner_lpSeminorm_one]
  have hx1 : lpSeminorm (Fin 2) 1 !₂[(1 : ℝ), -1] = 2 := by
    rw [lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
  have hinner : ⟪v, !₂[(1 : ℝ), -1]⟫_ℝ = v 0 - v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hsup : lpSeminorm (Fin 2) ∞ v ≤ 1 ↔ |v 0| ≤ 1 ∧ |v 1| ≤ 1 := by
    rw [lpSeminorm_top_fin2_apply]; exact max_le_iff
  rw [hx1, hinner, hsup]
  constructor
  · rintro ⟨hdiff, hv0, hv1⟩
    have hv0' := abs_le.mp hv0; have hv1' := abs_le.mp hv1
    ext i; fin_cases i
    · change v 0 = 1; linarith
    · change v 1 = -1; linarith
  · rintro rfl; norm_num

end Fin2Witnesses
end EuclideanSpace
