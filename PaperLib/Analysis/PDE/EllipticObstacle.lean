/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import PaperLib.Analysis.PDE.BoundedSobolev
public import PaperLib.Analysis.PDE.HolderDomains
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Topology.Semicontinuity.Sequences

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Symmetric Elliptic Forms, Smooth Mixed-Trace Approximation, and Surface Positivity

Reusable elliptic energy, mixed-boundary smooth clamping approximation, and surface measure
positivity infrastructure on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$):

1. **Symmetric uniformly positive matrix fields & energy forms**:
   `EllipticPDE.IsUniformlyPositiveSymmetricOn`, polarization bilinear upper bounds, norm bounds
   on `toEuclideanCLM`, ellipticity of $\gamma^T \gamma$, inversion $(b^{-1}, a^{-1})$ on
   $\gamma(x)^{-1}$ (`EllipticPDE.IsUniformlyPositiveSymmetricOn.inv`), and
   `EllipticPDE.symMatrixEnergy` with continuity, convexity, midpoint identity, coercivity, and
   weak sequential lower semicontinuity.
2. **Smooth clamped approximation vanishing on the Dirichlet part $\Gamma$**:
   `EllipticPDE.exists_seq_testFunction_clamped_vanishing_tendsto_W1p`.
3. **Surface positivity on the Neumann/perforated part $\Sigma$**:
   `EllipticPDE.ae_nonneg_of_setIntegral_nonneg_cutoff`.

## Main declarations

* `EllipticPDE.IsUniformlyPositiveSymmetricOn`, `EllipticPDE.IsUniformlyPositiveSymmetricOn.sq`,
  `EllipticPDE.IsUniformlyPositiveSymmetricOn.inv`,
  `EllipticPDE.IsUniformlyPositiveSymmetricOn.uniformlyEllipticOn_sq`
* `EllipticPDE.symMatrixEnergy`, `EllipticPDE.symMatrixEnergy_eq_integral`,
  `EllipticPDE.convexOn_symMatrixEnergy`, `EllipticPDE.continuous_symMatrixEnergy`,
  `EllipticPDE.symMatrixEnergy_midpoint_identity`,
  `EllipticPDE.isWeakSeqLowerSemicontinuous_symMatrixEnergy`
* `EllipticPDE.exists_seq_testFunction_clamped_vanishing_tendsto_W1p`
* `EllipticPDE.ae_nonneg_of_setIntegral_nonneg_cutoff`

## References

* Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen Wang, *Boundary homogenization of a class of
  obstacle problems*, arXiv:2104.06877 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace EllipticPDE

open TauCeti TauCeti.PDE

/-! ### 1. Symmetric Uniformly Positive Matrix Fields and Energy Forms -/

section MatrixEllipticity

variable {X : Type*} {d : ℕ}

/-- A matrix-valued field `γ : X → Matrix (Fin d) (Fin d) ℝ` is uniformly positive symmetric on
`s` with constants `0 < a ≤ b` if `γ x` is symmetric and `a ‖ξ‖² ≤ ⟪ξ, (γ x) ξ⟫ ≤ b ‖ξ‖²` for
all `x ∈ s` and `ξ ∈ ℝ^d`. -/
@[expose] def IsUniformlyPositiveSymmetricOn (s : Set X) (γ : X → Matrix (Fin d) (Fin d) ℝ)
    (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ ⦃x⦄, x ∈ s →
    (γ x).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      a * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ∧
        ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b * ‖ξ‖ ^ 2

/-- Definitional unfolding of `IsUniformlyPositiveSymmetricOn`. -/
theorem isUniformlyPositiveSymmetricOn_def (s : Set X) (γ : X → Matrix (Fin d) (Fin d) ℝ)
    (a b : ℝ) :
    IsUniformlyPositiveSymmetricOn s γ a b =
      (0 < a ∧ a ≤ b ∧ ∀ ⦃x⦄, x ∈ s →
        (γ x).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
          a * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ∧
            ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b * ‖ξ‖ ^ 2) := rfl

/-- Equivalence characterization of `IsUniformlyPositiveSymmetricOn`. -/
@[simp, grind =]
theorem isUniformlyPositiveSymmetricOn_iff {s : Set X}
    {γ : X → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} :
    IsUniformlyPositiveSymmetricOn s γ a b ↔
      0 < a ∧ a ≤ b ∧ ∀ ⦃x⦄, x ∈ s →
        (γ x).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
          a * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ∧
            ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b * ‖ξ‖ ^ 2 := Iff.rfl

namespace IsUniformlyPositiveSymmetricOn

variable {s s' : Set X} {γ : X → Matrix (Fin d) (Fin d) ℝ} {a b a' b' : ℝ}

/-- The lower ellipticity constant is strictly positive. -/
theorem pos (h : IsUniformlyPositiveSymmetricOn s γ a b) : 0 < a := h.1

/-- The lower constant is at most the upper constant. -/
theorem le (h : IsUniformlyPositiveSymmetricOn s γ a b) : a ≤ b := h.2.1

/-- The upper constant is strictly positive. -/
theorem upper_pos (h : IsUniformlyPositiveSymmetricOn s γ a b) : 0 < b := h.pos.trans_le h.le

/-- Symmetry of `γ x` at any point `x ∈ s`. -/
theorem isSymm (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s) :
    (γ x).IsSymm := (h.2.2 hx).1

/-- Quadratic lower bound `a * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ` on `s`. -/
theorem lower_bound (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    a * ‖ξ‖ ^ 2 ≤ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ := ((h.2.2 hx).2 ξ).1

/-- Quadratic upper bound `⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b * ‖ξ‖ ^ 2` on `s`. -/
theorem upper_bound (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b * ‖ξ‖ ^ 2 := ((h.2.2 hx).2 ξ).2

/-- Restriction to a subset preserves `IsUniformlyPositiveSymmetricOn`. -/
theorem mono_set (h : IsUniformlyPositiveSymmetricOn s γ a b) (hs : s' ⊆ s) :
    IsUniformlyPositiveSymmetricOn s' γ a b :=
  ⟨h.pos, h.le, fun _ hx ↦ h.2.2 (hs hx)⟩

/-- Weakening constants preserves `IsUniformlyPositiveSymmetricOn`. -/
theorem mono_constants (h : IsUniformlyPositiveSymmetricOn s γ a b) (ha' : 0 < a')
    (ha : a' ≤ a) (hb : b ≤ b') :
    IsUniformlyPositiveSymmetricOn s γ a' b' :=
  ⟨ha', ha.trans (h.le.trans hb), fun _ hx ↦
    ⟨h.isSymm hx, fun ξ ↦
      ⟨(mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (h.lower_bound hx ξ),
       (h.upper_bound hx ξ).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩⟩⟩

private lemma symm_clm_selfAdjoint {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A η, ξ⟫_ℝ = ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma bilinear_le_of_unit (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X}
    (hx : x ∈ s) {η ξ : EuclideanSpace ℝ (Fin d)} (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ ≤ b := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)
  have hself : ⟪T η, ξ⟫_ℝ = ⟪η, T ξ⟫_ℝ := symm_clm_selfAdjoint (h.isSymm hx) η ξ
  have hsym : ⟪ξ, T η⟫_ℝ = ⟪η, T ξ⟫_ℝ := by
    rw [real_inner_comm]
    exact hself
  have hpol : 4 * ⟪η, T ξ⟫_ℝ = ⟪η + ξ, T (η + ξ)⟫_ℝ - ⟪η - ξ, T (η - ξ)⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hsym]
    ring
  have hpos_sub : 0 ≤ ⟪η - ξ, T (η - ξ)⟫_ℝ :=
    (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower_bound hx (η - ξ))
  have hpar := parallelogram_law_with_norm ℝ η ξ
  have hnorm_sum : ‖η + ξ‖ ^ 2 ≤ 4 := by
    have hsq := sq_nonneg ‖η - ξ‖
    rw [hη, hξ] at hpar
    linarith [pow_two ‖η + ξ‖, pow_two ‖η - ξ‖]
  have hupp : ⟪η + ξ, T (η + ξ)⟫_ℝ ≤ 4 * b :=
    (h.upper_bound hx (η + ξ)).trans (by nlinarith [h.upper_pos])
  linarith

/-- Polarization bilinear upper bound
`|⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ| ≤ b * ‖η‖ * ‖ξ‖`. -/
theorem abs_inner_le (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    |⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ| ≤ b * ‖η‖ * ‖ξ‖ := by
  by_cases hη : η = 0
  · simp [hη]
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hnη : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u := ‖η‖⁻¹ • η
  let v := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnη.ne']
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnξ.ne']
  have hpos_u : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) v⟫_ℝ ≤ b :=
    h.bilinear_le_of_unit hx hu hv
  have hneg_u : ⟪-u, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) v⟫_ℝ ≤ b :=
    h.bilinear_le_of_unit hx (by simpa [norm_neg] using hu) hv
  have habs_uv : |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) v⟫_ℝ| ≤ b := by
    rw [inner_neg_left] at hneg_u
    exact abs_le.mpr ⟨by linarith, hpos_u⟩
  have hscale : ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ⟫_ℝ =
      (‖η‖ * ‖ξ‖) * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) v⟫_ℝ := by
    simp only [u, v, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hnη.le hnξ.le)]
  nlinarith [mul_le_mul_of_nonneg_left habs_uv (mul_nonneg hnη.le hnξ.le)]

/-- Operator upper bound `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ ≤ b * ‖ξ‖` on `s`. -/
theorem norm_toEuclideanCLM_le (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ ≤ b * ‖ξ‖ := by
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ
  have hsq : ‖y‖ ^ 2 ≤ (b * ‖ξ‖) * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans ((h.abs_inner_le hx y ξ).trans_eq (by ring))
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity [h.upper_pos]
  · nlinarith

/-- Lower norm bound `a * ‖ξ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖` on `s`. -/
theorem le_norm_toEuclideanCLM (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    a * ‖ξ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hlow := (h.lower_bound hx ξ).trans (real_inner_le_norm _ _)
  nlinarith

/-- Every `IsUniformlyPositiveSymmetricOn` field is `UniformlyEllipticOn` with constants `a, b`. -/
theorem uniformlyEllipticOn (h : IsUniformlyPositiveSymmetricOn s γ a b) :
    UniformlyEllipticOn s γ a b := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun _ hx ξ ↦ ?_) (fun _ hx η ξ ↦ ?_)
  · rw [Matrix.toQuadraticForm'_apply, ← Matrix.inner_toEuclideanCLM]
    exact h.lower_bound hx ξ
  · rw [← Matrix.inner_toEuclideanCLM]
    exact h.abs_inner_le hx η ξ

/-- The squared field `x ↦ (γ x)ᵀ * γ x` is uniformly positive symmetric with constants
`a ^ 2, b ^ 2`. -/
theorem sq (h : IsUniformlyPositiveSymmetricOn s γ a b) :
    IsUniformlyPositiveSymmetricOn s (fun x ↦ (γ x)ᵀ * γ x) (a ^ 2) (b ^ 2) := by
  refine ⟨sq_pos_of_pos h.pos, (sq_le_sq₀ h.pos.le h.upper_pos.le).mpr h.le, fun x hx ↦ ?_⟩
  have hsym_sq : ((γ x)ᵀ * γ x).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hsym_sq, fun ξ ↦ ?_⟩
  have hquad : ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) ((γ x)ᵀ * γ x) ξ⟫_ℝ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ ^ 2 := by
    rw [map_mul, mul_apply_eq_comp,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hquad]
  have hlo : a * ‖ξ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ := h.le_norm_toEuclideanCLM hx ξ
  have hhi : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ‖ ≤ b * ‖ξ‖ := h.norm_toEuclideanCLM_le hx ξ
  exact ⟨by nlinarith [mul_nonneg h.pos.le (norm_nonneg ξ)],
    by nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) ξ)]⟩

/-- The squared field `x ↦ (γ x)ᵀ * γ x` is `UniformlyEllipticOn` with constants `a ^ 2, b ^ 2`. -/
theorem uniformlyEllipticOn_sq (h : IsUniformlyPositiveSymmetricOn s γ a b) :
    UniformlyEllipticOn s (fun x ↦ (γ x)ᵀ * γ x) (a ^ 2) (b ^ 2) :=
  h.sq.uniformlyEllipticOn

/-- Each matrix `γ x` (`x ∈ s`) has nonzero determinant. -/
theorem det_ne_zero (h : IsUniformlyPositiveSymmetricOn s γ a b) {x : X} (hx : x ∈ s) :
    (γ x).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)).toLinearMap := by
    intro u v huv
    rw [← sub_eq_zero]
    have hnorm : a * ‖u - v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (u - v)‖ :=
      h.le_norm_toEuclideanCLM hx (u - v)
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) u = Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) v at huv
    rw [map_sub, huv, sub_self, norm_zero] at hnorm
    exact norm_le_zero_iff.mp (by nlinarith [h.pos, norm_nonneg (u - v)])
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)).toLinearMap := by
    rw [LinearMap.isUnit_iff_ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr hinj
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ)]
  exact (LinearMap.isUnit_det _ hunit).ne_zero

/-- The pointwise matrix inverse `x ↦ (γ x)⁻¹` is uniformly positive symmetric on `s` with
ellipticity constants `b⁻¹ ≤ a⁻¹`. -/
theorem inv (h : IsUniformlyPositiveSymmetricOn s γ a b) :
    IsUniformlyPositiveSymmetricOn s (fun x ↦ (γ x)⁻¹) b⁻¹ a⁻¹ := by
  refine ⟨inv_pos.mpr h.upper_pos, inv_anti₀ h.pos h.le, fun x hx ↦ ?_⟩
  have hsym : (γ x).IsSymm := h.isSymm hx
  have hdet : (γ x).det ≠ 0 := h.det_ne_zero hx
  have hsym_inv : ((γ x)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
  refine ⟨hsym_inv, fun ξ ↦ ?_⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)
  let w := Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)⁻¹ ξ
  have hTw : T w = ξ := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet ξ
  have hupper_w : a * ‖w‖ ≤ ‖ξ‖ := by
    have h1 := h.le_norm_toEuclideanCLM hx w
    simpa [T, hTw] using h1
  have hinner_eq : ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x)⁻¹ ξ⟫_ℝ = ⟪w, T w⟫_ℝ := by
    change ⟪ξ, w⟫_ℝ = ⟪w, T w⟫_ℝ
    rw [hTw, real_inner_comm]
  rw [hinner_eq]
  have hle_b : b⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪w, T w⟫_ℝ := by
    let u := w - b⁻¹ • T w
    have hu0 : 0 ≤ ⟪u, T u⟫_ℝ :=
      (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower_bound hx u)
    have hsym_T : ⟪T w, T w⟫_ℝ = ⟪w, T (T w)⟫_ℝ := symm_clm_selfAdjoint hsym w (T w)
    have hTT : ⟪T w, T (T w)⟫_ℝ ≤ b * ‖T w‖ ^ 2 := h.upper_bound hx (T w)
    have hexp : ⟪u, T u⟫_ℝ = ⟪w, T w⟫_ℝ - 2 * b⁻¹ * ‖T w‖ ^ 2 + b⁻¹ ^ 2 * ⟪T w, T (T w)⟫_ℝ := by
      simp only [u, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [← hsym_T, real_inner_self_eq_norm_sq]
      ring
    have hb_ne : b ≠ 0 := h.upper_pos.ne'
    have hmul : b⁻¹ ^ 2 * ⟪T w, T (T w)⟫_ℝ ≤ b⁻¹ * ‖T w‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hTT (sq_nonneg b⁻¹)
      refine h1.trans_eq ?_
      field_simp
    calc b⁻¹ * ‖ξ‖ ^ 2 = b⁻¹ * ‖T w‖ ^ 2 := by rw [hTw]
      _ ≤ ⟪w, T w⟫_ℝ := by linarith
  have hle_a : ⟪w, T w⟫_ℝ ≤ a⁻¹ * ‖ξ‖ ^ 2 := by
    rw [hTw]
    have h1 := (real_inner_le_norm w ξ)
    have h2 : ‖w‖ ≤ a⁻¹ * ‖ξ‖ := by
      have ha_pos := h.pos
      have h3 := mul_le_mul_of_nonneg_left hupper_w (inv_nonneg.mpr ha_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at h3
    calc ⟪w, ξ⟫_ℝ ≤ ‖w‖ * ‖ξ‖ := h1
      _ ≤ (a⁻¹ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg ξ)
      _ = a⁻¹ * ‖ξ‖ ^ 2 := by ring
  exact ⟨hle_b, hle_a⟩

end IsUniformlyPositiveSymmetricOn

end MatrixEllipticity


section SymMatrixEnergy

variable {d : ℕ}

/-- Elliptic gradient energy `∫_Ω ‖γ(x) ∇u(x)‖² dx := energyFormH1 (γᵀ γ) 0 0 u u` on `W^{1,2}(Ω)`.
-/
@[expose] def symMatrixEnergy (γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) : ℝ :=
  energyFormH1 (fun x ↦ (γ x)ᵀ * γ x) 0 0 u u

/-- Definitional unfolding of `symMatrixEnergy`. -/
theorem symMatrixEnergy_def (γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    symMatrixEnergy γ Ω u = energyFormH1 (fun x ↦ (γ x)ᵀ * γ x) 0 0 u u := rfl

/-- Integral evaluation formula `symMatrixEnergy γ Ω u = ∫_Ω ‖γ(x) ∇u(x)‖² dx`. -/
@[simp, grind =]
theorem symMatrixEnergy_eq_integral (γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    symMatrixEnergy γ Ω u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient u x)‖ ^ 2 ∂volume := by
  rw [symMatrixEnergy_def, energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM, map_mul,
    mul_apply_eq_comp,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

private lemma aestronglyMeasurable_transpose_sq
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    AEStronglyMeasurable (fun x ↦ (γ x)ᵀ * γ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Continuous.comp_aestronglyMeasurable
    (by fun_prop : Continuous (Matrix.transpose :
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ))
    hγ_meas).mul hγ_meas

/-- Lower gradient coercivity `a² ‖∇u‖² ≤ symMatrixEnergy γ Ω u` for uniformly positive symmetric
`γ`. -/
theorem mul_norm_gradient_sq_le_symMatrixEnergy
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : W1p volume Ω 2) :
    a ^ 2 * ‖W1p.gradient u‖ ^ 2 ≤ symMatrixEnergy γ Ω u :=
  UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0)
    hγ.uniformlyEllipticOn_sq (aestronglyMeasurable_transpose_sq hγ_meas)
    aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) u

private lemma memLp_energyIntegrand_sq_of_uniformlyPositive
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ energyIntegrand ((γ x)ᵀ * γ x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) (sq_nonneg b)
    (aestronglyMeasurable_transpose_sq hγ_meas)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hγ.uniformlyEllipticOn_sq.upper_bound hx η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Upper gradient bound `symMatrixEnergy γ Ω u ≤ b² ‖∇u‖²` for uniformly positive symmetric `γ`. -/
theorem symMatrixEnergy_le_mul_norm_gradient_sq
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : W1p volume Ω 2) :
    symMatrixEnergy γ Ω u ≤ b ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  have hcoeff := memLp_energyIntegrand_sq_of_uniformlyPositive hγ hγ_meas
  have hint_l : Integrable (fun x ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient u x)‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (integrable_energyIntegrand_jetField hcoeff u u).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      zero_mul, inner_zero_left, add_zero, matrixBilinearForm_apply,
      ← Matrix.inner_toEuclideanCLM, map_mul, mul_apply_eq_comp,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [symMatrixEnergy_eq_integral, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
    ← integral_const_mul]
  refine integral_mono_ae hint_l
    ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul (b ^ 2)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient u x)‖ ≤
      b * ‖W1p.gradient u x‖ :=
    hγ.norm_toEuclideanCLM_le hx (W1p.gradient u x)
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient u x)‖ ^ 2
      ≤ (b * ‖W1p.gradient u x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ.upper_pos.le (norm_nonneg _))).mpr hnorm
    _ = b ^ 2 * ‖W1p.gradient u x‖ ^ 2 := by ring

/-- Nonnegativity of `symMatrixEnergy γ Ω u`. -/
theorem symMatrixEnergy_nonneg (γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    0 ≤ symMatrixEnergy γ Ω u := by
  rw [symMatrixEnergy_eq_integral]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Norm continuity of `symMatrixEnergy γ Ω` on `W^{1,2}(Ω)`. -/
theorem continuous_symMatrixEnergy
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Continuous (symMatrixEnergy γ Ω) := by
  have hcoeff := memLp_energyIntegrand_sq_of_uniformlyPositive hγ hγ_meas
  let B := energyFormH1L (mu := volume) (Omega := Ω) hcoeff
  have hB : Continuous (fun u : W1p volume Ω 2 ↦ B u u) :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  refine hB.congr fun u ↦ ?_
  rw [energyFormH1L_apply]
  rfl

private lemma bilinear_midpoint_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x) (u v : E) :
    B ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
        B ((1 / 2 : ℝ) • (u - v)) ((1 / 2 : ℝ) • (u - v)) =
      (1 / 2 : ℝ) * B u u + (1 / 2 : ℝ) * B v v := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hsym v u]
  ring

private lemma bilinear_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x) (hnn : ∀ x, 0 ≤ B x x) :
    ConvexOn ℝ univ (fun u ↦ B u u) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  have hquad_nn : 0 ≤ B (u - v) (u - v) := hnn (u - v)
  have hsub : B (u - v) (u - v) = B u u - 2 * B u v + B v v := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsym v u]
    ring
  have hcomb : B (s • u + t • v) (s • u + t • v) =
      s ^ 2 * B u u + 2 * s * t * B u v + t ^ 2 * B v v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym v u]
    ring
  have hid : s * B u u + t * B v v - (s ^ 2 * B u u + 2 * s * t * B u v + t ^ 2 * B v v) =
      s * t * B (u - v) (u - v) := by
    rw [hsub]
    have hs1 : s - s ^ 2 = s * t := by
      calc s - s ^ 2 = s * (s + t) - s ^ 2 := by rw [hst, mul_one]
        _ = s * t := by ring
    have ht1 : t - t ^ 2 = s * t := by
      calc t - t ^ 2 = t * (s + t) - t ^ 2 := by rw [hst, mul_one]
        _ = s * t := by ring
    linear_combination (B u u) * hs1 + (B v v) * ht1
  have hmul_nn : 0 ≤ s * t * B (u - v) (u - v) := mul_nonneg (mul_nonneg hs ht) hquad_nn
  simp only [smul_eq_mul] at hid ⊢
  linarith

private lemma symMatrixEnergy_midpoint_identity_of_bilin
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (F : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ)
    (hFsym : ∀ x y, F x y = F y x) (hFeq : ∀ x, symMatrixEnergy γ Ω x = F x x)
    (u v : W1p volume Ω 2) :
    symMatrixEnergy γ Ω ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
        symMatrixEnergy γ Ω ((1 / 2 : ℝ) • (u - v)) =
      (1 / 2 : ℝ) * symMatrixEnergy γ Ω u + (1 / 2 : ℝ) * symMatrixEnergy γ Ω v := by
  calc symMatrixEnergy γ Ω ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
        symMatrixEnergy γ Ω ((1 / 2 : ℝ) • (u - v))
      = F ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
          F ((1 / 2 : ℝ) • (u - v)) ((1 / 2 : ℝ) • (u - v)) :=
        congrArg₂ (· + ·) (hFeq _) (hFeq _)
    _ = (1 / 2 : ℝ) * F u u + (1 / 2 : ℝ) * F v v :=
        bilinear_midpoint_id F.toLinearMap₁₂ hFsym u v
    _ = (1 / 2 : ℝ) * symMatrixEnergy γ Ω u + (1 / 2 : ℝ) * symMatrixEnergy γ Ω v :=
        congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) (hFeq u).symm)
          (congrArg ((1 / 2 : ℝ) * ·) (hFeq v).symm)

/-- Parallelogram identity for `symMatrixEnergy γ Ω`:
`J((u + v)/2) + J((u - v)/2) = (J(u) + J(v))/2`. -/
theorem symMatrixEnergy_midpoint_identity
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    symMatrixEnergy γ Ω ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
        symMatrixEnergy γ Ω ((1 / 2 : ℝ) • (u - v)) =
      (1 / 2 : ℝ) * symMatrixEnergy γ Ω u + (1 / 2 : ℝ) * symMatrixEnergy γ Ω v := by
  have hcoeff := memLp_energyIntegrand_sq_of_uniformlyPositive hγ hγ_meas
  obtain ⟨B, hB⟩ : ∃ B : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ,
      B = energyFormH1L (mu := volume) (Omega := Ω) (a := fun x ↦ (γ x)ᵀ * γ x)
        (b := 0) (c := 0) hcoeff := ⟨_, rfl⟩
  have hsym : ∀ x y : W1p volume Ω 2, B x y = B y x := fun x y ↦ by
    rw [hB, energyFormH1L_apply, energyFormH1L_apply]
    exact energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun z ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) x y
  have hBeq : ∀ x : W1p volume Ω 2, symMatrixEnergy γ Ω x = B x x := fun x ↦ by
    rw [hB, energyFormH1L_apply, symMatrixEnergy_def]
  exact symMatrixEnergy_midpoint_identity_of_bilin B hsym hBeq u v

/-- Convexity of `symMatrixEnergy γ Ω` on `W^{1,2}(Ω)`. -/
theorem convexOn_symMatrixEnergy
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ConvexOn ℝ univ (symMatrixEnergy γ Ω) := by
  have hcoeff := memLp_energyIntegrand_sq_of_uniformlyPositive hγ hγ_meas
  let B := energyFormH1L (mu := volume) (Omega := Ω)
    (a := fun x ↦ (γ x)ᵀ * γ x) (b := 0) (c := 0) hcoeff
  have hsym : ∀ x y : W1p volume Ω 2, B x y = B y x := fun x y ↦ by
    rw [energyFormH1L_apply, energyFormH1L_apply]
    exact energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun z ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) x y
  have hBeq : ∀ x : W1p volume Ω 2, symMatrixEnergy γ Ω x = B x x := fun x ↦ by
    rw [energyFormH1L_apply, symMatrixEnergy_def]
  suffices hgen : ∀ (F : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ),
      (∀ x y, F x y = F y x) → (∀ x, symMatrixEnergy γ Ω x = F x x) →
      ConvexOn ℝ univ (symMatrixEnergy γ Ω) from
    hgen B hsym hBeq
  intro F hFsym hFeq
  have hconv := bilinear_convexOn F.toLinearMap₁₂ hFsym fun x ↦ by
    change 0 ≤ F x x
    rw [← hFeq]
    exact symMatrixEnergy_nonneg γ Ω x
  exact hconv.congr fun x _ ↦ (hFeq x).symm

/-- Weak sequential lower semicontinuity of `symMatrixEnergy γ Ω` on `W^{1,2}(Ω)`. -/
theorem isWeakSeqLowerSemicontinuous_symMatrixEnergy
    {γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (Ω : Set (EuclideanSpace ℝ (Fin d))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    SeqLowerSemicontinuous
      (fun w : WeakSpace ℝ (W1p volume Ω 2) ↦
        (symMatrixEnergy γ Ω ((toWeakSpace ℝ (W1p volume Ω 2)).symm w) : EReal)) := by
  have hlsc : LowerSemicontinuous
      (fun w : WeakSpace ℝ (W1p volume Ω 2) ↦
        symMatrixEnergy γ Ω ((toWeakSpace ℝ (W1p volume Ω 2)).symm w)) :=
    (convexOn_symMatrixEnergy hγ hγ_meas).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      (continuous_symMatrixEnergy hγ hγ_meas).lowerSemicontinuous
  exact continuous_coe_real_ereal.comp_seqLowerSemicontinuous
    hlsc.seqLowerSemicontinuous EReal.coe_strictMono.monotone

end SymMatrixEnergy

/-! ### 2. Smooth Clamped Approximation Vanishing on the Dirichlet Boundary -/

section SmoothVanishingApprox

private def capSlope (B δ s : ℝ) : ℝ :=
  Real.smoothTransition (s / δ - 1) * (1 - Real.smoothTransition ((s - (B - 2 * δ)) / δ))

private def capPos (B δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, capSlope B δ s

private lemma contDiff_capSlope (B δ : ℝ) : ContDiff ℝ ∞ (capSlope B δ) := by
  refine (Real.smoothTransition.contDiff.comp (by fun_prop)).mul ?_
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma capSlope_mem_Icc (B δ s : ℝ) : capSlope B δ s ∈ Icc 0 1 := by
  have h1 := Real.smoothTransition.nonneg (s / δ - 1)
  have h2 := Real.smoothTransition.le_one (s / δ - 1)
  have h3 := Real.smoothTransition.nonneg ((s - (B - 2 * δ)) / δ)
  have h4 := Real.smoothTransition.le_one ((s - (B - 2 * δ)) / δ)
  refine ⟨mul_nonneg h1 (sub_nonneg.mpr h4), ?_⟩
  calc Real.smoothTransition (s / δ - 1) * (1 - Real.smoothTransition ((s - (B - 2 * δ)) / δ))
      ≤ 1 * (1 - Real.smoothTransition ((s - (B - 2 * δ)) / δ)) :=
        mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h4)
    _ ≤ 1 := by linarith

private lemma capSlope_zero_of_le (B : ℝ) {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ δ) :
    capSlope B δ s = 0 := by
  have hle : s / δ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hδ).mpr hs)
  simp [capSlope, Real.smoothTransition.zero_of_nonpos hle]

private lemma capSlope_zero_of_ge {B δ s : ℝ} (hδ : 0 < δ) (hs : B - δ ≤ s) :
    capSlope B δ s = 0 := by
  have hge : 1 ≤ (s - (B - 2 * δ)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [capSlope, Real.smoothTransition.one_of_one_le hge]

private lemma capSlope_eq_one_of_mem {B δ s : ℝ} (hδ : 0 < δ)
    (hs1 : 2 * δ ≤ s) (hs2 : s ≤ B - 2 * δ) :
    capSlope B δ s = 1 := by
  have h1 : 1 ≤ s / δ - 1 := by
    have : 2 ≤ s / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  have h2 : (s - (B - 2 * δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [capSlope, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]

private lemma contDiff_capPos (B δ : ℝ) : ContDiff ℝ ∞ (capPos B δ) := by
  have hderiv : ∀ t, HasDerivAt (capPos B δ) (capSlope B δ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((contDiff_capSlope B δ).continuous.intervalIntegrable 0 t)
      ((contDiff_capSlope B δ).continuous.stronglyMeasurableAtFilter _ _)
      (contDiff_capSlope B δ).continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have heq : deriv (capPos B δ) = capSlope B δ := funext fun t ↦ (hderiv t).deriv
  rw [heq]
  exact contDiff_capSlope B δ

private lemma deriv_capPos (B δ t : ℝ) : deriv (capPos B δ) t = capSlope B δ t :=
  (intervalIntegral.integral_hasDerivAt_right
    ((contDiff_capSlope B δ).continuous.intervalIntegrable 0 t)
    ((contDiff_capSlope B δ).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_capSlope B δ).continuous.continuousAt).deriv

private lemma capPos_bounds {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hBδ : δ ≤ B) (t : ℝ) :
    capPos B δ t ∈ Icc 0 B ∧ |capPos B δ t| ≤ |t| := by
  have hcs := (contDiff_capSlope B δ).continuous
  have hnonneg : ∀ x, 0 ≤ capSlope B δ x := fun x ↦ (capSlope_mem_Icc B δ x).1
  have hleone : ∀ x, capSlope B δ x ≤ 1 := fun x ↦ (capSlope_mem_Icc B δ x).2
  by_cases ht0 : t ≤ 0
  · have hzero' : capPos B δ t = 0 := by
      rw [capPos, intervalIntegral.integral_of_ge ht0, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        capSlope_zero_of_le B hδ (hx.2.trans hδ.le)
    rw [hzero']
    exact ⟨⟨le_rfl, hB.le⟩, by simp⟩
  · push Not at ht0
    have h_pos : 0 ≤ capPos B δ t :=
      intervalIntegral.integral_nonneg ht0.le fun x _ ↦ hnonneg x
    have h_le_t : capPos B δ t ≤ t := by
      calc capPos B δ t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) ∂volume :=
            intervalIntegral.integral_mono_on ht0.le (hcs.intervalIntegrable 0 t)
              (intervalIntegrable_const (μ := volume)) fun x _ ↦ hleone x
        _ = t := by simp
    have h_le_B : capPos B δ t ≤ B := by
      by_cases htB : t ≤ B - δ
      · exact h_le_t.trans (by linarith)
      · push Not at htB
        have hsplit : capPos B δ t = capPos B δ (B - δ) + ∫ s in (B - δ)..t, capSlope B δ s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcs.intervalIntegrable 0 (B - δ)) (hcs.intervalIntegrable (B - δ) t)).symm
        have htail : ∫ s in (B - δ)..t, capSlope B δ s = 0 := by
          rw [intervalIntegral.integral_of_le htB.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
            capSlope_zero_of_ge hδ hx.1.le
        have hhead : capPos B δ (B - δ) ≤ B - δ := by
          calc capPos B δ (B - δ) ≤ ∫ _ in (0 : ℝ)..(B - δ), (1 : ℝ) ∂volume :=
                intervalIntegral.integral_mono_on (sub_nonneg.mpr hBδ)
                  (hcs.intervalIntegrable 0 (B - δ)) (intervalIntegrable_const (μ := volume))
                  fun x _ ↦ hleone x
            _ = B - δ := by simp
        rw [hsplit, htail, add_zero]
        linarith
    rw [abs_of_nonneg h_pos, abs_of_pos ht0]
    exact ⟨⟨h_pos, h_le_B⟩, h_le_t⟩

private lemma tendsto_capPos {B : ℝ} (hB : 0 < B) (t : ℝ) (ht : t ∈ Icc 0 B) :
    Tendsto (fun k : ℕ ↦ capPos B (B / (k + 5)) t) atTop (𝓝 t) := by
  have hsub : ∀ k : ℕ, t - capPos B (B / (k + 5)) t =
      ∫ s in Ioc (0 : ℝ) t, (1 - capSlope B (B / (k + 5)) s) := fun k ↦ by
    have hi := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
      ((contDiff_capSlope B (B / (k + 5))).continuous.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hi
    unfold capPos
    rw [← intervalIntegral.integral_of_le ht.1, ← hi]
  suffices h0 : Tendsto (fun k : ℕ ↦ ∫ s in Ioc (0 : ℝ) t, (1 - capSlope B (B / (k + 5)) s))
      atTop (𝓝 0) by
    have hsum : Tendsto (fun k : ℕ ↦ t - ∫ s in Ioc (0 : ℝ) t, (1 - capSlope B (B / (k + 5)) s))
        atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at hsum
    exact hsum.congr fun k ↦ by rw [← hsub k]; ring
  have hint : ∀ k : ℕ, AEStronglyMeasurable (fun s ↦ 1 - capSlope B (B / (k + 5)) s)
      (volume.restrict (Ioc 0 t)) := fun k ↦
    (continuous_const.sub (contDiff_capSlope B (B / (k + 5))).continuous).aestronglyMeasurable
  have hlim_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Tendsto (fun k : ℕ ↦ 1 - capSlope B (B / (k + 5)) s) atTop (𝓝 0) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hcompl : (volume : Measure ℝ) ({t} : Set ℝ) = 0 := measure_singleton t
    filter_upwards [compl_mem_ae_iff.mpr hcompl] with s hne hs
    have hs_pos : 0 < s := hs.1
    have hs_lt : s < B := (lt_of_le_of_ne hs.2 hne).trans_le ht.2
    have hm : ∃ N : ℕ, 2 * B / ((N : ℝ) + 5) < min s (B - s) := by
      have hpos_m : 0 < min s (B - s) := lt_min hs_pos (sub_pos.mpr hs_lt)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / min s (B - s))
      refine ⟨N, ?_⟩
      rw [div_lt_iff₀ (by positivity)] at hN ⊢
      have h1 : (N : ℝ) * min s (B - s) < ((N : ℝ) + 5) * min s (B - s) := by nlinarith
      linarith
    obtain ⟨N, hN⟩ := hm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk_lt : 2 * (B / ((k : ℝ) + 5)) < min s (B - s) := by
      calc 2 * (B / ((k : ℝ) + 5)) = 2 * B / ((k : ℝ) + 5) := by ring
        _ ≤ 2 * B / ((N : ℝ) + 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ < min s (B - s) := hN
    have hδ : 0 < B / ((k : ℝ) + 5) := by positivity
    rw [capSlope_eq_one_of_mem hδ (lt_of_lt_of_le hk_lt (min_le_left _ _)).le
      (by linarith [lt_of_lt_of_le hk_lt (min_le_right _ _)]), sub_self]
  have hfin_Ioc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 t) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hint hfin_Ioc (fun k ↦ Eventually.of_forall fun s ↦ by
      have hmem := capSlope_mem_Icc B (B / (k + 5)) s
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
      linarith [hmem.1])
    hlim_ae

private def smoothClamp (a b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (if 0 < b then capPos b (b / (k + 5)) t else 0) -
    (if 0 < -a then capPos (-a) ((-a) / (k + 5)) (-t) else 0)

private lemma contDiff_smoothClamp (a b : ℝ) (k : ℕ) : ContDiff ℝ ∞ (smoothClamp a b k) := by
  unfold smoothClamp
  refine ContDiff.sub ?_ ?_
  · split_ifs
    · exact contDiff_capPos _ _
    · exact contDiff_const
  · split_ifs
    · exact (contDiff_capPos _ _).comp contDiff_neg
    · exact contDiff_const

private lemma smoothClamp_zero (a b : ℝ) (k : ℕ) : smoothClamp a b k 0 = 0 := by
  simp [smoothClamp, capPos]

private lemma smoothClamp_mem_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (k : ℕ) (t : ℝ) :
    smoothClamp a b k t ∈ Icc a b ∧ |smoothClamp a b k t| ≤ |t| := by
  dsimp only [smoothClamp]
  have hpos_part : (if 0 < b then capPos b (b / (k + 5)) t else 0) ∈ Icc 0 b ∧
      |if 0 < b then capPos b (b / (k + 5)) t else 0| ≤ |t| := by
    split_ifs with hb0
    · refine capPos_bounds hb0 (by positivity) ?_ t
      exact div_le_self hb0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · exact ⟨⟨le_rfl, hb⟩, by simp⟩
  have hneg_part : (if 0 < -a then capPos (-a) ((-a) / (k + 5)) (-t) else 0) ∈ Icc 0 (-a) ∧
      |if 0 < -a then capPos (-a) ((-a) / (k + 5)) (-t) else 0| ≤ |-t| := by
    split_ifs with ha0
    · refine capPos_bounds ha0 (by positivity) ?_ (-t)
      exact div_le_self ha0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · exact ⟨⟨le_rfl, neg_nonneg.mpr ha⟩, by simp⟩
  by_cases ht : 0 ≤ t
  · have hneg0 : (if 0 < -a then capPos (-a) ((-a) / (k + 5)) (-t) else 0) = 0 := by
      split_ifs with ha0
      · rw [capPos, intervalIntegral.integral_of_ge (neg_nonpos.mpr ht), neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          capSlope_zero_of_le (-a) (div_pos ha0 (by positivity))
            (hx.2.trans (div_pos ha0 (by positivity)).le)
      · rfl
    rw [hneg0, sub_zero]
    exact ⟨⟨ha.trans hpos_part.1.1, hpos_part.1.2⟩, hpos_part.2⟩
  · push Not at ht
    have hpos0 : (if 0 < b then capPos b (b / (k + 5)) t else 0) = 0 := by
      split_ifs with hb0
      · rw [capPos, intervalIntegral.integral_of_ge ht.le, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          capSlope_zero_of_le b (by positivity) (hx.2.trans (by positivity))
      · rfl
    rw [hpos0, zero_sub, abs_neg]
    refine ⟨⟨by linarith [hneg_part.1.2], (neg_nonpos.mpr hneg_part.1.1).trans hb⟩, ?_⟩
    simpa [abs_neg] using hneg_part.2

private lemma deriv_smoothClamp_mem_Icc (a b : ℝ) (k : ℕ) (t : ℝ) :
    deriv (smoothClamp a b k) t ∈ Icc 0 1 := by
  let f₁ : ℝ → ℝ := if 0 < b then capPos b (b / (k + 5)) else 0
  let f₂ : ℝ → ℝ := if 0 < -a then (fun x ↦ capPos (-a) ((-a) / (k + 5)) (-x)) else 0
  have hf₁ : HasDerivAt f₁ (if 0 < b then capSlope b (b / (k + 5)) t else 0) t := by
    dsimp only [f₁]
    split_ifs
    · have := ((contDiff_capPos b (b / (k + 5))).differentiable (by simp) t).hasDerivAt
      rwa [deriv_capPos] at this
    · exact hasDerivAt_const t 0
  have hf₂ : HasDerivAt f₂ (if 0 < -a then -capSlope (-a) ((-a) / (k + 5)) (-t) else 0) t := by
    dsimp only [f₂]
    split_ifs
    · have h1 := ((contDiff_capPos (-a) ((-a) / (k + 5))).differentiable (by simp) (-t)).hasDerivAt
      rw [deriv_capPos] at h1
      have h2 := h1.comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at h2
      exact h2
    · exact hasDerivAt_const t 0
  have hfn : smoothClamp a b k = f₁ - f₂ := by
    ext x
    simp only [smoothClamp, f₁, f₂, Pi.sub_apply]
    split_ifs <;> simp
  rw [hfn, (hf₁.sub hf₂).deriv]
  by_cases ht : t ≤ 0
  · have hc1 : (if 0 < b then capSlope b (b / (k + 5)) t else 0) = 0 := by
      split_ifs with hb0
      · exact capSlope_zero_of_le b (by positivity) (ht.trans (by positivity))
      · rfl
    rw [hc1, zero_sub]
    split_ifs with ha0
    · rw [neg_neg]; exact capSlope_mem_Icc _ _ _
    · simp
  · push Not at ht
    have hc2 : (if 0 < -a then -capSlope (-a) ((-a) / (k + 5)) (-t) else 0) = 0 := by
      split_ifs with ha0
      · rw [capSlope_zero_of_le (-a) (div_pos ha0 (by positivity))
            ((neg_nonpos.mpr ht.le).trans (div_pos ha0 (by positivity)).le),
          neg_zero]
      · rfl
    rw [hc2, sub_zero]
    split_ifs with hb0
    · exact capSlope_mem_Icc _ _ _
    · simp

private lemma tendsto_smoothClamp {a b : ℝ} {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k : ℕ ↦ smoothClamp a b k t) atTop (𝓝 t) := by
  by_cases ht0 : 0 ≤ t
  · have hneg : ∀ k : ℕ, (if 0 < -a then capPos (-a) ((-a) / (k + 5)) (-t) else 0) = 0 := fun k ↦ by
      split_ifs with ha0
      · rw [capPos, intervalIntegral.integral_of_ge (neg_nonpos.mpr ht0), neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          capSlope_zero_of_le (-a) (div_pos ha0 (by positivity))
            (hx.2.trans (div_pos ha0 (by positivity)).le)
      · rfl
    simp_rw [smoothClamp, hneg, sub_zero]
    by_cases hb0 : 0 < b
    · simp only [hb0, ↓reduceIte]
      exact tendsto_capPos hb0 t ⟨ht0, ht.2⟩
    · have hteq : t = 0 := le_antisymm (ht.2.trans (not_lt.mp hb0)) ht0
      simp [hb0, hteq]
  · push Not at ht0
    have hpos : ∀ k : ℕ, (if 0 < b then capPos b (b / (k + 5)) t else 0) = 0 := fun k ↦ by
      split_ifs with hb0
      · rw [capPos, intervalIntegral.integral_of_ge ht0.le, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          capSlope_zero_of_le b (by positivity) (hx.2.trans (by positivity))
      · rfl
    simp_rw [smoothClamp, hpos, zero_sub]
    have ha0 : 0 < -a := by linarith [ht.1]
    simp only [ha0, ↓reduceIte]
    simpa only [neg_neg] using (tendsto_capPos ha0 (-t) ⟨by linarith, by linarith [ht.1]⟩).neg

private lemma tendsto_deriv_smoothClamp {a b : ℝ} {t : ℝ} (ht : t ∈ Ioo a b) (ht0 : t ≠ 0) :
    ∀ᶠ k : ℕ in atTop, deriv (smoothClamp a b k) t = 1 := by
  let f₁ : ℕ → ℝ → ℝ := fun k ↦ if 0 < b then capPos b (b / (k + 5)) else 0
  let f₂ : ℕ → ℝ → ℝ := fun k ↦ if 0 < -a then (fun x ↦ capPos (-a) ((-a) / (k + 5)) (-x)) else 0
  have hderiv (k : ℕ) : deriv (smoothClamp a b k) t =
      (if 0 < b then capSlope b (b / (k + 5)) t else 0) -
        (if 0 < -a then -capSlope (-a) ((-a) / (k + 5)) (-t) else 0) := by
    have hf₁ : HasDerivAt (f₁ k) (if 0 < b then capSlope b (b / (k + 5)) t else 0) t := by
      dsimp only [f₁]
      split_ifs
      · have := ((contDiff_capPos b (b / (k + 5))).differentiable (by simp) t).hasDerivAt
        rwa [deriv_capPos] at this
      · exact hasDerivAt_const t 0
    have hf₂ :
        HasDerivAt (f₂ k) (if 0 < -a then -capSlope (-a) ((-a) / (k + 5)) (-t) else 0) t := by
      dsimp only [f₂]
      split_ifs
      · have h1 :=
          ((contDiff_capPos (-a) ((-a) / (k + 5))).differentiable (by simp) (-t)).hasDerivAt
        rw [deriv_capPos] at h1
        have h2 := h1.comp t (hasDerivAt_neg t)
        rw [mul_neg_one] at h2
        exact h2
      · exact hasDerivAt_const t 0
    have hfn : smoothClamp a b k = f₁ k - f₂ k := by
      ext x; simp only [smoothClamp, f₁, f₂, Pi.sub_apply]; split_ifs <;> simp
    rw [hfn, (hf₁.sub hf₂).deriv]
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have ha0 : 0 < -a := by linarith [ht.1]
    have hpos_m : 0 < min (-t) (-a + t) := lt_min (by linarith) (by linarith [ht.1])
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (-a) / min (-t) (-a + t))
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [hderiv k]
    have h1 : (if 0 < b then capSlope b (b / ((k : ℝ) + 5)) t else 0) = 0 := by
      split_ifs with hb0
      · exact capSlope_zero_of_le b (by positivity) (ht_neg.le.trans (by positivity))
      · rfl
    have hk_lt : 2 * ((-a) / ((k : ℝ) + 5)) < min (-t) (-a + t) := by
      rw [div_lt_iff₀ hpos_m] at hN
      calc 2 * ((-a) / ((k : ℝ) + 5)) = 2 * (-a) / ((k : ℝ) + 5) := by ring
        _ ≤ 2 * (-a) / ((N : ℝ) + 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ < min (-t) (-a + t) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
    have h2 : capSlope (-a) ((-a) / ((k : ℝ) + 5)) (-t) = 1 :=
      capSlope_eq_one_of_mem (by positivity)
        (lt_of_lt_of_le hk_lt (min_le_left _ _)).le
        (by linarith [lt_of_lt_of_le hk_lt (min_le_right _ _)])
    simp [h1, ha0, h2]
  · have hb0 : 0 < b := ht_pos.trans ht.2
    have hpos_m : 0 < min t (b - t) := lt_min ht_pos (sub_pos.mpr ht.2)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * b / min t (b - t))
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [hderiv k]
    have h2 : (if 0 < -a then -capSlope (-a) ((-a) / ((k : ℝ) + 5)) (-t) else 0) = 0 := by
      split_ifs with ha0
      · rw [capSlope_zero_of_le (-a) (div_pos ha0 (by positivity))
            ((neg_nonpos.mpr ht_pos.le).trans (div_pos ha0 (by positivity)).le),
          neg_zero]
      · rfl
    have hk_lt : 2 * (b / ((k : ℝ) + 5)) < min t (b - t) := by
      rw [div_lt_iff₀ hpos_m] at hN
      calc 2 * (b / ((k : ℝ) + 5)) = 2 * b / ((k : ℝ) + 5) := by ring
        _ ≤ 2 * b / ((N : ℝ) + 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ < min t (b - t) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
    have h1 : capSlope b (b / ((k : ℝ) + 5)) t = 1 :=
      capSlope_eq_one_of_mem (by positivity)
        (lt_of_lt_of_le hk_lt (min_le_left _ _)).le
        (by linarith [lt_of_lt_of_le hk_lt (min_le_right _ _)])
    rw [h1, h2, ite_eq_left hb0, sub_zero]

private lemma nnnorm_deriv_smoothClamp_le (a b : ℝ) (k : ℕ) (t : ℝ) :
    ‖deriv (smoothClamp a b k) t‖₊ ≤ (1 : ℝ≥0) := by
  have hm := deriv_smoothClamp_mem_Icc a b k t
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

private lemma tendsto_contDiffComp_smoothClamp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (w : W1p volume Ω 2)
    (hw_Icc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value w x ∈ Icc a b) :
    Tendsto (fun k : ℕ ↦ W1p.contDiffComp ENNReal.ofNat_ne_top
        ((contDiff_smoothClamp a b k).of_le (by simp))
        (M := (1 : ℝ≥0)) (nnnorm_deriv_smoothClamp_le a b k)
        (smoothClamp_zero a b k) w)
      atTop (𝓝 w) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let c : ℕ → W1p volume Ω 2 := fun k ↦
    W1p.contDiffComp ENNReal.ofNat_ne_top ((contDiff_smoothClamp a b k).of_le (by simp))
      (M := (1 : ℝ≥0)) (nnnorm_deriv_smoothClamp_le a b k)
      (smoothClamp_zero a b k) w
  rw [W1p.tendsto_iff_value_gradient]
  refine ⟨?_, ?_⟩
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hres := tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (q := (2 : ℝ≥0∞))
      (f := fun k x ↦ W1p.value (c k) x) (g := W1p.value w)
      ENNReal.ofNat_ne_top (Eventually.of_forall fun k ↦ Lp.aestronglyMeasurable _)
      (Lp.memLp (W1p.value w)) (C := 2)
      (Eventually.of_forall fun k ↦ by
        filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          ((contDiff_smoothClamp a b k).of_le (by simp)) _ (smoothClamp_zero a b k) w] with x hx
        rw [hx, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        have hbd := (smoothClamp_mem_Icc ha hb k (W1p.value w x)).2
        calc ENNReal.ofReal |smoothClamp a b k (W1p.value w x) - W1p.value w x|
            ≤ ENNReal.ofReal (2 * |W1p.value w x|) := ENNReal.ofReal_le_ofReal (by
              calc |smoothClamp a b k (W1p.value w x) - W1p.value w x|
                  ≤ |smoothClamp a b k (W1p.value w x)| + |W1p.value w x| := abs_sub _ _
                _ ≤ 2 * |W1p.value w x| := by linarith)
          _ = 2 * ENNReal.ofReal |W1p.value w x| := by
              rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
      (by
        filter_upwards [ae_all_iff.mpr fun k ↦ W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          ((contDiff_smoothClamp a b k).of_le (by simp)) _ (smoothClamp_zero a b k) w, hw_Icc]
          with x hx hIcc
        exact (tendsto_smoothClamp hIcc).congr fun k ↦ (hx k).symm)
    refine hres.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value (c k)) (W1p.value w)] with x hx
    rw [Pi.sub_apply]
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hres := tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (q := (2 : ℝ≥0∞))
      (f := fun k x ↦ W1p.gradient (c k) x) (g := W1p.gradient w)
      ENNReal.ofNat_ne_top (Eventually.of_forall fun k ↦ Lp.aestronglyMeasurable _)
      (Lp.memLp (W1p.gradient w)) (C := 2)
      (Eventually.of_forall fun k ↦ by
        filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
          ((contDiff_smoothClamp a b k).of_le (by simp)) _ (smoothClamp_zero a b k) w] with x hx
        rw [hx, ← ofReal_norm, ← ofReal_norm]
        have hm := deriv_smoothClamp_mem_Icc a b k (W1p.value w x)
        have hsm : ‖deriv (smoothClamp a b k) (W1p.value w x) • W1p.gradient w x‖ ≤
            ‖W1p.gradient w x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hm.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hm.2
        calc ENNReal.ofReal ‖deriv (smoothClamp a b k) (W1p.value w x) •
                W1p.gradient w x - W1p.gradient w x‖
            ≤ ENNReal.ofReal (2 * ‖W1p.gradient w x‖) := ENNReal.ofReal_le_ofReal
              ((norm_sub_le _ _).trans (by linarith))
          _ = 2 * ENNReal.ofReal ‖W1p.gradient w x‖ := by
              rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
      (by
        filter_upwards [ae_all_iff.mpr fun k ↦ W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
          ((contDiff_smoothClamp a b k).of_le (by simp)) _ (smoothClamp_zero a b k) w, hw_Icc,
          W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top w 0,
          W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top w a,
          W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top w b]
          with x hx hIcc h0 hza hzb
        have hlim : Tendsto (fun k : ℕ ↦ deriv (smoothClamp a b k) (W1p.value w x) •
            W1p.gradient w x) atTop (𝓝 (W1p.gradient w x)) := by
          by_cases hzero : W1p.value w x = 0
          · simp [h0 hzero]
          · by_cases heqa : W1p.value w x = a
            · simp [hza heqa]
            · by_cases heqb : W1p.value w x = b
              · simp [hzb heqb]
              · have hIoo : W1p.value w x ∈ Ioo a b :=
                  ⟨lt_of_le_of_ne hIcc.1 (Ne.symm heqa), lt_of_le_of_ne hIcc.2 heqb⟩
                refine (tendsto_const_nhds (x := W1p.gradient w x) (f := atTop)).congr' ?_
                filter_upwards [tendsto_deriv_smoothClamp hIoo hzero] with k hk
                rw [hk, one_smul]
        exact hlim.congr fun k ↦ (hx k).symm)
    refine hres.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient (c k)) (W1p.gradient w)] with x hx
    rw [Pi.sub_apply]

private lemma exists_seq_testFunction_vanishing_tendsto_W1p_aux {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsClosed Γ) (hΓN : IsClosed ΓN)
    (hunion : Γ ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hdisj : Disjoint Γ ΓN)
    {M : ℝ} (hM : 0 ≤ M) (w : W1p volume Ω 2)
    (hwΓ : w ∈ scalarMixedDirichletSubmodule hd hΩ Γ)
    (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value w x| ≤ M) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∀ n, ∃ U, IsOpen U ∧ Γ ⊆ U ∧ ∀ x ∈ U, ψ n x = 0) ∧
      Tendsto (fun n ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n))) atTop (𝓝 w) := by
  have hfr_cpt : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hΓ_cpt : IsCompact Γ := hfr_cpt.of_isClosed_subset hΓ (hunion ▸ subset_union_left)
  have hΓ_sub : Γ ⊆ ΓNᶜ := Set.disjoint_left.mp hdisj
  obtain ⟨ρ, Mρ, hρ_cd, -, hρ_one, -, hρ_supp, hMρ0, hρM, hρg⟩ :=
    hΓ_cpt.exists_contDiff_cutoff_with_bounds hΓN.isOpen_compl hΓ_sub
  let ρw : W1p volume Ω 2 := W1p.contDiffSMul ρ hρ_cd hMρ0 (fun x _ ↦ hρM x) (fun x _ ↦ hρg x) w
  have hρw_zero : ρw ∈ w1p0Submodule volume Ω 2 := by
    rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have htr := frontierTraceEuclidL_contDiffSMul_ae hd hΩ hρ_cd hMρ0
      (fun x _ ↦ hρM x) (fun x _ ↦ hρg x) w
    have hΓ0 : frontierTraceEuclidL hd hΩ w =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] 0 := by
      rw [mem_scalarMixedDirichletSubmodule_iff] at hwΓ
      have h0 : (partialBoundaryTraceL hd hΩ Γ w : _ → ℝ) =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] 0 := by
        rw [hwΓ]; exact Lp.coeFn_zero ℝ 2 _
      exact (partialBoundaryTraceL_ae_eq hd hΩ Γ w).symm.trans h0
    have hΓN0 : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓN,
        ρ x = 0 := by
      rw [ae_restrict_iff' hΓN.measurableSet]
      exact Eventually.of_forall fun x hxΓN ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hρ_supp hmem hxΓN
    have hprod_ae : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ρ x * frontierTraceEuclidL hd hΩ w x = 0 := by
      generalize htw : (frontierTraceEuclidL hd hΩ w : EuclideanSpace ℝ (Fin d) → ℝ) = tw at hΓ0 ⊢
      rw [euclideanSurfaceMeasure_def] at hΓ0 hΓN0 ⊢
      rw [← hunion, ae_restrict_union_iff]
      refine ⟨?_, ?_⟩
      · rw [Measure.restrict_restrict hΓ.measurableSet,
          inter_eq_left.mpr (hunion ▸ subset_union_left)] at hΓ0
        filter_upwards [hΓ0] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      · rw [Measure.restrict_restrict hΓN.measurableSet,
          inter_eq_left.mpr (hunion ▸ subset_union_right)] at hΓN0
        filter_upwards [hΓN0] with x hx
        rw [hx, zero_mul]
    exact htr.trans hprod_ae
  have hmem_cl : ρw ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose u hu_eq using hu_mem
  have hu_lim' : Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume Ω 2 (u n)) atTop (𝓝 ρw) := by
    simpa only [hu_eq] using hu_lim
  obtain ⟨h_seq, -, hh_lim⟩ :=
    exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain hd hΩ ENNReal.ofNat_ne_top
      hM w hw_bd
  let σ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ρ x
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_const.sub hρ_cd
  have hσ_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |σ x| ≤ 1 + Mρ := fun x _ ↦
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hρM x])
  have hσ_grad : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ σ x‖ ≤ 1 + Mρ := fun x _ ↦ by
    have hfd : fderiv ℝ σ x = -fderiv ℝ ρ x := by
      change fderiv ℝ ((fun _ ↦ (1 : ℝ)) - ρ) x = -fderiv ℝ ρ x
      rw [fderiv_sub (differentiableAt_const (1 : ℝ)) (hρ_cd.differentiable (by simp) x)]
      simp
    have hgrad : ∇ σ x = -∇ ρ x := by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ σ x) =
        -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ ρ x))
      rw [hfd, map_neg]
    rw [hgrad, norm_neg]
    exact (hρg x).trans (by linarith)
  have hσ_lim : Tendsto (fun n ↦
      W1p.contDiffSMul σ hσ_cd (by linarith) hσ_bd hσ_grad
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (h_seq n))))
      atTop (𝓝 (W1p.contDiffSMul σ hσ_cd (by linarith) hσ_bd hσ_grad w)) := by
    have hcont :=
      ((W1p.contDiffSMulL σ hσ_cd (by linarith) hσ_bd hσ_grad).continuous.tendsto w).comp
        hh_lim
    rw [← W1p.contDiffSMulL_apply hσ_cd (by linarith) hσ_bd hσ_grad w]
    refine hcont.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    exact W1p.contDiffSMulL_apply hσ_cd (by linarith) hσ_bd hσ_grad _
  have hsum_w : ρw + W1p.contDiffSMul σ hσ_cd (by linarith) hσ_bd hσ_grad w = w := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_add_ae ρw _,
      W1p.value_contDiffSMul_ae hρ_cd hMρ0 (fun x _ ↦ hρM x) (fun x _ ↦ hρg x) w,
      W1p.value_contDiffSMul_ae hσ_cd (by linarith) hσ_bd hσ_grad w] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, smul_eq_mul, smul_eq_mul]
    simp only [σ]; ring
  let ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := fun n ↦
    { toFun := fun x ↦ (u n : EuclideanSpace ℝ (Fin d) → ℝ) x + σ x * h_seq n x
      contDiff' := (u n).contDiff.add (hσ_cd.mul (h_seq n).contDiff)
      hasCompactSupport' := (u n).hasCompactSupport.add (h_seq n).hasCompactSupport.mul_left
      tsupport_subset' := fun _ _ ↦ trivial }
  refine ⟨ψ, fun n ↦ ?_, ?_⟩
  · let U : Set (EuclideanSpace ℝ (Fin d)) := (tsupport (u n : _ → ℝ))ᶜ ∩ interior {x | ρ x = 1}
    refine ⟨U, (isClosed_tsupport _).isOpen_compl.inter isOpen_interior, ?_, fun x hx ↦ ?_⟩
    · intro x hxΓ
      refine ⟨fun hmem ↦ ?_, hρ_one hxΓ⟩
      have hxΩ := (u n).tsupport_subset hmem
      have hxfr : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        hunion ▸ Or.inl hxΓ
      rw [frontier, Ω.isOpen.interior_eq] at hxfr
      exact hxfr.2 hxΩ
    · have hu0 : (u n : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx.1
      have hρ1 : ρ x = 1 := interior_subset hx.2
      change (u n : _ → ℝ) x + σ x * h_seq n x = 0
      rw [hu0, zero_add]
      dsimp [σ]
      rw [hρ1]
      ring
  · have heq (n : ℕ) : W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n)) =
        W1p.ofTestFunctionₗ volume Ω 2 (u n) +
          W1p.contDiffSMul σ hσ_cd (by linarith) hσ_bd hσ_grad
            (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (h_seq n))) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (ψ n),
        W1p.value_add_ae (W1p.ofTestFunctionₗ volume Ω 2 (u n)) _,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (u n),
        W1p.value_contDiffSMul_ae hσ_cd (by linarith) hσ_bd hσ_grad
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (h_seq n))),
        W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (h_seq n)]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, smul_eq_mul, h5]
      rfl
    simp_rw [heq]
    rw [← hsum_w]
    exact hu_lim'.add hσ_lim

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with closed disjoint boundary partition
`Γ ∪ ΓN = ∂Ω` (`Disjoint Γ ΓN`), every bounded `w ∈ H¹(Ω, Γ)` with `a ≤ w ≤ b` a.e. (`a ≤ 0 ≤ b`)
is the `W^{1,2}(Ω)`-limit of whole-space smooth compactly supported test functions
`φₙ ∈ C_c^∞(ℝ^d)` taking values in `[a, b]` and vanishing identically on an open neighborhood of
`Γ`. -/
theorem exists_seq_testFunction_clamped_vanishing_tendsto_W1p {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsClosed Γ) (hΓN : IsClosed ΓN)
    (hunion : Γ ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hdisj : Disjoint Γ ΓN)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (w : W1p volume Ω 2)
    (hwΓ : w ∈ scalarMixedDirichletSubmodule hd hΩ Γ)
    (hw_Icc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      a ≤ W1p.value w x ∧ W1p.value w x ≤ b) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∀ n x, φ n x ∈ Icc a b) ∧
      (∀ n, ∃ U, IsOpen U ∧ Γ ⊆ U ∧ ∀ x ∈ U, φ n x = 0) ∧
      Tendsto (fun n ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))) atTop (𝓝 w) := by
  have hmax0 : 0 ≤ max (-a) b := hb.trans (le_max_right (-a) b)
  obtain ⟨ψ, hψ_vanish, hψ_lim⟩ :=
    exists_seq_testFunction_vanishing_tendsto_W1p_aux hd hΩ hΓ hΓN hunion hdisj hmax0 w hwΓ
      (hw_Icc.mono fun x hx ↦ abs_le.mpr ⟨by linarith [le_max_left (-a) b],
        hx.2.trans (le_max_right (-a) b)⟩)
  let clampOp (k : ℕ) : W1p volume Ω 2 → W1p volume Ω 2 :=
    W1p.contDiffComp ENNReal.ofNat_ne_top ((contDiff_smoothClamp a b k).of_le (by simp))
      (M := (1 : ℝ≥0)) (nnnorm_deriv_smoothClamp_le a b k) (smoothClamp_zero a b k)
  have hcomp_lim (k : ℕ) : Tendsto
      (fun n ↦ clampOp k (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n))))
      atTop (𝓝 (clampOp k w)) :=
    ((W1p.continuous_contDiffComp (mu := volume) (Omega := Ω) (p := 2) ENNReal.ofNat_ne_top
      ((contDiff_smoothClamp a b k).of_le (by simp)) _
      (smoothClamp_zero a b k)).tendsto w).comp hψ_lim
  have hdiag : ∀ m : ℕ, ∃ n : ℕ,
      dist (clampOp m (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n))))
        (clampOp m w) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcomp_lim m) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨N, hN N le_rfl⟩
  choose n_idx hn_idx using hdiag
  let φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := fun m ↦
    { toFun := fun x ↦ smoothClamp a b m (ψ (n_idx m) x)
      contDiff' := (contDiff_smoothClamp a b m).comp (ψ (n_idx m)).contDiff
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (ψ (n_idx m)).hasCompactSupport.isCompact fun x hx ↦ by
          by_contra hnot
          have h0 : ψ (n_idx m) x = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds
          exact hx (by simp [h0, smoothClamp_zero])
      tsupport_subset' := fun _ _ ↦ trivial }
  refine ⟨φ, fun m x ↦ (smoothClamp_mem_Icc ha hb m _).1, fun m ↦ ?_, ?_⟩
  · obtain ⟨U, hUo, hΓU, hU0⟩ := hψ_vanish (n_idx m)
    refine ⟨U, hUo, hΓU, fun x hx ↦ ?_⟩
    change smoothClamp a b m (ψ (n_idx m) x) = 0
    rw [hU0 x hx, smoothClamp_zero]
  · have heq_comp (m : ℕ) :
        W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ m)) =
          clampOp m (W1p.restrictL (le_top : Ω ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (n_idx m)))) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ m),
        W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          ((contDiff_smoothClamp a b m).of_le (by simp))
          (M := (1 : ℝ≥0)) (nnnorm_deriv_smoothClamp_le a b m) (smoothClamp_zero a b m)
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (n_idx m)))),
        W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (ψ (n_idx m))]
        with x h1 h2 h3
      rw [h1, h2, h3]
      rfl
    simp_rw [heq_comp]
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ 1 / ((m : ℝ) + 1) + dist (clampOp m w) w)
      (fun _ ↦ dist_nonneg) (fun m ↦ ?_) ?_
    · refine (dist_triangle _ _ _).trans (add_le_add (hn_idx m).le le_rfl)
    · have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := tendsto_iff_dist_tendsto_zero.mp (tendsto_contDiffComp_smoothClamp ha hb w hw_Icc)
      simpa only [add_zero] using h1.add h2

end SmoothVanishingApprox

/-! ### 3. Surface Density Positivity from Nonnegative Smooth Cutoffs -/

section SurfacePositivity

/-- If `μ ∈ L¹(ΓN, σ_∂)` satisfies `0 ≤ ∫_ΓN φ μ dσ_∂` for every nonnegative smooth compactly
supported function `φ ∈ C_c^∞(ℝ^d)` vanishing on `Γ`, where `Γ` and `ΓN` are closed disjoint
subsets of `∂Ω` (`Ω` bounded Lipschitz), then `0 ≤ μ` `σ_∂`-a.e. on `ΓN`. -/
theorem ae_nonneg_of_setIntegral_nonneg_cutoff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {Γ ΓN : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsClosed Γ) (hΓN : IsClosed ΓN)
    (hdisj : Disjoint Γ ΓN) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_int : IntegrableOn μ ΓN (euclideanSurfaceMeasure Ω))
    (hnonneg : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∀ x ∈ Γ, φ x = 0) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in ΓN, φ x * μ x ∂euclideanSurfaceMeasure Ω) :
    ∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict ΓN, 0 ≤ μ x := by
  let σ := euclideanSurfaceMeasure Ω
  let _ : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  obtain ⟨g, hg_meas, hμg⟩ := hμ_int.aestronglyMeasurable
  suffices hgoal : ∀ᵐ x ∂σ.restrict ΓN, 0 ≤ g x by
    filter_upwards [hgoal, hμg] with x hx hgx
    rwa [hgx]
  by_contra hnot
  have hneg_pos : 0 < (σ.restrict ΓN) {x | g x < 0} :=
    pos_iff_ne_zero.mpr fun h0 ↦ hnot (ae_iff.mpr (by simpa [not_le] using h0))
  have heq_union : {x | g x < 0} = ⋃ n : ℕ, {x | g x ≤ -(1 / ((n : ℝ) + 1))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [heq_union] at hneg_pos
  have hex : ∃ n : ℕ, 0 < (σ.restrict ΓN) {x | g x ≤ -(1 / ((n : ℝ) + 1))} := by
    by_contra! hall : ∀ n : ℕ, (σ.restrict ΓN) {x | g x ≤ -(1 / ((n : ℝ) + 1))} ≤ 0
    have h0 : ∀ n : ℕ, (σ.restrict ΓN) {x | g x ≤ -(1 / ((n : ℝ) + 1))} = 0 :=
      fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    exact hneg_pos.ne' (measure_iUnion_null h0)
  obtain ⟨n, hn_pos⟩ := hex
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let E : Set (EuclideanSpace ℝ (Fin d)) := ΓN ∩ {x | g x ≤ -ε}
  have hE_meas : MeasurableSet E := hΓN.measurableSet.inter
    (measurableSet_le hg_meas.measurable measurable_const)
  have hE_pos : 0 < σ E := by
    rwa [Measure.restrict_apply' hΓN.measurableSet, inter_comm] at hn_pos
  have hE_lt : σ E < ⊤ := measure_lt_top σ E
  have hdiv_ne : σ E / 2 ≠ 0 := (ENNReal.div_pos hE_pos.ne' (by norm_num)).ne'
  obtain ⟨K, hKE, hK_cpt, hEK_lt⟩ :=
    hE_meas.exists_isCompact_sdiff_lt hE_lt.ne hdiv_ne
  have hK_pos : 0 < σ K := by
    have hle : σ E ≤ σ K + σ (E \ K) := by
      calc σ E ≤ σ (K ∪ (E \ K)) := measure_mono fun x hx ↦ by
            by_cases hxK : x ∈ K
            · exact Or.inl hxK
            · exact Or.inr ⟨hx, hxK⟩
        _ ≤ σ K + σ (E \ K) := measure_union_le _ _
    by_contra hK0
    have hKz : σ K = 0 := le_antisymm (not_lt.mp hK0) zero_le
    rw [hKz, zero_add] at hle
    exact (ENNReal.half_lt_self hE_pos.ne' hE_lt.ne).not_ge (hle.trans hEK_lt.le)
  have hK_real_pos : 0 < σ.real K := ENNReal.toReal_pos hK_pos.ne' (measure_lt_top σ K).ne
  have hK_meas : MeasurableSet K := hK_cpt.measurableSet
  have hopen_approx : ∀ m : ℕ, ∃ V : Set (EuclideanSpace ℝ (Fin d)),
      K ⊆ V ∧ IsOpen V ∧ σ (V \ K) < 1 / ((m : ℝ≥0∞) + 1) := fun m ↦ by
    obtain ⟨V, hKV, hVo, _, hVK⟩ := hK_meas.exists_isOpen_sdiff_lt (measure_lt_top σ K).ne
      (ENNReal.div_ne_zero.mpr ⟨one_ne_zero,
        ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩⟩)
    exact ⟨V, hKV, hVo, hVK⟩
  choose V hKV hVo hVK_lt using hopen_approx
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ V m ∩ Γᶜ
  have hUo : ∀ m, IsOpen (U m) := fun m ↦ (hVo m).inter hΓ.isOpen_compl
  have hKU : ∀ m, K ⊆ U m := fun m x hxK ↦
    ⟨hKV m hxK, Set.disjoint_right.mp hdisj (hKE hxK).1⟩
  have hU_lim : Tendsto (fun m ↦ (σ.restrict ΓN) (U m \ K)) atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have hreal := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ENNReal.ofReal_zero] at hreal
      refine hreal.congr fun m ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ ↦ zero_le)
      fun m ↦ ?_
    have hle1 : (σ.restrict ΓN) (U m \ K) ≤ σ (U m \ K) := by
      rw [Measure.restrict_apply' hΓN.measurableSet]
      exact measure_mono inter_subset_left
    have hle2 : σ (U m \ K) ≤ σ (V m \ K) :=
      measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)
    exact (hle1.trans hle2).trans (hVK_lt m).le
  have hlim_abs : Tendsto (fun m ↦ ∫ x in U m \ K, |μ x| ∂(σ.restrict ΓN)) atTop (𝓝 0) :=
    hμ_int.abs.tendsto_setIntegral_nhds_zero hU_lim
  obtain ⟨m, hm⟩ :=
    (hlim_abs.eventually (gt_mem_nhds (by positivity : 0 < ε * σ.real K / 2))).exists
  obtain ⟨ρ, -, hρ_cd, hρ_range, hρ_one, hρ_cpt, hρ_supp, -, -, -⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds (hUo m) (hKU m)
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    { toFun := ρ
      contDiff' := hρ_cd
      hasCompactSupport' := hρ_cpt
      tsupport_subset' := fun _ _ ↦ trivial }
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ (hρ_range (mem_range_self x)).1
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun x ↦ (hρ_range (mem_range_self x)).2
  have hφ_Γ : ∀ x ∈ Γ, φ x = 0 := fun x hxΓ ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (hρ_supp hmem).2 hxΓ
  have hge0 : 0 ≤ ∫ x in ΓN, φ x * μ x ∂σ := hnonneg φ hφ_Γ hφ_nn
  have hφ_int : Integrable (fun x ↦ φ x * μ x) (σ.restrict ΓN) := by
    refine hμ_int.bdd_mul (c := 1) (hρ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]
    exact hφ_le_one x
  have hsplit : (fun x ↦ φ x * μ x) =
      K.indicator (fun x ↦ φ x * μ x) + (U m \ K).indicator (fun x ↦ φ x * μ x) := by
    ext x
    rw [Pi.add_apply]
    by_cases hxK : x ∈ K
    · simp [indicator, hxK]
    · by_cases hxU : x ∈ U m
      · simp [indicator, hxK, hxU]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hρ_supp hmem)
        simp [indicator, hxK, hxU, h0]
  have hK_le : ∫ x in K, φ x * μ x ∂(σ.restrict ΓN) ≤ -ε * σ.real K := by
    have hK_eq : ∫ x in K, φ x * μ x ∂(σ.restrict ΓN) = ∫ x in K, g x ∂(σ.restrict ΓN) := by
      refine setIntegral_congr_ae hK_meas ?_
      filter_upwards [hμg] with x hgx hxK
      have h1 : φ x = 1 := interior_subset (hρ_one hxK)
      rw [h1, one_mul, hgx]
    rw [hK_eq]
    have hg_int : IntegrableOn g K (σ.restrict ΓN) :=
      (hμ_int.congr_fun_ae hμg).integrableOn
    have hle_neg : ∫ x in K, g x ∂(σ.restrict ΓN) ≤ ∫ _ in K, (-ε) ∂(σ.restrict ΓN) :=
      setIntegral_mono_on hg_int integrableOn_const hK_meas
        fun x hxK ↦ (hKE hxK).2
    refine hle_neg.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
      Measure.restrict_apply' hΓN.measurableSet, inter_eq_left.mpr (hKE.trans inter_subset_left)]
    rfl
  have hU_le : ∫ x in U m \ K, φ x * μ x ∂(σ.restrict ΓN) ≤
      ∫ x in U m \ K, |μ x| ∂(σ.restrict ΓN) := by
    refine setIntegral_mono_on (hφ_int.integrableOn) (hμ_int.abs.integrableOn)
      ((hUo m).measurableSet.diff hK_meas) fun x _ ↦ ?_
    calc φ x * μ x ≤ |φ x * μ x| := le_abs_self _
      _ = φ x * |μ x| := by rw [abs_mul, abs_of_nonneg (hφ_nn x)]
      _ ≤ 1 * |μ x| := mul_le_mul_of_nonneg_right (hφ_le_one x) (abs_nonneg _)
      _ = |μ x| := one_mul _
  have hsum_eq : ∫ x in ΓN, φ x * μ x ∂σ =
      ∫ x in K, φ x * μ x ∂(σ.restrict ΓN) + ∫ x in U m \ K, φ x * μ x ∂(σ.restrict ΓN) := by
    have h1 : ∫ x in K, φ x * μ x ∂(σ.restrict ΓN) =
        ∫ x, K.indicator (fun x ↦ φ x * μ x) x ∂(σ.restrict ΓN) :=
      (integral_indicator hK_meas).symm
    have h2 : ∫ x in U m \ K, φ x * μ x ∂(σ.restrict ΓN) =
        ∫ x, (U m \ K).indicator (fun x ↦ φ x * μ x) x ∂(σ.restrict ΓN) :=
      (integral_indicator ((hUo m).measurableSet.diff hK_meas)).symm
    have hadd : (fun x ↦ K.indicator (fun x ↦ φ x * μ x) x +
        (U m \ K).indicator (fun x ↦ φ x * μ x) x) = fun x ↦ φ x * μ x := by
      ext x; exact congr_fun hsplit.symm x
    rw [h1, h2, ← integral_add (hφ_int.indicator hK_meas)
      (hφ_int.indicator ((hUo m).measurableSet.diff hK_meas)), hadd]
  have hneg : ∫ x in ΓN, φ x * μ x ∂σ < 0 := by
    have htot := add_lt_add_of_le_of_lt hK_le (hU_le.trans_lt hm)
    have hpos : 0 < ε * σ.real K := mul_pos hε hK_real_pos
    rw [← hsum_eq] at htot
    linarith
  exact hneg.not_ge hge0

end SurfacePositivity

end EllipticPDE

end

