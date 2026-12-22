/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.Determinant

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Unit Ball Automorphisms: Identities, Classification, and Jacobians

This module develops the algebraic, biholomorphic, and measure-theoretic theory of Rudin's
holomorphic automorphisms `Complex.ballAutomorphism` of the complex unit ball:

* Algebraic and topological identities on any complex inner product space (Rudin, Theorem 2.2.2):
  the inner-product transformation law `Complex.one_sub_inner_ballAutomorphism`, the involutive
  identity `Complex.ballAutomorphism_invol`, the closed-ball defect formula
  `Complex.one_sub_norm_sq_ballAutomorphism_closedBall`, preservation of the unit sphere and closed
  unit ball, continuity on the closed ball, biholomorphicity on the open ball, and unitary
  equivariance `Complex.ballAutomorphism_linearIsometryEquiv`.
* Complete classification of biholomorphic automorphisms of the finite-dimensional open unit ball
  `Complex.exists_linearIsometryEquiv_comp_ballAutomorphism` via Cartan rigidity.
* Exact real Jacobian determinant `Complex.abs_det_fderiv_real_ballAutomorphism` on
  `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`), change-of-variables formulas for the normalized ball volume
  measure `Complex.unitBallVolume`, pushforward of the normalized unit sphere measure
  `Complex.unitSphereMeasure` under `Complex.sphereBallAutomorphism`, and change-of-variables
  formulas on the unit sphere (Rudin, Theorem 2.2.6; Zhu, Theorem 1.12).

## Main declarations

* `Complex.one_sub_inner_ballAutomorphism_self`, `Complex.ballAutomorphism_invol`,
  `Complex.one_sub_inner_ballAutomorphism`, `Complex.one_sub_norm_sq_ballAutomorphism_closedBall`,
  `Complex.norm_ballAutomorphism_eq_one_of_norm_eq_one`,
  `Complex.mapsTo_ballAutomorphism_closedBall`, `Complex.continuousOn_ballAutomorphism_closedBall`,
  `Complex.isBiholomorphicOn_ballAutomorphism`, `Complex.ballAutomorphism_linearIsometryEquiv`,
  `Complex.exists_linearIsometryEquiv_comp_ballAutomorphism`.
* `Complex.abs_det_fderiv_real_ballAutomorphism`,
  `Complex.lintegral_unitBallVolume_comp_ballAutomorphism`,
  `Complex.integral_unitBallVolume_comp_ballAutomorphism`.
* `Complex.sphereBallAutomorphism`, `Complex.sphereBallAutomorphism_coe`,
  `Complex.map_unitSphereMeasure_sphereBallAutomorphism`,
  `Complex.lintegral_unitSphereMeasure_comp_ballAutomorphism`,
  `Complex.integral_unitSphereMeasure_comp_ballAutomorphism`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace Complex

/-! ### Algebraic and topological identities for `Complex.ballAutomorphism` -/

section AlgebraicIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma one_sub_inner_ne_zero_closed {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ⟪a, z⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ‖⟪a, z⟫_ℂ‖ = 1 := by
    have : ⟪a, z⟫_ℂ = 1 := (sub_eq_zero.mp h).symm
    simp [this]
  have hle : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma one_sub_inner_ne_zero_closed_symm {a w : E} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ⟪w, a⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ‖⟪w, a⟫_ℂ‖ = 1 := by
    have : ⟪w, a⟫_ℂ = 1 := (sub_eq_zero.mp h).symm
    simp [this]
  have hle : ‖⟪w, a⟫_ℂ‖ ≤ ‖w‖ * ‖a‖ := norm_inner_le_norm w a
  nlinarith [norm_nonneg a, norm_nonneg w]

private lemma inner_self_sub_ballProjCLM_eq_zero (a z : E) :
    ⟪a, z - ballProjCLM a z⟫_ℂ = 0 := by
  simpa only [ballProjCLM_self] using inner_ballProjCLM_sub a a z

private lemma inner_self_ballProjCLM (a z : E) :
    ⟪a, ballProjCLM a z⟫_ℂ = ⟪a, z⟫_ℂ := by
  have h := inner_self_sub_ballProjCLM_eq_zero a z
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

private lemma inner_ballProjCLM_self (a w : E) :
    ⟪ballProjCLM a w, a⟫_ℂ = ⟪w, a⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (inner_self_ballProjCLM a w)
  simpa only [inner_conj_symm] using h

private lemma norm_sq_smul_ballProjCLM (a z : E) :
    ((‖a‖ ^ 2 : ℝ) : ℂ) • ballProjCLM a z = ⟪a, z⟫_ℂ • a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    rw [ballProjCLM_apply, smul_smul, ← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]

private lemma norm_sq_mul_inner_ballProjCLM (a w z : E) :
    ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪ballProjCLM a w, ballProjCLM a z⟫_ℂ = ⟪w, a⟫_ℂ * ⟪a, z⟫_ℂ := by
  rw [← inner_smul_right, norm_sq_smul_ballProjCLM, inner_smul_right, inner_ballProjCLM_self,
    mul_comm]

/-- **Inner-product identity at the base point** (Rudin, Theorem 2.2.2(i)):
`1 - ⟪a, φ_a(z)⟫ = (1 - ‖a‖²) / (1 - ⟪a, z⟫)` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_sub_inner_ballAutomorphism_self {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ⟪a, ballAutomorphism a z⟫_ℂ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪a, z⟫_ℂ) := by
  have hden : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_closed ha hz
  have hinner :
      ⟪a, ballAutomorphism a z⟫_ℂ =
        (1 - ⟪a, z⟫_ℂ)⁻¹ * (((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ) := by
    rw [ballAutomorphism_def, inner_smul_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_ballProjCLM,
      inner_self_sub_ballProjCLM_eq_zero, mul_zero, sub_zero, Complex.ofReal_pow]
    rfl
  rw [hinner, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp [hden]
  ring

/-- **Involutive property of `Complex.ballAutomorphism`** (Rudin, Theorem 2.2.2(iv)):
`φ_a(φ_a(z)) = z` for all `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem ballAutomorphism_invol {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ballAutomorphism a (ballAutomorphism a z) = z := by
  have hden : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_closed ha hz
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_sq : (s : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1a_pos.le]
  set w : E := ballAutomorphism a z
  have hPw : ballProjCLM a w = (1 - ⟪a, z⟫_ℂ)⁻¹ • (a - ballProjCLM a z) := by
    simp only [w, ballAutomorphism_def, map_smul, map_sub, ballProjCLM_self, ballProjCLM_idem,
      sub_self, smul_zero, sub_zero]
  have hQw : w - ballProjCLM a w =
      -((1 - ⟪a, z⟫_ℂ)⁻¹ * (s : ℂ)) • (z - ballProjCLM a z) := by
    rw [hPw]
    simp only [w, ballAutomorphism_def, s]
    module
  have ha_sub_Pw :
      a - ballProjCLM a w =
        ((1 - ⟪a, z⟫_ℂ)⁻¹ * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) • ballProjCLM a z := by
    rw [hPw]
    apply smul_right_injective E hden
    dsimp only
    have hmul :
        (1 - ⟪a, z⟫_ℂ) • (a - (1 - ⟪a, z⟫_ℂ)⁻¹ • (a - ballProjCLM a z)) =
          ballProjCLM a z - ⟪a, z⟫_ℂ • a := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hden, one_smul, sub_smul, one_smul]
      abel
    rw [hmul, ← norm_sq_smul_ballProjCLM a z, smul_smul, ← mul_assoc, mul_inv_cancel₀ hden,
      one_mul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hnum :
      a - ballProjCLM a w - (s : ℂ) • (w - ballProjCLM a w) =
        ((1 - ⟪a, z⟫_ℂ)⁻¹ * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) • z := by
    rw [ha_sub_Pw, hQw, neg_smul, smul_neg, sub_neg_eq_add, smul_smul]
    have hcoeff : (s : ℂ) * ((1 - ⟪a, z⟫_ℂ)⁻¹ * (s : ℂ)) =
        (1 - ⟪a, z⟫_ℂ)⁻¹ * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hs_sq]; ring
    rw [hcoeff, ← smul_add, add_sub_cancel]
  rw [ballAutomorphism_def, one_sub_inner_ballAutomorphism_self ha hz, hnum, smul_smul]
  have hcancel :
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪a, z⟫_ℂ))⁻¹ *
        ((1 - ⟪a, z⟫_ℂ)⁻¹ * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    field_simp [hden, h1a_ne]
  rw [hcancel, one_smul]

/-- **General inner-product identity for `Complex.ballAutomorphism`** (Rudin, Theorem 2.2.2(ii)):
`1 - ⟪φ_a(w), φ_a(z)⟫ = (1 - ‖a‖²)(1 - ⟪w, z⟫) / ((1 - ⟪w, a⟫)(1 - ⟪a, z⟫))` for `‖a‖ < 1`
and `‖w‖, ‖z‖ ≤ 1`. -/
theorem one_sub_inner_ballAutomorphism {a w z : E} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    1 - ⟪ballAutomorphism a w, ballAutomorphism a z⟫_ℂ =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ⟪w, z⟫_ℂ) / ((1 - ⟪w, a⟫_ℂ) * (1 - ⟪a, z⟫_ℂ)) := by
  have hdw : 1 - ⟪w, a⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_closed_symm ha hw
  have hdz : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_closed ha hz
  have h1a_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_sq : (s : ℂ) * (s : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt h1a_nn]
  have hstar_dw : starRingEnd ℂ (1 - ⟪a, w⟫_ℂ)⁻¹ = (1 - ⟪w, a⟫_ℂ)⁻¹ := by
    rw [map_inv₀, map_sub, map_one, inner_conj_symm]
  have hortho1 : ⟪a - ballProjCLM a w, z - ballProjCLM a z⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_self_sub_ballProjCLM_eq_zero, inner_ballProjCLM_sub, sub_self]
  have hortho2 : ⟪w - ballProjCLM a w, a - ballProjCLM a z⟫_ℂ = 0 := by
    have h := congrArg (starRingEnd ℂ) (show ⟪a - ballProjCLM a z, w - ballProjCLM a w⟫_ℂ = 0 by
      rw [inner_sub_left, inner_self_sub_ballProjCLM_eq_zero, inner_ballProjCLM_sub, sub_self])
    simpa only [inner_conj_symm, map_zero] using h
  have hpart1 :
      ⟪a - ballProjCLM a w, a - ballProjCLM a z - (s : ℂ) • (z - ballProjCLM a z)⟫_ℂ =
        ((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ - ⟪w, a⟫_ℂ + ⟪ballProjCLM a w, ballProjCLM a z⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, hortho1, mul_zero, sub_zero,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K, inner_self_ballProjCLM, inner_ballProjCLM_self,
      Complex.ofReal_pow]
    change (‖a‖ : ℂ) ^ 2 - ⟪a, z⟫_ℂ - (⟪w, a⟫_ℂ - ⟪ballProjCLM a w, ballProjCLM a z⟫_ℂ) =
      (‖a‖ : ℂ) ^ 2 - ⟪a, z⟫_ℂ - ⟪w, a⟫_ℂ + ⟪ballProjCLM a w, ballProjCLM a z⟫_ℂ
    ring
  have hpart2 :
      ⟪(s : ℂ) • (w - ballProjCLM a w),
          a - ballProjCLM a z - (s : ℂ) • (z - ballProjCLM a z)⟫_ℂ =
        -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (⟪w, z⟫_ℂ - ⟪ballProjCLM a w, ballProjCLM a z⟫_ℂ) := by
    rw [inner_smul_left, inner_sub_right, hortho2, inner_smul_right, zero_sub, mul_neg,
      Complex.conj_ofReal, ← mul_assoc, hs_sq, inner_sub_ballProjCLM_sub, neg_mul]
  have hnum_inner :
      ⟪a - ballProjCLM a w - (s : ℂ) • (w - ballProjCLM a w),
        a - ballProjCLM a z - (s : ℂ) • (z - ballProjCLM a z)⟫_ℂ =
      ((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ - ⟪w, a⟫_ℂ +
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ⟪w, z⟫_ℂ + ⟪w, a⟫_ℂ * ⟪a, z⟫_ℂ := by
    rw [inner_sub_left, hpart1, hpart2]
    have hP := norm_sq_mul_inner_ballProjCLM a w z
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hP
  have hinner :
      ⟪ballAutomorphism a w, ballAutomorphism a z⟫_ℂ =
        (1 - ⟪w, a⟫_ℂ)⁻¹ * (1 - ⟪a, z⟫_ℂ)⁻¹ *
          (((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ - ⟪w, a⟫_ℂ +
            ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ⟪w, z⟫_ℂ + ⟪w, a⟫_ℂ * ⟪a, z⟫_ℂ) := by
    rw [ballAutomorphism_def, ballAutomorphism_def, inner_smul_left, inner_smul_right, hstar_dw,
      hnum_inner, ← mul_assoc]
  rw [hinner, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hdw, hdz]
  ring

/-- **Closed-ball Möbius defect identity** (Rudin, Theorem 2.2.2(iii)):
`1 - ‖φ_a(z)‖² = (1 - ‖a‖²)(1 - ‖z‖²) / ‖1 - ⟪a, z⟫‖²` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_sub_norm_sq_ballAutomorphism_closedBall {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖ballAutomorphism a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by
  have h := one_sub_inner_ballAutomorphism ha hz hz
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hden : (1 - ⟪z, a⟫_ℂ) * (1 - ⟪a, z⟫_ℂ) = ((‖1 - ⟪a, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : 1 - ⟪z, a⟫_ℂ = starRingEnd ℂ (1 - ⟪a, z⟫_ℂ) := by
      rw [map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.conj_mul', Complex.ofReal_pow]
  rw [hden] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow] using h)

/-- `Complex.ballAutomorphism a` preserves the unit sphere whenever `‖a‖ < 1`. -/
theorem norm_ballAutomorphism_eq_one_of_norm_eq_one {a ξ : E} (ha : ‖a‖ < 1) (hξ : ‖ξ‖ = 1) :
    ‖ballAutomorphism a ξ‖ = 1 := by
  have h := one_sub_norm_sq_ballAutomorphism_closedBall ha hξ.le
  rw [hξ, one_pow, sub_self, mul_zero, zero_div] at h
  nlinarith [norm_nonneg (ballAutomorphism a ξ)]

/-- `Complex.ballAutomorphism a` maps the closed unit ball into itself whenever `‖a‖ < 1`. -/
theorem mapsTo_ballAutomorphism_closedBall {a : E} (ha : ‖a‖ < 1) :
    MapsTo (ballAutomorphism a) (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  have h := one_sub_norm_sq_ballAutomorphism_closedBall ha hz
  have hnn : 0 ≤ 1 - ‖ballAutomorphism a z‖ ^ 2 := by
    rw [h]
    have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  nlinarith [norm_nonneg (ballAutomorphism a z)]

/-- `Complex.ballAutomorphism a` is continuous on the closed unit ball whenever `‖a‖ < 1`. -/
theorem continuousOn_ballAutomorphism_closedBall {a : E} (ha : ‖a‖ < 1) :
    ContinuousOn (ballAutomorphism a) (closedBall (0 : E) 1) := by
  have hden : ContinuousOn (fun z : E ↦ (1 - ⟪a, z⟫_ℂ)⁻¹) (closedBall (0 : E) 1) := by
    refine ContinuousOn.inv₀ ?_ fun z hz ↦
      one_sub_inner_ne_zero_closed ha (mem_closedBall_zero_iff.mp hz)
    exact (continuous_const.sub (continuous_const.inner continuous_id)).continuousOn
  have hnum : ContinuousOn
      (fun z : E ↦ a - ballProjCLM a z -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - ballProjCLM a z))
      (closedBall (0 : E) 1) := by
    have h1 : Continuous (fun z : E ↦ a - ballProjCLM a z) :=
      continuous_const.sub (ballProjCLM a).continuous
    have h2 : Continuous (fun z : E ↦ (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - ballProjCLM a z)) :=
      (continuous_id.sub (ballProjCLM a).continuous).const_smul _
    exact (h1.sub h2).continuousOn
  exact (hden.smul hnum).congr fun z _ ↦ ballAutomorphism_def a z

/-- `Complex.ballAutomorphism a` is a biholomorphism of the open unit ball onto itself. -/
theorem isBiholomorphicOn_ballAutomorphism {a : E} (ha : a ∈ ball (0 : E) 1) :
    IsBiholomorphicOn (ballAutomorphism a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hinv : LeftInvOn (ballAutomorphism a) (ballAutomorphism a) (ball (0 : E) 1) :=
    fun z hz ↦ ballAutomorphism_invol ha' (mem_ball_zero_iff.mp hz).le
  exact IsBiholomorphicOn.of_inv (differentiableOn_ballAutomorphism ha)
    (differentiableOn_ballAutomorphism ha) (mapsTo_ballAutomorphism ha)
    (mapsTo_ballAutomorphism ha) hinv hinv

/-- **Unitary equivariance of `Complex.ballAutomorphism`**: every complex linear isometry
equivalence conjugates `φ_a` to `φ_{U a}`. -/
theorem ballAutomorphism_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] E) (a z : E) :
    U (ballAutomorphism a z) = ballAutomorphism (U a) (U z) := by
  have hP : U (ballProjCLM a z) = ballProjCLM (U a) (U z) := by
    rw [ballProjCLM_apply, ballProjCLM_apply, map_smul, U.norm_map, U.inner_map_map]
  simp only [ballAutomorphism_def, map_smul, map_sub, U.norm_map, U.inner_map_map, hP]

/-- **Classification of automorphisms of the finite-dimensional complex unit ball**
(Rudin, Theorem 2.2.5): every biholomorphic self-map of `ball (0 : E) 1` on a finite-dimensional
complex inner product space has the form `z ↦ U (ballAutomorphism b z)` for some unitary
`U : E ≃ₗᵢ[ℂ] E` and `b ∈ ball (0 : E) 1`. -/
theorem exists_linearIsometryEquiv_comp_ballAutomorphism [FiniteDimensional ℂ E]
    {φ : E → E} (hφ : IsBiholomorphicOn φ (ball (0 : E) 1) (ball (0 : E) 1)) :
    ∃ (U : E ≃ₗᵢ[ℂ] E) (b : E), b ∈ ball (0 : E) 1 ∧
      ∀ z ∈ ball (0 : E) 1, φ z = U (ballAutomorphism b z) := by
  obtain ⟨hφ_diff, hφ_bij, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨ψ, hψ, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hψ_diff, hψ_bij, -⟩ := isBiholomorphicOn_iff.mp hψ
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  set b : E := ψ 0
  have hb : b ∈ ball (0 : E) 1 := hψ_bij.mapsTo h0
  have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  let g : E → E := φ ∘ ballAutomorphism b
  let g_inv : E → E := ballAutomorphism b ∘ ψ
  have hg_maps : MapsTo g (ball (0 : E) 1) (ball (0 : E) 1) :=
    hφ_bij.mapsTo.comp (mapsTo_ballAutomorphism hb)
  have hg_inv_maps : MapsTo g_inv (ball (0 : E) 1) (ball (0 : E) 1) :=
    (mapsTo_ballAutomorphism hb).comp hψ_bij.mapsTo
  have hg_diff : DifferentiableOn ℂ g (ball (0 : E) 1) :=
    hφ_diff.comp (differentiableOn_ballAutomorphism hb) (mapsTo_ballAutomorphism hb)
  have hg_inv_diff : DifferentiableOn ℂ g_inv (ball (0 : E) 1) :=
    (differentiableOn_ballAutomorphism hb).comp hψ_diff hψ_bij.mapsTo
  have hg_left : LeftInvOn g_inv g (ball (0 : E) 1) := fun z hz ↦ by
    simp only [g, g_inv, Function.comp_apply,
      hleft (mapsTo_ballAutomorphism hb hz),
      ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hz).le]
  have hg_right : RightInvOn g_inv g (ball (0 : E) 1) := fun w hw ↦ by
    simp only [g, g_inv, Function.comp_apply,
      ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp (hψ_bij.mapsTo hw)).le]
    exact hright hw
  let e : PartialBiholomorphism E E :=
    PartialBiholomorphism.mkOfOpen g g_inv (ball (0 : E) 1) (ball (0 : E) 1)
      isOpen_ball isOpen_ball hg_maps hg_inv_maps hg_left hg_right hg_diff hg_inv_diff
  have he_src : e.source = ball (0 : E) 1 := PartialBiholomorphism.mkOfOpen_source ..
  have he_tgt : e.target = ball (0 : E) 1 := PartialBiholomorphism.mkOfOpen_target ..
  have he0 : e 0 = 0 := by
    rw [PartialBiholomorphism.mkOfOpen_apply]
    change φ (ballAutomorphism b 0) = 0
    rw [ballAutomorphism_zero]
    exact hright h0
  let U : E ≃ₗᵢ[ℂ] E :=
    ballOriginLinearIsometryEquivOfFiniteDimensional e he_src he_tgt he0
  have hlin := (ball_automorphism_eq_fderiv_and_norm_of_finiteDimensional e he_src he_tgt he0).1
  refine ⟨U, b, hb, fun z hz ↦ ?_⟩
  have hbz : ballAutomorphism b z ∈ ball (0 : E) 1 := mapsTo_ballAutomorphism hb hz
  have he_eq := hlin (ballAutomorphism b z) hbz
  have hU_eq : U (ballAutomorphism b z) = fderiv ℂ e 0 (ballAutomorphism b z) :=
    ballOriginLinearIsometryEquivOfFiniteDimensional_apply e he_src he_tgt he0 _
  have he_app : e (ballAutomorphism b z) = φ (ballAutomorphism b (ballAutomorphism b z)) :=
    PartialBiholomorphism.mkOfOpen_apply ..
  rw [hU_eq, ← he_eq, he_app, ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hz).le]

end AlgebraicIdentities

/-! ### Real Jacobian determinant and change of variables on `B_n` -/

section BallJacobian

private lemma hasFDerivAt_ballAutomorphism_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a z : E} (hden : 1 - ⟪a, z⟫_ℂ ≠ 0) :
    HasFDerivAt (ballAutomorphism a)
      ((1 - ⟪a, z⟫_ℂ)⁻¹ •
          (-ballProjCLM a -
            (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM a)) +
        ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - ⟪a, z⟫_ℂ) ^ 2)⁻¹)).comp
          (-innerSL ℂ a)).smulRight
          (a - ballProjCLM a z - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - ballProjCLM a z))) z := by
  have hD : HasFDerivAt (fun x ↦ 1 - ⟪a, x⟫_ℂ) (-innerSL ℂ a) z := by
    have h : HasFDerivAt (fun x ↦ 1 - innerSL ℂ a x) (-innerSL ℂ a) z :=
      ((innerSL ℂ a).hasFDerivAt (x := z)).const_sub (1 : ℂ)
    simpa only [innerSL_apply_apply] using h
  have hDinv : HasFDerivAt (fun x ↦ (1 - ⟪a, x⟫_ℂ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - ⟪a, z⟫_ℂ) ^ 2)⁻¹)).comp (-innerSL ℂ a)) z :=
    (hasFDerivAt_inv hden).comp z hD
  have hN : HasFDerivAt
      (fun x ↦ a - ballProjCLM a x - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (x - ballProjCLM a x))
      (-ballProjCLM a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM a)) z := by
    have h1 : HasFDerivAt (fun x ↦ a - ballProjCLM a x) (-ballProjCLM a) z :=
      (ballProjCLM a).hasFDerivAt.const_sub a
    have h2 : HasFDerivAt (fun x ↦ (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (x - ballProjCLM a x))
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM a)) z :=
      ((hasFDerivAt_id z).fun_sub (ballProjCLM a).hasFDerivAt).const_smul _
    exact h1.fun_sub h2
  exact hDinv.fun_smul hN

private lemma hasFDerivAt_ballAutomorphism_at_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a : E) :
    HasFDerivAt (ballAutomorphism a)
      (-(1 - ‖a‖ ^ 2 : ℝ) • ballProjCLM a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM a)) 0 := by
  have haux := hasFDerivAt_ballAutomorphism_of_ne_zero (a := a) (z := 0) (by simp)
  refine haux.congr_fderiv ?_
  ext v
  simp only [inner_zero_right, sub_zero, inv_one, one_smul, map_zero, smul_zero,
    one_pow, add_apply, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, smul_eq_mul, mul_neg, neg_neg, mul_one,
    ← norm_sq_smul_ballProjCLM a v, ← Complex.coe_smul]
  module

private lemma fderiv_real_eq_restrictScalars_fderiv_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → E} {z : E} (hf : DifferentiableAt ℂ f z) :
    fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
  (hf.hasFDerivAt.restrictScalars ℝ).fderiv

private lemma det_fderiv_real_ballAutomorphism_zero_axis {n : ℕ} [NeZero n] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (fderiv ℝ (ballAutomorphism ((r : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ))) 0).det =
      (1 - r ^ 2) ^ (n + 1) := by
  set ob := EuclideanSpace.basisFun (Fin n) ℂ
  set e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single 0 1
  set a : EuclideanSpace ℂ (Fin n) := (r : ℂ) • e₀
  have he₀_ob : e₀ = ob 0 := by simp [e₀, ob, EuclideanSpace.basisFun_apply]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have ha_norm : ‖a‖ = r := by
    simp [a, norm_smul, he₀_norm, Real.norm_of_nonneg hr0]
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - r ^ 2)
  set T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    -(1 - ‖a‖ ^ 2 : ℝ) • ballProjCLM a -
      (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) •
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - ballProjCLM a)
  have hT_fderiv : fderiv ℂ (ballAutomorphism a) 0 = T :=
    (hasFDerivAt_ballAutomorphism_at_zero a).fderiv
  have hdiff : DifferentiableAt ℂ (ballAutomorphism a) 0 :=
    (hasFDerivAt_ballAutomorphism_at_zero a).differentiableAt
  rw [fderiv_real_eq_restrictScalars_fderiv_complex hdiff, hT_fderiv]
  change ((T.toLinearMap).restrictScalars ℝ).det = (1 - r ^ 2) ^ (n + 1)
  rw [LinearMap.det_restrictScalars_eq_normSq]
  set b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := ob.toBasis
  let d : Fin n → ℂ := fun i ↦ if i = 0 then -((1 - r ^ 2 : ℝ) : ℂ) else -(s : ℂ)
  have hTb : ∀ i : Fin n, T (b i) = d i • b i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hbi : b 0 = e₀ := he₀_ob.symm
      by_cases hr : r = 0
      · subst hr
        have ha0 : a = 0 := by simp [a]
        simp [T, d, ha0, s]
      · have hPa : ballProjCLM a e₀ = e₀ := by
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
          rw [ballProjCLM_apply, ha_norm]
          have hinner : ⟪a, e₀⟫_ℂ = (r : ℂ) := by
            dsimp only [a]
            rw [inner_smul_left, inner_self_eq_norm_sq_to_K, he₀_norm]
            simp
          rw [hinner, smul_smul]
          have hcoeff : (((r ^ 2 : ℝ) : ℂ)⁻¹ * (r : ℂ)) * (r : ℂ) = 1 := by
            rw [Complex.ofReal_pow]; field_simp [hrc]
          rw [hcoeff, one_smul]
        simp only [T, d, ↓reduceIte, hbi, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          hPa, sub_self, smul_zero, sub_zero, ha_norm, ← Complex.coe_smul, Complex.ofReal_neg]
    · have hinner : ⟪a, b i⟫_ℂ = 0 := by
        change ⟪(r : ℂ) • e₀, ob i⟫_ℂ = 0
        rw [he₀_ob, inner_smul_left, ob.orthonormal.2 (Ne.symm hi), mul_zero]
      have hP : ballProjCLM a (b i) = 0 := by
        rw [ballProjCLM_apply, hinner, mul_zero, zero_smul]
      simp only [T, d, hi, ↓reduceIte, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.id_apply, hP, smul_zero, neg_zero, sub_zero, zero_sub, ha_norm, s,
        neg_smul]
  have hmat : LinearMap.toMatrix b b T.toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hTb j, map_smul,
      smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet_C : T.toLinearMap.det = (-((1 - r ^ 2 : ℝ) : ℂ)) * (-(s : ℂ)) ^ (n - 1) := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (0 : Fin n))]
    have hprod :
        ∏ i ∈ Finset.univ.erase (0 : Fin n), d i = (-(s : ℂ)) ^ (n - 1) := by
      have hcongr :
          ∏ i ∈ Finset.univ.erase (0 : Fin n), d i =
            ∏ _i ∈ Finset.univ.erase (0 : Fin n), (-(s : ℂ)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [d, Finset.ne_of_mem_erase hi]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    simp [d]
  rw [hdet_C, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_neg,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hs_mul : s * s = 1 - r ^ 2 := by rw [← sq, Real.sq_sqrt h1r_pos.le]
  have hsq : (1 - r ^ 2) * (1 - r ^ 2) = (1 - r ^ 2) ^ 2 := (sq _).symm
  rw [hs_mul, hsq, ← pow_add]
  congr 1
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  omega

private lemma det_fderiv_real_ballAutomorphism_zero {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (fderiv ℝ (ballAutomorphism a) 0).det = (1 - ‖a‖ ^ 2) ^ (n + 1) := by
  obtain ⟨U, hUa⟩ := exists_linearIsometryEquiv_map_eq_norm_smul_single a
  set a₀ : EuclideanSpace ℂ (Fin n) := (‖a‖ : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)
  have hconj : ballAutomorphism a = fun z ↦ U.symm (ballAutomorphism a₀ (U z)) := by
    funext z
    have h := ballAutomorphism_linearIsometryEquiv U a z
    rw [hUa] at h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using congrArg U.symm h
  have hdiff_a₀ : DifferentiableAt ℂ (ballAutomorphism a₀) 0 :=
    (hasFDerivAt_ballAutomorphism_at_zero a₀).differentiableAt
  have hchain : HasFDerivAt (ballAutomorphism a)
      ((U.symm.toContinuousLinearMap.comp (fderiv ℂ (ballAutomorphism a₀) 0)).comp
        U.toContinuousLinearMap) 0 := by
    rw [hconj]
    have h1 : HasFDerivAt (ballAutomorphism a₀) (fderiv ℂ (ballAutomorphism a₀) 0) (U 0) := by
      simpa only [map_zero] using hdiff_a₀.hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ ballAutomorphism a₀ (U z))
        ((fderiv ℂ (ballAutomorphism a₀) 0).comp U.toContinuousLinearMap) 0 :=
      h1.comp 0 U.toContinuousLinearMap.hasFDerivAt
    exact U.symm.toContinuousLinearMap.hasFDerivAt.comp 0 h2
  have hdiff_a : DifferentiableAt ℂ (ballAutomorphism a) 0 := hchain.differentiableAt
  rw [fderiv_real_eq_restrictScalars_fderiv_complex hdiff_a, hchain.fderiv]
  change ((((U.symm.toContinuousLinearMap.comp (fderiv ℂ (ballAutomorphism a₀) 0)).comp
      U.toContinuousLinearMap).toLinearMap).restrictScalars ℝ).det = (1 - ‖a‖ ^ 2) ^ (n + 1)
  rw [LinearMap.det_restrictScalars_eq_normSq]
  have hdet_C :
      ((U.symm.toContinuousLinearMap.comp (fderiv ℂ (ballAutomorphism a₀) 0)).comp
        U.toContinuousLinearMap).toLinearMap.det =
        (fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap.det := by
    have hdecomp :
        ((U.symm.toContinuousLinearMap.comp (fderiv ℂ (ballAutomorphism a₀) 0)).comp
          U.toContinuousLinearMap).toLinearMap =
          (U.symm.toLinearEquiv.toLinearMap.comp
            (fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap).comp
            U.toLinearEquiv.toLinearMap := by
      ext x; rfl
    rw [hdecomp, LinearMap.det_comp, LinearMap.det_comp]
    have hUU : U.symm.toLinearEquiv.toLinearMap.det * U.toLinearEquiv.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp :
          U.symm.toLinearEquiv.toLinearMap.comp U.toLinearEquiv.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    calc
      U.symm.toLinearEquiv.toLinearMap.det *
          (fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap.det *
          U.toLinearEquiv.toLinearMap.det
          = (U.symm.toLinearEquiv.toLinearMap.det * U.toLinearEquiv.toLinearMap.det) *
              (fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap.det := by ring
      _ = (fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap.det := by rw [hUU, one_mul]
  rw [hdet_C, ← LinearMap.det_restrictScalars_eq_normSq]
  have hreal_a₀ :
      (((fderiv ℂ (ballAutomorphism a₀) 0).toLinearMap).restrictScalars ℝ).det =
        (fderiv ℝ (ballAutomorphism a₀) 0).det := by
    rw [fderiv_real_eq_restrictScalars_fderiv_complex hdiff_a₀]
    rfl
  rw [hreal_a₀]
  exact det_fderiv_real_ballAutomorphism_zero_axis (norm_nonneg a) (mem_ball_zero_iff.mp ha)

private lemma normSq_det_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    Complex.normSq U.toLinearEquiv.toLinearMap.det = 1 := by
  set ob := EuclideanSpace.basisFun (Fin n) ℂ
  set b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := ob.toBasis
  set M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b U.toLinearEquiv.toLinearMap
  have hM_unitary : Mᴴ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcoeff : ∀ k l : Fin n, M k l = U (b l) k := fun k l ↦ by
      change (LinearMap.toMatrix b b U.toLinearEquiv.toLinearMap) k l = U (b l) k
      rw [LinearMap.toMatrix_apply]
      change ob.repr (U (b l)) k = U (b l) k
      simp [ob]
    have hsum : ∑ k : Fin n, Mᴴ i k * M k j = ⟪U (b i), U (b j)⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_apply, hcoeff k i, hcoeff k j, RCLike.inner_apply, mul_comm]
      rfl
    rw [hsum, U.inner_map_map]
    change ⟪ob i, ob j⟫_ℂ = _
    by_cases hij : i = j
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, ob.orthonormal.1 i]
      simp
    · rw [ob.orthonormal.2 hij]
      simp [hij]
  have hdet_mul : M.det * starRingEnd ℂ M.det = 1 := by
    change M.det * star M.det = 1
    rw [mul_comm, ← Matrix.det_conjTranspose, ← Matrix.det_mul, hM_unitary, Matrix.det_one]
  have hdet_eq : U.toLinearEquiv.toLinearMap.det = M.det := (LinearMap.det_toMatrix b _).symm
  rw [hdet_eq]
  rw [Complex.mul_conj] at hdet_mul
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hdet_mul)

private lemma det_fderiv_real_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (U.toContinuousLinearMap.restrictScalars ℝ).det = 1 := by
  change (U.toLinearEquiv.toLinearMap.restrictScalars ℝ).det = 1
  rw [LinearMap.det_restrictScalars_eq_normSq, normSq_det_linearIsometryEquiv]

/-- **Real Jacobian determinant of `Complex.ballAutomorphism`** (Rudin, Theorem 2.2.6):
for `n ≥ 1` and `a, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1`,
`|(fderiv ℝ (ballAutomorphism a) z).det| = ((1 - ‖a‖²) / ‖1 - ⟪a, z⟫‖²) ^ (n + 1)`. -/
theorem abs_det_fderiv_real_ballAutomorphism {n : ℕ} [NeZero n]
    {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    |(fderiv ℝ (ballAutomorphism a) z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (n + 1) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ ball 0 1 := mem_ball_self zero_lt_one
  set b : EuclideanSpace ℂ (Fin n) := ballAutomorphism a z
  have hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mapsTo_ballAutomorphism ha hz
  have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  let ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    ballAutomorphism b ∘ ballAutomorphism a ∘ ballAutomorphism z
  let ψ_inv : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    ballAutomorphism z ∘ ballAutomorphism a ∘ ballAutomorphism b
  have hψ_bihol : IsBiholomorphicOn ψ (ball 0 1) (ball 0 1) :=
    (isBiholomorphicOn_ballAutomorphism hb).comp
      ((isBiholomorphicOn_ballAutomorphism ha).comp (isBiholomorphicOn_ballAutomorphism hz))
  have hψ_inv_bihol : IsBiholomorphicOn ψ_inv (ball 0 1) (ball 0 1) :=
    (isBiholomorphicOn_ballAutomorphism hz).comp
      ((isBiholomorphicOn_ballAutomorphism ha).comp (isBiholomorphicOn_ballAutomorphism hb))
  obtain ⟨hψ_diff, hψ_bij, -⟩ := isBiholomorphicOn_iff.mp hψ_bihol
  obtain ⟨hψi_diff, hψi_bij, -⟩ := isBiholomorphicOn_iff.mp hψ_inv_bihol
  have hψ_left : LeftInvOn ψ_inv ψ (ball 0 1) := fun w hw ↦ by
    have hw1 : ballAutomorphism z w ∈ ball 0 1 := mapsTo_ballAutomorphism hz hw
    have hw2 : ballAutomorphism a (ballAutomorphism z w) ∈ ball 0 1 :=
      mapsTo_ballAutomorphism ha hw1
    simp only [ψ, ψ_inv, Function.comp_apply,
      ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hw2).le,
      ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hw1).le,
      ballAutomorphism_invol hz_norm (mem_ball_zero_iff.mp hw).le]
  have hψ_right : RightInvOn ψ_inv ψ (ball 0 1) := fun w hw ↦ by
    have hw1 : ballAutomorphism b w ∈ ball 0 1 := mapsTo_ballAutomorphism hb hw
    have hw2 : ballAutomorphism a (ballAutomorphism b w) ∈ ball 0 1 :=
      mapsTo_ballAutomorphism ha hw1
    simp only [ψ, ψ_inv, Function.comp_apply,
      ballAutomorphism_invol hz_norm (mem_ball_zero_iff.mp hw2).le,
      ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hw1).le,
      ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hw).le]
  let e : PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
    PartialBiholomorphism.mkOfOpen ψ ψ_inv (ball 0 1) (ball 0 1) isOpen_ball isOpen_ball
      hψ_bij.mapsTo hψi_bij.mapsTo hψ_left hψ_right hψ_diff hψi_diff
  have he_src : e.source = ball 0 1 := PartialBiholomorphism.mkOfOpen_source ..
  have he_tgt : e.target = ball 0 1 := PartialBiholomorphism.mkOfOpen_target ..
  have he0 : e 0 = 0 := by
    rw [PartialBiholomorphism.mkOfOpen_apply]
    simp [ψ, b]
  let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    ballOriginLinearIsometryEquivOfFiniteDimensional e he_src he_tgt he0
  have hψ_eq_U : ψ =ᶠ[𝓝 0] U := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    have hlin := (ball_automorphism_eq_fderiv_and_norm_of_finiteDimensional
      e he_src he_tgt he0).1 w hw
    have hU := ballOriginLinearIsometryEquivOfFiniteDimensional_apply e he_src he_tgt he0 w
    have hew : e w = ψ w := PartialBiholomorphism.mkOfOpen_apply ..
    rw [← hew, hlin, ← hU]
  have hψ_fderiv_R : fderiv ℝ ψ 0 = U.toContinuousLinearMap.restrictScalars ℝ := by
    rw [hψ_eq_U.fderiv_eq]
    exact (U.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdiff_z : DifferentiableAt ℝ (ballAutomorphism z) 0 :=
    ((differentiableOn_ballAutomorphism hz).differentiableAt
      (isOpen_ball.mem_nhds h0)).restrictScalars ℝ
  have hdiff_a : DifferentiableAt ℝ (ballAutomorphism a) z :=
    ((differentiableOn_ballAutomorphism ha).differentiableAt
      (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
  have hdiff_b : DifferentiableAt ℝ (ballAutomorphism b) b :=
    ((differentiableOn_ballAutomorphism hb).differentiableAt
      (isOpen_ball.mem_nhds hb)).restrictScalars ℝ
  have hdiff_b0 : DifferentiableAt ℝ (ballAutomorphism b) 0 :=
    ((differentiableOn_ballAutomorphism hb).differentiableAt
      (isOpen_ball.mem_nhds h0)).restrictScalars ℝ
  have hchain_ψ :
      fderiv ℝ ψ 0 =
        ((fderiv ℝ (ballAutomorphism b) b).comp (fderiv ℝ (ballAutomorphism a) z)).comp
          (fderiv ℝ (ballAutomorphism z) 0) := by
    have h1 : HasFDerivAt (ballAutomorphism a ∘ ballAutomorphism z)
        ((fderiv ℝ (ballAutomorphism a) z).comp (fderiv ℝ (ballAutomorphism z) 0)) 0 := by
      have ha' : HasFDerivAt (ballAutomorphism a) (fderiv ℝ (ballAutomorphism a) z)
          (ballAutomorphism z 0) := by simpa only [ballAutomorphism_zero] using hdiff_a.hasFDerivAt
      exact ha'.comp 0 hdiff_z.hasFDerivAt
    have hb' : HasFDerivAt (ballAutomorphism b) (fderiv ℝ (ballAutomorphism b) b)
        ((ballAutomorphism a ∘ ballAutomorphism z) 0) := by
      simpa only [Function.comp_apply, ballAutomorphism_zero] using hdiff_b.hasFDerivAt
    exact (hb'.comp 0 h1).fderiv
  have hchain_bb :
      (fderiv ℝ (ballAutomorphism b) b).comp (fderiv ℝ (ballAutomorphism b) 0) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) := by
    have heq : (ballAutomorphism b ∘ ballAutomorphism b) =ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds h0] with w hw
      exact ballAutomorphism_invol hb_norm (mem_ball_zero_iff.mp hw).le
    have h1 : HasFDerivAt (ballAutomorphism b ∘ ballAutomorphism b)
        ((fderiv ℝ (ballAutomorphism b) b).comp (fderiv ℝ (ballAutomorphism b) 0)) 0 := by
      have hb' : HasFDerivAt (ballAutomorphism b) (fderiv ℝ (ballAutomorphism b) b)
          (ballAutomorphism b 0) := by simpa only [ballAutomorphism_zero] using hdiff_b.hasFDerivAt
      exact hb'.comp 0 hdiff_b0.hasFDerivAt
    rw [← h1.fderiv, heq.fderiv_eq, fderiv_id]
  have hdet_bb :
      (fderiv ℝ (ballAutomorphism b) b).det * (fderiv ℝ (ballAutomorphism b) 0).det = 1 := by
    change ((fderiv ℝ (ballAutomorphism b) b).toLinearMap).det *
      ((fderiv ℝ (ballAutomorphism b) 0).toLinearMap).det = 1
    rw [← LinearMap.det_comp]
    have hcomp :
        (fderiv ℝ (ballAutomorphism b) b).toLinearMap.comp
          (fderiv ℝ (ballAutomorphism b) 0).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrFun (congrArg DFunLike.coe hchain_bb) x
    rw [hcomp, LinearMap.det_id]
  have hdet_ψ :
      (fderiv ℝ (ballAutomorphism b) b).det * (fderiv ℝ (ballAutomorphism a) z).det *
        (fderiv ℝ (ballAutomorphism z) 0).det = 1 := by
    have h1 := congrArg ContinuousLinearMap.det hchain_ψ
    rw [hψ_fderiv_R, det_fderiv_real_linearIsometryEquiv U] at h1
    have hdecomp :
        (((fderiv ℝ (ballAutomorphism b) b).comp (fderiv ℝ (ballAutomorphism a) z)).comp
          (fderiv ℝ (ballAutomorphism z) 0)).toLinearMap =
          ((fderiv ℝ (ballAutomorphism b) b).toLinearMap.comp
            (fderiv ℝ (ballAutomorphism a) z).toLinearMap).comp
            (fderiv ℝ (ballAutomorphism z) 0).toLinearMap := by
      ext x; rfl
    change 1 = (((fderiv ℝ (ballAutomorphism b) b).comp (fderiv ℝ (ballAutomorphism a) z)).comp
      (fderiv ℝ (ballAutomorphism z) 0)).toLinearMap.det at h1
    rw [hdecomp, LinearMap.det_comp, LinearMap.det_comp] at h1
    exact h1.symm
  have hdet_b0 : (fderiv ℝ (ballAutomorphism b) 0).det = (1 - ‖b‖ ^ 2) ^ (n + 1) :=
    det_fderiv_real_ballAutomorphism_zero hb
  have hdet_z0 : (fderiv ℝ (ballAutomorphism z) 0).det = (1 - ‖z‖ ^ 2) ^ (n + 1) :=
    det_fderiv_real_ballAutomorphism_zero hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1b_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hdet_az :
      (fderiv ℝ (ballAutomorphism a) z).det =
        ((1 - ‖b‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (n + 1) := by
    rw [hdet_b0] at hdet_bb
    rw [hdet_z0] at hdet_ψ
    have hbb_val :
        (fderiv ℝ (ballAutomorphism b) b).det = ((1 - ‖b‖ ^ 2) ^ (n + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left hdet_bb
    rw [hbb_val] at hdet_ψ
    have hnz_b : (1 - ‖b‖ ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ h1b_pos.ne'
    have hnz_z : (1 - ‖z‖ ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ h1z_pos.ne'
    rw [div_pow]
    field_simp [hnz_b, hnz_z] at hdet_ψ ⊢
    linarith
  have hratio : (1 - ‖b‖ ^ 2) / (1 - ‖z‖ ^ 2) = (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by
    rw [one_sub_norm_sq_ballAutomorphism ha_norm hz_norm]
    field_simp [h1z_pos.ne']
  rw [hdet_az, hratio, abs_of_nonneg]
  have h1a_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  positivity

private lemma image_ballAutomorphism_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a : E} (ha : a ∈ ball (0 : E) 1) :
    ballAutomorphism a '' ball (0 : E) 1 = ball (0 : E) 1 := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mapsTo_ballAutomorphism ha hz
  · intro hw
    exact ⟨ballAutomorphism a w, mapsTo_ballAutomorphism ha hw,
      ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hw).le⟩

private lemma injOn_ballAutomorphism_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a : E} (ha : a ∈ ball (0 : E) 1) :
    InjOn (ballAutomorphism a) (ball (0 : E) 1) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  intro z₁ hz₁ z₂ hz₂ h
  have h1 := congrArg (ballAutomorphism a) h
  rwa [ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hz₁).le,
    ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hz₂).le] at h1

private lemma hasFDerivWithinAt_real_ballAutomorphism {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    HasFDerivWithinAt (ballAutomorphism a) (fderiv ℝ (ballAutomorphism a) z)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) z :=
  (((differentiableOn_ballAutomorphism ha).differentiableAt
    (isOpen_ball.mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt

private lemma map_restrict_ball_ballAutomorphism {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Measure.map (ballAutomorphism a)
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1)) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1)).withDensity
        (fun u ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set μ : Measure (EuclideanSpace ℂ (Fin n)) :=
    (volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1)
  have hjac := map_withDensity_abs_det_fderiv_eq_addHaar
    (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (s := ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (f := ballAutomorphism a) (f' := fun z ↦ fderiv ℝ (ballAutomorphism a) z)
    measurableSet_ball.nullMeasurableSet
    (fun z hz ↦ hasFDerivWithinAt_real_ballAutomorphism ha hz)
    (injOn_ballAutomorphism_ball ha)
  rw [image_ballAutomorphism_ball ha] at hjac
  have hdens_eq :
      μ.withDensity (fun u ↦ ENNReal.ofReal |(fderiv ℝ (ballAutomorphism a) u).det|) =
        μ.withDensity (fun u ↦
          ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [abs_det_fderiv_real_ballAutomorphism ha hu]
  rw [hdens_eq] at hjac
  have hφ_ae : AEMeasurable (ballAutomorphism a) μ :=
    ((continuousOn_ballAutomorphism_closedBall ha_norm).mono
      ball_subset_closedBall).aemeasurable measurableSet_ball
  have hφ_ae_wd : AEMeasurable (ballAutomorphism a)
      (μ.withDensity (fun u ↦
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)))) :=
    hφ_ae.mono_ac (withDensity_absolutelyContinuous _ _)
  have hcomp_id :
      (ballAutomorphism a ∘ ballAutomorphism a) =ᵐ[μ.withDensity (fun u ↦
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)))] id := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with u hu
    exact ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hu).le
  calc
    Measure.map (ballAutomorphism a) μ
        = Measure.map (ballAutomorphism a)
            (Measure.map (ballAutomorphism a)
              (μ.withDensity (fun u ↦
                ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))))) := by
          rw [hjac]
    _ = Measure.map (ballAutomorphism a ∘ ballAutomorphism a)
          (μ.withDensity (fun u ↦
            ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)))) := by
          rw [AEMeasurable.map_map_of_aemeasurable ?_ hφ_ae_wd]
          rwa [hjac]
    _ = Measure.map id
          (μ.withDensity (fun u ↦
            ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)))) :=
          Measure.map_congr hcomp_id
    _ = μ.withDensity (fun u ↦
          ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))) :=
          Measure.map_id

/-- **Change of variables for lower Lebesgue integrals on `B_n`** under `Complex.ballAutomorphism`
(Rudin, Theorem 2.2.6; Zhu, Theorem 1.12). -/
theorem lintegral_unitBallVolume_comp_ballAutomorphism {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (ballAutomorphism a w) ∂(unitBallVolume n) =
      ∫⁻ u, f u *
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))
        ∂(unitBallVolume n) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  rw [lintegral_unitBallVolume_eq, lintegral_unitBallVolume_eq]
  congr 1
  set μ : Measure (EuclideanSpace ℂ (Fin n)) :=
    (volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1)
  have hφ_ae : AEMeasurable (ballAutomorphism a) μ :=
    ((continuousOn_ballAutomorphism_closedBall ha_norm).mono
      ball_subset_closedBall).aemeasurable measurableSet_ball
  have hdens_meas : Measurable (fun u : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.pow_const ?_ _
    refine measurable_const.div ?_
    exact ((continuous_const.sub (continuous_const.inner continuous_id)).norm.pow 2).measurable
  calc
    ∫⁻ w, f (ballAutomorphism a w) ∂μ
        = ∫⁻ u, f u ∂(Measure.map (ballAutomorphism a) μ) :=
          (lintegral_map' hf.aemeasurable hφ_ae).symm
    _ = ∫⁻ u, f u ∂(μ.withDensity (fun u ↦
          ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)))) := by
          rw [map_restrict_ball_ballAutomorphism ha]
    _ = ∫⁻ u, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)) * f u ∂μ :=
          lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf
    _ = ∫⁻ u, f u * ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)) ∂μ := by
          simp_rw [mul_comm]

/-- **Change of variables for Bochner integrals on `B_n`** under `Complex.ballAutomorphism`
(Rudin, Theorem 2.2.6; Zhu, Theorem 1.12). -/
theorem integral_unitBallVolume_comp_ballAutomorphism {n : ℕ} [NeZero n]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ w, f (ballAutomorphism a w) ∂(unitBallVolume n) =
      ∫ u, (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  rw [integral_unitBallVolume_eq, integral_unitBallVolume_eq]
  congr 1
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (s := ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (f := ballAutomorphism a) (f' := fun z ↦ fderiv ℝ (ballAutomorphism a) z)
    measurableSet_ball
    (fun z hz ↦ hasFDerivWithinAt_real_ballAutomorphism ha hz)
    (injOn_ballAutomorphism_ball ha)
    (fun w ↦ f (ballAutomorphism a w))
  rw [image_ballAutomorphism_ball ha] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  rw [abs_det_fderiv_real_ballAutomorphism ha hu,
    ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hu).le]

end BallJacobian

/-! ### Restriction to `S_n`, measure pushforward, and sphere change of variables -/

section SphereJacobian

/-- The restriction of `Complex.ballAutomorphism a` (`a ∈ B_n`) to the unit sphere `S_n`. -/
noncomputable def sphereBallAutomorphism {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  fun ξ ↦ ⟨ballAutomorphism a ξ, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_ballAutomorphism_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp ha)
      (mem_sphere_zero_iff_norm.mp ξ.property)⟩

/-- Coercing `Complex.sphereBallAutomorphism ha ξ` back to `EuclideanSpace ℂ (Fin n)` yields
`Complex.ballAutomorphism a ξ`. -/
@[simp]
theorem sphereBallAutomorphism_coe {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (sphereBallAutomorphism ha ξ : EuclideanSpace ℂ (Fin n)) = ballAutomorphism a ξ := by
  rfl

private noncomputable def sphereBallAutomorphismHomeomorph {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun := sphereBallAutomorphism ha
  invFun := sphereBallAutomorphism ha
  left_inv ξ := Subtype.ext (ballAutomorphism_invol (mem_ball_zero_iff.mp ha)
    (mem_sphere_zero_iff_norm.mp ξ.property).le)
  right_inv ξ := Subtype.ext (ballAutomorphism_invol (mem_ball_zero_iff.mp ha)
    (mem_sphere_zero_iff_norm.mp ξ.property).le)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn (ballAutomorphism a) (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      (continuousOn_ballAutomorphism_closedBall (mem_ball_zero_iff.mp ha)).mono
        sphere_subset_closedBall
    exact hcont.comp_continuous continuous_subtypeVal fun ξ ↦ ξ.property
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn (ballAutomorphism a) (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      (continuousOn_ballAutomorphism_closedBall (mem_ball_zero_iff.mp ha)).mono
        sphere_subset_closedBall
    exact hcont.comp_continuous continuous_subtypeVal fun ξ ↦ ξ.property

private lemma measurableEmbedding_sphereBallAutomorphism {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MeasurableEmbedding (sphereBallAutomorphism ha) :=
  (sphereBallAutomorphismHomeomorph ha).measurableEmbedding

private noncomputable def radialSphereExtension {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) (u : EuclideanSpace ℂ (Fin n)) : ℝ :=
  if hu : u = 0 then 0 else ‖u‖ * f ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩

private lemma radialSphereExtension_sphere {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ)
    (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    radialSphereExtension f ξ = f ξ := by
  have hnorm : ‖(ξ : EuclideanSpace ℂ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  have hne : (ξ : EuclideanSpace ℂ (Fin n)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  simp [radialSphereExtension, hne, hnorm]

private lemma continuous_radialSphereExtension {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Continuous (radialSphereExtension f) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hcomp : IsCompact (univ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)) := isCompact_univ
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / max M 1, div_pos hε hM_pos, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx
    have h0 : radialSphereExtension f 0 = 0 := by simp [radialSphereExtension]
    rw [h0, dist_zero_right, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [radialSphereExtension, hx0, hε]
    · have hx_sph : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hval : radialSphereExtension f x = ‖x‖ * f ⟨‖x‖⁻¹ • x, hx_sph⟩ := by
        simp [radialSphereExtension, hx0]
      rw [hval, abs_mul, abs_of_nonneg (norm_nonneg x)]
      have hfx : |f ⟨‖x‖⁻¹ • x, hx_sph⟩| ≤ max M 1 :=
        (Real.norm_eq_abs (f ⟨‖x‖⁻¹ • x, hx_sph⟩) ▸
          hM ⟨‖x‖⁻¹ • x, hx_sph⟩ (mem_univ _)).trans (le_max_left M 1)
      calc
        ‖x‖ * |f ⟨‖x‖⁻¹ • x, hx_sph⟩| ≤ ‖x‖ * max M 1 :=
          mul_le_mul_of_nonneg_left hfx (norm_nonneg x)
        _ < (ε / max M 1) * max M 1 := mul_lt_mul_of_pos_right hx hM_pos
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  · have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isClosed_singleton.isOpen_compl
    have hcont_on : ContinuousOn (radialSphereExtension f)
        ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g : ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ : Set _) →
          sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
        fun x ↦ ⟨‖x.val‖⁻¹ • x.val, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
            Real.norm_of_nonneg (norm_nonneg x.val), inv_mul_cancel₀
                (norm_ne_zero_iff.mpr x.property)]⟩
      have hg : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtypeVal.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.property).smul
          continuous_subtypeVal
      have hfun : ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ : Set _).domRestrict
          (radialSphereExtension f) = fun x ↦ ‖x.val‖ * f (g x) := by
        ext x
        have hx : x.val ≠ 0 := x.property
        simp [Set.domRestrict_apply, radialSphereExtension, hx, g]
      rw [hfun]
      exact continuous_subtypeVal.norm.mul (hf.comp hg)
    exact hcont_on.continuousAt (hopen.mem_nhds hu)

private lemma poissonBase_bounds {n : ℕ} {a u : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) :
    (1 - ‖a‖) / (1 + ‖a‖) ≤ (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 ∧
      (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
  have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
  have h1ma : 0 < 1 - ‖a‖ := by linarith
  have h1pa : 0 < 1 + ‖a‖ := by linarith
  have hinner : ‖⟪a, u⟫_ℂ‖ ≤ ‖a‖ :=
    (norm_inner_le_norm a u).trans (by nlinarith)
  have hlow : 1 - ‖a‖ ≤ ‖1 - ⟪a, u⟫_ℂ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ⟪a, u⟫_ℂ
    rw [norm_one] at htri
    linarith
  have hhigh : ‖1 - ⟪a, u⟫_ℂ‖ ≤ 1 + ‖a‖ := by
    calc ‖1 - ⟪a, u⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪a, u⟫_ℂ‖ := norm_sub_le _ _
      _ = 1 + ‖⟪a, u⟫_ℂ‖ := by rw [norm_one]
      _ ≤ 1 + ‖a‖ := by linarith
  have hlow_sq : (1 - ‖a‖) ^ 2 ≤ ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 := by nlinarith
  have hhigh_sq : ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 := by nlinarith
  have hden_pos : 0 < ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 := by nlinarith
  have h1a2 : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
  constructor
  · rw [div_le_div_iff₀ h1pa hden_pos, h1a2]
    nlinarith
  · rw [div_le_div_iff₀ hden_pos h1ma, h1a2]
    nlinarith

private lemma poissonBase_pos {n : ℕ} {a u : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) :
    0 < (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2 := by
  have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
  have hlow := (poissonBase_bounds ha hu).1
  have hpos : 0 < (1 - ‖a‖) / (1 + ‖a‖) := div_pos (by linarith) (by linarith)
  exact lt_of_lt_of_le hpos hlow

private lemma continuousOn_poissonBase {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} (ha : ‖a‖ < 1) :
    ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2)
      (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  refine continuousOn_const.div ?_ fun u hu ↦ ?_
  · exact ((continuous_const.sub (continuous_const.inner continuous_id)).norm.pow 2).continuousOn
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (one_sub_inner_ne_zero_closed ha (mem_closedBall_zero_iff.mp hu)))

private lemma measurable_spherePoissonDensity {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Measurable (fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ENNReal.ofReal
        (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n)) := by
  refine (ENNReal.continuous_ofReal.comp ?_).measurable
  have hcont_on : ContinuousOn
      (fun u : EuclideanSpace ℂ (Fin n) ↦ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ n)
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ((continuousOn_poissonBase (mem_ball_zero_iff.mp ha)).pow n).mono sphere_subset_closedBall
  exact hcont_on.comp_continuous continuous_subtypeVal fun η ↦ η.property

private lemma tendstoUniformlyOn_poisson_rpow_mul {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) {F : EuclideanSpace ℂ (Fin n) → ℝ}
    (hF : ContinuousOn F (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    TendstoUniformlyOn
      (fun β u ↦ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ ((n : ℝ) + 1 + β) * F u)
      (fun u ↦ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ n * F u)
      (nhdsWithin (-1 : ℝ) (Ioi (-1)))
      (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
  set cLow : ℝ := (1 - ‖a‖) / (1 + ‖a‖)
  set cHigh : ℝ := (1 + ‖a‖) / (1 - ‖a‖)
  have hcLow_pos : 0 < cLow := div_pos (by linarith) (by linarith)
  have hcHigh_pos : 0 < cHigh := div_pos (by linarith) (by linarith)
  have hcLow_le_one : cLow ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hone_le_cHigh : 1 ≤ cHigh := by
    rw [one_le_div (by linarith)]; linarith
  have hG_cont : ContinuousOn
      (fun u : EuclideanSpace ℂ (Fin n) ↦
        ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ n * F u)
      (closedBall 0 1) :=
    ((continuousOn_poissonBase ha).pow n).mul hF
  have hcomp_ball : IsCompact (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hcomp_ball.exists_bound_of_continuousOn hG_cont
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h0 : Tendsto (fun β : ℝ ↦ β + 1) (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds (0 : ℝ)) := by
    have hc : Continuous (fun β : ℝ ↦ β + (1 : ℝ)) := continuous_id.add continuous_const
    simpa using (hc.continuousAt (x := (-1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_low :
      Tendsto (fun β : ℝ ↦ 1 - cLow ^ (β + 1)) (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds 0) := by
    have hpow : Tendsto (fun β : ℝ ↦ cLow ^ (β + 1))
        (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds (cLow ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hcLow_pos.ne').tendsto.comp h0
    simpa [Real.rpow_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hlim_high :
      Tendsto (fun β : ℝ ↦ cHigh ^ (β + 1) - 1) (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds 0) := by
    have hpow : Tendsto (fun β : ℝ ↦ cHigh ^ (β + 1))
        (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds (cHigh ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hcHigh_pos.ne').tendsto.comp h0
    simpa [Real.rpow_zero] using hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hεM : 0 < ε / M' := div_pos hε hM'_pos
  have hlow_ev := (Metric.tendsto_nhds.mp hlim_low) (ε / M') hεM
  have hhigh_ev := (Metric.tendsto_nhds.mp hlim_high) (ε / M') hεM
  filter_upwards [self_mem_nhdsWithin, hlow_ev, hhigh_ev] with β hβ_gt hlow_lt hhigh_lt u hu
  have hβ1 : 0 < β + 1 := by linarith [mem_Ioi.mp hβ_gt]
  have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  set p : ℝ := (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2
  have hp_pos : 0 < p := poissonBase_pos ha hu_norm
  have hp_bounds := poissonBase_bounds ha hu_norm
  have hpow_split : p ^ ((n : ℝ) + 1 + β) = p ^ n * p ^ (β + 1) := by
    rw [show (n : ℝ) + 1 + β = (n : ℝ) + (β + 1) by ring, Real.rpow_add hp_pos, Real.rpow_natCast]
  have hlow_rpow : cLow ^ (β + 1) ≤ p ^ (β + 1) :=
    Real.rpow_le_rpow hcLow_pos.le hp_bounds.1 hβ1.le
  have hhigh_rpow : p ^ (β + 1) ≤ cHigh ^ (β + 1) :=
    Real.rpow_le_rpow hp_pos.le hp_bounds.2 hβ1.le
  have hcLow_rpow_le : cLow ^ (β + 1) ≤ 1 := Real.rpow_le_one hcLow_pos.le hcLow_le_one hβ1.le
  have hone_le_cHigh_rpow : 1 ≤ cHigh ^ (β + 1) := Real.one_le_rpow hone_le_cHigh hβ1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hcLow_rpow_le)] at hlow_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hone_le_cHigh_rpow)] at hhigh_lt
  have habs_rpow : |p ^ (β + 1) - 1| < ε / M' := by
    rw [abs_lt]
    constructor <;> linarith
  have hGu_le : |p ^ n * F u| ≤ M' :=
    (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left M 1)
  rw [Real.dist_eq, abs_sub_comm, hpow_split]
  have hfac : p ^ n * p ^ (β + 1) * F u - p ^ n * F u = (p ^ n * F u) * (p ^ (β + 1) - 1) := by
    ring
  rw [hfac, abs_mul]
  calc
    |p ^ n * F u| * |p ^ (β + 1) - 1|
        ≤ M' * |p ^ (β + 1) - 1| := mul_le_mul_of_nonneg_right hGu_le (abs_nonneg _)
    _ < M' * (ε / M') := mul_lt_mul_of_pos_left habs_rpow hM'_pos
    _ = ε := mul_div_cancel₀ ε hM'_pos.ne'

/-- **Pushforward of `Complex.unitSphereMeasure` under `Complex.sphereBallAutomorphism`**
(Rudin, Theorem 2.2.6; Zhu, Theorem 1.12): the pushforward of `dσ` by `φ_a|_{S_n}` is the measure
`((1 - ‖a‖²) / ‖1 - ⟪a, η⟫‖²) ^ n · dσ(η)`. -/
theorem map_unitSphereMeasure_sphereBallAutomorphism {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (unitSphereMeasure n).map (sphereBallAutomorphism ha) =
      (unitSphereMeasure n).withDensity (fun η ↦
        ENNReal.ofReal
          (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n)) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set s_a := sphereBallAutomorphism ha
  set w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n)
  have hw_meas : Measurable w := measurable_spherePoissonDensity ha
  have hfin_map : IsFiniteMeasure ((unitSphereMeasure n).map s_a) :=
    Measure.isFiniteMeasure_map (unitSphereMeasure n) s_a
  have hfin_wd : IsFiniteMeasure ((unitSphereMeasure n).withDensity w) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    set C : ℝ := ((1 + ‖a‖) / (1 - ‖a‖)) ^ n
    have hle : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, w η ≤ ENNReal.ofReal C := fun η ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hη : ‖(η : EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
        (mem_sphere_zero_iff_norm.mp η.property).le
      exact pow_le_pow_left₀ (poissonBase_pos ha_norm hη).le (poissonBase_bounds ha_norm hη).2 n
    calc
      ∫⁻ η, w η ∂(unitSphereMeasure n)
          ≤ ∫⁻ _η, ENNReal.ofReal C ∂(unitSphereMeasure n) := lintegral_mono hle
      _ = ENNReal.ofReal C * unitSphereMeasure n univ := lintegral_const _
      _ < ⊤ := by
          rw [unitSphereMeasure_apply_univ, mul_one]
          exact ENNReal.ofReal_lt_top
  have _ : IsFiniteMeasure ((unitSphereMeasure n).map s_a) := hfin_map
  have _ : IsFiniteMeasure ((unitSphereMeasure n).withDensity w) := hfin_wd
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  set F : EuclideanSpace ℂ (Fin n) → ℝ := radialSphereExtension f
  have hF_cont : Continuous F := continuous_radialSphereExtension f.continuous
  have hF_comp_cont : ContinuousOn (fun u ↦ F (ballAutomorphism a u)) (closedBall 0 1) :=
    hF_cont.comp_continuousOn (continuousOn_ballAutomorphism_closedBall ha_norm)
  have hlim_lhs :
      Tendsto (fun β ↦ ∫ u, F (ballAutomorphism a u) ∂(weightedBallVolume n β))
        (nhdsWithin (-1 : ℝ) (Ioi (-1)))
        (nhds (∫ ξ, F (ballAutomorphism a ξ) ∂(unitSphereMeasure n))) :=
    tendsto_integral_weightedBallVolume_to_sphere hF_comp_cont
  have hH_cont :
      ∀ᶠ β in nhdsWithin (-1 : ℝ) (Ioi (-1)),
        ContinuousOn (fun u ↦
          ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ ((n : ℝ) + 1 + β) * F u) (closedBall 0 1) := by
    filter_upwards [self_mem_nhdsWithin] with β _
    have hpow : ContinuousOn
        (fun u : EuclideanSpace ℂ (Fin n) ↦
          ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ ((n : ℝ) + 1 + β)) (closedBall 0 1) := by
      refine ContinuousOn.rpow_const (continuousOn_poissonBase ha_norm) fun u hu ↦ Or.inl ?_
      exact (poissonBase_pos ha_norm (mem_closedBall_zero_iff.mp hu)).ne'
    exact hpow.mul hF_cont.continuousOn
  have hG_cont :
      ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦
        ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ n * F u) (closedBall 0 1) :=
    ((continuousOn_poissonBase ha_norm).pow n).mul hF_cont.continuousOn
  have hlim_rhs :
      Tendsto (fun β ↦ ∫ u,
        (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ ((n : ℝ) + 1 + β) * F u)
        ∂(weightedBallVolume n β))
        (nhdsWithin (-1 : ℝ) (Ioi (-1)))
        (nhds (∫ η,
          (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n * F η)
          ∂(unitSphereMeasure n))) :=
    tendsto_integral_weightedBallVolume_uniform_to_sphere hG_cont hH_cont
      (tendstoUniformlyOn_poisson_rpow_mul ha_norm hF_cont.continuousOn)
  have hβ_eq :
      ∀ᶠ β in nhdsWithin (-1 : ℝ) (Ioi (-1)),
        ∫ u, F (ballAutomorphism a u) ∂(weightedBallVolume n β) =
          ∫ u, (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ ((n : ℝ) + 1 + β) * F u)
            ∂(weightedBallVolume n β) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ_gt
    have hβ : -1 < β := mem_Ioi.mp hβ_gt
    rw [integral_weightedBallVolume_eq hβ, integral_weightedBallVolume_eq hβ]
    let g : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦
      (weightedBallNormConst n β * (1 - ‖ballAutomorphism a u‖ ^ 2) ^ β) * F u
    have hae1 :
        (fun w ↦ (weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β) • F (ballAutomorphism a w))
          =ᵐ[unitBallVolume n] fun w ↦ g (ballAutomorphism a w) := by
      filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
      simp only [g, smul_eq_mul, ballAutomorphism_invol ha_norm (mem_ball_zero_iff.mp hw).le]
    rw [integral_congr_ae hae1, integral_unitBallVolume_comp_ballAutomorphism ha g]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
    have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    set p : ℝ := (1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2
    have hp_pos : 0 < p := poissonBase_pos ha_norm hu_norm.le
    have h1u_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hdef : 1 - ‖ballAutomorphism a u‖ ^ 2 = p * (1 - ‖u‖ ^ 2) := by
      rw [one_sub_norm_sq_ballAutomorphism ha_norm hu_norm]
      dsimp [p]
      ring
    have hrpow_mul : (1 - ‖ballAutomorphism a u‖ ^ 2) ^ β = p ^ β * (1 - ‖u‖ ^ 2) ^ β := by
      rw [hdef, Real.mul_rpow hp_pos.le h1u_pos.le]
    have hpow_comb : p ^ (n + 1) * p ^ β = p ^ ((n : ℝ) + 1 + β) := by
      rw [← Real.rpow_natCast p (n + 1), ← Real.rpow_add hp_pos]
      push_cast
      rfl
    simp only [g, smul_eq_mul, hrpow_mul]
    calc
      p ^ (n + 1) * (weightedBallNormConst n β * (p ^ β * (1 - ‖u‖ ^ 2) ^ β) * F u)
          = weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β * ((p ^ (n + 1) * p ^ β) * F u) := by
            ring
      _ = weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β *
            (p ^ ((n : ℝ) + 1 + β) * F u) := by
            rw [hpow_comb]
  have heq_sphere :
      ∫ ξ, F (ballAutomorphism a ξ) ∂(unitSphereMeasure n) =
        ∫ η, (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n * F η)
          ∂(unitSphereMeasure n) :=
    tendsto_nhds_unique (hlim_lhs.congr' hβ_eq) hlim_rhs
  have hlhs :
      ∫ η, f η ∂((unitSphereMeasure n).map s_a) =
        ∫ ξ, F (ballAutomorphism a ξ) ∂(unitSphereMeasure n) := by
    rw [(measurableEmbedding_sphereBallAutomorphism ha).integral_map (g := fun η ↦ f η)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hval := radialSphereExtension_sphere f (s_a ξ)
    simpa only [F, s_a, sphereBallAutomorphism_coe] using hval.symm
  have hrhs :
      ∫ η, f η ∂((unitSphereMeasure n).withDensity w) =
        ∫ η, (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n * F η)
          ∂(unitSphereMeasure n) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun η ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only [F]
    have hη_norm : ‖(η : EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
      (mem_sphere_zero_iff_norm.mp η.property).le
    have hnn : 0 ≤ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n :=
      pow_nonneg (poissonBase_pos ha_norm hη_norm).le n
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, radialSphereExtension_sphere]
  rw [hlhs, hrhs, heq_sphere]

/-- **Change of variables for lower Lebesgue integrals on `S_n`** under `Complex.ballAutomorphism`
(Rudin, Theorem 2.2.6; Zhu, Theorem 1.12). -/
theorem lintegral_unitSphereMeasure_comp_ballAutomorphism {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫⁻ η, f (η : EuclideanSpace ℂ (Fin n)) *
        ENNReal.ofReal
          (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n)
        ∂(unitSphereMeasure n) := by
  have hemb := measurableEmbedding_sphereBallAutomorphism ha
  have h1 :
      ∫⁻ ξ, f (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
        ∫⁻ η, (f ∘ Subtype.val) η
          ∂((unitSphereMeasure n).map (sphereBallAutomorphism ha)) := by
    simpa only [Function.comp_apply, sphereBallAutomorphism_coe] using
      (hemb.lintegral_map (μ := unitSphereMeasure n) (f := f ∘ Subtype.val)).symm
  rw [h1, map_unitSphereMeasure_sphereBallAutomorphism ha,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_spherePoissonDensity ha)
      (hf.comp measurable_subtypeVal)]
  exact lintegral_congr fun η ↦ mul_comm _ _

/-- **Change of variables for Bochner integrals on `S_n`** under `Complex.ballAutomorphism`
(Rudin, Theorem 2.2.6; Zhu, Theorem 1.12). -/
theorem integral_unitSphereMeasure_comp_ballAutomorphism {n : ℕ} [NeZero n]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ ξ, f (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫ η, (((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n) •
        f (η : EuclideanSpace ℂ (Fin n)) ∂(unitSphereMeasure n) := by
  have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hemb := measurableEmbedding_sphereBallAutomorphism ha
  have h1 :
      ∫ ξ, f (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
        ∫ η, f (η : EuclideanSpace ℂ (Fin n))
          ∂((unitSphereMeasure n).map (sphereBallAutomorphism ha)) := by
    simpa only [sphereBallAutomorphism_coe] using
      (hemb.integral_map (μ := unitSphereMeasure n)
        (g := fun η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f η)).symm
  rw [h1, map_unitSphereMeasure_sphereBallAutomorphism ha,
    integral_withDensity_eq_integral_toReal_smul (measurable_spherePoissonDensity ha)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hη_norm : ‖(η : EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.mp η.property).le
  have hnn : 0 ≤ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n :=
    pow_nonneg (poissonBase_pos ha_norm hη_norm).le n
  rw [ENNReal.toReal_ofReal hnn]

end SphereJacobian

end Complex
