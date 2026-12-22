/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.EuclideanDual
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Normed Relaxed Smoothness, Dual-Norm Bounds, and Linear Minimization Oracles

Generalized symmetric $(L_0, L_1)$-gradient smoothness and $(M_0, M_1)$-Hessian smoothness
measured in an arbitrary real Banach norm `F` paired with a real inner product space `E` via a
continuous linear equivalence `e : E ≃L[ℝ] F` and its dual norm on `StrongDual ℝ F` (via
`NonsmoothOptimization.dualOfInner`), following the arbitrary-norm relaxed smoothness framework of
Chen et al. (2023).

## Main declarations (`namespace Optimization`)

* **Dual-norm continuous linear maps and norm equivalence**:
  `dualOfInnerCLM` (`_def`, `_apply`, `dualOfInnerCLM_opNorm_le`), `dualOpCLM` (`_def`, `_apply`,
  `dualOpCLM_add`, `dualOpCLM_sub`, `dualOpCLM_neg`, `dualOpCLM_smul`, `dualOpCLM_zero`,
  `norm_dualOpCLM_sub`, `norm_dualOfInner_apply_le_dualOpCLM`, `norm_dualOpCLM_le_iff`,
  `norm_dualOpCLM_le_opNorm`), `norm_le_opNorm_symm_mul`, `norm_le_opNorm_mul_dualOfInner`.
* **Linear minimization oracles on arbitrary norm balls**:
  `lmo_closedBall_preimage_inner_eq`, `exists_isLinearMinOracle_closedBall_preimage`.
* **Symmetric `(L₀, L₁)` gradient smoothness**:
  `IsRelaxedGradLipschitz` (`_def`, `_iff`, `.nonneg_left`, `.nonneg_right`, `.differentiable`,
  `.bddAbove_segment`, `.norm_dualOfInner_sub_le`, `.mono`,
  `isRelaxedGradLipschitz_of_continuous_gradient`, `isRelaxedGradLipschitz_of_lipschitz_grad`,
  `.lipschitzOnWith_gradient_segment`, `.continuousOn_gradient_segment`,
  `.absolutelyContinuousOnInterval_localSmoothness`), together with Grönwall-based exponential
  local smoothness (`IsRelaxedGradLipschitz.localSmoothness_le_mul_exp`), gradient increment
  (`IsRelaxedGradLipschitz.norm_dualOfInner_gradient_sub_le_exp`), Bregman divergence descent
  (`bregmanDivergence_eq_sub_inner_gradient`, `IsRelaxedGradLipschitz.bregmanDivergence_le_exp`,
  `IsRelaxedGradLipschitz.grad_sub_le_exp`),
  and second-order Hessian dual-norm bounds (`IsRelaxedGradLipschitz.dualOpNorm_hessian_le`,
  `.dualOpNorm_hessian_le_of_contDiffAt`, `.dualOpNorm_hessian_le_of_contDiff`).
* **Symmetric `(M₀, M₁)` Hessian smoothness and second-order Taylor remainder**:
  `IsRelaxedHessianLipschitz` (`_def`, `_iff`, `.nonneg_left`, `.nonneg_right`, `.differentiable`,
  `.differentiable_gradient`, `.continuous_gradient`, `.bddAbove_segment`,
  `.norm_dualOpCLM_sub_le`, `.mono`), `secondOrderTaylorErr` (`_def`, `_self`), and
  `norm_dualOfInner_secondOrderTaylorErr_le`.
* **Non-vacuity and sharpness witnesses**:
  `isRelaxedGradLipschitz_half_norm_sq`, `isRelaxedHessianLipschitz_half_norm_sq`,
  `not_isRelaxedGradLipschitz_half_norm_sq_of_lt`, `isRelaxedGradLipschitz_exp`,
  `isRelaxedHessianLipschitz_exp`, `not_lipschitz_grad_exp`,
  `not_isRelaxedGradLipschitz_exp_zero`, `isLinearMinOracle_closedBall_l2`,
  `isLinearMinOracle_closedBall_linfty`, `norm_dualOfInner_piLp_idCLE_two_top_eq`.

All results are proved under standard Lean axioms.

## References

* Sarit Khirirat, Abdurakhmon Sadiev, Yury Demidovich, Peter Richtárik, *Better LMO-based
  Momentum Methods with Second-Order Information*, arXiv:2512.13227 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open NonsmoothOptimization (dualOfInner)
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Dual-Norm Continuous Linear Maps and Norm Equivalence -/

section DualNormCLM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear map embedding `E` into `StrongDual ℝ F` via
`v ↦ NonsmoothOptimization.dualOfInner e v`. -/
def dualOfInnerCLM (e : E ≃L[ℝ] F) : E →L[ℝ] StrongDual ℝ F :=
  ((ContinuousLinearMap.compL ℝ F E ℝ).flip e.symm.toContinuousLinearMap).comp
    (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap

/-- Definitional unfolding of `Optimization.dualOfInnerCLM`. -/
theorem dualOfInnerCLM_def (e : E ≃L[ℝ] F) :
    dualOfInnerCLM e =
      ((ContinuousLinearMap.compL ℝ F E ℝ).flip e.symm.toContinuousLinearMap).comp
        (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap := by
  rfl

/-- Applying `Optimization.dualOfInnerCLM e` recovers `NonsmoothOptimization.dualOfInner e`. -/
@[simp, grind =]
theorem dualOfInnerCLM_apply (e : E ≃L[ℝ] F) (v : E) :
    dualOfInnerCLM e v = dualOfInner e v := by
  rw [dualOfInnerCLM_def]
  ext y
  simp [NonsmoothOptimization.dualOfInner_apply]

/-- Operator-norm bound `‖dualOfInnerCLM e‖ ≤ ‖(e.symm : F →L[ℝ] E)‖`. -/
theorem dualOfInnerCLM_opNorm_le (e : E ≃L[ℝ] F) :
    ‖dualOfInnerCLM e‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [dualOfInnerCLM_apply] using NonsmoothOptimization.norm_dualOfInner_le e v

/-- Dual-norm operator lifting `H : E →L[ℝ] E` to `F →L[ℝ] StrongDual ℝ F` via
`y ↦ dualOfInner e (H (e.symm y))`. -/
def dualOpCLM (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) : F →L[ℝ] StrongDual ℝ F :=
  (dualOfInnerCLM e).comp (H.comp e.symm.toContinuousLinearMap)

/-- Definitional unfolding of `Optimization.dualOpCLM`. -/
theorem dualOpCLM_def (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) :
    dualOpCLM e H = (dualOfInnerCLM e).comp (H.comp e.symm.toContinuousLinearMap) := by
  rfl

/-- Pointwise evaluation of `Optimization.dualOpCLM`. -/
@[simp, grind =]
theorem dualOpCLM_apply (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) (y : F) :
    dualOpCLM e H y = dualOfInner e (H (e.symm y)) := by
  rw [dualOpCLM_def]
  ext z
  simp [NonsmoothOptimization.dualOfInner_apply]

/-- Additivity of `Optimization.dualOpCLM` in the operator argument. -/
@[simp, grind =]
theorem dualOpCLM_add (e : E ≃L[ℝ] F) (H₁ H₂ : E →L[ℝ] E) :
    dualOpCLM e (H₁ + H₂) = dualOpCLM e H₁ + dualOpCLM e H₂ := by
  ext y; simp

/-- Subtraction distributes through `Optimization.dualOpCLM`. -/
@[simp, grind =]
theorem dualOpCLM_sub (e : E ≃L[ℝ] F) (H₁ H₂ : E →L[ℝ] E) :
    dualOpCLM e (H₁ - H₂) = dualOpCLM e H₁ - dualOpCLM e H₂ := by
  ext y; simp

/-- Negation commutes with `Optimization.dualOpCLM`. -/
@[simp, grind =]
theorem dualOpCLM_neg (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) :
    dualOpCLM e (-H) = -dualOpCLM e H := by
  ext y; simp

/-- Scalar homogeneity of `Optimization.dualOpCLM`. -/
@[simp, grind =]
theorem dualOpCLM_smul (e : E ≃L[ℝ] F) (c : ℝ) (H : E →L[ℝ] E) :
    dualOpCLM e (c • H) = c • dualOpCLM e H := by
  ext y; simp

/-- Zero operator maps to zero under `Optimization.dualOpCLM`. -/
@[simp, grind =]
theorem dualOpCLM_zero (e : E ≃L[ℝ] F) : dualOpCLM e (0 : E →L[ℝ] E) = 0 := by
  ext y; simp

/-- Norm identity `‖dualOpCLM e H₁ - dualOpCLM e H₂‖ = ‖dualOpCLM e (H₁ - H₂)‖`. -/
theorem norm_dualOpCLM_sub (e : E ≃L[ℝ] F) (H₁ H₂ : E →L[ℝ] E) :
    ‖dualOpCLM e H₁ - dualOpCLM e H₂‖ = ‖dualOpCLM e (H₁ - H₂)‖ := by
  rw [dualOpCLM_sub]

/-- Dual-norm bound for `H v` in terms of `‖dualOpCLM e H‖` and `‖e v‖`. -/
theorem norm_dualOfInner_apply_le_dualOpCLM (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) (v : E) :
    ‖dualOfInner e (H v)‖ ≤ ‖dualOpCLM e H‖ * ‖e v‖ := by
  have heq : dualOfInner e (H v) = dualOpCLM e H (e v) := by simp
  rw [heq]
  exact (dualOpCLM e H).le_opNorm (e v)

/-- Characterization of the induced operator norm `‖dualOpCLM e H‖ ≤ C` for `0 ≤ C`. -/
theorem norm_dualOpCLM_le_iff (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C) :
    ‖dualOpCLM e H‖ ≤ C ↔ ∀ v : E, ‖dualOfInner e (H v)‖ ≤ C * ‖e v‖ := by
  constructor
  · intro h v
    exact (norm_dualOfInner_apply_le_dualOpCLM e H v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
    simpa using h (e.symm y)

/-- Comparison between `‖dualOpCLM e H‖` and the Euclidean operator norm `‖H‖`. -/
theorem norm_dualOpCLM_le_opNorm (e : E ≃L[ℝ] F) (H : E →L[ℝ] E) :
    ‖dualOpCLM e H‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ ^ 2 * ‖H‖ := by
  refine (norm_dualOpCLM_le_iff e H (by positivity)).2 fun v ↦ ?_
  calc ‖dualOfInner e (H v)‖
      ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖H v‖ := NonsmoothOptimization.norm_dualOfInner_le e (H v)
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖H‖ * ‖v‖) := by gcongr; exact H.le_opNorm v
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖H‖ * (‖(e.symm : F →L[ℝ] E)‖ * ‖e v‖)) := by
        gcongr
        have hv : v = e.symm (e v) := (e.symm_apply_apply v).symm
        conv_lhs => rw [hv]
        exact (e.symm : F →L[ℝ] E).le_opNorm (e v)
    _ = ‖(e.symm : F →L[ℝ] E)‖ ^ 2 * ‖H‖ * ‖e v‖ := by ring

/-- Primal norm bound by the `F`-norm via `e.symm`. -/
theorem norm_le_opNorm_symm_mul (e : E ≃L[ℝ] F) (x : E) :
    ‖x‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e x‖ := by
  have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
  conv_lhs => rw [hx]
  exact (e.symm : F →L[ℝ] E).le_opNorm (e x)

/-- Primal norm bound by the dual norm `‖NonsmoothOptimization.dualOfInner e x‖`. -/
theorem norm_le_opNorm_mul_dualOfInner (e : E ≃L[ℝ] F) (x : E) :
    ‖x‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsq : ‖x‖ * ‖x‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e x‖ * ‖x‖ := by
    calc ‖x‖ * ‖x‖ = ⟪x, x⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
      _ = dualOfInner e x (e x) := (NonsmoothOptimization.dualOfInner_apply_equiv e x x).symm
      _ ≤ ‖dualOfInner e x (e x)‖ := Real.le_norm_self _
      _ ≤ ‖dualOfInner e x‖ * ‖e x‖ := (dualOfInner e x).le_opNorm (e x)
      _ ≤ ‖dualOfInner e x‖ * (‖(e : E →L[ℝ] F)‖ * ‖x‖) := by
          gcongr; exact (e : E →L[ℝ] F).le_opNorm x
      _ = ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e x‖ * ‖x‖ := by ring
  exact le_of_mul_le_mul_right hsq hx_pos

end DualNormCLM

/-! ### 2. Linear Minimization Oracles on Arbitrary Norm Balls -/

section LMO

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Closed-form inner-product value of a linear minimization oracle on the preimage norm ball
`{x : E | ‖e x‖ ≤ η}` for `0 ≤ η`. -/
theorem lmo_closedBall_preimage_inner_eq (e : E ≃L[ℝ] F) {η : ℝ} (hη : 0 ≤ η) {u v : E}
    (hv : IsLinearMinOracle {x : E | ‖e x‖ ≤ η} u v) :
    ‖e v‖ ≤ η ∧ ⟪u, v⟫_ℝ = -η * ‖dualOfInner e u‖ := by
  refine ⟨hv.mem, ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · rw [Subsingleton.elim u 0, Subsingleton.elim v 0]; simp
  have : Nontrivial F := e.injective.nontrivial
  have hlower : -η * ‖dualOfInner e u‖ ≤ ⟪u, v⟫_ℝ := by
    have h1 : -⟪u, v⟫_ℝ ≤ ‖dualOfInner e u‖ * η := by
      calc -⟪u, v⟫_ℝ = -(dualOfInner e u (e v)) := by
            rw [NonsmoothOptimization.dualOfInner_apply_equiv]
        _ ≤ |dualOfInner e u (e v)| := neg_le_abs _
        _ ≤ ‖dualOfInner e u‖ * ‖e v‖ := by
            simpa [Real.norm_eq_abs] using (dualOfInner e u).le_opNorm (e v)
        _ ≤ ‖dualOfInner e u‖ * η := mul_le_mul_of_nonneg_left hv.mem (norm_nonneg _)
    linarith
  have hupper : ⟪u, v⟫_ℝ ≤ -η * ‖dualOfInner e u‖ := by
    rcases hη.eq_or_lt with rfl | hη_pos
    · simpa using hv.inner_le (show (0 : E) ∈ {x : E | ‖e x‖ ≤ (0 : ℝ)} by simp)
    · have hdual : ‖dualOfInner e u‖ ≤ (-⟪u, v⟫_ℝ) / η := by
        rw [NormedSpace.norm_strongDual_eq_sSup]
        refine csSup_le (NormedSpace.dualNormQuotientSet_nonempty _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
        let z : E := (-η / ‖y‖) • e.symm y
        have hz_mem : z ∈ {x : E | ‖e x‖ ≤ η} := by
          change ‖e ((-η / ‖y‖) • e.symm y)‖ ≤ η
          rw [map_smul, e.apply_symm_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_pos hη_pos, abs_of_pos hy_pos, div_mul_cancel₀ _ hy_pos.ne']
        have hle := hv.inner_le hz_mem
        rw [show ⟪u, z⟫_ℝ = -(η * (dualOfInner e u y / ‖y‖)) by
          simp [z, real_inner_smul_right, NonsmoothOptimization.dualOfInner_apply]; ring] at hle
        exact (le_div_iff₀ hη_pos).2 (by linarith)
      have hmul : ‖dualOfInner e u‖ * η ≤ -⟪u, v⟫_ℝ := (le_div_iff₀ hη_pos).1 hdual
      linarith
  exact le_antisymm hupper hlower

/-- Existence of a linear minimization oracle on the preimage norm ball `{x : E | ‖e x‖ ≤ η}` in
finite dimension whenever `0 ≤ η`. -/
theorem exists_isLinearMinOracle_closedBall_preimage [FiniteDimensional ℝ E] (e : E ≃L[ℝ] F)
    {η : ℝ} (hη : 0 ≤ η) (u : E) :
    ∃ v : E, IsLinearMinOracle {x : E | ‖e x‖ ≤ η} u v := by
  have : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  have hcomp : IsCompact ({x : E | ‖e x‖ ≤ η}) := by
    have hpre : {x : E | ‖e x‖ ≤ η} = e ⁻¹' Metric.closedBall (0 : F) η := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpre]
    exact e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (0 : F) η)
  exact exists_isLinearMinOracle_of_isCompact hcomp ⟨0, by simpa using hη⟩ u

end LMO

/-! ### 3. Symmetric `(L₀, L₁)` Gradient Smoothness and Grönwall Bounds -/

section RelaxedGradLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Symmetric `(L₀, L₁)` gradient smoothness** in the norm `e : E ≃L[ℝ] F`: `0 ≤ L₀`, `0 ≤ L₁`,
`f` is everywhere Fréchet differentiable, and on every segment `[x, y]` the dual gradient norm
`u ↦ ‖dualOfInner e (gradient f u)‖` is bounded above with
`‖dualOfInner e (∇f x - ∇f y)‖ ≤ (L₀ + L₁ * sup_{[x,y]} ‖dualOfInner e (∇f)‖) * ‖e (x - y)‖`. -/
def IsRelaxedGradLipschitz (e : E ≃L[ℝ] F) (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
    ∀ x y : E,
      BddAbove ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) ∧
      ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
        (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
          ‖e (x - y)‖

/-- Definitional unfolding of `Optimization.IsRelaxedGradLipschitz`. -/
theorem isRelaxedGradLipschitz_def (e : E ≃L[ℝ] F) (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsRelaxedGradLipschitz e L₀ L₁ f =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E,
          BddAbove ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) ∧
          ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
            (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
              ‖e (x - y)‖) := by
  rfl

/-- Equivalence characterization of `Optimization.IsRelaxedGradLipschitz`. -/
@[simp, grind =]
theorem isRelaxedGradLipschitz_iff {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ} :
    IsRelaxedGradLipschitz e L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E,
          BddAbove ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) ∧
          ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
            (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
              ‖e (x - y)‖ :=
  Iff.rfl

private theorem nonempty_dualNorm_gradient_segment (e : E ≃L[ℝ] F) (f : E → ℝ) (x y : E) :
    ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y).Nonempty :=
  ⟨_, x, left_mem_segment ℝ x y, rfl⟩

private theorem sSup_dualNorm_gradient_segment_nonneg (e : E ≃L[ℝ] F) (f : E → ℝ) (x y : E) :
    0 ≤ sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

namespace IsRelaxedGradLipschitz

/-- Nonnegativity of `L₀` in `IsRelaxedGradLipschitz`. -/
theorem nonneg_left {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) : 0 ≤ L₀ := h.1

/-- Nonnegativity of `L₁` in `IsRelaxedGradLipschitz`. -/
theorem nonneg_right {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) : 0 ≤ L₁ := h.2.1

/-- Global Fréchet differentiability of `f` under `IsRelaxedGradLipschitz`. -/
theorem differentiable {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) : Differentiable ℝ f := h.2.2.1

/-- Boundedness above of the dual gradient norm along any segment `[x, y]`. -/
theorem bddAbove_segment {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    BddAbove ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) :=
  (h.2.2.2 x y).1

/-- Segment-supremum dual-norm gradient increment inequality. -/
theorem norm_dualOfInner_sub_le {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
      (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
        ‖e (x - y)‖ :=
  (h.2.2.2 x y).2

/-- Monotonicity of `IsRelaxedGradLipschitz` in `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono {e : E ≃L[ℝ] F} {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') :
    IsRelaxedGradLipschitz e L₀' L₁' f := by
  refine ⟨h.nonneg_left.trans hL₀, h.nonneg_right.trans hL₁, h.differentiable,
    fun x y ↦ ⟨h.bddAbove_segment x y, (h.norm_dualOfInner_sub_le x y).trans ?_⟩⟩
  have hs := sSup_dualNorm_gradient_segment_nonneg e f x y
  gcongr

end IsRelaxedGradLipschitz

/-- Constructing `IsRelaxedGradLipschitz` when `gradient f` is globally continuous. -/
theorem isRelaxedGradLipschitz_of_continuous_gradient (e : E ≃L[ℝ] F) {L₀ L₁ : ℝ} {f : E → ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hdiff : Differentiable ℝ f)
    (hcont : Continuous (gradient f))
    (hbound : ∀ x y : E,
      ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
        (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
          ‖e (x - y)‖) :
    IsRelaxedGradLipschitz e L₀ L₁ f := by
  refine ⟨hL₀, hL₁, hdiff, fun x y ↦ ⟨?_, hbound x y⟩⟩
  have hcomp : IsCompact (segment ℝ x y) :=
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  exact (hcomp.image ((NonsmoothOptimization.continuous_dualOfInner e).comp hcont).norm).bddAbove

/-- Any everywhere differentiable function with globally `L₀`-Lipschitz gradient in the dual
norm of `e` is `(L₀, L₁)`-relaxed gradient Lipschitz for every `L₁ ≥ 0`. -/
theorem isRelaxedGradLipschitz_of_lipschitz_grad (e : E ≃L[ℝ] F) {L₀ L₁ : ℝ} {f : E → ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y : E, ‖dualOfInner e (gradient f x - gradient f y)‖ ≤ L₀ * ‖e (x - y)‖) :
    IsRelaxedGradLipschitz e L₀ L₁ f := by
  have hcont : Continuous (gradient f) := by
    have hlipE : LipschitzWith (Real.toNNReal (‖(e : E →L[ℝ] F)‖ * L₀ * ‖(e : E →L[ℝ] F)‖))
        (gradient f) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      calc ‖gradient f x - gradient f y‖
          ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e (gradient f x - gradient f y)‖ :=
            norm_le_opNorm_mul_dualOfInner e _
        _ ≤ ‖(e : E →L[ℝ] F)‖ * (L₀ * ‖e (x - y)‖) := by gcongr; exact hlip x y
        _ ≤ ‖(e : E →L[ℝ] F)‖ * (L₀ * (‖(e : E →L[ℝ] F)‖ * ‖x - y‖)) := by
            gcongr; exact (e : E →L[ℝ] F).le_opNorm (x - y)
        _ = ‖(e : E →L[ℝ] F)‖ * L₀ * ‖(e : E →L[ℝ] F)‖ * ‖x - y‖ := by ring
    exact hlipE.continuous
  refine isRelaxedGradLipschitz_of_continuous_gradient e hL₀ hL₁ hdiff hcont fun x y ↦ ?_
  refine (hlip x y).trans ?_
  have hs := sSup_dualNorm_gradient_segment_nonneg e f x y
  gcongr
  nlinarith

namespace IsRelaxedGradLipschitz

omit [CompleteSpace E] in
private lemma mem_segment_line {x y : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    y + t • (x - y) ∈ segment ℝ x y := by
  rw [segment_symm, segment_eq_image']
  exact ⟨t, ht, rfl⟩

private lemma dualOfInner_gradient_line_lipschitz {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    LipschitzOnWith
      (Real.toNNReal ((L₀ + L₁ * sSup
        ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) * ‖e (x - y)‖))
      (fun t : ℝ ↦ dualOfInner e (gradient f (y + t • (x - y)))) (Icc (0 : ℝ) 1) := by
  set S := sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)
  have hS0 : 0 ≤ S := sSup_dualNorm_gradient_segment_nonneg e f x y
  have hK0 : 0 ≤ (L₀ + L₁ * S) * ‖e (x - y)‖ := by
    have := h.nonneg_left; have := h.nonneg_right; positivity
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq,
    ← NonsmoothOptimization.dualOfInner_sub]
  have hsSup_le :
      sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
        segment ℝ (y + s • (x - y)) (y + t • (x - y))) ≤ S :=
    csSup_le_csSup (h.bddAbove_segment x y) (nonempty_dualNorm_gradient_segment e f _ _)
      (image_mono ((convex_segment x y).segment_subset
        (mem_segment_line hs) (mem_segment_line ht)))
  have hdiff : e ((y + s • (x - y)) - (y + t • (x - y))) = (s - t) • e (x - y) := by
    rw [show (y + s • (x - y)) - (y + t • (x - y)) = (s - t) • (x - y) by module, map_smul]
  calc ‖dualOfInner e (gradient f (y + s • (x - y)) - gradient f (y + t • (x - y)))‖
      ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
          segment ℝ (y + s • (x - y)) (y + t • (x - y)))) *
          ‖e ((y + s • (x - y)) - (y + t • (x - y)))‖ := h.norm_dualOfInner_sub_le _ _
    _ ≤ (L₀ + L₁ * S) * (|s - t| * ‖e (x - y)‖) := by
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have := h.nonneg_right
        gcongr
    _ = (L₀ + L₁ * S) * ‖e (x - y)‖ * |s - t| := by ring

/-- Restriction of `gradient f` to the line segment `t ↦ y + t • (x - y)` is Lipschitz on
`Icc 0 1`. -/
theorem lipschitzOnWith_gradient_segment {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    LipschitzOnWith
      (Real.toNNReal (‖(e : E →L[ℝ] F)‖ * (L₀ + L₁ * sSup
        ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) * ‖e (x - y)‖))
      (fun t : ℝ ↦ gradient f (y + t • (x - y))) (Icc (0 : ℝ) 1) := by
  set S := sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)
  have hS0 : 0 ≤ S := sSup_dualNorm_gradient_segment_nonneg e f x y
  have hK0 : 0 ≤ ‖(e : E →L[ℝ] F)‖ * (L₀ + L₁ * S) * ‖e (x - y)‖ := by
    have := h.nonneg_left; have := h.nonneg_right; positivity
  have hdual := h.dualOfInner_gradient_line_lipschitz x y
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq]
  have h1 := hdual.dist_le_mul s hs t ht
  rw [Real.coe_toNNReal _ (by have := h.nonneg_left; have := h.nonneg_right; positivity),
    dist_eq_norm, Real.dist_eq, ← NonsmoothOptimization.dualOfInner_sub] at h1
  calc ‖gradient f (y + s • (x - y)) - gradient f (y + t • (x - y))‖
      ≤ ‖(e : E →L[ℝ] F)‖ *
          ‖dualOfInner e (gradient f (y + s • (x - y)) - gradient f (y + t • (x - y)))‖ :=
        norm_le_opNorm_mul_dualOfInner e _
    _ ≤ ‖(e : E →L[ℝ] F)‖ * ((L₀ + L₁ * S) * ‖e (x - y)‖ * |s - t|) := by gcongr
    _ = ‖(e : E →L[ℝ] F)‖ * (L₀ + L₁ * S) * ‖e (x - y)‖ * |s - t| := by ring

/-- Continuity of `t ↦ gradient f (y + t • (x - y))` on `Icc 0 1`. -/
theorem continuousOn_gradient_segment {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    ContinuousOn (fun t : ℝ ↦ gradient f (y + t • (x - y))) (Icc (0 : ℝ) 1) :=
  (h.lipschitzOnWith_gradient_segment x y).continuousOn

/-- Along any line segment `[y, x]`, the local smoothness profile
`t ↦ L₀ + L₁ * ‖dualOfInner e (gradient f (y + t • (x - y)))‖` is absolutely continuous on
`[0, 1]`. -/
theorem absolutelyContinuousOnInterval_localSmoothness {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ}
    {f : E → ℝ} (h : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ L₀ + L₁ * ‖dualOfInner e (gradient f (y + t • (x - y)))‖) 0 1 := by
  set S := sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)
  have hS0 : 0 ≤ S := sSup_dualNorm_gradient_segment_nonneg e f x y
  have hK0 : 0 ≤ L₁ * ((L₀ + L₁ * S) * ‖e (x - y)‖) := by
    have := h.nonneg_left; have := h.nonneg_right; positivity
  have hdual := h.dualOfInner_gradient_line_lipschitz x y
  refine LipschitzOnWith.absolutelyContinuousOnInterval
    (K := Real.toNNReal (L₁ * ((L₀ + L₁ * S) * ‖e (x - y)‖))) ?_
  rw [uIcc_of_le zero_le_one]
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal _ hK0, Real.dist_eq, Real.dist_eq,
    show (L₀ + L₁ * ‖dualOfInner e (gradient f (y + s • (x - y)))‖) -
      (L₀ + L₁ * ‖dualOfInner e (gradient f (y + t • (x - y)))‖) =
      L₁ * (‖dualOfInner e (gradient f (y + s • (x - y)))‖ -
        ‖dualOfInner e (gradient f (y + t • (x - y)))‖) by ring,
    abs_mul, abs_of_nonneg h.nonneg_right]
  have h1 := hdual.dist_le_mul s hs t ht
  rw [Real.coe_toNNReal _ (by have := h.nonneg_left; have := h.nonneg_right; positivity),
    dist_eq_norm, Real.dist_eq] at h1
  exact (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans h1) h.nonneg_right).trans_eq
    (by ring)

private lemma sSup_dualNorm_segment_step_le {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : s + h ≤ 1) :
    sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
        segment ℝ (y + (s + h) • (x - y)) (y + s • (x - y))) ≤
      ‖dualOfInner e (gradient f (y + s • (x - y)))‖ +
        (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
          ‖e (x - y)‖ * h := by
  have hdual := hf.dualOfInner_gradient_line_lipschitz x y
  set S := sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)
  have hS0 : 0 ≤ S := sSup_dualNorm_gradient_segment_nonneg e f x y
  have hK0 : 0 ≤ (L₀ + L₁ * S) * ‖e (x - y)‖ := by
    have := hf.nonneg_left; have := hf.nonneg_right; positivity
  refine csSup_le (nonempty_dualNorm_gradient_segment e f _ _) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [segment_eq_image'] at hu
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hu
  set t' : ℝ := s + (1 - θ) * h
  have hpt : (y + (s + h) • (x - y)) + θ • ((y + s • (x - y)) - (y + (s + h) • (x - y))) =
      y + t' • (x - y) := by
    simp only [t']; module
  have h1θh : 0 ≤ (1 - θ) * h := mul_nonneg (sub_nonneg.2 hθ1) hh0.le
  have hle_h : (1 - θ) * h ≤ h := mul_le_of_le_one_left hh0.le (by linarith)
  have ht'_mem : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
  have hdist := hdual.dist_le_mul t' ht'_mem s (Ico_subset_Icc_self hs)
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq,
    show t' - s = (1 - θ) * h by simp [t'], abs_of_nonneg h1θh] at hdist
  have hnorm_diff : ‖dualOfInner e (gradient f (y + t' • (x - y)))‖ -
      ‖dualOfInner e (gradient f (y + s • (x - y)))‖ ≤ (L₀ + L₁ * S) * ‖e (x - y)‖ * h :=
    calc ‖dualOfInner e (gradient f (y + t' • (x - y)))‖ -
          ‖dualOfInner e (gradient f (y + s • (x - y)))‖
        ≤ ‖dualOfInner e (gradient f (y + t' • (x - y))) -
            dualOfInner e (gradient f (y + s • (x - y)))‖ := norm_sub_norm_le _ _
      _ ≤ (L₀ + L₁ * S) * ‖e (x - y)‖ * ((1 - θ) * h) := hdist
      _ ≤ (L₀ + L₁ * S) * ‖e (x - y)‖ * h := mul_le_mul_of_nonneg_left hle_h hK0
  change ‖dualOfInner e (gradient f
      ((y + (s + h) • (x - y)) + θ • ((y + s • (x - y)) - (y + (s + h) • (x - y)))))‖ ≤ _
  rw [hpt]
  linarith

private lemma tendsto_sSup_dualNorm_segment_step {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto
      (fun h : ℝ ↦ sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
        segment ℝ (y + (s + h) • (x - y)) (y + s • (x - y))))
      (𝓝[>] 0) (𝓝 ‖dualOfInner e (gradient f (y + s • (x - y)))‖) := by
  set K := (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
    ‖e (x - y)‖
  set L := ‖dualOfInner e (gradient f (y + s • (x - y)))‖
  have hnhds : Ioo (0 : ℝ) (1 - s) ∈ 𝓝[>] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (1 - s), Iio_mem_nhds (sub_pos.2 hs.2), fun h ⟨hh1, hh0⟩ ↦ ⟨hh0, hh1⟩⟩
  have htop : Tendsto (fun h : ℝ ↦ L + K * h) (𝓝[>] 0) (𝓝 L) :=
    ((by fun_prop : Continuous fun h : ℝ ↦ L + K * h).tendsto' 0 L (by simp)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hnhds] with h hh
    exact le_csSup (hf.bddAbove_segment _ _) ⟨_, right_mem_segment ℝ _ _, rfl⟩
  · filter_upwards [hnhds] with h hh
    exact sSup_dualNorm_segment_step_le hf x y hs hh.1 (by linarith [hh.2])

/-- **Lemma 1(i): Exponential growth bound on the local smoothness.** For any `(L₀, L₁)`-relaxed
gradient Lipschitz function `f` (`0 ≤ L₀`, `0 ≤ L₁`),
`L₀ + L₁ * ‖dualOfInner e (∇f x)‖ ≤
  (L₀ + L₁ * ‖dualOfInner e (∇f y)‖) * exp (L₁ * ‖e (x - y)‖)`. -/
theorem localSmoothness_le_mul_exp {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ ≤
      (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖) := by
  rcases hf.nonneg_right.eq_or_lt with hL₁ | hL₁
  · simp [← hL₁]
  let φ : ℝ → ℝ := fun t ↦ L₀ + L₁ * ‖dualOfInner e (gradient f (y + t • (x - y)))‖
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hf.absolutelyContinuousOnInterval_localSmoothness x y
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hφ_ac.continuousOn
  have hae1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.2 (by simp)
  have hderiv_le : ∀ᵐ s : ℝ, s ∈ uIcc (0 : ℝ) 1 → deriv φ s ≤ L₁ * ‖e (x - y)‖ * φ s := by
    filter_upwards [hφ_ac.ae_differentiableAt, hae1] with s hds hs1 hsI
    have hs_ico : s ∈ Ico (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one] at hsI; exact ⟨hsI.1, lt_of_le_of_ne hsI.2 hs1⟩
    have hlhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (s + h) - φ s)) (𝓝[>] 0) (𝓝 (deriv φ s)) := by
      simpa [smul_eq_mul] using (hds hsI).hasDerivAt.tendsto_slope_zero_right
    have hrhs := (((tendsto_sSup_dualNorm_segment_step hf x y hs_ico).const_mul L₁).const_add
      L₀).const_mul (L₁ * ‖e (x - y)‖)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hsub := hf.norm_dualOfInner_sub_le (y + (s + h) • (x - y)) (y + s • (x - y))
    have hdiff : e ((y + (s + h) • (x - y)) - (y + s • (x - y))) = h • e (x - y) := by
      rw [show (y + (s + h) • (x - y)) - (y + s • (x - y)) = h • (x - y) by module, map_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hsub
    have hstep : φ (s + h) - φ s ≤ L₁ * ‖dualOfInner e
        (gradient f (y + (s + h) • (x - y)) - gradient f (y + s • (x - y)))‖ := by
      rw [show φ (s + h) - φ s = L₁ * (‖dualOfInner e (gradient f (y + (s + h) • (x - y)))‖ -
          ‖dualOfInner e (gradient f (y + s • (x - y)))‖) by simp only [φ]; ring,
        NonsmoothOptimization.dualOfInner_sub]
      exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) hL₁.le
    calc h⁻¹ * (φ (s + h) - φ s)
        ≤ h⁻¹ * (L₁ * ((L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
            segment ℝ (y + (s + h) • (x - y)) (y + s • (x - y)))) * (h * ‖e (x - y)‖))) := by
          gcongr; exact hstep.trans (mul_le_mul_of_nonneg_left hsub hL₁.le)
      _ = L₁ * ‖e (x - y)‖ * (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
            segment ℝ (y + (s + h) • (x - y)) (y + s • (x - y)))) := by field_simp [hh.ne']
  have hint_ineq : ∀ t ∈ Icc (0 : ℝ) 1,
      φ t ≤ φ 0 + (L₁ * ‖e (x - y)‖) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
    have hle_int := intervalIntegral.integral_mono_ae_restrict (μ := volume) ht.1
      (hφ_ac.mono hsub).intervalIntegrable_deriv
      ((hφ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul _)
      (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hderiv_le] with s hs hsI
        exact hs (hsub (uIcc_of_le ht.1 ▸ hsI)))
    rw [(hφ_ac.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hle_int
    linarith
  simpa [φ] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc
    (by positivity) (ae_restrict_of_forall_mem measurableSet_Icc hint_ineq)
    (right_mem_Icc.2 zero_le_one) (hint_ineq 1 (right_mem_Icc.2 zero_le_one))

/-- **Lemma 1(ii): Exponential gradient increment bound:**
`‖dualOfInner e (∇f x - ∇f y)‖` is bounded by
`(L₀ + L₁ * ‖dualOfInner e (∇f y)‖) * exp (L₁ * ‖e (x - y)‖) * ‖e (x - y)‖`. -/
theorem norm_dualOfInner_gradient_sub_le_exp {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    ‖dualOfInner e (gradient f x - gradient f y)‖ ≤
      (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖) * ‖e (x - y)‖ := by
  set B := (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖)
  have hseg : L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) ≤ B := by
    rcases hf.nonneg_right.eq_or_lt with hL₁ | hL₁
    · simp [B, ← hL₁]
    · have hpt : ∀ u ∈ segment ℝ x y, ‖dualOfInner e (gradient f u)‖ ≤ (B - L₀) / L₁ := by
        intro u hu
        rw [segment_symm, segment_eq_image'] at hu
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
        have hloc := hf.localSmoothness_le_mul_exp (y + t • (x - y)) y
        have he_le : ‖e ((y + t • (x - y)) - y)‖ ≤ ‖e (x - y)‖ := by
          rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          exact mul_le_of_le_one_left (norm_nonneg _) ht1
        have hnn : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f y)‖ := by
          have := hf.nonneg_left; positivity
        have hloc_le : L₀ + L₁ * ‖dualOfInner e (gradient f (y + t • (x - y)))‖ ≤ B :=
          hloc.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left he_le hL₁.le)) hnn)
        exact (le_div_iff₀ hL₁).2 (by linarith)
      have hsSup := csSup_le (nonempty_dualNorm_gradient_segment e f x y) (by
        rintro _ ⟨u, hu, rfl⟩; exact hpt u hu)
      have hmul := mul_le_mul_of_nonneg_left hsSup hL₁.le
      rw [mul_div_cancel₀ _ hL₁.ne'] at hmul
      linarith
  exact (hf.norm_dualOfInner_sub_le x y).trans (mul_le_mul_of_nonneg_right hseg (norm_nonneg _))

end IsRelaxedGradLipschitz

/-- Expressing `bregmanDivergence f x y` via `gradient f y` on a real Hilbert space. -/
theorem bregmanDivergence_eq_sub_inner_gradient (f : E → ℝ) (x y : E) :
    bregmanDivergence f x y = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by
  rw [bregmanDivergence_def, ← toDual_gradient (𝕜 := ℝ), InnerProductSpace.toDual_apply_apply]

namespace IsRelaxedGradLipschitz

/-- **Lemma 1(iii): Exponential Bregman divergence bound:**
`bregmanDivergence f x y` is bounded by
`((L₀ + L₁ * ‖dualOfInner e (∇f y)‖) * exp (L₁ * ‖e (x - y)‖) / 2) * ‖e (x - y)‖ ^ 2`. -/
theorem bregmanDivergence_le_exp {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    bregmanDivergence f x y ≤
      ((L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖) / 2) *
        ‖e (x - y)‖ ^ 2 := by
  rw [bregmanDivergence_eq_sub_inner_gradient f x y]
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), x - y⟫_ℝ t := fun t ↦ by
    have hγ : HasDerivAt γ (x - y) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf.differentiable (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
  have hcont_g : ContinuousOn (fun t : ℝ ↦ gradient f (γ t)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn_gradient_segment x y
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), x - y⟫_ℝ) volume 0 1 :=
    (ContinuousOn.inner hcont_g continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hdiff_int : f x - f y - ⟪gradient f y, x - y⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f y, x - y⟫_ℝ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t) hint_g
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const, hftc]
    simp [γ]
  rw [hdiff_int]
  set B := (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪gradient f (γ t) - gradient f y, x - y⟫_ℝ ≤ B * ‖e (x - y)‖ ^ 2 * t := by
    intro t ht
    have hgb := hf.norm_dualOfInner_gradient_sub_le_exp (γ t) y
    rw [show e (γ t - y) = t • e (x - y) by simp [γ, map_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hgb
    have hnn : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f y)‖ := by
      have := hf.nonneg_left; have := hf.nonneg_right; positivity
    have hgb' : ‖dualOfInner e (gradient f (γ t) - gradient f y)‖ ≤ B * (t * ‖e (x - y)‖) :=
      hgb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) ht.2) hf.nonneg_right)) hnn)
        (mul_nonneg ht.1 (norm_nonneg _)))
    calc ⟪gradient f (γ t) - gradient f y, x - y⟫_ℝ
        = dualOfInner e (gradient f (γ t) - gradient f y) (e (x - y)) :=
          (NonsmoothOptimization.dualOfInner_apply_equiv e _ _).symm
      _ ≤ ‖dualOfInner e (gradient f (γ t) - gradient f y) (e (x - y))‖ := Real.le_norm_self _
      _ ≤ ‖dualOfInner e (gradient f (γ t) - gradient f y)‖ * ‖e (x - y)‖ :=
          (dualOfInner e _).le_opNorm _
      _ ≤ (B * (t * ‖e (x - y)‖)) * ‖e (x - y)‖ := mul_le_mul_of_nonneg_right hgb' (norm_nonneg _)
      _ = B * ‖e (x - y)‖ ^ 2 * t := by ring
  have hint_lhs :
      IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t) - gradient f y, x - y⟫_ℝ) volume 0 1 :=
    (ContinuousOn.inner (hcont_g.sub continuousOn_const)
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.integral_mono_on zero_le_one hint_lhs
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hpt).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Lemma 1(iii), gradient-linearized difference form.** -/
theorem grad_sub_le_exp {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (x y : E) :
    f x - f y - ⟪gradient f y, x - y⟫_ℝ ≤
      ((L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖) / 2) *
        ‖e (x - y)‖ ^ 2 := by
  simpa only [bregmanDivergence_eq_sub_inner_gradient f x y] using hf.bregmanDivergence_le_exp x y

/-- **Lemma 1(iv): Second-order Hessian dual operator-norm bound.** Whenever `gradient f` is
Fréchet differentiable at `x`,
`‖dualOpCLM e (TauCeti.hessianOperator f x)‖ ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖`. -/
theorem dualOpNorm_hessian_le {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) {x : E} (hd : DifferentiableAt ℝ (gradient f) x) :
    ‖dualOpCLM e (TauCeti.hessianOperator f x)‖ ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ := by
  have hC : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ := by
    have := hf.nonneg_left; have := hf.nonneg_right; positivity
  refine (norm_dualOpCLM_le_iff e (TauCeti.hessianOperator f x) hC).2 fun v ↦ ?_
  have hfd : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) x := by
    rw [← TauCeti.fderiv_gradient]; exact hd.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v))
      (TauCeti.hessianOperator f x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa [Function.comp_def] using hfd.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hlhs : Tendsto
      (fun h : ℝ ↦ ‖dualOfInner e (h⁻¹ • (gradient f (x + h • v) - gradient f x))‖)
      (𝓝[>] 0) (𝓝 ‖dualOfInner e (TauCeti.hessianOperator f x v)‖) :=
    ((continuous_norm.comp (NonsmoothOptimization.continuous_dualOfInner e)).tendsto _).comp
      (by simpa using hline.tendsto_slope_zero_right)
  have htendS : Tendsto
      (fun h : ℝ ↦ sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ (x + h • v) x))
      (𝓝[>] 0) (𝓝 ‖dualOfInner e (gradient f x)‖) := by
    simpa [zero_add, zero_smul, add_sub_cancel_left] using
      tendsto_sSup_dualNorm_segment_step hf (x + v) x ⟨le_rfl, zero_lt_one⟩
  have hrhs := ((htendS.const_mul L₁).const_add L₀).mul_const ‖e v‖
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub := hf.norm_dualOfInner_sub_le (x + h • v) x
  have hdiff : e ((x + h • v) - x) = h • e v := by rw [add_sub_cancel_left, map_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hsub
  rw [NonsmoothOptimization.dualOfInner_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hh)]
  calc h⁻¹ * ‖dualOfInner e (gradient f (x + h • v) - gradient f x)‖
      ≤ h⁻¹ * ((L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
          segment ℝ (x + h • v) x)) * (h * ‖e v‖)) := by gcongr
    _ = (L₀ + L₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
          segment ℝ (x + h • v) x)) * ‖e v‖ := by field_simp [hh.ne']

/-- Corollary of `IsRelaxedGradLipschitz.dualOpNorm_hessian_le` for functions `C²` at `x`. -/
theorem dualOpNorm_hessian_le_of_contDiffAt {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) {x : E} (hf2 : ContDiffAt ℝ 2 f x) :
    ‖dualOpCLM e (TauCeti.hessianOperator f x)‖ ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ :=
  hf.dualOpNorm_hessian_le hf2.hasFDerivAt_gradient.differentiableAt

/-- Corollary of `IsRelaxedGradLipschitz.dualOpNorm_hessian_le` for globally `C²` functions. -/
theorem dualOpNorm_hessian_le_of_contDiff {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (hf2 : ContDiff ℝ 2 f) (x : E) :
    ‖dualOpCLM e (TauCeti.hessianOperator f x)‖ ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ :=
  hf.dualOpNorm_hessian_le_of_contDiffAt (hf2.contDiffAt (x := x))

end IsRelaxedGradLipschitz

end RelaxedGradLipschitz

/-! ### 4. Symmetric `(M₀, M₁)` Hessian Smoothness and Second-Order Taylor Remainder -/

section RelaxedHessianLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Symmetric `(M₀, M₁)` Hessian smoothness** in the norm `e : E ≃L[ℝ] F`: `0 ≤ M₀`, `0 ≤ M₁`,
`f` and `gradient f` are everywhere Fréchet differentiable, and for all `x, y : E`,
`‖dualOpCLM e (H x - H y)‖ ≤ (M₀ + M₁ * sup_{[x,y]} ‖dualOfInner e (∇f)‖) * ‖e (x - y)‖`. -/
def IsRelaxedHessianLipschitz (e : E ≃L[ℝ] F) (M₀ M₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ M₀ ∧ 0 ≤ M₁ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
    ∀ x y : E,
      ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f y)‖ ≤
        (M₀ + M₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
          ‖e (x - y)‖

/-- Definitional unfolding of `Optimization.IsRelaxedHessianLipschitz`. -/
theorem isRelaxedHessianLipschitz_def (e : E ≃L[ℝ] F) (M₀ M₁ : ℝ) (f : E → ℝ) :
    IsRelaxedHessianLipschitz e M₀ M₁ f =
      (0 ≤ M₀ ∧ 0 ≤ M₁ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E,
          ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f y)‖ ≤
            (M₀ + M₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
              ‖e (x - y)‖) := by
  rfl

/-- Equivalence characterization of `Optimization.IsRelaxedHessianLipschitz`. -/
@[simp, grind =]
theorem isRelaxedHessianLipschitz_iff {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ} :
    IsRelaxedHessianLipschitz e M₀ M₁ f ↔
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E,
          ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f y)‖ ≤
            (M₀ + M₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
              ‖e (x - y)‖ :=
  Iff.rfl

namespace IsRelaxedHessianLipschitz

/-- Nonnegativity of `M₀` in `IsRelaxedHessianLipschitz`. -/
theorem nonneg_left {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) : 0 ≤ M₀ := h.1

/-- Nonnegativity of `M₁` in `IsRelaxedHessianLipschitz`. -/
theorem nonneg_right {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) : 0 ≤ M₁ := h.2.1

/-- Global differentiability of `f` under `IsRelaxedHessianLipschitz`. -/
theorem differentiable {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) : Differentiable ℝ f := h.2.2.1

/-- Global differentiability of `gradient f` under `IsRelaxedHessianLipschitz`. -/
theorem differentiable_gradient {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) : Differentiable ℝ (gradient f) := h.2.2.2.1

/-- Global continuity of `gradient f` under `IsRelaxedHessianLipschitz`. -/
theorem continuous_gradient {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) : Continuous (gradient f) :=
  h.differentiable_gradient.continuous

/-- Boundedness above of `u ↦ ‖dualOfInner e (gradient f u)‖` along any segment `[x, y]`. -/
theorem bddAbove_segment {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) (x y : E) :
    BddAbove ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y) := by
  have hcomp : IsCompact (segment ℝ x y) :=
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  exact (hcomp.image
    ((NonsmoothOptimization.continuous_dualOfInner e).comp h.continuous_gradient).norm).bddAbove

/-- Segment-supremum dual operator-norm Hessian increment bound. -/
theorem norm_dualOpCLM_sub_le {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) (x y : E) :
    ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f y)‖ ≤
      (M₀ + M₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)) *
        ‖e (x - y)‖ :=
  h.2.2.2.2 x y

/-- Monotonicity of `IsRelaxedHessianLipschitz` in `M₀ ≤ M₀'` and `M₁ ≤ M₁'`. -/
theorem mono {e : E ≃L[ℝ] F} {M₀ M₁ M₀' M₁' : ℝ} {f : E → ℝ}
    (h : IsRelaxedHessianLipschitz e M₀ M₁ f) (hM₀ : M₀ ≤ M₀') (hM₁ : M₁ ≤ M₁') :
    IsRelaxedHessianLipschitz e M₀' M₁' f := by
  refine ⟨h.nonneg_left.trans hM₀, h.nonneg_right.trans hM₁, h.differentiable,
    h.differentiable_gradient, fun x y ↦ (h.norm_dualOpCLM_sub_le x y).trans ?_⟩
  have hs := sSup_dualNorm_gradient_segment_nonneg e f x y
  gcongr

end IsRelaxedHessianLipschitz

/-- Second-order gradient Taylor remainder `∇f(x) - ∇f(y) - ∇²f(y)(x - y)`. -/
def secondOrderTaylorErr (f : E → ℝ) (x y : E) : E :=
  gradient f x - gradient f y - TauCeti.hessianOperator f y (x - y)

/-- Definitional unfolding of `Optimization.secondOrderTaylorErr`. -/
theorem secondOrderTaylorErr_def (f : E → ℝ) (x y : E) :
    secondOrderTaylorErr f x y =
      gradient f x - gradient f y - TauCeti.hessianOperator f y (x - y) := by
  rfl

/-- Diagonal vanishing of `Optimization.secondOrderTaylorErr`. -/
@[simp, grind =]
theorem secondOrderTaylorErr_self (f : E → ℝ) (x : E) :
    secondOrderTaylorErr f x x = 0 := by
  simp [secondOrderTaylorErr_def]

/-- **Lemma 2: Second-order Taylor remainder bound** under joint `(L₀, L₁)`-gradient and
`(M₀, M₁)`-Hessian relaxed smoothness. -/
theorem norm_dualOfInner_secondOrderTaylorErr_le {e : E ≃L[ℝ] F} {L₀ L₁ M₀ M₁ : ℝ} {f : E → ℝ}
    (hg : IsRelaxedGradLipschitz e L₀ L₁ f) (hh : IsRelaxedHessianLipschitz e M₀ M₁ f)
    (x y : E) :
    ‖dualOfInner e (secondOrderTaylorErr f x y)‖ ≤
      ((M₀ + M₁ * ‖dualOfInner e (gradient f y)‖) / 2) * ‖e (x - y)‖ ^ 2 +
        (M₁ / 3) * (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) *
          Real.exp (L₁ * ‖e (x - y)‖) * ‖e (x - y)‖ ^ 3 := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ gradient f (γ s)) (TauCeti.hessianOperator f (γ t) (x - y)) t := by
    intro t
    have hγ : HasDerivAt γ (x - y) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hfd : HasFDerivAt (gradient f) (TauCeti.hessianOperator f (γ t)) (γ t) := by
      rw [← TauCeti.fderiv_gradient]; exact (hh.differentiable_gradient (γ t)).hasFDerivAt
    simpa [Function.comp_def] using hfd.comp_hasDerivAt t hγ
  have hH_cont : ContinuousOn (fun t : ℝ ↦ TauCeti.hessianOperator f (γ t) (x - y))
      (Icc (0 : ℝ) 1) := by
    set S := sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ x y)
    have hS0 : 0 ≤ S := sSup_dualNorm_gradient_segment_nonneg e f x y
    have hK0 : 0 ≤ ‖(e : E →L[ℝ] F)‖ * ((M₀ + M₁ * S) * ‖e (x - y)‖ ^ 2) := by
      have := hh.nonneg_left; have := hh.nonneg_right; positivity
    refine (LipschitzOnWith.of_dist_le_mul
        (K := Real.toNNReal (‖(e : E →L[ℝ] F)‖ * ((M₀ + M₁ * S) * ‖e (x - y)‖ ^ 2)))
        fun s hs t ht ↦ ?_).continuousOn
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq, ← sub_apply]
    have hseg_s : γ s ∈ segment ℝ x y := by
      rw [segment_symm, segment_eq_image']; exact ⟨s, hs, rfl⟩
    have hseg_t : γ t ∈ segment ℝ x y := by
      rw [segment_symm, segment_eq_image']; exact ⟨t, ht, rfl⟩
    have hsSup_le : sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) ''
        segment ℝ (γ s) (γ t)) ≤ S :=
      csSup_le_csSup (hh.bddAbove_segment x y) (nonempty_dualNorm_gradient_segment e f _ _)
        (image_mono ((convex_segment x y).segment_subset hseg_s hseg_t))
    have hdiff : e (γ s - γ t) = (s - t) • e (x - y) := by
      rw [show γ s - γ t = (s - t) • (x - y) by simp [γ]; module, map_smul]
    calc ‖(TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f (γ t)) (x - y)‖
        ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e
            ((TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f (γ t)) (x - y))‖ :=
          norm_le_opNorm_mul_dualOfInner e _
      _ ≤ ‖(e : E →L[ℝ] F)‖ *
            (‖dualOpCLM e (TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f (γ t))‖ *
              ‖e (x - y)‖) := by
          gcongr; exact norm_dualOfInner_apply_le_dualOpCLM e _ _
      _ ≤ ‖(e : E →L[ℝ] F)‖ * (((M₀ + M₁ * S) * (|s - t| * ‖e (x - y)‖)) * ‖e (x - y)‖) := by
          gcongr
          refine (hh.norm_dualOpCLM_sub_le (γ s) (γ t)).trans ?_
          rw [hdiff, norm_smul, Real.norm_eq_abs]; have := hh.nonneg_right; gcongr
      _ = ‖(e : E →L[ℝ] F)‖ * ((M₀ + M₁ * S) * ‖e (x - y)‖ ^ 2) * |s - t| := by ring
  have hH_int : IntervalIntegrable (fun t : ℝ ↦ TauCeti.hessianOperator f (γ t) (x - y))
      volume 0 1 := hH_cont.intervalIntegrable_of_Icc zero_le_one
  have hrem_int : IntervalIntegrable
      (fun t : ℝ ↦ (TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))
      volume 0 1 := by
    simpa only [sub_apply] using hH_int.sub intervalIntegrable_const
  have herr_eq : secondOrderTaylorErr f x y =
      ∫ t in (0 : ℝ)..1, (TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y)
        (x - y) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t) hH_int
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub hH_int intervalIntegrable_const, hftc,
      intervalIntegral.integral_const, sub_zero, one_smul]
    simp [secondOrderTaylorErr_def, γ]
  have hnorm_le_int : ‖dualOfInner e (secondOrderTaylorErr f x y)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖dualOfInner e
        ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖ := by
    have hdual_eq : dualOfInner e (secondOrderTaylorErr f x y) = ∫ t in (0 : ℝ)..1,
        dualOfInnerCLM e ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y)
          (x - y)) := by
      rw [herr_eq, ← dualOfInnerCLM_apply, (dualOfInnerCLM e).intervalIntegral_comp_comm hrem_int]
    rw [hdual_eq]
    simpa [dualOfInnerCLM_apply] using intervalIntegral.norm_integral_le_integral_norm zero_le_one
  set A : ℝ := M₀ + M₁ * ‖dualOfInner e (gradient f y)‖
  set B : ℝ := (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) * Real.exp (L₁ * ‖e (x - y)‖)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualOfInner e ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖ ≤
        A * ‖e (x - y)‖ ^ 2 * t + M₁ * B * ‖e (x - y)‖ ^ 3 * t ^ 2 := by
    intro t ht
    have hsSup_seg : sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ (γ t) y) ≤
        ‖dualOfInner e (gradient f y)‖ + t * B * ‖e (x - y)‖ := by
      refine csSup_le (nonempty_dualNorm_gradient_segment e f _ _) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [segment_symm, segment_eq_image'] at hu
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hu
      set u' : E := y + θ • (γ t - y)
      have hgrad_sub := hg.norm_dualOfInner_gradient_sub_le_exp u' y
      have heu' : e (u' - y) = (θ * t) • e (x - y) := by
        rw [show u' - y = (θ * t) • (x - y) by simp only [u', γ]; module, map_smul]
      rw [heu', norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ0 ht.1)] at hgrad_sub
      have hθt_le1 : θ * t ≤ 1 := by
        calc θ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hθ1 ht.1
          _ ≤ 1 := by linarith [ht.2]
      have hB_nn : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f y)‖ := by
        have := hg.nonneg_left; have := hg.nonneg_right; positivity
      have hθt_le : θ * t * ‖e (x - y)‖ ≤ t * ‖e (x - y)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.1 hθ1) (norm_nonneg _)
      have hexp_le : (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) *
          Real.exp (L₁ * (θ * t * ‖e (x - y)‖)) ≤ B :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hθt_le1)
            hg.nonneg_right)) hB_nn
      have hgrad_sub' : ‖dualOfInner e (gradient f u' - gradient f y)‖ ≤ t * B * ‖e (x - y)‖ :=
        (hgrad_sub.trans (mul_le_mul hexp_le hθt_le
          (mul_nonneg (mul_nonneg hθ0 ht.1) (norm_nonneg _))
          (mul_nonneg hB_nn (Real.exp_pos _).le))).trans_eq (by ring)
      calc ‖dualOfInner e (gradient f u')‖
          = ‖dualOfInner e (gradient f y) +
              (dualOfInner e (gradient f u') - dualOfInner e (gradient f y))‖ := by
            congr 1; abel
        _ ≤ ‖dualOfInner e (gradient f y)‖ +
              ‖dualOfInner e (gradient f u') - dualOfInner e (gradient f y)‖ :=
            norm_add_le _ _
        _ = ‖dualOfInner e (gradient f y)‖ +
              ‖dualOfInner e (gradient f u' - gradient f y)‖ := by
            rw [NonsmoothOptimization.dualOfInner_sub]
        _ ≤ ‖dualOfInner e (gradient f y)‖ + t * B * ‖e (x - y)‖ :=
            add_le_add le_rfl hgrad_sub'
    have h2 := hh.norm_dualOpCLM_sub_le (γ t) y
    rw [show e (γ t - y) = t • e (x - y) by simp [γ, map_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at h2
    have htn : 0 ≤ t * ‖e (x - y)‖ := mul_nonneg ht.1 (norm_nonneg _)
    calc ‖dualOfInner e ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖
        ≤ ‖dualOpCLM e (TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y)‖ *
            ‖e (x - y)‖ := norm_dualOfInner_apply_le_dualOpCLM e _ _
      _ ≤ ((M₀ + M₁ * sSup ((fun u ↦ ‖dualOfInner e (gradient f u)‖) '' segment ℝ (γ t) y)) *
            (t * ‖e (x - y)‖)) * ‖e (x - y)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ ((M₀ + M₁ * (‖dualOfInner e (gradient f y)‖ + t * B * ‖e (x - y)‖)) *
            (t * ‖e (x - y)‖)) * ‖e (x - y)‖ := by have := hh.nonneg_right; gcongr
      _ = A * ‖e (x - y)‖ ^ 2 * t + M₁ * B * ‖e (x - y)‖ ^ 3 * t ^ 2 := by simp only [A]; ring
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖dualOfInner e
      ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖) volume 0 1 := by
    have heq : (fun t : ℝ ↦ ‖dualOfInner e
        ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖) =
        fun t : ℝ ↦ ‖dualOfInnerCLM e
          ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f y) (x - y))‖ := by
      ext t; simp [dualOfInnerCLM_apply]
    rw [heq]
    exact ((dualOfInnerCLM e).continuous.comp_continuousOn
      (hH_cont.sub continuousOn_const)).norm.intervalIntegrable_of_Icc zero_le_one
  refine hnorm_le_int.trans ((intervalIntegral.integral_mono_on zero_le_one hint_norm
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hpt).trans_eq ?_)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  simp only [A, B]
  norm_num
  ring

end RelaxedHessianLipschitz

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x :=
  (TauCeti.hasGradientAt_mul_norm_sq_add (a := 1) (c := 0) x |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp) |>.gradient).trans (by simp)

private theorem differentiable_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Differentiable ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := fun x ↦
  (TauCeti.hasGradientAt_mul_norm_sq_add (a := 1) (c := 0) x |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp)).differentiableAt

/-- **Quadratic witness on any real Hilbert space:** `f x = (1 / 2) * ‖x‖ ^ 2` is
`(L₀, L₁)`-relaxed gradient Lipschitz for all `1 ≤ L₀, 0 ≤ L₁`. -/
theorem isRelaxedGradLipschitz_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L₀ L₁ : ℝ} (hL₀ : 1 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ E) L₀ L₁
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine isRelaxedGradLipschitz_of_lipschitz_grad (ContinuousLinearEquiv.refl ℝ E)
    (by linarith) hL₁ differentiable_half_norm_sq fun x y ↦ ?_
  rw [gradient_half_norm_sq x, gradient_half_norm_sq y,
    NonsmoothOptimization.norm_dualOfInner_refl, ContinuousLinearEquiv.refl_apply]
  exact le_mul_of_one_le_left (norm_nonneg _) hL₀

/-- **Quadratic Hessian witness:** `f x = (1 / 2) * ‖x‖ ^ 2` has constant identity Hessian, so it
is `(M₀, M₁)`-relaxed Hessian Lipschitz for all `0 ≤ M₀, 0 ≤ M₁`. -/
theorem isRelaxedHessianLipschitz_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    IsRelaxedHessianLipschitz (ContinuousLinearEquiv.refl ℝ E) M₀ M₁
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hgrad : gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id :=
    funext gradient_half_norm_sq
  have hdiffG : Differentiable ℝ (gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
    rw [hgrad]; exact differentiable_id
  have hH : ∀ x : E,
      TauCeti.hessianOperator (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x =
        ContinuousLinearMap.id ℝ E := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, hgrad, fderiv_id]
  refine ⟨hM₀, hM₁, differentiable_half_norm_sq, hdiffG, fun x y ↦ ?_⟩
  rw [hH x, hH y, sub_self, dualOpCLM_zero, norm_zero]
  have hs := sSup_dualNorm_gradient_segment_nonneg (ContinuousLinearEquiv.refl ℝ E)
    (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y
  positivity

/-- **Sharpness on `[Nontrivial E]`:** `L₀ = 1` is tight for `f x = (1 / 2) * ‖x‖ ^ 2` when
`L₁ = 0`. -/
theorem not_isRelaxedGradLipschitz_half_norm_sq_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {L₀ : ℝ} (hL₀ : L₀ < 1) :
    ¬ IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ E) L₀ 0
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro h
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hsub := h.norm_dualOfInner_sub_le u 0
  rw [gradient_half_norm_sq u, gradient_half_norm_sq 0, sub_zero, zero_mul, add_zero,
    NonsmoothOptimization.norm_dualOfInner_refl, ContinuousLinearEquiv.refl_apply] at hsub
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  nlinarith

/-- **`1D` exponential `(0, 1)`-relaxed gradient smoothness witness:** `Real.exp` satisfies
`IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) 0 1 Real.exp`. -/
theorem isRelaxedGradLipschitz_exp :
    IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) 0 1 Real.exp := by
  have hgrad : gradient Real.exp = Real.exp := by
    ext x; rw [gradient_eq_deriv', Real.deriv_exp]
  refine isRelaxedGradLipschitz_of_continuous_gradient (ContinuousLinearEquiv.refl ℝ ℝ)
    le_rfl zero_le_one Real.differentiable_exp (by rw [hgrad]; exact Real.continuous_exp)
    fun x y ↦ ?_
  simp only [hgrad, NonsmoothOptimization.norm_dualOfInner_refl,
    ContinuousLinearEquiv.refl_apply, zero_add, one_mul]
  set S := sSup ((fun u : ℝ ↦ ‖Real.exp u‖) '' segment ℝ x y)
  have hcomp : IsCompact (segment ℝ x y) :=
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  have hbdd : BddAbove ((fun u : ℝ ↦ ‖Real.exp u‖) '' segment ℝ x y) :=
    (hcomp.image Real.continuous_exp.norm).bddAbove
  have hbound : ∀ u ∈ segment ℝ x y, ‖fderiv ℝ Real.exp u‖ ≤ S := fun u hu ↦ by
    have hfd : ‖fderiv ℝ Real.exp u‖ ≤ ‖Real.exp u‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [fderiv_eq_smul_deriv]
        simp [Real.deriv_exp, Real.norm_eq_abs, mul_comm]
    exact hfd.trans (le_csSup hbdd ⟨u, hu, rfl⟩)
  simpa only [dist_eq_norm, norm_sub_rev] using
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ Real.differentiable_exp u |>.hasFDerivAt.hasFDerivWithinAt) hbound
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- **`1D` exponential `(0, 1)`-relaxed Hessian smoothness witness:** `Real.exp` satisfies
`IsRelaxedHessianLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) 0 1 Real.exp`. -/
theorem isRelaxedHessianLipschitz_exp :
    IsRelaxedHessianLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) 0 1 Real.exp := by
  have hgrad : gradient Real.exp = Real.exp := by
    ext x; rw [gradient_eq_deriv', Real.deriv_exp]
  have hH : ∀ x : ℝ,
      TauCeti.hessianOperator Real.exp x = (Real.exp x) • ContinuousLinearMap.id ℝ ℝ := fun x ↦
    ContinuousLinearMap.ext fun y ↦ by
      rw [← TauCeti.fderiv_gradient, hgrad]; simp [fderiv_eq_smul_deriv, Real.deriv_exp, mul_comm]
  refine ⟨le_rfl, zero_le_one, Real.differentiable_exp,
    by rw [hgrad]; exact Real.differentiable_exp, fun x y ↦ ?_⟩
  have hnorm_op : ‖dualOpCLM (ContinuousLinearEquiv.refl ℝ ℝ)
      (TauCeti.hessianOperator Real.exp x - TauCeti.hessianOperator Real.exp y)‖ ≤
      |Real.exp x - Real.exp y| := by
    refine (norm_dualOpCLM_le_iff _ _ (abs_nonneg _)).2 fun v ↦ ?_
    rw [hH x, hH y, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, ← sub_smul,
      NonsmoothOptimization.norm_dualOfInner_refl, norm_smul, Real.norm_eq_abs,
      ContinuousLinearEquiv.refl_apply]
  have hexp_lip := isRelaxedGradLipschitz_exp.norm_dualOfInner_sub_le x y
  simp only [hgrad, NonsmoothOptimization.norm_dualOfInner_refl,
    ContinuousLinearEquiv.refl_apply, zero_add, one_mul, Real.norm_eq_abs] at hexp_lip
  refine hnorm_op.trans ?_
  simpa only [hgrad, NonsmoothOptimization.norm_dualOfInner_refl,
    ContinuousLinearEquiv.refl_apply, zero_add, one_mul, Real.norm_eq_abs] using hexp_lip

/-- **Negative sharpness witness:** `Real.exp` does not have a globally Lipschitz gradient. -/
theorem not_lipschitz_grad_exp :
    ¬ ∃ L : ℝ, ∀ x y : ℝ, ‖gradient Real.exp x - gradient Real.exp y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  have hgrad : gradient Real.exp = Real.exp := by
    ext x; rw [gradient_eq_deriv', Real.deriv_exp]
  set t : ℝ := Real.log (max L 0 + 2)
  have hexp_t : Real.exp t = max L 0 + 2 := Real.exp_log (by positivity)
  have hexp1 : (1 : ℝ) < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  have h1 := hL (t + 1) t
  rw [hgrad, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    Real.exp_add, show Real.exp t * Real.exp 1 - Real.exp t = Real.exp t * (Real.exp 1 - 1) by
      ring,
    abs_of_pos (mul_pos (Real.exp_pos t) (by linarith)), hexp_t] at h1
  have hgt : max L 0 + 2 < (max L 0 + 2) * (Real.exp 1 - 1) :=
    lt_mul_of_one_lt_right (by positivity) hexp1
  linarith [le_max_left L 0]

/-- **Negative sharpness witness:** `Real.exp` is not `(L₀, 0)`-relaxed gradient Lipschitz for any
`L₀ : ℝ`. -/
theorem not_isRelaxedGradLipschitz_exp_zero (L₀ : ℝ) :
    ¬ IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) L₀ 0 Real.exp := by
  intro h
  refine not_lipschitz_grad_exp ⟨L₀, fun x y ↦ ?_⟩
  have hsub := h.norm_dualOfInner_sub_le x y
  simpa only [zero_mul, add_zero, NonsmoothOptimization.norm_dualOfInner_refl,
    ContinuousLinearEquiv.refl_apply] using hsub

/-- **Closed-form `ℓ₂` LMO witness** on any real inner product space `E`. -/
theorem isLinearMinOracle_closedBall_l2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℝ} (hη : 0 ≤ η) (u : E) :
    IsLinearMinOracle {x : E | ‖(ContinuousLinearEquiv.refl ℝ E) x‖ ≤ η} u
      ((-η / ‖u‖) • u) := by
  rw [isLinearMinOracle_iff]
  by_cases hu : u = 0
  · subst hu; simp [hη]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine ⟨?_, fun z hz ↦ ?_⟩
    · change ‖(-η / ‖u‖) • u‖ ≤ η
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hη, abs_of_pos hu_pos,
        div_mul_cancel₀ _ hu_pos.ne']
    · change ‖z‖ ≤ η at hz
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        show (-η / ‖u‖) * ‖u‖ ^ 2 = -(η * ‖u‖) by field_simp [hu_pos.ne']]
      have hcs : -⟪u, z⟫_ℝ ≤ ‖u‖ * η := by
        calc -⟪u, z⟫_ℝ ≤ |⟪u, z⟫_ℝ| := neg_le_abs _
          _ ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
          _ ≤ ‖u‖ * η := mul_le_mul_of_nonneg_left hz (norm_nonneg u)
      linarith

/-- **Closed-form `ℓ_∞` LMO witness** on `EuclideanSpace ℝ (Fin 2)` under
`PiLp.idCLE ℝ (Fin 2) 2 ⊤`. -/
theorem isLinearMinOracle_closedBall_linfty {η : ℝ} (hη : 0 ≤ η)
    (u : EuclideanSpace ℝ (Fin 2)) :
    IsLinearMinOracle {x : EuclideanSpace ℝ (Fin 2) | ‖PiLp.idCLE ℝ (Fin 2) 2 ⊤ x‖ ≤ η} u
      (WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))) := by
  rw [isLinearMinOracle_iff]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))
  have hv_mem : ‖PiLp.idCLE ℝ (Fin 2) 2 ⊤ v‖ ≤ η := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [PiLp.idCLE_apply, Real.norm_eq_abs, PiLp.toLp_apply, abs_mul, abs_neg, abs_of_nonneg hη]
    have hsign : |Real.sign (u i)| ≤ 1 := by
      rcases Real.sign_apply_eq (u i) with h | h | h <;> simp [h]
    exact mul_le_of_le_one_right hη hsign
  refine ⟨hv_mem, fun z hz ↦ ?_⟩
  change ‖PiLp.idCLE ℝ (Fin 2) 2 ⊤ z‖ ≤ η at hz
  have hz_coord : ∀ i : Fin 2, |z i| ≤ η := fun i ↦ by
    simpa [PiLp.idCLE_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (PiLp.idCLE ℝ (Fin 2) 2 ⊤ z) i).trans hz
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsu : Real.sign (u i) * u i = |u i| := by
    rcases lt_trichotomy (u i) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hmul_v : v i * u i = -η * |u i| := by
    calc v i * u i = (-η * Real.sign (u i)) * u i := by simp [v]
      _ = -η * (Real.sign (u i) * u i) := by ring
      _ = -η * |u i| := by rw [hsu]
  have habs : -(z i * u i) ≤ η * |u i| := by
    calc -(z i * u i) ≤ |z i * u i| := neg_le_abs _
      _ = |z i| * |u i| := abs_mul _ _
      _ ≤ η * |u i| := mul_le_mul_of_nonneg_right (hz_coord i) (abs_nonneg _)
  linarith

/-- Explicit dual-norm evaluation `‖dualOfInner (PiLp.idCLE ℝ (Fin 2) 2 ⊤) u‖ = |u 0| + |u 1|`
deduced from the `ℓ_∞` LMO characterization. -/
theorem norm_dualOfInner_piLp_idCLE_two_top_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖dualOfInner (PiLp.idCLE ℝ (Fin 2) 2 ⊤) u‖ = |u 0| + |u 1| := by
  have hlmo := (lmo_closedBall_preimage_inner_eq (PiLp.idCLE ℝ (Fin 2) 2 ⊤) zero_le_one
    (isLinearMinOracle_closedBall_linfty zero_le_one u)).2
  have hinner :
      ⟪u, WithLp.toLp 2 (fun i : Fin 2 ↦ -(1 : ℝ) * Real.sign (u i))⟫_ℝ = -(|u 0| + |u 1|) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      neg_mul, one_mul]
    have h0 : (-Real.sign (u 0)) * u 0 = -|u 0| := by
      rcases lt_trichotomy (u 0) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have h1 : (-Real.sign (u 1)) * u 1 = -|u 1| := by
      rcases lt_trichotomy (u 1) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    linarith
  linarith

end Witnesses

end Optimization
