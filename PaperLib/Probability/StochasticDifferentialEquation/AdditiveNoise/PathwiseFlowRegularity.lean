module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Spatial Smoothness of Pathwise Additive-Noise Flows and Smooth Mollifications

This module develops the higher-regularity theory for `ProbabilityTheory.pathwiseFlow` and the
mollification / cutoff approximations used in Kolmogorov PDE viscosity theory:

1. **Smooth spatial dependence and path-independent derivative bounds**: when `φ₁ : E → E` is
   globally `K`-Lipschitz and `ContDiff ℝ (n + 1)` and `w : ℝ → E` is continuous, proves via the
   Banach-space implicit function theorem on `C(Icc 0 1, E)` and cocycle substepping that
   `x ↦ pathwiseFlow φ₁ w x t` is `ContDiff ℝ (n + 1)` for every `t : ℝ`. Establishes deterministic
   (`w`-independent) uniform bounds on its first and second spatial Fréchet derivatives as well as
   deterministic time-Lipschitz bounds for both derivatives on `[0, ∞)`.
2. **Smooth global mollification of Lipschitz drifts and compactly supported approximations**: for
   any `L`-Lipschitz map `φ₁ : E → F` on a finite-dimensional real normed space `E` and any `δ > 0`,
   constructs a `C^∞` `L`-Lipschitz mollification `φ₁_δ` satisfying `‖φ₁_δ x - φ₁ x‖ ≤ L * δ`
   globally with uniformly bounded `iteratedFDeriv ℝ k φ₁_δ` for every `k ≥ 1`; and for continuous
   `φ₀ : E → ℝ`, constructs compactly supported `C^∞` approximations matching `φ₀` within `η` on
   arbitrary closed balls.

## Main declarations

* `ProbabilityTheory.contDiff_pathwiseFlow_left`: `C^(n+1)` spatial regularity of `pathwiseFlow`.
* `ProbabilityTheory.norm_fderiv_pathwiseFlow_left_le`,
  `ProbabilityTheory.norm_iteratedFDeriv_two_pathwiseFlow_left_le`: deterministic (`w`-independent)
  first and second spatial Fréchet derivative bounds.
* `ProbabilityTheory.norm_fderiv_pathwiseFlow_left_sub_le`,
  `ProbabilityTheory.norm_iteratedFDeriv_two_pathwiseFlow_left_sub_le`: deterministic time-Lipschitz
  bounds for the first and second spatial Fréchet derivatives.
* `ProbabilityTheory.exists_contDiff_lipschitzWith_approx_and_bounded_iteratedFDeriv`,
  `ProbabilityTheory.exists_contDiff_hasCompactSupport_approx_on_closedBall`: smooth global
  mollification of Lipschitz drifts and compactly supported smooth approximation on balls.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution NNReal

namespace ProbabilityTheory

/-! ### Section 1: Smooth spatial dependence and path-independent derivative bounds -/

section SpatialSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma integral_neg_endpoint_reg (g : ℝ → E) (s : ℝ) :
    ∫ u in (0 : ℝ)..(-s), g u = ∫ u in (0 : ℝ)..s, -g (-u) := by
  have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := s)
  simp only [neg_zero] at hcomp
  rw [intervalIntegral.integral_neg, hcomp, intervalIntegral.integral_symm]

omit [CompleteSpace E] in
private def forcedPicardResidual (φ₁ : C(E, E)) (t : ℝ) (ξ : C(Icc (0 : ℝ) 1, E))
    (p : E × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  p.2 - ContinuousMap.const _ p.1 - ξ -
    t • ContinuousMap.unitIntervalIntegral (φ₁.comp p.2)

omit [CompleteSpace E] in
private lemma contDiff_forcedPicardResidual {n : ℕ} (φ₁ : C(E, E))
    (hφ : ContDiff ℝ (n + 1) φ₁) (t : ℝ) (ξ : C(Icc (0 : ℝ) 1, E)) :
    ContDiff ℝ (n + 1) (forcedPicardResidual φ₁ t ξ) := by
  have hconst : ContDiff ℝ (n + 1)
      (fun p : E × C(Icc (0 : ℝ) 1, E) ↦ ContinuousMap.const (Icc (0 : ℝ) 1) p.1) :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) (M := E)).contDiff).comp contDiff_fst
  have hpost : ContDiff ℝ (n + 1)
      (fun q : C(Icc (0 : ℝ) 1, E) ↦ φ₁.comp q) := by
    have h := ContinuousMap.contDiff_postcomp (K := Icc (0 : ℝ) 1) (𝕜 := ℝ)
      ((n + 1 : ℕ) : ℕ∞) φ₁ (by exact_mod_cast hφ)
    exact_mod_cast h
  have hI : ContDiff ℝ (n + 1)
      (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E)) :=
    ContinuousLinearMap.contDiff _
  have hterm : ContDiff ℝ (n + 1)
      (fun p : E × C(Icc (0 : ℝ) 1, E) ↦
        t • ContinuousMap.unitIntervalIntegral (φ₁.comp p.2)) :=
    (contDiff_const (c := t)).smul ((hI.comp hpost).comp contDiff_snd)
  exact ((contDiff_snd.sub hconst).sub contDiff_const).sub hterm

private lemma isInvertible_fderiv_forcedPicardResidual_snd {φ₁ : E → E} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c1 : ContDiff ℝ 1 φ₁)
    (t : ℝ) (ht : |t| < ((K : ℝ) + 1)⁻¹) (ξ : C(Icc (0 : ℝ) 1, E))
    (x₀ : E) (q₀ : C(Icc (0 : ℝ) 1, E)) :
    (fderiv ℝ (forcedPicardResidual ⟨φ₁, hφ_c1.continuous⟩ t ξ) (x₀, q₀) ∘L
      ContinuousLinearMap.inr ℝ E C(Icc (0 : ℝ) 1, E)).IsInvertible := by
  let φc : C(E, E) := ⟨φ₁, hφ_c1.continuous⟩
  have hφc_c1 : ContDiff ℝ 1 (⇑φc) := hφ_c1
  let Dq : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    (⟨fderiv ℝ φ₁, hφ_c1.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] E)).comp q₀
  let V : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
    t • (ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap Dq))
  have hpartial : HasFDerivAt
      (fun q : C(Icc (0 : ℝ) 1, E) ↦ forcedPicardResidual φc t ξ (x₀, q))
      (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) - V) q₀ := by
    have h1 : HasFDerivAt (fun q : C(Icc (0 : ℝ) 1, E) ↦ q - ContinuousMap.const _ x₀ - ξ)
        (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E)) q₀ := by
      simpa [sub_sub] using hasFDerivAt_sub_const (ContinuousMap.const _ x₀ + ξ) (x := q₀)
    have h2 : HasFDerivAt (fun q : C(Icc (0 : ℝ) 1, E) ↦ φc.comp q)
        (ContinuousMap.applyContinuousLinearMap Dq) q₀ :=
      ContinuousMap.hasFDerivAt_postcomp φc hφc_c1 q₀
    have h3 : HasFDerivAt
        (fun q : C(Icc (0 : ℝ) 1, E) ↦ t • ContinuousMap.unitIntervalIntegral (φc.comp q))
        V q₀ :=
      (ContinuousMap.unitIntervalIntegral.hasFDerivAt.comp q₀ h2).const_smul t
    exact h1.sub h3
  have hR_diff : DifferentiableAt ℝ (forcedPicardResidual φc t ξ) (x₀, q₀) :=
    ((contDiff_forcedPicardResidual (n := 0) φc (by simpa using hφc_c1) t ξ).differentiable
      (by simp)).differentiableAt
  have heq : fderiv ℝ (forcedPicardResidual φc t ξ) (x₀, q₀) ∘L
      ContinuousLinearMap.inr ℝ E C(Icc (0 : ℝ) 1, E) =
      ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) - V :=
    (hR_diff.hasFDerivAt.comp q₀ (hasFDerivAt_prodMk_right x₀ q₀)).unique hpartial
  rw [heq]
  have hDq_le : ‖Dq‖ ≤ K :=
    (ContinuousMap.norm_le _ K.coe_nonneg).mpr fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hφ_lip
  have h2 : ‖ContinuousMap.applyContinuousLinearMap Dq‖ ≤ ‖Dq‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Dq) fun f ↦
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg Dq) (norm_nonneg f))).mpr fun s ↦ ?_
    rw [ContinuousMap.applyContinuousLinearMap_apply]
    exact ((Dq s).le_opNorm (f s)).trans
      (mul_le_mul (Dq.norm_coe_le_norm s) (f.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))
  have hV_norm : ‖V‖ < 1 := by
    have hcomp_le : ‖ContinuousMap.unitIntervalIntegral.comp
        (ContinuousMap.applyContinuousLinearMap Dq)‖ ≤ K := by
      calc ‖ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap Dq)‖
          ≤ ‖ContinuousMap.unitIntervalIntegral (E := E)‖ *
              ‖ContinuousMap.applyContinuousLinearMap Dq‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * K := mul_le_mul ContinuousMap.norm_unitIntervalIntegral_le_one
            (h2.trans hDq_le) (norm_nonneg _) zero_le_one
        _ = K := one_mul _
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap Dq)‖
        ≤ |t| * K := mul_le_mul_of_nonneg_left hcomp_le (abs_nonneg t)
      _ ≤ ((K : ℝ) + 1)⁻¹ * K := mul_le_mul_of_nonneg_right ht.le K.coe_nonneg
      _ < 1 := by rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ C(Icc (0 : ℝ) 1, E) (Units.oneSub V hV_norm), rfl⟩

private lemma contDiff_pathwiseFlow_left_of_small {n : ℕ} {φ₁ : E → E} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ₁) (hφ_smooth : ContDiff ℝ (n + 1) φ₁)
    {w : ℝ → E} (hw : Continuous w) {t : ℝ} (ht : |t| < ((K : ℝ) + 1)⁻¹) :
    ContDiff ℝ (n + 1) (fun x ↦ pathwiseFlow φ₁ w x t) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let φc : C(E, E) := ⟨φ₁, hφ_lip.continuous⟩
  let ξ : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun s ↦ w (t * s.val) - w 0, (hw.comp (continuous_const.mul continuous_subtypeVal)).sub
      continuous_const⟩
  let q₀ : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun s ↦ pathwiseFlow φ₁ w x₀ (t * s.val),
      (continuous_pathwiseFlow φ₁ hw x₀).comp (continuous_const.mul continuous_subtypeVal)⟩
  let R := forcedPicardResidual φc t ξ
  have hR_smooth : ContDiff ℝ (n + 1) R := contDiff_forcedPicardResidual φc hφ_smooth t ξ
  have hR_zero : R (x₀, q₀) = 0 := by
    ext s
    simp only [R, forcedPicardResidual, sub_apply, ContinuousMap.const_apply,
      smul_apply, ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, zero_apply, φc, ξ, q₀]
    have heq := pathwiseFlow_eq_integral hφ_lip hw x₀ (t * s.val)
    have hchg : ∫ u in (0 : ℝ)..(t * s.val), φ₁ (pathwiseFlow φ₁ w x₀ u) =
        t • ∫ r in (0 : ℝ)..s.val, φ₁ (pathwiseFlow φ₁ w x₀ (t *
            (projIcc 0 1 zero_le_one r).val)) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have hmul := intervalIntegral.smul_integral_comp_mul_left
          (fun u ↦ φ₁ (pathwiseFlow φ₁ w x₀ u)) t (a := 0) (b := s.val)
        simp only [mul_zero] at hmul
        rw [← hmul]
        congr 1
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.property.1] at hr
        simp [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.property.2⟩]
    rw [heq, hchg]; abel
  have hinv := isInvertible_fderiv_forcedPicardResidual_snd hφ_lip
    (hφ_smooth.of_le (by exact_mod_cast Nat.le_add_left 1 n)) t ht ξ x₀ q₀
  have hn0 : ((n + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have hR_at : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) R (x₀, q₀) := by exact_mod_cast hR_smooth.contDiffAt
  let γ : E → C(Icc (0 : ℝ) 1, E) := hR_at.implicitFunction hn0 hinv
  obtain ⟨U, hU, hx₀U, hγU⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
    (by exact_mod_cast hR_smooth.contDiffOn : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) R univ)
    isOpen_univ (mem_univ (x₀, q₀)) hn0 hinv
  have hγ_at : ContDiffAt ℝ (n + 1) γ x₀ := by exact_mod_cast hγU.contDiffAt (hU.mem_nhds hx₀U)
  let ev1 : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
    ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)
  have heval : ContDiffAt ℝ (n + 1) (fun x ↦ γ x ⟨1, zero_le_one, le_rfl⟩) x₀ := by
    simpa [ev1, Function.comp_def] using (ev1.contDiff (n := n + 1)).contDiffAt.comp x₀ hγ_at
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [hR_at.eventually_apply_implicitFunction hn0 hinv] with x hx
  rw [hR_zero] at hx
  have hres : ∀ r ∈ Icc (0 : ℝ) 1,
      γ x (projIcc 0 1 zero_le_one r) =
        x + (t • ∫ v in (0 : ℝ)..r, φ₁ (γ x (projIcc 0 1 zero_le_one v))) +
          (w (t * r) - w 0) := by
    intro r hr
    have hs0 := congrArg (fun f : C(Icc (0 : ℝ) 1, E) ↦ f ⟨r, hr⟩) hx
    simp only [R, forcedPicardResidual, sub_apply, ContinuousMap.const_apply,
      smul_apply, ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, zero_apply, φc, ξ] at hs0
    rw [projIcc_of_mem zero_le_one hr]
    rw [sub_eq_zero] at hs0
    rw [eq_add_of_sub_eq (eq_add_of_sub_eq hs0)]; abel
  have hproj1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⟨1, zero_le_one, le_rfl⟩ :=
    projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · have h1 := hres 1 ⟨zero_le_one, le_rfl⟩
    rw [hproj1] at h1
    simpa [mul_zero, sub_self, zero_smul, add_zero] using h1.symm
  · rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · let w_neg : ℝ → E := fun u ↦ w (-u)
      have hsol₁ : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ₁ y) w_neg x
          (fun u ↦ γ x (projIcc 0 1 zero_le_one (u / (-t)))) := by
        rw [solvesAdditiveIntegralEqOn_iff]
        refine ⟨(γ x).continuous.comp_continuousOn
          (continuous_projIcc.comp (continuous_id.div_const (-t))).continuousOn, fun u hu ↦ ?_⟩
        have hdiv : u / (-t) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hu.1 (by linarith), (div_le_one (by linarith)).mpr hu.2⟩
        dsimp only [w_neg]
        rw [hres (u / (-t)) hdiv, show t * (u / (-t)) = -u by field_simp [ht0], neg_zero]
        congr 2
        have hmul := intervalIntegral.smul_integral_comp_mul_right
          (fun r ↦ φ₁ (γ x (projIcc 0 1 zero_le_one r))) ((-t)⁻¹) (a := 0) (b := u)
        simp only [← div_eq_mul_inv, zero_div] at hmul
        rw [← hmul, smul_smul, show t * (-t)⁻¹ = -1 by field_simp [ht0],
          neg_one_smul, ← intervalIntegral.integral_neg]
      have hsol₂ : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ₁ y) w_neg x
          (fun u ↦ pathwiseFlow φ₁ w x (-u)) :=
        solvesAdditiveIntegralEqOn_iff.mpr
          ⟨((continuous_pathwiseFlow φ₁ hw x).comp continuous_neg).continuousOn, fun u _ ↦ by
            dsimp only [w_neg]
            rw [pathwiseFlow_eq_integral hφ_lip hw x (-u), integral_neg_endpoint_reg, neg_zero]⟩
      have heq := eqOn_of_solvesAdditiveIntegralEqOn K.coe_nonneg hφ_lip.neg.continuous
        hφ_lip.neg.norm_sub_le hsol₂ hsol₁ ⟨by linarith, le_rfl⟩
      have heq' : pathwiseFlow φ₁ w x (-(-t)) = γ x (projIcc 0 1 zero_le_one (-t / -t)) := heq
      rw [neg_neg, div_self (by linarith : -t ≠ 0), hproj1] at heq'
      exact heq'
    · have hsol₁ : SolvesAdditiveIntegralEqOn t φ₁ w x
          (fun u ↦ γ x (projIcc 0 1 zero_le_one (u / t))) := by
        rw [solvesAdditiveIntegralEqOn_iff]
        refine ⟨(γ x).continuous.comp_continuousOn
          (continuous_projIcc.comp (continuous_id.div_const t)).continuousOn, fun u hu ↦ ?_⟩
        have hdiv : u / t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr hu.2⟩
        rw [hres (u / t) hdiv, mul_div_cancel₀ u ht0]
        congr 2
        have hmul := intervalIntegral.smul_integral_comp_mul_right
          (fun r ↦ φ₁ (γ x (projIcc 0 1 zero_le_one r))) t⁻¹ (a := 0) (b := u)
        simp only [← div_eq_mul_inv, zero_div] at hmul
        rw [← hmul, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      have heq := eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ_lip hw hsol₁ ⟨hpos.le, le_rfl⟩
      have heq' : γ x (projIcc 0 1 zero_le_one (t / t)) = pathwiseFlow φ₁ w x t := heq
      rw [div_self ht0, hproj1] at heq'
      exact heq'.symm

/-- **`C^(n+1)` spatial regularity of `pathwiseFlow`**: if `φ₁ : E → E` is globally `K`-Lipschitz
and `ContDiff ℝ (n + 1)` and `w : ℝ → E` is continuous, then `x ↦ pathwiseFlow φ₁ w x t` is
`ContDiff ℝ (n + 1)` for every `t : ℝ`. -/
theorem contDiff_pathwiseFlow_left {n : ℕ} {φ₁ : E → E} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ₁) (hφ_smooth : ContDiff ℝ (n + 1) φ₁)
    {w : ℝ → E} (hw : Continuous w) (t : ℝ) :
    ContDiff ℝ (n + 1) (fun x ↦ pathwiseFlow φ₁ w x t) := by
  let δ : ℝ := ((K : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / δ)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exfalso; linarith [div_nonneg (abs_nonneg t) hδ.le]
    · exact hpos
  have hm_rpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : |t / (m : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hm_rpos, div_lt_iff₀ hm_rpos]
    exact ((div_lt_iff₀ hδ).mp hm).trans_eq (mul_comm _ _)
  let τ : ℝ := t / (m : ℝ)
  have hrec : ∀ k : ℕ, ContDiff ℝ (n + 1) (fun x ↦ pathwiseFlow φ₁ w x ((k : ℝ) * τ)) := by
    intro k
    induction k with
    | zero =>
      have h0 : (fun x : E ↦ pathwiseFlow φ₁ w x ((0 : ℕ) * τ)) = id := by ext x; simp
      rw [h0]; exact contDiff_id
    | succ k ih =>
      have hsplit : ∀ x, pathwiseFlow φ₁ w x (((k + 1 : ℕ) : ℝ) * τ) =
          pathwiseFlow φ₁ (fun s ↦ w ((k : ℝ) * τ + s) - w ((k : ℝ) * τ))
            (pathwiseFlow φ₁ w x ((k : ℝ) * τ)) τ := fun x ↦ by
        rw [Nat.cast_add, Nat.cast_one, right_distrib, one_mul]
        exact pathwiseFlow_add hφ_lip hw x ((k : ℝ) * τ) τ
      rw [funext hsplit]
      have hw_k : Continuous (fun s ↦ w ((k : ℝ) * τ + s) - w ((k : ℝ) * τ)) :=
        (hw.comp (continuous_const.add continuous_id)).sub continuous_const
      exact (contDiff_pathwiseFlow_left_of_small hφ_lip hφ_smooth hw_k hstep_lt).comp ih
  have hmt : (m : ℝ) * τ = t := mul_div_cancel₀ t hm_rpos.ne'
  simpa [hmt] using hrec m

/-- **Deterministic first spatial Fréchet derivative bound (`w`-independent)**: if `φ₁` is
`K`-Lipschitz and `w` is continuous, then for every `t : ℝ` and `x : E`,
`‖fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x‖ ≤ exp (K * |t|)`. -/
theorem norm_fderiv_pathwiseFlow_left_le {φ₁ : E → E} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ₁) {w : ℝ → E} (hw : Continuous w) (x : E) (t : ℝ) :
    ‖fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x‖ ≤ Real.exp (K * |t|) := by
  let L : ℝ≥0 := ⟨Real.exp (K * |t|), (Real.exp_pos _).le⟩
  have hlip_flow : LipschitzWith L (fun y ↦ pathwiseFlow φ₁ w y t) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      change dist (pathwiseFlow φ₁ w y₁ t) (pathwiseFlow φ₁ w y₂ t) ≤
        Real.exp (K * |t|) * dist y₁ y₂
      rw [dist_eq_norm, dist_eq_norm, mul_comm]
      exact norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw y₁ y₂ t
  exact norm_fderiv_le_of_lipschitz ℝ hlip_flow

omit [CompleteSpace E] in
private lemma second_diff_tendsto_fderiv_fderiv {G : E → E} (hG : ContDiff ℝ 2 G)
    (x u v : E) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (G (x + h • u + h • v) - G (x + h • u) - G (x + h • v) + G x))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ G) x u v)) := by
  have hGd1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hGd2 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  have hGd2_diff : Differentiable ℝ (fderiv ℝ G) := hGd2.differentiable one_ne_zero
  have hGd2_cont : Continuous (fderiv ℝ (fderiv ℝ G)) := hGd2.continuous_fderiv one_ne_zero
  let Q : ℝ → E := fun h ↦
    (h ^ 2)⁻¹ • (G (x + h • u + h • v) - G (x + h • u) - G (x + h • v) + G x)
  let ψ : ℝ → E := fun r ↦ fderiv ℝ G (x + r • u) v - fderiv ℝ G x v
  have hψ_deriv : HasDerivAt ψ (fderiv ℝ (fderiv ℝ G) x u v) 0 := by
    have hd1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (x + (0 : ℝ) • u))
        (x + (0 : ℝ) • u) := (hGd2_diff _).hasFDerivAt
    have hd2 : HasDerivAt (fun r : ℝ ↦ x + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hd3 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ G (x + r • u))
        (fderiv ℝ (fderiv ℝ G) x u) 0 := by
      have h := hd1.comp_hasDerivAt 0 hd2
      simp only [zero_smul, add_zero] at h
      exact h
    exact ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt 0 hd3).sub_const _
  have hψ_lim : Tendsto (fun h : ℝ ↦ h⁻¹ • ψ h) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ G) x u v)) := by
    simpa [ψ] using hψ_deriv.tendsto_slope_zero_right
  have hdiff_o : Tendsto (fun h : ℝ ↦ Q h - h⁻¹ • ψ h) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hv0 : ‖v‖ = 0
    · filter_upwards [self_mem_nhdsWithin] with h _
      simp [Q, ψ, norm_eq_zero.mp hv0, hε]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let η : ℝ := ε / (4 * (‖u‖ + 1) * ‖v‖)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hGd2_cont.continuousAt η (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / (‖u‖ + ‖v‖ + 1))] with h ⟨hh0, hhδ⟩
      let g : ℝ → E := fun s ↦ G (x + h • u + s • v) - G (x + s • v) - s • ψ h
      have hgh : g h - g 0 = h ^ 2 • (Q h - h⁻¹ • ψ h) := by
        have h1 : h ^ 2 • Q h =
            G (x + h • u + h • v) - G (x + h • u) - G (x + h • v) + G x :=
          smul_inv_smul₀ (pow_ne_zero 2 hh0.ne') _
        have h2 : h ^ 2 • (h⁻¹ • ψ h) = h • ψ h := by
          rw [smul_smul, sq, mul_assoc, mul_inv_cancel₀ hh0.ne', mul_one]
        rw [smul_sub, h1, h2]; simp only [g, zero_smul, add_zero, sub_zero]; abel
      have hg_deriv : ∀ s ∈ Icc 0 h,
          HasDerivAt g ((fderiv ℝ G (x + h • u + s • v) v - fderiv ℝ G (x + s • v) v) - ψ h) s := by
        intro s _
        have hd_phi : ∀ z : E, HasDerivAt (fun r : ℝ ↦ G (z + r • v))
            (fderiv ℝ G (z + s • v) v) s := fun z ↦
          (hGd1 (z + s • v)).hasFDerivAt.comp_hasDerivAt s
            (by simpa using ((hasDerivAt_id s).smul_const v).const_add z)
        exact ((hd_phi (x + h • u)).sub (hd_phi x)).sub
          (by simpa using (hasDerivAt_id s).smul_const (ψ h))
      have hg_norm : ∀ s ∈ Icc 0 h,
          ‖(fderiv ℝ G (x + h • u + s • v) v - fderiv ℝ G (x + s • v) v) - ψ h‖ ≤
            2 * η * h * ‖u‖ * ‖v‖ := by
        intro s hs
        let F : E → E →L[ℝ] E := fun z ↦ fderiv ℝ G (z + s • v) - fderiv ℝ G z
        have hF_eq : (fderiv ℝ G (x + h • u + s • v) v - fderiv ℝ G (x + s • v) v) - ψ h =
            (F (x + h • u) - F x) v := by simp only [F, ψ, sub_apply]; abel
        rw [hF_eq]
        have hseg_F : ‖F (x + h • u) - F x‖ ≤ (2 * η) * ‖(x + h • u) - x‖ := by
          refine (convex_segment x (x + h • u)).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ ((hGd2_diff (z + s • v)).comp z
              (differentiableAt_id.add_const _)).sub (hGd2_diff z))
            (fun z hz ↦ ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          have hdF1 : HasFDerivAt (fun y ↦ fderiv ℝ G (y + s • v))
              (fderiv ℝ (fderiv ℝ G) (z + s • v)) z := by
            simpa [Function.comp_def] using
              (hGd2_diff (z + s • v)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (s • v))
          have hdF : HasFDerivAt F
              (fderiv ℝ (fderiv ℝ G) (z + s • v) - fderiv ℝ (fderiv ℝ G) z) z :=
            hdF1.sub (hGd2_diff z).hasFDerivAt
          rw [hdF.fderiv]
          have hzx : ‖z - x‖ ≤ h * ‖u‖ := by
            have := norm_sub_le_of_mem_segment hz
            rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le] at this
          have hlt1 := (lt_div_iff₀ (by positivity : 0 < ‖u‖ + ‖v‖ + 1)).mp hhδ
          have hz_lt : dist z x < δ := by
            rw [dist_eq_norm]; nlinarith [norm_nonneg u, norm_nonneg v]
          have hzsv_lt : dist (z + s • v) x < δ := by
            rw [dist_eq_norm, show z + s • v - x = (z - x) + s • v by abel]
            have hsv : ‖s • v‖ ≤ h * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs.1]
              exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
            have htri := norm_add_le (z - x) (s • v)
            nlinarith [norm_nonneg u, norm_nonneg v]
          have hb1 := (hball hzsv_lt).le; have hb2 := (hball hz_lt).le
          rw [dist_eq_norm] at hb1 hb2
          rw [norm_sub_rev (fderiv ℝ (fderiv ℝ G) z) (fderiv ℝ (fderiv ℝ G) x)] at hb2
          linarith [norm_sub_le_norm_sub_add_norm_sub
            (fderiv ℝ (fderiv ℝ G) (z + s • v)) (fderiv ℝ (fderiv ℝ G) x) (fderiv ℝ (fderiv ℝ G) z)]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le] at hseg_F
        calc ‖(F (x + h • u) - F x) v‖
            ≤ ‖F (x + h • u) - F x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * η * (h * ‖u‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hseg_F (norm_nonneg v)
          _ = 2 * η * h * ‖u‖ * ‖v‖ := by ring
      have hmvt := convex_Icc 0 h |>.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_norm
        (left_mem_Icc.mpr hh0.le) (right_mem_Icc.mpr hh0.le)
      rw [hgh, norm_smul, Real.norm_of_nonneg (sq_nonneg h), Real.norm_eq_abs, sub_zero,
        abs_of_pos hh0] at hmvt
      have hdiv_le : ‖Q h - h⁻¹ • ψ h‖ ≤ 2 * η * ‖u‖ * ‖v‖ :=
        le_of_mul_le_mul_left (hmvt.trans_eq (by ring)) (sq_pos_of_pos hh0)
      rw [dist_zero_right]
      calc ‖Q h - h⁻¹ • ψ h‖ ≤ 2 * η * ‖u‖ * ‖v‖ := hdiv_le
        _ = ε * (‖u‖ / (2 * (‖u‖ + 1))) := by dsimp only [η]; field_simp [hv_pos.ne']; ring
        _ < ε * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith [norm_nonneg u]
        _ = ε := mul_one ε
  have hsum := hdiff_o.add hψ_lim
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

omit [CompleteSpace E] in
private lemma four_point_bound_of_contDiff_two {φ₁ : E → E} {K : ℝ≥0} {M₂ : ℝ}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c2 : ContDiff ℝ 2 φ₁)
    (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂) (a b c d : E) :
    ‖φ₁ a - φ₁ b - φ₁ c + φ₁ d‖ ≤ K * ‖a - b - c + d‖ + M₂ * ‖b - d‖ * ‖c - d‖ := by
  have hφ_d1_diff : Differentiable ℝ φ₁ := hφ_c2.differentiable (by norm_num)
  have hφ_d2_diff : Differentiable ℝ (fderiv ℝ φ₁) :=
    (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsplit : φ₁ a - φ₁ b - φ₁ c + φ₁ d =
      (φ₁ a - φ₁ (b + (c - d))) + ((φ₁ (b + (c - d)) - φ₁ b) - (φ₁ (d + (c - d)) - φ₁ d)) := by
    simp only [add_sub_cancel]; abel
  rw [hsplit]
  have h1 : ‖φ₁ a - φ₁ (b + (c - d))‖ ≤ K * ‖a - b - c + d‖ := by
    refine (hφ_lip.norm_sub_le a (b + (c - d))).trans_eq ?_; congr 2; abel
  let g : E → E := fun z ↦ φ₁ (z + (c - d)) - φ₁ z
  have hg_hasFDeriv : ∀ z, HasFDerivAt g (fderiv ℝ φ₁ (z + (c - d)) - fderiv ℝ φ₁ z) z := fun z ↦ by
    have hcomp : HasFDerivAt (fun y ↦ φ₁ (y + (c - d))) (fderiv ℝ φ₁ (z + (c - d))) z := by
      simpa [Function.comp_def] using
        (hφ_d1_diff (z + (c - d))).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (c - d))
    exact hcomp.sub (hφ_d1_diff z).hasFDerivAt
  have hg_fderiv : ∀ z, ‖fderiv ℝ g z‖ ≤ M₂ * ‖c - d‖ := fun z ↦ by
    rw [(hg_hasFDeriv z).fderiv]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ φ₁) (fun y _ ↦ hφ_d2_diff y)
      (fun y _ ↦ by
        rw [← norm_iteratedFDeriv_one (fderiv ℝ φ₁), norm_iteratedFDeriv_fderiv (n := 1)]
        exact hφ_d2 y)
      (mem_univ z) (mem_univ (z + (c - d)))
    simpa [add_sub_cancel_left] using hmvt
  have h2 : ‖g b - g d‖ ≤ M₂ * ‖c - d‖ * ‖b - d‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hg_hasFDeriv z).differentiableAt)
      (fun z _ ↦ hg_fderiv z) (mem_univ d) (mem_univ b)
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_second_diff_pathwiseFlow_le {φ₁ : E → E} {K : ℝ≥0} {M₂ : ℝ}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c2 : ContDiff ℝ 2 φ₁) (hM₂ : 0 ≤ M₂)
    (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂) {w : ℝ → E} (hw : Continuous w)
    (x u v : E) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    ∀ r ∈ Icc 0 t,
      ‖pathwiseFlow φ₁ w (x + h • u + h • v) r - pathwiseFlow φ₁ w (x + h • u) r -
          pathwiseFlow φ₁ w (x + h • v) r + pathwiseFlow φ₁ w x r‖ ≤
        M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (3 * K * t) := by
  let D : ℝ → E := fun r ↦
    pathwiseFlow φ₁ w (x + h • u + h • v) r - pathwiseFlow φ₁ w (x + h • u) r -
      pathwiseFlow φ₁ w (x + h • v) r + pathwiseFlow φ₁ w x r
  have hD_cont : ContinuousOn (fun q ↦ ‖D q‖) (Icc 0 t) :=
    ((((continuous_pathwiseFlow φ₁ hw _).sub (continuous_pathwiseFlow φ₁ hw _)).sub
      (continuous_pathwiseFlow φ₁ hw _)).add (continuous_pathwiseFlow φ₁ hw _)).norm.continuousOn
  have hbound : ∀ q ∈ Icc 0 t,
      ‖D q‖ ≤ M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (2 * K * t) +
        (K : ℝ) * ∫ p in (0 : ℝ)..q, ‖D p‖ := by
    intro q hq
    have hi : ∀ z, IntervalIntegrable (fun p ↦ φ₁ (pathwiseFlow φ₁ w z p)) volume 0 q :=
      fun z ↦ (hφ_lip.continuous.comp (continuous_pathwiseFlow φ₁ hw z)).intervalIntegrable 0 q
    have hint_eq : D q = ∫ p in (0 : ℝ)..q,
        (φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) p) - φ₁ (pathwiseFlow φ₁ w (x + h • u) p) -
          φ₁ (pathwiseFlow φ₁ w (x + h • v) p) + φ₁ (pathwiseFlow φ₁ w x p)) := by
      dsimp only [D]
      rw [pathwiseFlow_eq_integral hφ_lip hw (x + h • u + h • v) q,
        pathwiseFlow_eq_integral hφ_lip hw (x + h • u) q,
        pathwiseFlow_eq_integral hφ_lip hw (x + h • v) q,
        pathwiseFlow_eq_integral hφ_lip hw x q]
      have hc :
          ((x + h • u + h • v + ∫ p in (0 : ℝ)..q,
              φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) p)) + (w q - w 0)) -
            ((x + h • u + ∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w (x + h • u) p)) + (w q - w 0)) -
            ((x + h • v + ∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w (x + h • v) p)) + (w q - w 0)) +
            ((x + ∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w x p)) + (w q - w 0)) =
          ((∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) p)) -
            ∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w (x + h • u) p)) -
            (∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w (x + h • v) p)) +
            ∫ p in (0 : ℝ)..q, φ₁ (pathwiseFlow φ₁ w x p) := by abel
      rw [hc, ← intervalIntegral.integral_sub (hi _) (hi _),
        ← intervalIntegral.integral_sub ((hi _).sub (hi _)) (hi _),
        ← intervalIntegral.integral_add (((hi _).sub (hi _)).sub (hi _)) (hi _)]
    rw [hint_eq]
    have hsubI : uIcc 0 q ⊆ Icc 0 t := by rw [uIcc_of_le hq.1]; exact Icc_subset_Icc_right hq.2
    have hn : IntervalIntegrable (fun p ↦ ‖D p‖) volume 0 q :=
      (hD_cont.mono hsubI).intervalIntegrable
    let C₀ : ℝ := M₂ * h ^ 2 * ‖u‖ * ‖v‖ * Real.exp (2 * K * t)
    have hC₀_nn : 0 ≤ C₀ := by positivity
    calc ‖∫ p in (0 : ℝ)..q,
          (φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) p) - φ₁ (pathwiseFlow φ₁ w (x + h • u) p) -
            φ₁ (pathwiseFlow φ₁ w (x + h • v) p) + φ₁ (pathwiseFlow φ₁ w x p))‖
        ≤ ∫ p in (0 : ℝ)..q, ((K : ℝ) * ‖D p‖ + C₀) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hq.1 (.of_forall fun p hp ↦ ?_)
            ((hn.const_mul K).add intervalIntegrable_const)
          have hb : ‖pathwiseFlow φ₁ w (x + h • u) p - pathwiseFlow φ₁ w x p‖ ≤
              h * ‖u‖ * Real.exp (K * p) := by
            simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
              abs_of_nonneg hp.1.le] using norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw
                (x + h • u) x p
          have hc : ‖pathwiseFlow φ₁ w (x + h • v) p - pathwiseFlow φ₁ w x p‖ ≤
              h * ‖v‖ * Real.exp (K * p) := by
            simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
              abs_of_nonneg hp.1.le] using norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw
                (x + h • v) x p
          have hpt : p ≤ t := hp.2.trans hq.2
          have hprod : M₂ * ‖pathwiseFlow φ₁ w (x + h • u) p - pathwiseFlow φ₁ w x p‖ *
              ‖pathwiseFlow φ₁ w (x + h • v) p - pathwiseFlow φ₁ w x p‖ ≤ C₀ := by
            calc M₂ * ‖pathwiseFlow φ₁ w (x + h • u) p - pathwiseFlow φ₁ w x p‖ *
                  ‖pathwiseFlow φ₁ w (x + h • v) p - pathwiseFlow φ₁ w x p‖
                ≤ M₂ * (h * ‖u‖ * Real.exp (K * p)) * (h * ‖v‖ * Real.exp (K * p)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hb hM₂) hc (norm_nonneg _) (by positivity)
              _ = M₂ * h ^ 2 * ‖u‖ * ‖v‖ * Real.exp (2 * K * p) := by
                  rw [show 2 * (K : ℝ) * p = K * p + K * p by ring, Real.exp_add]; ring
              _ ≤ C₀ := by dsimp only [C₀]; gcongr
          exact (four_point_bound_of_contDiff_two hφ_lip hφ_c2 hφ_d2 _ _ _ _).trans (by linarith)
      _ = (K : ℝ) * (∫ p in (0 : ℝ)..q, ‖D p‖) + C₀ * q := by
          rw [intervalIntegral.integral_add (hn.const_mul K) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (2 * K * t) +
            (K : ℝ) * ∫ p in (0 : ℝ)..q, ‖D p‖ := by
          have hCs : C₀ * q ≤ C₀ * t := mul_le_mul_of_nonneg_left hq.2 hC₀_nn
          dsimp only [C₀] at hCs ⊢; linarith
  intro r hr
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := t)
    (c := M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (2 * K * t)) (K := K)
    hD_cont.integrableOn_Icc K.coe_nonneg
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) hr (hbound r hr)).trans ?_
  rw [sub_zero]
  calc (M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (2 * K * t)) * Real.exp (K * r)
      ≤ (M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (2 * K * t)) * Real.exp (K * t) := by
        gcongr; exact hr.2
    _ = M₂ * h ^ 2 * ‖u‖ * ‖v‖ * t * Real.exp (3 * K * t) := by
        rw [show 3 * (K : ℝ) * t = 2 * K * t + K * t by ring, Real.exp_add]; ring

/-- **Deterministic second spatial Fréchet derivative bound (`w`-independent)**: if `φ₁` is
`K`-Lipschitz and `ContDiff ℝ 2` with `∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂` (`0 ≤ M₂`), then for
every continuous path `w : ℝ → E`, every `t ≥ 0`, and every `x : E`,
`‖iteratedFDeriv ℝ 2 (fun y ↦ pathwiseFlow φ₁ w y t) x‖ ≤ M₂ * t * exp (3 * K * t)`. -/
theorem norm_iteratedFDeriv_two_pathwiseFlow_left_le {φ₁ : E → E} {K : ℝ≥0} {M₂ : ℝ}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c2 : ContDiff ℝ 2 φ₁) (hM₂ : 0 ≤ M₂)
    (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂)
    {w : ℝ → E} (hw : Continuous w) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ pathwiseFlow φ₁ w y t) x‖ ≤
      M₂ * t * Real.exp (3 * K * t) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [Fin.prod_univ_two fun i ↦ ‖m i‖, iteratedFDeriv_two_apply]
  have hΦ_c2 := contDiff_pathwiseFlow_left (n := 1) hφ_lip hφ_c2 hw t
  refine le_of_tendsto (second_diff_tendsto_fderiv_fderiv hΦ_c2 x (m 0) (m 1)).norm
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg h)),
    inv_mul_le_iff₀ (sq_pos_of_pos hh)]
  exact (norm_second_diff_pathwiseFlow_le hφ_lip hφ_c2 hM₂ hφ_d2 hw x (m 0) (m 1) hh ht t
    ⟨ht, le_rfl⟩).trans_eq (by ring)

/-- **Deterministic time-Lipschitz bound for the first spatial derivative**: for `K`-Lipschitz
`ContDiff ℝ 1` drift `φ₁`, continuous `w`, and `0 ≤ s ≤ t`,
`‖D_x Φ(t) - D_x Φ(s)‖ ≤ K * (t - s) * exp (K * t)`. -/
theorem norm_fderiv_pathwiseFlow_left_sub_le {φ₁ : E → E} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c1 : ContDiff ℝ 1 φ₁)
    {w : ℝ → E} (hw : Continuous w) (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x - fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y s) x‖ ≤
      K * (t - s) * Real.exp (K * t) := by
  have hΦt := (contDiff_pathwiseFlow_left (n := 0) hφ_lip hφ_c1 hw t).differentiable one_ne_zero x
  have hΦs := (contDiff_pathwiseFlow_left (n := 0) hφ_lip hφ_c1 hw s).differentiable one_ne_zero x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let G : E → E := fun y ↦ pathwiseFlow φ₁ w y t - pathwiseFlow φ₁ w y s
  have hG_deriv : HasDerivAt (fun h : ℝ ↦ G (x + h • u))
      ((fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x -
        fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y s) x) u) 0 := by
    have hdG0 : HasFDerivAt G (fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x -
        fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y s) x) x := hΦt.hasFDerivAt.sub hΦs.hasFDerivAt
    have hdG : HasFDerivAt G (fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x -
        fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y s) x) (x + (0 : ℝ) • u) := by
      simpa [zero_smul, add_zero] using hdG0
    have hdline : HasDerivAt (fun h : ℝ ↦ x + h • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    exact hdG.comp_hasDerivAt 0 hdline
  have hlim : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (G (x + h • u) - G x)‖) (𝓝[>] 0)
      (𝓝 ‖(fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y t) x -
        fderiv ℝ (fun y ↦ pathwiseFlow φ₁ w y s) x) u‖) := by
    simpa [zero_smul, add_zero] using hG_deriv.tendsto_slope_zero_right.norm
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have hh_pos : 0 < h := hh
  have hi : ∀ z, IntervalIntegrable (fun r ↦ φ₁ (pathwiseFlow φ₁ w z r)) volume s t :=
    fun z ↦ (hφ_lip.continuous.comp (continuous_pathwiseFlow φ₁ hw z)).intervalIntegrable s t
  have hdiff_eq : G (x + h • u) - G x =
      ∫ r in s..t, (φ₁ (pathwiseFlow φ₁ w (x + h • u) r) - φ₁ (pathwiseFlow φ₁ w x r)) := by
    dsimp only [G]
    rw [pathwiseFlow_sub_eq_integral hφ_lip hw (x + h • u) s t,
      pathwiseFlow_sub_eq_integral hφ_lip hw x s t, add_sub_add_right_eq_sub,
      ← intervalIntegral.integral_sub (hi _) (hi _)]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), inv_mul_le_iff₀ hh_pos]
  calc ‖∫ r in s..t, (φ₁ (pathwiseFlow φ₁ w (x + h • u) r) - φ₁ (pathwiseFlow φ₁ w x r))‖
      ≤ ∫ _r in s..t, ((K : ℝ) * (h * ‖u‖ * Real.exp (K * t))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hst (.of_forall fun r hr ↦ ?_)
          intervalIntegrable_const
        have hr0 : 0 ≤ r := hs.trans hr.1.le
        have hstep : ‖pathwiseFlow φ₁ w (x + h • u) r - pathwiseFlow φ₁ w x r‖ ≤
            h * ‖u‖ * Real.exp (K * r) := by
          simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le,
            abs_of_nonneg hr0] using
            norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw (x + h • u) x r
        have hexp : Real.exp (K * r) ≤ Real.exp (K * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg)
        calc ‖φ₁ (pathwiseFlow φ₁ w (x + h • u) r) - φ₁ (pathwiseFlow φ₁ w x r)‖
            ≤ K * ‖pathwiseFlow φ₁ w (x + h • u) r - pathwiseFlow φ₁ w x r‖ :=
              hφ_lip.norm_sub_le _ _
          _ ≤ K * (h * ‖u‖ * Real.exp (K * r)) := mul_le_mul_of_nonneg_left hstep K.coe_nonneg
          _ ≤ K * (h * ‖u‖ * Real.exp (K * t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp (mul_nonneg hh_pos.le (norm_nonneg u))) K.coe_nonneg
    _ = h * (K * (t - s) * Real.exp (K * t) * ‖u‖) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Deterministic time-Lipschitz bound for the second spatial derivative**: for `K`-Lipschitz
`ContDiff ℝ 2` drift `φ₁` with `∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂`, continuous `w`, and
`0 ≤ s ≤ t`, the difference of second spatial derivatives at `t` and `s` is bounded by
`M₂ * (1 + K * t) * (t - s) * exp (3 * K * t)`. -/
theorem norm_iteratedFDeriv_two_pathwiseFlow_left_sub_le {φ₁ : E → E} {K : ℝ≥0} {M₂ : ℝ}
    (hφ_lip : LipschitzWith K φ₁) (hφ_c2 : ContDiff ℝ 2 φ₁) (hM₂ : 0 ≤ M₂)
    (hφ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ M₂)
    {w : ℝ → E} (hw : Continuous w) (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ pathwiseFlow φ₁ w y t) x -
        iteratedFDeriv ℝ 2 (fun y ↦ pathwiseFlow φ₁ w y s) x‖ ≤
      M₂ * (1 + K * t) * (t - s) * Real.exp (3 * K * t) := by
  have ht : 0 ≤ t := hs.trans hst
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [Fin.prod_univ_two fun i ↦ ‖m i‖, sub_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  set u := m 0; set v := m 1
  have hΦt := contDiff_pathwiseFlow_left (n := 1) hφ_lip hφ_c2 hw t
  have hΦs := contDiff_pathwiseFlow_left (n := 1) hφ_lip hφ_c2 hw s
  refine le_of_tendsto ((second_diff_tendsto_fderiv_fderiv hΦt x u v).sub
    (second_diff_tendsto_fderiv_fderiv hΦs x u v)).norm
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have hh_pos : 0 < h := hh
  let D : ℝ → E := fun r ↦
    pathwiseFlow φ₁ w (x + h • u + h • v) r - pathwiseFlow φ₁ w (x + h • u) r -
      pathwiseFlow φ₁ w (x + h • v) r + pathwiseFlow φ₁ w x r
  have hDt_sub : D t - D s = ∫ r in s..t,
      (φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) r) - φ₁ (pathwiseFlow φ₁ w (x + h • u) r) -
        φ₁ (pathwiseFlow φ₁ w (x + h • v) r) + φ₁ (pathwiseFlow φ₁ w x r)) := by
    have hi : ∀ z, IntervalIntegrable (fun r ↦ φ₁ (pathwiseFlow φ₁ w z r)) volume s t :=
      fun z ↦ (hφ_lip.continuous.comp (continuous_pathwiseFlow φ₁ hw z)).intervalIntegrable s t
    have hre : D t - D s =
        (pathwiseFlow φ₁ w (x + h • u + h • v) t - pathwiseFlow φ₁ w (x + h • u + h • v) s) -
        (pathwiseFlow φ₁ w (x + h • u) t - pathwiseFlow φ₁ w (x + h • u) s) -
        (pathwiseFlow φ₁ w (x + h • v) t - pathwiseFlow φ₁ w (x + h • v) s) +
        (pathwiseFlow φ₁ w x t - pathwiseFlow φ₁ w x s) := by dsimp only [D]; abel
    rw [hre, pathwiseFlow_sub_eq_integral hφ_lip hw _ s t,
      pathwiseFlow_sub_eq_integral hφ_lip hw _ s t,
      pathwiseFlow_sub_eq_integral hφ_lip hw _ s t,
      pathwiseFlow_sub_eq_integral hφ_lip hw _ s t]
    have hc :
        ((∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) r)) + (w t - w s)) -
        ((∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • u) r)) + (w t - w s)) -
        ((∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • v) r)) + (w t - w s)) +
        ((∫ r in s..t, φ₁ (pathwiseFlow φ₁ w x r)) + (w t - w s)) =
        (∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) r)) -
        (∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • u) r)) -
        (∫ r in s..t, φ₁ (pathwiseFlow φ₁ w (x + h • v) r)) +
        (∫ r in s..t, φ₁ (pathwiseFlow φ₁ w x r)) := by abel
    rw [hc, ← intervalIntegral.integral_sub (hi _) (hi _),
      ← intervalIntegral.integral_sub ((hi _).sub (hi _)) (hi _),
      ← intervalIntegral.integral_add (((hi _).sub (hi _)).sub (hi _)) (hi _)]
  change ‖(h ^ 2)⁻¹ • D t - (h ^ 2)⁻¹ • D s‖ ≤ _
  rw [← smul_sub, hDt_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg h)),
    inv_mul_le_iff₀ (sq_pos_of_pos hh_pos)]
  calc ‖∫ r in s..t,
        (φ₁ (pathwiseFlow φ₁ w (x + h • u + h • v) r) - φ₁ (pathwiseFlow φ₁ w (x + h • u) r) -
          φ₁ (pathwiseFlow φ₁ w (x + h • v) r) + φ₁ (pathwiseFlow φ₁ w x r))‖
      ≤ ∫ _r in s..t, (h ^ 2 * (M₂ * (1 + K * t) * Real.exp (3 * K * t) * (‖u‖ * ‖v‖))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hst (.of_forall fun r hr ↦ ?_)
          intervalIntegrable_const
        have hr0 : 0 ≤ r := hs.trans hr.1.le
        have hb : ‖pathwiseFlow φ₁ w (x + h • u) r - pathwiseFlow φ₁ w x r‖ ≤
            h * ‖u‖ * Real.exp (K * r) := by
          simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le,
            abs_of_nonneg hr0] using
            norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw (x + h • u) x r
        have hc : ‖pathwiseFlow φ₁ w (x + h • v) r - pathwiseFlow φ₁ w x r‖ ≤
            h * ‖v‖ * Real.exp (K * r) := by
          simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le,
            abs_of_nonneg hr0] using
            norm_pathwiseFlow_sub_pathwiseFlow_le hφ_lip hw (x + h • v) x r
        have hexp23 : Real.exp (2 * K * r) ≤ Real.exp (3 * K * t) :=
          Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg, hr.2])
        have hprod : M₂ * ‖pathwiseFlow φ₁ w (x + h • u) r - pathwiseFlow φ₁ w x r‖ *
            ‖pathwiseFlow φ₁ w (x + h • v) r - pathwiseFlow φ₁ w x r‖ ≤
            M₂ * h ^ 2 * ‖u‖ * ‖v‖ * Real.exp (3 * K * t) := by
          calc M₂ * ‖pathwiseFlow φ₁ w (x + h • u) r - pathwiseFlow φ₁ w x r‖ *
                ‖pathwiseFlow φ₁ w (x + h • v) r - pathwiseFlow φ₁ w x r‖
              ≤ M₂ * (h * ‖u‖ * Real.exp (K * r)) * (h * ‖v‖ * Real.exp (K * r)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb hM₂) hc (norm_nonneg _)
                  (mul_nonneg hM₂ (by positivity))
            _ = M₂ * h ^ 2 * ‖u‖ * ‖v‖ * Real.exp (2 * K * r) := by
                rw [show 2 * (K : ℝ) * r = K * r + K * r by ring, Real.exp_add]; ring
            _ ≤ M₂ * h ^ 2 * ‖u‖ * ‖v‖ * Real.exp (3 * K * t) :=
                mul_le_mul_of_nonneg_left hexp23 (by positivity)
        have hDr := mul_le_mul_of_nonneg_left
          (norm_second_diff_pathwiseFlow_le hφ_lip hφ_c2 hM₂ hφ_d2 hw x u v hh_pos ht r
            ⟨hr0, hr.2⟩) K.coe_nonneg
        exact (four_point_bound_of_contDiff_two hφ_lip hφ_c2 hφ_d2 _ _ _ _).trans (by linarith)
    _ = h ^ 2 * (M₂ * (1 + K * t) * (t - s) * Real.exp (3 * K * t) * (‖u‖ * ‖v‖)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end SpatialSmoothness

/-! ### Section 2: Smooth mollification of Lipschitz drifts and compactly supported cutoffs -/

section Mollification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Smooth global mollification of a Lipschitz map**: for any `L`-Lipschitz map `φ₁ : E → F` on a
finite-dimensional real normed space `E` into a Banach space `F` and any `δ > 0`, there exists an
infinitely smooth (`ContDiff ℝ ∞`) map `φ₁_δ : E → F` such that:
1. `φ₁_δ` is globally `L`-Lipschitz (`LipschitzWith L φ₁_δ`), with the **same** Lipschitz constant
   `L` independent of `δ`;
2. `‖φ₁_δ x - φ₁ x‖ ≤ L * δ` for all `x : E`;
3. For every derivative order `k ≥ 1`, `iteratedFDeriv ℝ k φ₁_δ` is uniformly bounded on all of
   `E`. -/
theorem exists_contDiff_lipschitzWith_approx_and_bounded_iteratedFDeriv
    {φ₁ : E → F} {L : ℝ≥0} (hφ₁ : LipschitzWith L φ₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧
      (∀ x, ‖g x - φ₁ x‖ ≤ L * δ) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ M ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ρ : E → ℝ := b.normed μ
  have hρ_cpt : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_smooth : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := b.nonneg_normed
  have hρ_int1 : ∫ y, ρ y ∂μ = 1 := b.integral_normed
  have hρ_int : Integrable ρ μ := b.integrable_normed
  have hφ_loc : LocallyIntegrable φ₁ μ := hφ₁.continuous.locallyIntegrable
  let g : E → F := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ₁
  refine ⟨g, hρ_cpt.contDiff_convolution_left _ hρ_smooth hφ_loc, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm]
    have hconv_x := (hρ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ_smooth.continuous hφ_loc x).integrable
    have hconv_y := (hρ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ_smooth.continuous hφ_loc y).integrable
    have hsub : g x - g y = ∫ t, ρ t • (φ₁ (x - t) - φ₁ (y - t)) ∂μ := by
      dsimp only [g]
      rw [convolution_def, convolution_def, ← integral_sub hconv_x hconv_y]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [smul_sub]
    rw [hsub]
    calc ‖∫ t, ρ t • (φ₁ (x - t) - φ₁ (y - t)) ∂μ‖
        ≤ ∫ t, ρ t * ((L : ℝ) * dist x y) ∂μ := by
          refine norm_integral_le_of_norm_le (hρ_int.mul_const _) (.of_forall fun t ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg t)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg t)
          simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hφ₁.dist_le_mul (x - t) (y - t)
      _ = (L : ℝ) * dist x y := by rw [integral_mul_const, hρ_int1, one_mul]
  · intro x
    have hd := b.dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := (L : ℝ) * δ)
      hφ_loc.aestronglyMeasurable fun y hy ↦
        (hφ₁.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)
    rwa [dist_eq_norm] at hd
  · intro k hk
    let Bilin := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k ↦ E) ℝ F).comp (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip
    have hD_int : Integrable (fun t ↦ ‖iteratedFDeriv ℝ k ρ t‖) μ :=
      ((hρ_smooth.continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
        (hρ_cpt.iteratedFDeriv k)).norm
    refine ⟨‖Bilin‖ * (L * δ) * ∫ t, ‖iteratedFDeriv ℝ k ρ t‖ ∂μ,
      mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (integral_nonneg fun _ ↦ norm_nonneg _), fun x₀ ↦ ?_⟩
    let u : E → F := fun y ↦ φ₁ y - φ₁ x₀
    have hu_loc : LocallyIntegrable u μ := (hφ₁.continuous.sub continuous_const).locallyIntegrable
    let g_u : E → F := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
    have hg_u_smooth : ContDiff ℝ ∞ g_u := hρ_cpt.contDiff_convolution_left _ hρ_smooth hu_loc
    have hg_eq : g = g_u + fun _ ↦ φ₁ x₀ := by
      ext x
      have hconv_u : Integrable (fun t ↦ ρ t • u (x - t)) μ :=
        (hρ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          hρ_smooth.continuous hu_loc x).integrable
      have hconv_c : Integrable (fun t ↦ ρ t • φ₁ x₀) μ := hρ_int.smul_const (φ₁ x₀)
      have h1 : g x = ∫ t, (ρ t • u (x - t) + ρ t • φ₁ x₀) ∂μ := by
        dsimp only [g, u]
        rw [convolution_def]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [smul_sub]
      rw [h1, integral_add hconv_u hconv_c, integral_smul_const, hρ_int1, one_smul]
      rfl
    have hD_eq : iteratedFDeriv ℝ k g x₀ = iteratedFDeriv ℝ k g_u x₀ := by
      have hk0 : k ≠ 0 := by omega
      rw [hg_eq, iteratedFDeriv_add_apply (hg_u_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
        contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, add_zero]
    have hiter_u : iteratedFDeriv ℝ k g_u = iteratedFDeriv ℝ k ρ ⋆[Bilin, μ] u := by
      dsimp only [g_u]
      rw [← convolution_flip,
        hρ_cpt.iteratedFDeriv_convolution_right (N := (⊤ : ℕ∞)) _ hu_loc hρ_smooth
          (by exact_mod_cast le_top),
        ← convolution_flip]
    rw [hD_eq, hiter_u, convolution_def]
    calc ‖∫ t, Bilin (iteratedFDeriv ℝ k ρ t) (u (x₀ - t)) ∂μ‖
        ≤ ∫ t, (‖Bilin‖ * (L * δ) * ‖iteratedFDeriv ℝ k ρ t‖) ∂μ := by
          refine norm_integral_le_of_norm_le (hD_int.const_mul _) (.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ tsupport (iteratedFDeriv ℝ k ρ)
          · have ht_ρ : t ∈ tsupport ρ := tsupport_iteratedFDeriv_subset k ht
            have ht_ball : t ∈ closedBall (0 : E) δ := by rwa [b.tsupport_normed_eq] at ht_ρ
            have ht_norm : ‖t‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using ht_ball
            have hu_le : ‖u (x₀ - t)‖ ≤ L * δ := by
              calc ‖φ₁ (x₀ - t) - φ₁ x₀‖
                  ≤ L * ‖(x₀ - t) - x₀‖ := hφ₁.norm_sub_le _ _
                _ = L * ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
                _ ≤ L * δ := mul_le_mul_of_nonneg_left ht_norm L.coe_nonneg
            calc ‖Bilin (iteratedFDeriv ℝ k ρ t) (u (x₀ - t))‖
                ≤ ‖Bilin‖ * ‖iteratedFDeriv ℝ k ρ t‖ * ‖u (x₀ - t)‖ := Bilin.le_opNorm₂ _ _
              _ ≤ ‖Bilin‖ * ‖iteratedFDeriv ℝ k ρ t‖ * (L * δ) :=
                  mul_le_mul_of_nonneg_left hu_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = ‖Bilin‖ * (L * δ) * ‖iteratedFDeriv ℝ k ρ t‖ := by ring
          · simp [image_eq_zero_of_notMem_tsupport ht]
      _ = ‖Bilin‖ * (L * δ) * ∫ t, ‖iteratedFDeriv ℝ k ρ t‖ ∂μ := integral_const_mul _ _

/-- **Compactly supported smooth approximation on balls**: for any continuous function
`φ₀ : E → ℝ` on a finite-dimensional real normed space, any radius `R ≥ 0`, and any tolerance
`η > 0`, there exists `g : E → ℝ` with `ContDiff ℝ ∞ g` and `HasCompactSupport g` such that:
1. `|g x - φ₀ x| ≤ η` for every `x ∈ closedBall 0 R`;
2. `∀ x, ∃ y ∈ closedBall 0 (R + 2), |g x| ≤ |φ₀ y|`. -/
theorem exists_contDiff_hasCompactSupport_approx_on_closedBall
    {φ₀ : E → ℝ} (hφ₀ : Continuous φ₀) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x ∈ closedBall (0 : E) R, |g x - φ₀ x| ≤ η) ∧
      (∀ x : E, ∃ y ∈ closedBall (0 : E) (R + 2), |g x| ≤ |φ₀ y|) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall (0 : E) (R + 1)).exists_contDiff_cutoff
      (isOpen_ball (x := (0 : E)) (ε := R + 3 / 2))
      (closedBall_subset_ball (by linarith))
  let f : E → ℝ := fun y ↦ χ y * φ₀ y
  have hf_cont : Continuous f := hχ_smooth.continuous.mul hφ₀
  have hf_cpt : HasCompactSupport f := hχ_cpt.mul_right
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (hf_cpt.uniformContinuous_of_continuous hf_cont) η hη
  let r : ℝ := min (δ₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ₀) (by norm_num)
  have hr_δ₀ : r < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : E → ℝ := b.normed μ
  have hρ_cpt : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_smooth : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := b.nonneg_normed
  have hρ_int1 : ∫ y, ρ y ∂μ = 1 := b.integral_normed
  have hρ_int : Integrable ρ μ := b.integrable_normed
  let g : E → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  refine ⟨g, hρ_cpt.contDiff_convolution_left _ hρ_smooth hf_cont.locallyIntegrable,
    hρ_cpt.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_cpt, ?_, ?_⟩
  · intro x hx
    have hχx : χ x = 1 := interior_subset (hχ_one (closedBall_subset_closedBall (by linarith) hx))
    have hfx : f x = φ₀ x := by simp [f, hχx]
    have hd := b.dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := η)
      hf_cont.aestronglyMeasurable fun y hy ↦ (huc ((mem_ball.mp hy).trans hr_δ₀)).le
    simpa [g, hfx, Real.dist_eq] using hd
  · intro x
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := (isCompact_closedBall (0 : E) (R + 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith)⟩ (continuous_abs.comp hφ₀).continuousOn
    refine ⟨y₀, hy₀_mem, ?_⟩
    have hf_le : ∀ z : E, |f z| ≤ |φ₀ y₀| := fun z ↦ by
      by_cases hz : z ∈ tsupport χ
      · have hz_ball : z ∈ closedBall (0 : E) (R + 2) :=
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hχ_tsupp hz)
        have hχz : χ z ∈ Icc (0 : ℝ) 1 := hχ_range ⟨z, rfl⟩
        have habs_χ : |χ z| ≤ 1 := by rw [abs_of_nonneg hχz.1]; exact hχz.2
        calc |χ z * φ₀ z| = |χ z| * |φ₀ z| := abs_mul _ _
          _ ≤ 1 * |φ₀ y₀| := mul_le_mul habs_χ (hy₀_max hz_ball) (abs_nonneg _) zero_le_one
          _ = |φ₀ y₀| := one_mul _
      · simp [f, image_eq_zero_of_notMem_tsupport hz]
    dsimp only [g]
    rw [convolution_def]
    calc |∫ t, ρ t • f (x - t) ∂μ|
        = ‖∫ t, ρ t • f (x - t) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ρ t * |φ₀ y₀| ∂μ := by
          refine norm_integral_le_of_norm_le (hρ_int.mul_const _) (.of_forall fun t ↦ ?_)
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg t)]
          exact mul_le_mul_of_nonneg_left (hf_le (x - t)) (hρ_nonneg t)
      _ = |φ₀ y₀| := by rw [integral_mul_const, hρ_int1, one_mul]

end Mollification

end ProbabilityTheory
