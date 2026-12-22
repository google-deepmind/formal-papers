/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance
import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Hessian

/-!
# Entropic Schrödinger Potentials: Variance Lower Bounds and Log-Laplace Regularity

This file develops four foundational results for entropic optimal transport and log-concave
sampling on a finite-dimensional real inner product space `E`:

1. `PaperLib.MeasureTheory.variance_inner_ge_of_hessian_le`: a directional variance lower bound
   `‖v‖ ^ 2 / M ≤ ProbabilityTheory.variance (fun x ↦ ⟪x, v⟫_ℝ) ρ` for any probability measure
   `ρ(dx) = e^{-U(x)} dx` with `C^2` potential satisfying `∇² U ≤ M I` (`0 < M`) and finite second
   moment, proved via translation invariance of Lebesgue measure, midpoint convexity of
   `(M / 2) ‖x‖ ^ 2 - U(x)`, and Cauchy--Schwarz.
2. `PaperLib.MeasureTheory.exp_neg_le_of_hessian_le`: a uniform pointwise upper bound on the
   density `e^{-V(x)}` of any probability measure `μ(dx) = e^{-V(x)} dx` with `C^2` potential
   satisfying `∇² V ≤ α I` (`0 < α`), proved by averaging midpoint bounds over the unit ball.
3. `PaperLib.MeasureTheory.integrable_norm_pow_mul_exp_gaussian`: integrability of all
   polynomial-times-exponential moments `‖x‖ ^ n * exp (C * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)` (`0 < δ`)
   with respect to Lebesgue measure.
4. `PaperLib.MeasureTheory.logIntegral_exp_properties`: positivity, normalization, `C^∞` smoothness,
   first-moment gradient formula, and conditional-variance Hessian identities for the log-Laplace
   potential `u(x) = log ∫ exp (⟪x, y⟫ / ε - ψ(y)) dρ(y)`.

All four theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.MeasureTheory.variance_inner_ge_of_hessian_le`: directional variance lower bound under
  an upper Hessian bound `∇² U ≤ M I`.
* `PaperLib.MeasureTheory.exp_neg_le_of_hessian_le`: uniform upper bound on a probability density
  `e^{-V}` under `∇² V ≤ α I`.
* `PaperLib.MeasureTheory.integrable_norm_pow_mul_exp_gaussian`: integrability of
  polynomial-exponential moments against a Gaussian weight.
* `PaperLib.MeasureTheory.logIntegral_exp_properties`: `C^∞` smoothness, gradient, and
  Hessian/variance identities for exponential-tilt log-Laplace potentials.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

universe u v

namespace PaperLib.MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient of `x ↦ (c / 2) * ‖x‖ ^ 2` equals `c • x`. -/
private lemma hasGradientAt_half_mul_norm_sq [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • InnerProductSpace.toDual ℝ E x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hEq : (fun t : E ↦ ⟪id t, id t⟫_ℝ) = fun z : E ↦ ‖z‖ ^ 2 := by
      ext z; exact real_inner_self_eq_norm_sq z
    rw [hEq] at h
    convert h using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
  convert h1.const_mul (c / 2) using 1
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- `fderiv` of `x ↦ c • x` equals `c • ContinuousLinearMap.id ℝ E`. -/
private lemma hasFDerivAt_const_smul_id (c : ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ c • z) (c • ContinuousLinearMap.id ℝ E) x :=
  (hasFDerivAt_id x).const_smul c

/-- If `U` is `C^2` and `⟪fderiv ℝ (∇ U) x v, v⟫ ≤ M * ‖v‖ ^ 2`, then
`x ↦ (M / 2) * ‖x‖ ^ 2 - U x` is convex on `Set.univ`. -/
private lemma convexOn_quad_sub_of_hessian_le [CompleteSpace E] {U : E → ℝ} {M : ℝ}
    (hU_cd : ContDiff ℝ 2 U)
    (hU_hess : ∀ x v : E, ⟪fderiv ℝ (∇ U) x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (M / 2) * ‖x‖ ^ 2 - U x) := by
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable (by norm_num)
  have hgradU_diff : Differentiable ℝ (∇ U) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hU_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num))).differentiable one_ne_zero
  have hgrad_at : ∀ x : E,
      HasGradientAt (fun z : E ↦ (M / 2) * ‖z‖ ^ 2 - U z) (M • x - ∇ U x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_half_mul_norm_sq M x).hasFDerivAt.sub
      (hU_diff x).hasGradientAt.hasFDerivAt
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (hgrad_at x).differentiableAt)
    (H := fun x ↦ M • ContinuousLinearMap.id ℝ E - fderiv ℝ (∇ U) x) (fun x _ ↦ ?_)
    (fun x _ v ↦ ?_)
  · have hEq : ∇ (fun z : E ↦ (M / 2) * ‖z‖ ^ 2 - U z) = fun z ↦ M • z - ∇ U z :=
      funext fun z ↦ (hgrad_at z).gradient
    rw [hEq]
    exact (hasFDerivAt_const_smul_id M x).sub (hgradU_diff x).hasFDerivAt
  · simp only [_root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith [hU_hess x v]

/-- Midpoint excess bound from an upper Hessian bound `∇² U ≤ M I`. -/
private lemma midpoint_sub_le_of_hessian_le [CompleteSpace E] {U : E → ℝ} {M : ℝ}
    (hU_cd : ContDiff ℝ 2 U)
    (hU_hess : ∀ x v : E, ⟪fderiv ℝ (∇ U) x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) (a b : E) :
    (U a + U b) / 2 - U ((2 : ℝ)⁻¹ • (a + b)) ≤ (M / 8) * ‖a - b‖ ^ 2 := by
  have hconv := convexOn_quad_sub_of_hessian_le hU_cd hU_hess
  have hmid := hconv.2 (mem_univ a) (mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [← smul_add] at hmid
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := norm_add_sq_real a b
    have h2 := norm_sub_sq_real a b
    linarith
  have hnorm_half : ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ 2 = (1 / 4 : ℝ) * ‖a + b‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow]
    ring
  rw [hnorm_half] at hmid
  have hparM : M * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) = M * (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := by rw [hpar]
  linarith

/-- Elementary integral Cauchy--Schwarz inequality `(∫ A * B) ^ 2 ≤ (∫ A ^ 2) * (∫ B ^ 2)`. -/
private lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA2 : Integrable (fun x ↦ A x ^ 2) μ)
    (hB2 : Integrable (fun x ↦ B x ^ 2) μ) (hAB : Integrable (fun x ↦ A x * B x) μ) :
    (∫ x, A x * B x ∂μ) ^ 2 ≤ (∫ x, A x ^ 2 ∂μ) * (∫ x, B x ^ 2 ∂μ) := by
  have hquad : ∀ c : ℝ,
      0 ≤ (∫ x, A x ^ 2 ∂μ) - 2 * c * (∫ x, A x * B x ∂μ) + c ^ 2 * (∫ x, B x ^ 2 ∂μ) := by
    intro c
    have h1 : 0 ≤ ∫ x, (A x - c * B x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (A x - c * B x) ^ 2) =
        fun x ↦ (A x ^ 2 - 2 * c * (A x * B x)) + c ^ 2 * B x ^ 2 := by
      ext x; ring
    have hsub : Integrable (fun x ↦ A x ^ 2 - 2 * c * (A x * B x)) μ :=
      hA2.sub (hAB.const_mul (2 * c))
    rw [hexp, integral_add hsub (hB2.const_mul (c ^ 2)), integral_sub hA2 (hAB.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  set a := ∫ x, A x ^ 2 ∂μ
  set b := ∫ x, A x * B x ∂μ
  set d := ∫ x, B x ^ 2 ∂μ
  have hd : 0 ≤ d := integral_nonneg fun x ↦ sq_nonneg _
  rcases hd.eq_or_lt with hd0 | hd_pos
  · by_contra hlt
    push Not at hlt
    rw [← hd0, mul_zero] at hlt
    have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have h := hquad ((a + 1) / (2 * b))
    rw [← hd0, mul_zero, add_zero] at h
    have hcancel : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by field_simp
    linarith
  · have h := hquad (b / d)
    have hmul := mul_nonneg h hd_pos.le
    have hsimp : (a - 2 * (b / d) * b + (b / d) ^ 2 * d) * d = a * d - b ^ 2 := by field_simp; ring
    linarith

end Helpers

/-- **Directional variance lower bound under an upper Hessian bound**: if `ρ` is a probability
measure on a finite-dimensional real inner product space `E` with density `e^{-U(x)}` where `U`
is `C^2`, `⟪fderiv ℝ (∇ U) x v, v⟫ ≤ M * ‖v‖ ^ 2` (`0 < M`), and `ρ` has finite second moment,
then `‖v‖ ^ 2 / M ≤ ProbabilityTheory.variance (fun x ↦ ⟪x, v⟫_ℝ) ρ` for every `v : E`. -/
theorem variance_inner_ge_of_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {ρ : Measure E} {M : ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x)))
    (hU_cd : ContDiff ℝ 2 U) (hM : 0 < M)
    (hU_hess : ∀ x v : E, ⟪fderiv ℝ (∇ U) x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hρ2 : MemLp (id : E → E) 2 ρ) (v : E) :
    ‖v‖ ^ 2 / M ≤ ProbabilityTheory.variance (fun x : E ↦ ⟪x, v⟫_ℝ) ρ := by
  by_cases hv : v = 0
  · subst hv; simp [ProbabilityTheory.variance_nonneg]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let p : E → ℝ := fun x ↦ Real.exp (-U x)
  have hp_cont : Continuous p := Real.continuous_exp.comp hU_cd.continuous.neg
  have hp_meas : Measurable p := hp_cont.measurable
  have hp_pos : ∀ x, 0 < p x := fun x ↦ Real.exp_pos _
  have hp_lint : ∫⁻ x : E, ENNReal.ofReal (p x) ∂volume = 1 := by
    have h1 : ρ Set.univ = 1 := measure_univ
    rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hp_int : Integrable p volume := by
    refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun x ↦ ‖p x‖ₑ) = fun x ↦ ENNReal.ofReal (p x) := by
      ext x; rw [Real.eNorm_eq_ofReal (hp_pos x).le]
    rw [hEq, hp_lint]
    exact ENNReal.one_lt_top
  have hp_mass : ∫ x : E, p x ∂volume = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun x ↦ (hp_pos x).le)
    rw [hp_lint, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hp_pos x).le) zero_le_one).mp h
  let m : ℝ := ∫ y : E, ⟪y, v⟫_ℝ ∂ρ
  let g : E → ℝ := fun x ↦ ⟪x, v⟫_ℝ - m
  have hg_cont : Continuous g := (continuous_id.inner continuous_const).sub continuous_const
  have hinner_memLp : MemLp (fun x : E ↦ ⟪x, v⟫_ℝ) 2 ρ := by
    refine (hρ2.norm.const_mul ‖v‖).mono'
      (continuous_id.inner continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm x v
  have hg_memLp : MemLp g 2 ρ := hinner_memLp.sub (memLp_const m)
  have hρ_int_eq : ∀ f : E → ℝ, ∫ x : E, f x ∂ρ = ∫ x : E, p x * f x ∂volume := fun f ↦ by
    have hρ' : ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := hρ
    rw [hρ', integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    simp [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul]
  have hρ_integrable_iff : ∀ {f : E → ℝ}, Integrable f ρ ↔ Integrable (fun x ↦ p x * f x) volume :=
    fun {f} ↦ by
      have hρ' : ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := hρ
      rw [hρ', integrable_withDensity_iff hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integrable_congr (ae_of_all _ fun x ↦ ?_)
      simp [ENNReal.toReal_ofReal (hp_pos x).le, mul_comm]
  have hgp_int : Integrable (fun x ↦ g x * p x) volume := by
    have h := hρ_integrable_iff.mp (hg_memLp.integrable one_le_two)
    simpa [mul_comm] using h
  have hg2p_int : Integrable (fun x ↦ g x ^ 2 * p x) volume := by
    have hsq : Integrable (fun x ↦ g x ^ 2) ρ := by
      simpa using hg_memLp.integrable_sq
    have h := hρ_integrable_iff.mp hsq
    simpa [mul_comm] using h
  have hgp_zero : ∫ x : E, g x * p x ∂volume = 0 := by
    have hcomm : (fun x ↦ g x * p x) = fun x ↦ p x * g x := funext fun x ↦ mul_comm _ _
    rw [hcomm, ← hρ_int_eq g]
    have h1 : Integrable (fun x : E ↦ ⟪x, v⟫_ℝ) ρ := hinner_memLp.integrable one_le_two
    simp only [g, integral_sub h1 (integrable_const m), integral_const, probReal_univ, one_smul,
      m, sub_self]
  set Vv : ℝ := ProbabilityTheory.variance (fun x : E ↦ ⟪x, v⟫_ℝ) ρ
  have hg2p_eq : ∫ x : E, g x ^ 2 * p x ∂volume = Vv := by
    have hcomm : (fun x ↦ g x ^ 2 * p x) = fun x ↦ p x * g x ^ 2 := funext fun x ↦ mul_comm _ _
    rw [hcomm, ← hρ_int_eq (fun x ↦ g x ^ 2)]
    dsimp only [Vv, g, m]
    have hmeas : Measurable (fun x : E ↦ ⟪x, v⟫_ℝ) :=
      (continuous_id'.inner continuous_const).measurable
    rw [ProbabilityTheory.variance_eq_integral hmeas.aemeasurable]
  have hbound : ∀ t : ℝ, 0 < t → ‖v‖ ^ 2 ≤ M * Vv + (M / 2) * t ^ 2 * ‖v‖ ^ 4 := by
    intro t ht
    let pt : E → ℝ := fun x ↦ p (x - t • v)
    have hpt_pos : ∀ x, 0 < pt x := fun x ↦ hp_pos _
    have hpt_int : Integrable pt volume := hp_int.comp_sub_right (t • v)
    have hpt_mass : ∫ x : E, pt x ∂volume = 1 := by
      simpa [pt] using (integral_sub_right_eq_self p (t • v)).trans hp_mass
    have hg_shift : ∀ x : E, g (x + t • v) = g x + t * ‖v‖ ^ 2 := fun x ↦ by
      simp only [g, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      ring
    have hgpt_int : Integrable (fun x ↦ g x * pt x) volume := by
      have h1 : Integrable (fun x ↦ g (x + t • v) * p x) volume := by
        simp_rw [hg_shift, add_mul]
        exact hgp_int.add (hp_int.const_mul (t * ‖v‖ ^ 2))
      simpa [pt, sub_add_cancel] using h1.comp_sub_right (t • v)
    have hgpt_val : ∫ x : E, g x * pt x ∂volume = t * ‖v‖ ^ 2 := by
      have htrans := integral_sub_right_eq_self (fun x ↦ g (x + t • v) * p x) (t • v) (μ := volume)
      have hEq : (fun x ↦ g (x - t • v + t • v) * p (x - t • v)) = fun x ↦ g x * pt x := by
        ext x; simp [pt]
      rw [hEq] at htrans
      rw [htrans]
      simp_rw [hg_shift, add_mul]
      rw [integral_add hgp_int (hp_int.const_mul (t * ‖v‖ ^ 2)), hgp_zero, zero_add,
        integral_const_mul, hp_mass, mul_one]
    have hg2pt_int : Integrable (fun x ↦ g x ^ 2 * pt x) volume := by
      have h1 : Integrable (fun x ↦ g (x + t • v) ^ 2 * p x) volume := by
        have hEq : (fun x ↦ g (x + t • v) ^ 2 * p x) =
            fun x ↦ (g x ^ 2 * p x + (2 * (t * ‖v‖ ^ 2)) * (g x * p x)) +
              (t * ‖v‖ ^ 2) ^ 2 * p x := by
          ext x; rw [hg_shift]; ring
        rw [hEq]
        exact (hg2p_int.add (hgp_int.const_mul _)).add (hp_int.const_mul _)
      simpa [pt, sub_add_cancel] using h1.comp_sub_right (t • v)
    have hg2pt_val : ∫ x : E, g x ^ 2 * pt x ∂volume = Vv + t ^ 2 * ‖v‖ ^ 4 := by
      have htrans :=
        integral_sub_right_eq_self (fun x ↦ g (x + t • v) ^ 2 * p x) (t • v) (μ := volume)
      have hEq : (fun x ↦ g (x - t • v + t • v) ^ 2 * p (x - t • v)) = fun x ↦ g x ^ 2 * pt x := by
        ext x; simp [pt]
      rw [hEq] at htrans
      rw [htrans]
      have hEq2 : (fun x ↦ g (x + t • v) ^ 2 * p x) =
          fun x ↦ (g x ^ 2 * p x + (2 * (t * ‖v‖ ^ 2)) * (g x * p x)) +
            (t * ‖v‖ ^ 2) ^ 2 * p x := by
        ext x; rw [hg_shift]; ring
      have hsum1 : Integrable (fun x ↦ g x ^ 2 * p x + (2 * (t * ‖v‖ ^ 2)) * (g x * p x)) volume :=
        hg2p_int.add (hgp_int.const_mul _)
      rw [hEq2, integral_add hsum1 (hp_int.const_mul _),
        integral_add hg2p_int (hgp_int.const_mul _), hg2p_eq, integral_const_mul, hgp_zero,
        mul_zero, add_zero, integral_const_mul, hp_mass, mul_one]
      ring
    let A : E → ℝ := fun x ↦ g x * (Real.sqrt (pt x) + Real.sqrt (p x))
    let B : E → ℝ := fun x ↦ Real.sqrt (pt x) - Real.sqrt (p x)
    have hAB_eq : (fun x ↦ A x * B x) = fun x ↦ g x * pt x - g x * p x := by
      ext x
      have h1 : (Real.sqrt (pt x) + Real.sqrt (p x)) * (Real.sqrt (pt x) - Real.sqrt (p x)) =
          pt x - p x := by
        nlinarith [Real.sq_sqrt (hpt_pos x).le, Real.sq_sqrt (hp_pos x).le]
      dsimp only [A, B]
      rw [mul_assoc, h1, mul_sub]
    have hAB_int : Integrable (fun x ↦ A x * B x) volume := by
      rw [hAB_eq]; exact hgpt_int.sub hgp_int
    have hAB_val : ∫ x : E, A x * B x ∂volume = t * ‖v‖ ^ 2 := by
      rw [hAB_eq, integral_sub hgpt_int hgp_int, hgpt_val, hgp_zero, sub_zero]
    have hA_cont : Continuous A :=
      hg_cont.mul
        ((Real.continuous_sqrt.comp (hp_cont.comp (continuous_id.sub continuous_const))).add
          (Real.continuous_sqrt.comp hp_cont))
    have hB_cont : Continuous B :=
      (Real.continuous_sqrt.comp (hp_cont.comp (continuous_id.sub continuous_const))).sub
        (Real.continuous_sqrt.comp hp_cont)
    have hA2_le : ∀ x : E, A x ^ 2 ≤ 2 * (g x ^ 2 * pt x + g x ^ 2 * p x) := fun x ↦ by
      have hsq : (Real.sqrt (pt x) + Real.sqrt (p x)) ^ 2 ≤ 2 * (pt x + p x) := by
        nlinarith [sq_nonneg (Real.sqrt (pt x) - Real.sqrt (p x)),
          Real.sq_sqrt (hpt_pos x).le, Real.sq_sqrt (hp_pos x).le]
      dsimp only [A]
      rw [mul_pow]
      nlinarith [sq_nonneg (g x)]
    have hA2_dom : Integrable (fun x ↦ 2 * (g x ^ 2 * pt x + g x ^ 2 * p x)) volume :=
      (hg2pt_int.add hg2p_int).const_mul 2
    have hA2_int : Integrable (fun x ↦ A x ^ 2) volume := by
      refine hA2_dom.mono' (hA_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hA2_le x
    have hA2_val : ∫ x : E, A x ^ 2 ∂volume ≤ 4 * Vv + 2 * t ^ 2 * ‖v‖ ^ 4 := by
      have hle := integral_mono hA2_int hA2_dom hA2_le
      rw [integral_const_mul, integral_add hg2pt_int hg2p_int, hg2pt_val, hg2p_eq] at hle
      linarith
    have hpt_add_p_int : Integrable (fun x ↦ pt x + p x) volume := hpt_int.add hp_int
    have hsqrt_prod_int : Integrable (fun x ↦ Real.sqrt (pt x * p x)) volume := by
      have hcont : Continuous (fun x ↦ Real.sqrt (pt x * p x)) :=
        Real.continuous_sqrt.comp ((hp_cont.comp (continuous_id.sub continuous_const)).mul hp_cont)
      refine hpt_add_p_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (pt x * p x) = Real.sqrt (pt x) * Real.sqrt (p x) :=
        Real.sqrt_mul (hpt_pos x).le (p x)
      rw [h1]
      nlinarith [sq_nonneg (Real.sqrt (pt x) - Real.sqrt (p x)),
        Real.sq_sqrt (hpt_pos x).le, Real.sq_sqrt (hp_pos x).le, hpt_pos x, hp_pos x]
    have hB2_eq : (fun x ↦ B x ^ 2) = fun x ↦ (pt x + p x) - 2 * Real.sqrt (pt x * p x) := by
      ext x
      dsimp only [B]
      rw [Real.sqrt_mul (hpt_pos x).le]
      nlinarith [Real.sq_sqrt (hpt_pos x).le, Real.sq_sqrt (hp_pos x).le]
    have hB2_int : Integrable (fun x ↦ B x ^ 2) volume := by
      rw [hB2_eq]
      exact hpt_add_p_int.sub (hsqrt_prod_int.const_mul 2)
    have hmid_pt : ∀ x : E,
        Real.exp (-(M / 8) * t ^ 2 * ‖v‖ ^ 2) * p (x - (t / 2) • v) ≤ Real.sqrt (pt x * p x) := by
      intro x
      have hmid := midpoint_sub_le_of_hessian_le hU_cd hU_hess (x - t • v) x
      have hhalf : (2 : ℝ)⁻¹ • ((x - t • v) + x) = x - (t / 2) • v := by
        rw [sub_add_eq_add_sub, ← two_smul ℝ x, smul_sub, smul_smul, smul_smul]
        norm_num
        ring_nf
      have hdiff : ‖(x - t • v) - x‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      rw [hhalf, hdiff] at hmid
      have hsqrt : Real.sqrt (pt x * p x) = Real.exp (-((U (x - t • v) + U x) / 2)) := by
        dsimp only [pt, p]
        rw [← Real.exp_add, ← Real.exp_half]
        congr 1; ring
      rw [hsqrt]
      dsimp only [p]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hphalf_int : Integrable (fun x ↦ p (x - (t / 2) • v)) volume :=
      hp_int.comp_sub_right ((t / 2) • v)
    have hphalf_mass : ∫ x : E, p (x - (t / 2) • v) ∂volume = 1 :=
      (integral_sub_right_eq_self p ((t / 2) • v)).trans hp_mass
    have hsqrt_ge : Real.exp (-(M / 8) * t ^ 2 * ‖v‖ ^ 2) ≤
        ∫ x : E, Real.sqrt (pt x * p x) ∂volume := by
      have hle := integral_mono (hphalf_int.const_mul _) hsqrt_prod_int hmid_pt
      rw [integral_const_mul, hphalf_mass, mul_one] at hle
      exact hle
    have hB2_val : ∫ x : E, B x ^ 2 ∂volume ≤ (M / 4) * t ^ 2 * ‖v‖ ^ 2 := by
      rw [hB2_eq, integral_sub hpt_add_p_int (hsqrt_prod_int.const_mul 2),
        integral_add hpt_int hp_int, hpt_mass, hp_mass, integral_const_mul]
      have hexp := Real.add_one_le_exp (-(M / 8) * t ^ 2 * ‖v‖ ^ 2)
      linarith
    have hcs := integral_mul_sq_le hA2_int hB2_int hAB_int
    rw [hAB_val] at hcs
    have hA2_nonneg : 0 ≤ ∫ x : E, A x ^ 2 ∂volume := integral_nonneg fun x ↦ sq_nonneg _
    have hB2_nonneg : 0 ≤ ∫ x : E, B x ^ 2 ∂volume := integral_nonneg fun x ↦ sq_nonneg _
    have hprod_le : (t * ‖v‖ ^ 2) ^ 2 ≤
        (4 * Vv + 2 * t ^ 2 * ‖v‖ ^ 4) * ((M / 4) * t ^ 2 * ‖v‖ ^ 2) :=
      hcs.trans (mul_le_mul hA2_val hB2_val hB2_nonneg (by linarith [hA2_nonneg, hA2_val]))
    have hpos : 0 < t ^ 2 * ‖v‖ ^ 2 := mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hv_pos)
    have hrew : (t * ‖v‖ ^ 2) ^ 2 = (t ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by ring
    have hrew2 : (4 * Vv + 2 * t ^ 2 * ‖v‖ ^ 4) * ((M / 4) * t ^ 2 * ‖v‖ ^ 2) =
        (t ^ 2 * ‖v‖ ^ 2) * (M * Vv + (M / 2) * t ^ 2 * ‖v‖ ^ 4) := by ring
    rw [hrew, hrew2] at hprod_le
    exact le_of_mul_le_mul_left hprod_le hpos
  rw [div_le_iff₀ hM, mul_comm]
  by_contra hlt
  push Not at hlt
  set η : ℝ := ‖v‖ ^ 2 - M * Vv
  have hη : 0 < η := by linarith
  have hden : 0 < M * ‖v‖ ^ 4 := mul_pos hM (pow_pos hv_pos 4)
  let t : ℝ := Real.sqrt (η / (M * ‖v‖ ^ 4))
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hη hden)
  have ht2 : t ^ 2 = η / (M * ‖v‖ ^ 4) := Real.sq_sqrt (div_pos hη hden).le
  have hb := hbound t ht
  rw [ht2] at hb
  have hcancel : (M / 2) * (η / (M * ‖v‖ ^ 4)) * ‖v‖ ^ 4 = η / 2 := by field_simp
  linarith

section SmoothnessAndMoments

/-- Uniform upper bound on `e^{-V(x)}` for a probability density `e^{-V(x)} dx` with
`∇² V ≤ α I`. -/
theorem exp_neg_le_of_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} {α : ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hV_cd : ContDiff ℝ 2 V) (hα : 0 < α)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, Real.exp (-V x) ≤ C := by
  let p : E → ℝ := fun x ↦ Real.exp (-V x)
  have hp_meas : Measurable p := (Real.continuous_exp.comp hV_cd.continuous.neg).measurable
  have hp_pos : ∀ x, 0 < p x := fun x ↦ Real.exp_pos _
  have hp_lint : ∫⁻ x : E, ENNReal.ofReal (p x) ∂volume = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hp_int : Integrable p volume := by
    refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun x ↦ ‖p x‖ₑ) = fun x ↦ ENNReal.ofReal (p x) := by
      ext x; rw [Real.eNorm_eq_ofReal (hp_pos x).le]
    rw [hEq, hp_lint]
    exact ENNReal.one_lt_top
  have hp_mass : ∫ x : E, p x ∂volume = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun x ↦ (hp_pos x).le)
    rw [hp_lint, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hp_pos x).le) zero_le_one).mp h
  let B : Set E := Metric.ball (0 : E) 1
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨Real.exp (α / 2) / volume.real B, div_pos (Real.exp_pos _) hB_pos, fun x ↦ ?_⟩
  rw [le_div_iff₀ hB_pos]
  have hpt : ∀ h ∈ B,
      Real.exp (-V x - α / 2) ≤ (p (x + h) + p (x - h)) / 2 := by
    intro h hh
    have hh_lt : ‖h‖ < 1 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hh
    have hmid := midpoint_sub_le_of_hessian_le hV_cd hV_hess (x + h) (x - h)
    have hhalf : (2 : ℝ)⁻¹ • ((x + h) + (x - h)) = x := by
      rw [add_add_sub_cancel, ← two_smul ℝ x, smul_smul]; norm_num
    have hdiff : ‖(x + h) - (x - h)‖ ^ 2 = 4 * ‖h‖ ^ 2 := by
      rw [add_sub_sub_cancel, ← two_smul ℝ h, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
      norm_num
    rw [hhalf, hdiff] at hmid
    have hsq_le : ‖h‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg h]
    have hexp_le : Real.exp (-V x - α / 2) ≤ Real.exp (-(V (x + h) + V (x - h)) / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hα])
    have hamgm : Real.exp (-(V (x + h) + V (x - h)) / 2) ≤ (p (x + h) + p (x - h)) / 2 := by
      have hsq : Real.exp (-(V (x + h) + V (x - h)) / 2) =
          Real.sqrt (p (x + h)) * Real.sqrt (p (x - h)) := by
        dsimp only [p]
        rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_half]
        congr 1; ring
      rw [hsq]
      nlinarith [sq_nonneg (Real.sqrt (p (x + h)) - Real.sqrt (p (x - h))),
        Real.sq_sqrt (hp_pos (x + h)).le, Real.sq_sqrt (hp_pos (x - h)).le]
    exact hexp_le.trans hamgm
  have havg_int : Integrable (fun h : E ↦ (p (x + h) + p (x - h)) / 2) volume :=
    ((hp_int.comp_add_left x).add (hp_int.comp_sub_left x)).div_const 2
  have havg_val : ∫ h : E, (p (x + h) + p (x - h)) / 2 ∂volume = 1 := by
    rw [integral_div, integral_add (hp_int.comp_add_left x) (hp_int.comp_sub_left x),
      integral_add_left_eq_self p x, integral_sub_left_eq_self p volume x, hp_mass]
    norm_num
  have hB_le : Real.exp (-V x - α / 2) * volume.real B ≤ 1 := by
    calc Real.exp (-V x - α / 2) * volume.real B
        = ∫ _h in B, Real.exp (-V x - α / 2) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in B, (p (x + h) + p (x - h)) / 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            havg_int.integrableOn Metric.isOpen_ball.measurableSet hpt
      _ ≤ ∫ h : E, (p (x + h) + p (x - h)) / 2 ∂volume :=
          setIntegral_le_integral havg_int
            (ae_of_all _ fun h ↦ div_nonneg (add_nonneg (hp_pos _).le (hp_pos _).le) zero_le_two)
      _ = 1 := havg_val
  have hsplit : Real.exp (-V x - α / 2) = Real.exp (-V x) * (Real.exp (α / 2))⁻¹ := by
    rw [Real.exp_sub, div_eq_mul_inv]
  rw [hsplit] at hB_le
  have hmul := mul_le_mul_of_nonneg_left hB_le (Real.exp_pos (α / 2)).le
  have hsimp : Real.exp (α / 2) * (Real.exp (-V x) * (Real.exp (α / 2))⁻¹ * volume.real B) =
      Real.exp (-V x) * volume.real B := by
    field_simp
  linarith

/-- Polynomial-times-exponential moments against a Gaussian weight are integrable on `E`. -/
theorem integrable_norm_pow_mul_exp_gaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (C * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)) volume := by
  let a : ℝ := δ / 4
  have ha : 0 < a := by positivity
  have hsc : StrongConvexOn Set.univ (2 * a) (fun x : E ↦ a * ‖x‖ ^ 2) := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have hEq : (fun x : E ↦ a * ‖x‖ ^ 2 - (2 * a) / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x; ring
    rw [hEq]
    exact convexOn_const 0 convex_univ
  have hgauss : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume :=
    hsc.integrable_exp_neg (by positivity : 0 < 2 * a)
  let M : ℝ := Real.exp (C ^ 2 / (2 * a)) * (1 + (n.factorial : ℝ) / (a / 2) ^ n)
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ n * Real.exp (C * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)) := by
    fun_prop
  refine (hgauss.const_mul M).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) n) (Real.exp_pos _).le)]
  set u : ℝ := ‖x‖
  have hu : 0 ≤ u := norm_nonneg x
  have hquad : C * u - a * u ^ 2 ≤ C ^ 2 / (2 * a) - (a / 2) * u ^ 2 := by
    have hsq : 0 ≤ (a * u - C) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have hrew : (a * u - C) ^ 2 / (2 * a) = (a / 2) * u ^ 2 - C * u + C ^ 2 / (2 * a) := by
      field_simp; ring
    linarith
  have hpow : u ^ n * Real.exp (-(a / 2) * u ^ 2) ≤ 1 + (n.factorial : ℝ) / (a / 2) ^ n := by
    have hsplit : u ^ n ≤ 1 + u ^ (2 * n) := by
      rcases le_total u 1 with hu1 | hu1
      · linarith [pow_le_one₀ hu hu1 (n := n), pow_nonneg hu (2 * n)]
      · have hle : u ^ n ≤ u ^ (2 * n) := pow_le_pow_right₀ hu1 (by omega)
        linarith
    have hexp_pow : ((a / 2) * u ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp ((a / 2) * u ^ 2) :=
      Real.pow_div_factorial_le_exp ((a / 2) * u ^ 2) (by positivity) n
    have h2n : u ^ (2 * n) * Real.exp (-(a / 2) * u ^ 2) ≤ (n.factorial : ℝ) / (a / 2) ^ n := by
      have ha2 : 0 < (a / 2) ^ n := pow_pos (by positivity) n
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h1 : (a / 2) ^ n * u ^ (2 * n) ≤ (n.factorial : ℝ) * Real.exp ((a / 2) * u ^ 2) := by
        have hrew : ((a / 2) * u ^ 2) ^ n = (a / 2) ^ n * u ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 n]
        rw [hrew, div_le_iff₀ hfac] at hexp_pow
        linarith
      rw [le_div_iff₀ ha2, neg_mul, Real.exp_neg]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos ((a / 2) * u ^ 2)).le)
      have h3 : (n.factorial : ℝ) * Real.exp ((a / 2) * u ^ 2) * (Real.exp ((a / 2) * u ^ 2))⁻¹ =
          (n.factorial : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      rw [h3] at h2
      linarith
    have h1_le : 1 * Real.exp (-(a / 2) * u ^ 2) ≤ 1 := by
      rw [one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc u ^ n * Real.exp (-(a / 2) * u ^ 2)
        ≤ (1 + u ^ (2 * n)) * Real.exp (-(a / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le
      _ = 1 * Real.exp (-(a / 2) * u ^ 2) + u ^ (2 * n) * Real.exp (-(a / 2) * u ^ 2) := by ring
      _ ≤ 1 + (n.factorial : ℝ) / (a / 2) ^ n := add_le_add h1_le h2n
  have hexp_split : Real.exp (C * u - (δ / 2) * u ^ 2) =
      Real.exp (C * u - a * u ^ 2) * Real.exp (-(a * u ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : Real.exp (C * u - a * u ^ 2) ≤
      Real.exp (C ^ 2 / (2 * a)) * Real.exp (-(a / 2) * u ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc u ^ n * Real.exp (C * u - a * u ^ 2)
      ≤ u ^ n * (Real.exp (C ^ 2 / (2 * a)) * Real.exp (-(a / 2) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hu n)
    _ = Real.exp (C ^ 2 / (2 * a)) * (u ^ n * Real.exp (-(a / 2) * u ^ 2)) := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Helper: Cauchy--Schwarz bound for `exp(⟪x, y⟫ / ε - ψ y)`. -/
private lemma exp_inner_div_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (ψ : E → ℝ) (x y : E) :
    Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ≤ Real.exp (‖x‖ / ε * ‖y‖ - ψ y) := by
  refine Real.exp_le_exp.mpr ?_
  have hdiv : ⟪x, y⟫_ℝ / ε ≤ (‖x‖ * ‖y‖) / ε :=
    div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
  linarith [show (‖x‖ * ‖y‖) / ε = ‖x‖ / ε * ‖y‖ by ring]

/-- Helper: `(1 + ‖y‖) ^ m * exp (M * ‖y‖ - ψ y)` is integrable whenever all `‖y‖ ^ n * exp(...)`
moments are integrable. -/
private lemma integrable_one_add_norm_pow_mul_exp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {ψ : E → ℝ} (hψ : Measurable ψ)
    (hMom : ∀ (M : ℝ) (n : ℕ), Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - ψ y)) ρ)
    (M : ℝ) (m : ℕ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ m * Real.exp (M * ‖y‖ - ψ y)) ρ := by
  have hdom : Integrable
      (fun y : E ↦ (2 : ℝ) ^ m * (‖y‖ ^ 0 * Real.exp (M * ‖y‖ - ψ y) +
        ‖y‖ ^ m * Real.exp (M * ‖y‖ - ψ y))) ρ :=
    ((hMom M 0).add (hMom M m)).const_mul ((2 : ℝ) ^ m)
  have hmeas : Measurable (fun y : E ↦ (1 + ‖y‖) ^ m * Real.exp (M * ‖y‖ - ψ y)) := by
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) m) (Real.exp_pos _).le)]
  have hpow : (1 + ‖y‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖y‖ ^ m) := by
    rcases le_total ‖y‖ 1 with hy | hy
    · have h1 : (1 + ‖y‖) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have h2 : (2 : ℝ) ^ m * 1 ≤ (2 : ℝ) ^ m * (1 + ‖y‖ ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg y) m]) (by positivity)
      linarith
    · have h1 : (1 + ‖y‖) ^ m ≤ (2 * ‖y‖) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at h1
      have h2 : (2 : ℝ) ^ m * ‖y‖ ^ m ≤ (2 : ℝ) ^ m * (1 + ‖y‖ ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  have hrew : (2 : ℝ) ^ m * (‖y‖ ^ 0 * Real.exp (M * ‖y‖ - ψ y) +
      ‖y‖ ^ m * Real.exp (M * ‖y‖ - ψ y)) =
      (2 : ℝ) ^ m * (1 + ‖y‖ ^ m) * Real.exp (M * ‖y‖ - ψ y) := by
    simp only [pow_zero, one_mul]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- Measurability of `y ↦ (ε⁻¹ • toDual y).smulRight (a y)` from `AEStronglyMeasurable a ρ`. -/
private lemma aestronglyMeasurable_smulRight_dual {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Measure E} {ε : ℝ}
    {a : E → F} (ha : AEStronglyMeasurable a ρ) :
    AEStronglyMeasurable
      (fun y : E ↦ (ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (a y)) ρ := by
  have h1 : Continuous (fun y : E ↦ ε⁻¹ • InnerProductSpace.toDual ℝ E y) :=
    (continuous_const_smul ε⁻¹).comp (InnerProductSpace.toDual ℝ E).continuous
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous₂.comp_aestronglyMeasurable
    (h1.aestronglyMeasurable.prodMk ha)

/-- Differentiation under the integral sign for exponential-tilt parametric integrals with
polynomial-growth vector weights. -/
private lemma hasFDerivAt_integral_exp_inner_smul {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Measure E} {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ : Measurable ψ)
    (hMom : ∀ (M : ℝ) (n : ℕ), Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - ψ y)) ρ)
    (m : ℕ) (a : E → F) (ha_meas : AEStronglyMeasurable a ρ)
    (ha_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ‖a y‖ ≤ C * (1 + ‖y‖) ^ m) (x₀ : E) :
    HasFDerivAt (fun x : E ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • a y ∂ρ)
      (∫ y : E, Real.exp (⟪x₀, y⟫_ℝ / ε - ψ y) •
        ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (a y)) ∂ρ) x₀ := by
  obtain ⟨C, hC0, hC⟩ := ha_bd
  let G : E → E → F := fun x y ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • a y
  let A : E → (E →L[ℝ] F) := fun y ↦ (ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (a y)
  let G' : E → E → (E →L[ℝ] F) := fun x y ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • A y
  let M₀ : ℝ := (‖x₀‖ + 1) / ε
  let bound : E → ℝ := fun y ↦
    (ε⁻¹ * C) * ((1 + ‖y‖) ^ (m + 1) * Real.exp (M₀ * ‖y‖ - ψ y))
  have hG_meas : ∀ x : E, AEStronglyMeasurable (G x) ρ := fun x ↦
    (Real.measurable_exp.comp (((continuous_const.inner continuous_id).measurable.div_const
      ε).sub hψ)).aestronglyMeasurable.smul ha_meas
  have hG_int : Integrable (G x₀) ρ := by
    refine ((integrable_one_add_norm_pow_mul_exp hψ hMom (‖x₀‖ / ε) m).const_mul C).mono'
      (hG_meas x₀) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (⟪x₀, y⟫_ℝ / ε - ψ y) * ‖a y‖
        ≤ Real.exp (‖x₀‖ / ε * ‖y‖ - ψ y) * (C * (1 + ‖y‖) ^ m) :=
          mul_le_mul (exp_inner_div_sub_le hε ψ x₀ y) (hC y) (norm_nonneg _) (Real.exp_pos _).le
      _ = C * ((1 + ‖y‖) ^ m * Real.exp (‖x₀‖ / ε * ‖y‖ - ψ y)) := by ring
  have hA_meas : AEStronglyMeasurable A ρ := aestronglyMeasurable_smulRight_dual ha_meas
  have hG'_meas : AEStronglyMeasurable (G' x₀) ρ :=
    (Real.measurable_exp.comp (((continuous_const.inner continuous_id).measurable.div_const
      ε).sub hψ)).aestronglyMeasurable.smul hA_meas
  have hbound_int : Integrable bound ρ :=
    (integrable_one_add_norm_pow_mul_exp hψ hMom M₀ (m + 1)).const_mul (ε⁻¹ * C)
  have hbound_le : ∀ᵐ y ∂ρ, ∀ z ∈ Metric.ball x₀ 1, ‖G' z y‖ ≤ bound y := by
    refine ae_of_all _ fun y z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖z - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖x₀‖ + ‖z - x₀‖ := by simpa [add_sub_cancel] using norm_add_le x₀ (z - x₀)
      linarith
    have hexp : Real.exp (⟪z, y⟫_ℝ / ε - ψ y) ≤ Real.exp (M₀ * ‖y‖ - ψ y) :=
      (exp_inner_div_sub_le hε ψ z y).trans (Real.exp_le_exp.mpr <| by
        dsimp only [M₀]; gcongr)
    have hA_norm : ‖A y‖ ≤ (ε⁻¹ * C) * (1 + ‖y‖) ^ (m + 1) := by
      dsimp only [A]
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hε).le, LinearIsometryEquiv.norm_map]
      have hny : ‖y‖ ≤ 1 + ‖y‖ := by linarith
      calc ε⁻¹ * ‖y‖ * ‖a y‖
          ≤ ε⁻¹ * (1 + ‖y‖) * (C * (1 + ‖y‖) ^ m) := by gcongr; exact hC y
        _ = (ε⁻¹ * C) * (1 + ‖y‖) ^ (m + 1) := by rw [pow_succ]; ring
    dsimp only [G', bound]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (⟪z, y⟫_ℝ / ε - ψ y) * ‖A y‖
        ≤ Real.exp (M₀ * ‖y‖ - ψ y) * ((ε⁻¹ * C) * (1 + ‖y‖) ^ (m + 1)) :=
          mul_le_mul hexp hA_norm (norm_nonneg _) (Real.exp_pos _).le
      _ = (ε⁻¹ * C) * ((1 + ‖y‖) ^ (m + 1) * Real.exp (M₀ * ‖y‖ - ψ y)) := by ring
  have hderiv : ∀ᵐ y ∂ρ, ∀ z ∈ Metric.ball x₀ 1, HasFDerivAt (fun w ↦ G w y) (G' z y) z := by
    refine ae_of_all _ fun y z _ ↦ ?_
    let L_y : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E y
    have hinner : HasFDerivAt (fun w : E ↦ ⟪w, y⟫_ℝ) L_y z := by
      have hEq : (fun w : E ↦ ⟪w, y⟫_ℝ) = fun w ↦ L_y w := by
        ext w; simp [L_y, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hEq]; exact L_y.hasFDerivAt
    have hlin : HasFDerivAt (fun w : E ↦ ⟪w, y⟫_ℝ / ε - ψ y) (ε⁻¹ • L_y) z := by
      have hEq : (fun w : E ↦ ⟪w, y⟫_ℝ / ε - ψ y) = fun w ↦ ε⁻¹ * ⟪w, y⟫_ℝ - ψ y := by
        ext w; rw [div_eq_mul_inv, mul_comm]
      rw [hEq]; exact (hinner.const_mul ε⁻¹).sub_const (ψ y)
    convert hlin.exp.smul_const (a y) using 1
    ext v; simp [G', A, L_y, smul_smul, mul_comm, mul_assoc]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall hG_meas) hG_int hG'_meas hbound_le hbound_int hderiv

/-- `C^n` smoothness of exponential-tilt parametric integrals with polynomial-growth weights,
proved by induction on `n : ℕ`. -/
private lemma contDiff_nat_integral_exp_inner_smul {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ : Measurable ψ)
    (hMom : ∀ (M : ℝ) (n : ℕ), Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - ψ y)) ρ)
    (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (m : ℕ) (a : E → F), AEStronglyMeasurable a ρ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ‖a y‖ ≤ C * (1 + ‖y‖) ^ m) →
      ContDiff ℝ n (fun x : E ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • a y ∂ρ) := by
  induction n with
  | zero =>
    intro F _ _ _ m a ha_meas ⟨C, hC0, hC⟩
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x₀
    let M₀ : ℝ := (‖x₀‖ + 1) / ε
    have hmeas : ∀ x : E, AEStronglyMeasurable
        (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • a y) ρ := fun x ↦
      (Real.measurable_exp.comp (((continuous_const.inner continuous_id).measurable.div_const
        ε).sub hψ)).aestronglyMeasurable.smul ha_meas
    refine continuousAt_of_dominated (Eventually.of_forall hmeas)
      (bound := fun y ↦ C * ((1 + ‖y‖) ^ m * Real.exp (M₀ * ‖y‖ - ψ y))) ?_
      ((integrable_one_add_norm_pow_mul_exp hψ hMom M₀ m).const_mul C) ?_
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with z hz
      refine ae_of_all _ fun y ↦ ?_
      have hz_norm : ‖z‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖z - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have htri : ‖z‖ ≤ ‖x₀‖ + ‖z - x₀‖ := by simpa [add_sub_cancel] using norm_add_le x₀ (z - x₀)
        linarith
      have hexp : Real.exp (⟪z, y⟫_ℝ / ε - ψ y) ≤ Real.exp (M₀ * ‖y‖ - ψ y) :=
        (exp_inner_div_sub_le hε ψ z y).trans (Real.exp_le_exp.mpr <| by
          dsimp only [M₀]; gcongr)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (⟪z, y⟫_ℝ / ε - ψ y) * ‖a y‖
          ≤ Real.exp (M₀ * ‖y‖ - ψ y) * (C * (1 + ‖y‖) ^ m) :=
            mul_le_mul hexp (hC y) (norm_nonneg _) (Real.exp_pos _).le
        _ = C * ((1 + ‖y‖) ^ m * Real.exp (M₀ * ‖y‖ - ψ y)) := by ring
    · refine ae_of_all _ fun y ↦ ?_
      exact ((Real.continuous_exp.comp (((continuous_id.inner continuous_const).div_const
        ε).sub continuous_const)).smul continuous_const).continuousAt
  | succ n ih =>
    intro F _ _ _ m a ha_meas ⟨C, hC0, hC⟩
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    let A : E → (E →L[ℝ] F) := fun y ↦ (ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (a y)
    have hfd : ∀ x : E, HasFDerivAt
        (fun z : E ↦ ∫ y : E, Real.exp (⟪z, y⟫_ℝ / ε - ψ y) • a y ∂ρ)
        (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • A y ∂ρ) x := fun x ↦
      hasFDerivAt_integral_exp_inner_smul hε hψ hMom m a ha_meas ⟨C, hC0, hC⟩ x
    refine ⟨fun x ↦ (hfd x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (fun z : E ↦ ∫ y : E, Real.exp (⟪z, y⟫_ℝ / ε - ψ y) • a y ∂ρ) =
        fun x ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • A y ∂ρ from
      funext fun x ↦ (hfd x).fderiv]
    have hA_meas : AEStronglyMeasurable A ρ := aestronglyMeasurable_smulRight_dual ha_meas
    refine ih (m + 1) A hA_meas ⟨ε⁻¹ * C, by positivity, fun y ↦ ?_⟩
    dsimp only [A]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le, LinearIsometryEquiv.norm_map]
    have hny : ‖y‖ ≤ 1 + ‖y‖ := by linarith
    calc ε⁻¹ * ‖y‖ * ‖a y‖
        ≤ ε⁻¹ * (1 + ‖y‖) * (C * (1 + ‖y‖) ^ m) := by gcongr; exact hC y
      _ = (ε⁻¹ * C) * (1 + ‖y‖) ^ (m + 1) := by rw [pow_succ]; ring

/-- Full smoothness, gradient, Hessian, and conditional-variance identities for a log-Laplace
potential `u(x) = log ∫ exp(⟪x, y⟫ / ε - ψ(y)) dρ(y)`. -/
theorem logIntegral_exp_properties {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ : Measurable ψ)
    (hMom : ∀ (M : ℝ) (n : ℕ), Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - ψ y)) ρ) :
    let Z : E → ℝ := fun x ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ρ
    let u : E → ℝ := fun x ↦ Real.log (Z x)
    (∀ x : E, 0 < Z x) ∧
    (∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) ∂ρ = 1) ∧
    ContDiff ℝ ∞ u ∧
    (∀ x : E, ∇ u x = ε⁻¹ • ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) • y ∂ρ) ∧
    (∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) *
          ⟪y - ε • ∇ u x, v⟫_ℝ ^ 2 ∂ρ) ∧
    (∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun y : E ↦ ⟪y, v⟫_ℝ)
          (ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y)))) := by
  intro Z u
  have hexp_meas : ∀ x : E, Measurable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y)) := fun x ↦
    Real.measurable_exp.comp
      (((continuous_const.inner continuous_id).measurable.div_const ε).sub hψ)
  have hZ_int : ∀ x : E, Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y)) ρ := fun x ↦ by
    refine (hMom (‖x‖ / ε) 0).mono' (hexp_meas x).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
    exact exp_inner_div_sub_le hε ψ x y
  have hZ_pos : ∀ x : E, 0 < Z x := fun x ↦ by
    have hsupp : Function.support (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y)) = Set.univ := by
      ext y; simp [(Real.exp_pos _).ne']
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (hZ_int x)).mpr
      (by rw [hsupp, measure_univ]; exact zero_lt_one)
  have hpx_factor : ∀ x y : E,
      Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) = (Z x)⁻¹ * Real.exp (⟪x, y⟫_ℝ / ε - ψ y) :=
    fun x y ↦ by
      rw [show ⟪x, y⟫_ℝ / ε - u x - ψ y = -u x + (⟪x, y⟫_ℝ / ε - ψ y) by ring, Real.exp_add,
        Real.exp_neg, Real.exp_log (hZ_pos x)]
  have hnorm_one : ∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) ∂ρ = 1 := fun x ↦ by
    simp_rw [hpx_factor x]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (hZ_pos x).ne'
  have hZ_fd_int : ∀ x : E, HasFDerivAt Z
      (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
        ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (1 : ℝ)) ∂ρ) x := fun x ↦ by
    have h := hasFDerivAt_integral_exp_inner_smul hε hψ hMom 0 (F := ℝ)
      (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const ⟨1, zero_le_one, fun _ ↦ by simp⟩ x
    rw [show (fun z : E ↦ ∫ y : E, Real.exp (⟪z, y⟫_ℝ / ε - ψ y) • (1 : ℝ) ∂ρ) = Z from by
      ext z; simp [Z]] at h
    exact h
  have hZ_cd : ContDiff ℝ ∞ Z := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact Differentiable.continuous fun x ↦ (hZ_fd_int x).differentiableAt
    | succ n =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hZ_fd_int x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rw [show fderiv ℝ Z = fun x ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
          ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight (1 : ℝ)) ∂ρ from
        funext fun x ↦ (hZ_fd_int x).fderiv]
      refine contDiff_nat_integral_exp_inner_smul hε hψ hMom n 1 _
        (aestronglyMeasurable_smulRight_dual aestronglyMeasurable_const)
        ⟨ε⁻¹, by positivity, fun y ↦ ?_⟩
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hε).le, LinearIsometryEquiv.norm_map, norm_one,
        mul_one, pow_one]
      have hny : ‖y‖ ≤ 1 + ‖y‖ := by linarith
      exact mul_le_mul_of_nonneg_left hny (inv_pos.mpr hε).le
  have hu_cd : ContDiff ℝ ∞ u := hZ_cd.log fun x ↦ (hZ_pos x).ne'
  let M : E → E := fun x ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • y ∂ρ
  have hint_y : ∀ x : E, Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) • y) ρ := fun x ↦ by
    refine (hMom (‖x‖ / ε) 1).mono' ((hexp_meas x).smul measurable_id).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_inner_div_sub_le hε ψ x y) (norm_nonneg y)
  have hZ_fd : ∀ x : E, HasFDerivAt Z (ε⁻¹ • InnerProductSpace.toDual ℝ E (M x)) x := fun x ↦ by
    convert hZ_fd_int x using 1
    let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
      ε⁻¹ • (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    rw [show ε⁻¹ • InnerProductSpace.toDual ℝ E (M x) = L (M x) from rfl,
      ← L.integral_comp_comm (hint_y x)]
    congr 1; funext y; ext v; simp [L, smul_smul, mul_comm, mul_assoc]
  have hgrad_u : ∀ x : E, ∇ u x = ε⁻¹ • ((Z x)⁻¹ • M x) := fun x ↦ by
    have hlog : HasFDerivAt u ((Z x)⁻¹ • (ε⁻¹ • InnerProductSpace.toDual ℝ E (M x))) x := by
      simpa [u, smul_smul] using (hZ_fd x).log (hZ_pos x).ne'
    have hgrad : HasGradientAt u (ε⁻¹ • ((Z x)⁻¹ • M x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hlog using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    exact hgrad.gradient
  have hgrad_u_eq : ∀ x : E, ∇ u x =
      ε⁻¹ • ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) • y ∂ρ := fun x ↦ by
    rw [hgrad_u x]
    congr 1
    dsimp only [M]
    rw [← integral_smul]
    congr 1 with y
    rw [smul_smul, ← hpx_factor x y]
  have hM_fd : ∀ x : E, HasFDerivAt M
      (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
        ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y) ∂ρ) x := fun x ↦
    hasFDerivAt_integral_exp_inner_smul hε hψ hMom 1 (fun y : E ↦ y)
      aestronglyMeasurable_id ⟨1, zero_le_one, fun y ↦ by simp⟩ x
  have hmean_v : ∀ x v : E,
      ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) * ⟪y, v⟫_ℝ ∂ρ = ⟪ε • ∇ u x, v⟫_ℝ := by
    intro x v
    have hint_py : Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) • y) ρ := by
      simp_rw [hpx_factor x, mul_smul]; exact (hint_y x).smul (Z x)⁻¹
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_py
    rw [show ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) • y ∂ρ = ε • ∇ u x from by
      rw [hgrad_u_eq x, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]] at hcomm
    simpa only [innerSL_apply_apply, real_inner_comm v, inner_smul_right] using hcomm
  have hhess : ∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y) *
          ⟪y - ε • ∇ u x, v⟫_ℝ ^ 2 ∂ρ := fun x v ↦ by
    have hinvZ : HasFDerivAt (fun z ↦ (Z z)⁻¹)
        (-((Z x) ^ 2)⁻¹ • (ε⁻¹ • InnerProductSpace.toDual ℝ E (M x))) x := by
      have hEq : (fun z : E ↦ (Z z)⁻¹) = fun z ↦ Real.exp (-u z) :=
        funext fun z ↦ by rw [Real.exp_neg, Real.exp_log (hZ_pos z)]
      rw [hEq]
      have hlog : HasFDerivAt u ((Z x)⁻¹ • (ε⁻¹ • InnerProductSpace.toDual ℝ E (M x))) x :=
        (hZ_fd x).log (hZ_pos x).ne'
      convert hlog.neg.exp using 1
      rw [Pi.neg_apply, Real.exp_neg, Real.exp_log (hZ_pos x)]
      ext w
      simp only [smul_apply, _root_.neg_apply, smul_eq_mul]
      rw [← inv_pow]
      ring
    have hfd_grad : fderiv ℝ (∇ u) x =
        ε⁻¹ • ((Z x)⁻¹ • (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
          ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y) ∂ρ) +
          (-((Z x) ^ 2)⁻¹ • (ε⁻¹ • InnerProductSpace.toDual ℝ E (M x))).smulRight (M x)) := by
      rw [show ∇ u = fun z ↦ ε⁻¹ • ((Z z)⁻¹ • M z) from funext hgrad_u]
      exact ((hinvZ.smul (hM_fd x)).const_smul ε⁻¹).fderiv
    let evalV : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
    have hint_A : Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
        ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y)) ρ := by
      have hA_meas : AEStronglyMeasurable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
          ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y)) ρ :=
        (hexp_meas x).aestronglyMeasurable.smul
          (aestronglyMeasurable_smulRight_dual aestronglyMeasurable_id)
      refine ((hMom (‖x‖ / ε) 2).const_mul ε⁻¹).mono' hA_meas (ae_of_all _ fun y ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hε).le, LinearIsometryEquiv.norm_map,
        show ε⁻¹ * ‖y‖ * ‖y‖ = ε⁻¹ * ‖y‖ ^ 2 by ring]
      calc Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * (ε⁻¹ * ‖y‖ ^ 2)
          ≤ Real.exp (‖x‖ / ε * ‖y‖ - ψ y) * (ε⁻¹ * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (exp_inner_div_sub_le hε ψ x y) (by positivity)
        _ = ε⁻¹ * (‖y‖ ^ 2 * Real.exp (‖x‖ / ε * ‖y‖ - ψ y)) := by ring
    have heval_lhs : ⟪(∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
        ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y) ∂ρ) v, v⟫_ℝ =
        ε⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * ⟪y, v⟫_ℝ ^ 2 ∂ρ := by
      have h1 : evalV (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
          ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y) ∂ρ) =
          ⟪(∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) •
            ((ε⁻¹ • InnerProductSpace.toDual ℝ E y).smulRight y) ∂ρ) v, v⟫_ℝ := by
        simp [evalV, innerSL_apply_apply, real_inner_comm]
      rw [← h1, ← evalV.integral_comp_comm hint_A, ← integral_const_mul]
      congr 1 with y
      simp only [evalV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_comm v y]
      ring
    let m_x : E := ε • ∇ u x
    have hmx_eq : m_x = (Z x)⁻¹ • M x := by
      dsimp only [m_x]; rw [hgrad_u x, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    have hterm1 : ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ((Z x)⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * ⟪y, v⟫_ℝ ^ 2 ∂ρ -
          ⟪m_x, v⟫_ℝ ^ 2) := by
      rw [hfd_grad]
      simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_add_left, RCLike.conj_to_real]
      rw [heval_lhs]
      have hmx_in : ⟪M x, v⟫_ℝ = Z x * ⟪m_x, v⟫_ℝ := by
        rw [hmx_eq, inner_smul_left, RCLike.conj_to_real]
        field_simp [(hZ_pos x).ne']
      rw [hmx_in]
      have hZ2 : (Z x ^ 2)⁻¹ * (Z x * Z x) = 1 := by
        rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 (hZ_pos x).ne')]
      linear_combination -ε⁻¹ ^ 2 * ⟪m_x, v⟫_ℝ ^ 2 * hZ2
    rw [hterm1]
    congr 1
    let p_x : E → ℝ := fun y ↦ Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y)
    have hpx_int : Integrable p_x ρ := by
      simp_rw [p_x, hpx_factor x]; exact (hZ_int x).const_mul (Z x)⁻¹
    have hpx1_int : Integrable (fun y : E ↦ p_x y * ⟪y, v⟫_ℝ) ρ := by
      have hm : Measurable (fun y : E ↦ p_x y * ⟪y, v⟫_ℝ) := by
        dsimp only [p_x]; fun_prop
      refine ((hMom (‖x‖ / ε) 1).const_mul ((Z x)⁻¹ * ‖v‖)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, hpx_factor x,
        pow_one]
      have hZ0 : 0 ≤ (Z x)⁻¹ := inv_nonneg.mpr (hZ_pos x).le
      calc (Z x)⁻¹ * Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * |⟪y, v⟫_ℝ|
          ≤ (Z x)⁻¹ * Real.exp (‖x‖ / ε * ‖y‖ - ψ y) * (‖y‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (exp_inner_div_sub_le hε ψ x y) hZ0)
              (abs_real_inner_le_norm y v) (abs_nonneg _) (mul_nonneg hZ0 (Real.exp_pos _).le)
        _ = (Z x)⁻¹ * ‖v‖ * (‖y‖ * Real.exp (‖x‖ / ε * ‖y‖ - ψ y)) := by ring
    have hpx2_int : Integrable (fun y : E ↦ p_x y * ⟪y, v⟫_ℝ ^ 2) ρ := by
      have hm : Measurable (fun y : E ↦ p_x y * ⟪y, v⟫_ℝ ^ 2) := by
        dsimp only [p_x]; fun_prop
      refine ((hMom (‖x‖ / ε) 2).const_mul ((Z x)⁻¹ * ‖v‖ ^ 2)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _),
        hpx_factor x]
      have hsq_cs : ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
        have habs : |⟪y, v⟫_ℝ| ≤ |‖y‖ * ‖v‖| := by
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg v))]
          exact abs_real_inner_le_norm y v
        linarith [sq_le_sq.mpr habs, show (‖y‖ * ‖v‖) ^ 2 = ‖y‖ ^ 2 * ‖v‖ ^ 2 by ring]
      have hZ0 : 0 ≤ (Z x)⁻¹ := inv_nonneg.mpr (hZ_pos x).le
      calc (Z x)⁻¹ * Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * ⟪y, v⟫_ℝ ^ 2
          ≤ (Z x)⁻¹ * Real.exp (‖x‖ / ε * ‖y‖ - ψ y) * (‖y‖ ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (exp_inner_div_sub_le hε ψ x y) hZ0)
              hsq_cs (sq_nonneg _) (mul_nonneg hZ0 (Real.exp_pos _).le)
        _ = (Z x)⁻¹ * ‖v‖ ^ 2 * (‖y‖ ^ 2 * Real.exp (‖x‖ / ε * ‖y‖ - ψ y)) := by ring
    have hexpand : (fun y : E ↦ p_x y * ⟪y - m_x, v⟫_ℝ ^ 2) =
        fun y ↦ (p_x y * ⟪y, v⟫_ℝ ^ 2 - (2 * ⟪m_x, v⟫_ℝ) * (p_x y * ⟪y, v⟫_ℝ)) +
          ⟪m_x, v⟫_ℝ ^ 2 * p_x y := by
      ext y; rw [inner_sub_left]; ring
    have hsub_int : Integrable
        (fun y : E ↦ p_x y * ⟪y, v⟫_ℝ ^ 2 - (2 * ⟪m_x, v⟫_ℝ) * (p_x y * ⟪y, v⟫_ℝ)) ρ :=
      hpx2_int.sub (hpx1_int.const_mul _)
    have hrhs_eq : ∫ y : E, p_x y * ⟪y - m_x, v⟫_ℝ ^ 2 ∂ρ =
        (Z x)⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * ⟪y, v⟫_ℝ ^ 2 ∂ρ - ⟪m_x, v⟫_ℝ ^ 2 := by
      rw [hexpand, integral_add hsub_int (hpx_int.const_mul _),
        integral_sub hpx2_int (hpx1_int.const_mul _), integral_const_mul, integral_const_mul,
        hmean_v x v, hnorm_one x, mul_one]
      have hZ_pull : ∫ y : E, p_x y * ⟪y, v⟫_ℝ ^ 2 ∂ρ =
          (Z x)⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * ⟪y, v⟫_ℝ ^ 2 ∂ρ := by
        rw [← integral_const_mul]
        congr 1 with y; dsimp only [p_x]; rw [hpx_factor x]; ring
      rw [hZ_pull]; ring
    exact hrhs_eq.symm
  have hvar : ∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun y : E ↦ ⟪y, v⟫_ℝ)
          (ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y))) := by
    intro x v
    rw [hhess x v]
    congr 1
    let p_x : E → ℝ := fun y ↦ Real.exp (⟪x, y⟫_ℝ / ε - u x - ψ y)
    have hpx_meas : Measurable p_x := by
      simpa [p_x, hpx_factor x] using (hexp_meas x).const_mul (Z x)⁻¹
    have hmeas_v : Measurable (fun y : E ↦ ⟪y, v⟫_ℝ) :=
      (continuous_id'.inner continuous_const).measurable
    have hρx_int : ∀ f : E → ℝ,
        ∫ y : E, f y ∂(ρ.withDensity fun y ↦ ENNReal.ofReal (p_x y)) = ∫ y : E, p_x y * f y ∂ρ :=
      fun f ↦ by
        rw [integral_withDensity_eq_integral_toReal_smul hpx_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        congr 1 with y
        dsimp only [p_x]
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [ProbabilityTheory.variance_eq_integral hmeas_v.aemeasurable, hρx_int, hρx_int, hmean_v x v]
    congr 1 with y
    rw [inner_sub_left]
  exact ⟨hZ_pos, hnorm_one, hu_cd, hgrad_u_eq, hhess, hvar⟩

end SmoothnessAndMoments

end PaperLib.MeasureTheory
