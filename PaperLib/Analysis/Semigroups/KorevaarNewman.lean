module

public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries

/-!
# Korevaar–Newman / Batty–Duyckaerts Rectangle Contour Estimate

This module establishes the quantitative Korevaar–Newman / Batty–Duyckaerts rectangle contour
estimate for uniformly bounded complex-linear `C₀`-semigroups on complex Banach spaces whose
generator resolvent set contains the imaginary axis `iℝ`.

## Main declarations

* `StronglyContinuousSemigroup.realOperator_resolvent_comm` — commutativity of `S(t)` and
  `R(z, A)` for every `z ∈ ρ(A)`.
* `StronglyContinuousSemigroup.exp_neg_smul_realOperator_sub_eq_integral` — fundamental theorem of
  calculus for `t ↦ e^{-z t} S(t) x` on `D(A)`.
* `StronglyContinuousSemigroup.norm_realOperator_resolvent_zero_le_contour` — quantitative
  Korevaar–Newman / Batty–Duyckaerts contour bound on `‖S(T) R(0, A) x‖` via a rectangle
  `[-δ, R] × [-R, R]` and Newman's kernel `(1 + z^2 / R^2) / z`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

section CommutativityAndFTC

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `S(t)` commutes with `R(z, A)` for every `t : ℝ` and `z ∈ ρ(A)`. -/
theorem realOperator_resolvent_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) (t : ℝ) (x : X) :
    S.realOperator t (LinearPMap.resolvent (S.complexGenerator hS) z x) =
      LinearPMap.resolvent (S.complexGenerator hS) z (S.realOperator t x) := by
  let A := S.complexGenerator hS
  let u : A.domain := ⟨LinearPMap.resolvent A z x, LinearPMap.resolvent_mem_domain hz x⟩
  obtain ⟨hmem, hgen⟩ := S.complexGenerator_commute hS (S.complexLinearOperator hS t.toNNReal)
    (fun s y ↦ by simp only [S.complexLinearOperator_apply hS, ← S.map_add_apply, add_comm]) u
  have heq : S.realOperator t (u : X) = S.complexLinearOperator hS t.toNNReal (u : X) := by
    simp [S.realOperator_def]
  have hmem' : S.realOperator t (u : X) ∈ A.domain := by
    rw [heq]; exact hmem
  have hsub_eq : (⟨S.realOperator t (u : X), hmem'⟩ : A.domain) =
      ⟨S.complexLinearOperator hS t.toNNReal (u : X), hmem⟩ :=
    Subtype.ext heq
  have h1 : z • S.realOperator t (u : X) - A ⟨S.realOperator t (u : X), hmem'⟩ =
      S.realOperator t x := by
    calc z • S.realOperator t (u : X) - A ⟨S.realOperator t (u : X), hmem'⟩
        = S.complexLinearOperator hS t.toNNReal (z • (u : X) - A u) := by
          rw [map_sub, map_smul, ← heq, hsub_eq, hgen]
      _ = S.realOperator t x := by
          rw [LinearPMap.smul_sub_apply_resolvent hz x]
          simp [S.realOperator_def]
  have h2 := LinearPMap.resolvent_smul_sub_apply hz ⟨S.realOperator t (u : X), hmem'⟩
  rw [h1] at h2
  exact h2.symm

/-- Fundamental theorem of calculus for the exponentially weighted complex orbit:
`e^{-z T} S(T) x - x = ∫₀ᵀ e^{-z t} S(t) (A x - z x) dt` for `z : ℂ`, `T ≥ 0`, `x ∈ D(A)`. -/
theorem exp_neg_smul_realOperator_sub_eq_integral [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (z : ℂ) {T : ℝ} (hT : 0 ≤ T)
    (x : (S.complexGenerator hS).domain) :
    Complex.exp (-(z * T)) • S.realOperator T (x : X) - (x : X) =
      ∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * t)) • S.realOperator t (S.complexGenerator hS x - z • (x : X)) := by
  let Ax : X := S.complexGenerator hS x
  let f : ℝ → X := fun t ↦ Complex.exp (-(z * t)) • S.realOperator t (x : X)
  let f' : ℝ → X := fun t ↦ Complex.exp (-(z * t)) • S.realOperator t (Ax - z • (x : X))
  have hx_dom : (x : X) ∈ S.domain := by
    have hx' : (x : X) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact x.property
    exact (S.mem_complexDomain_iff hS _).mp hx'
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (show Continuous (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) by fun_prop).continuousOn.smul
      ((S.realOperator_continuousOn_Ici (x : X)).mono fun t ht ↦ ht.1)
  have hf'_int : IntervalIntegrable f' volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact (show Continuous (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) by fun_prop).continuousOn.smul
      ((S.realOperator_continuousOn_Ici _).mono fun t ht ↦ ht.1)
  have hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ -(z * (u : ℂ))) (-z) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
      simpa using h1.fun_neg
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
        (-z * Complex.exp (-(z * (t : ℂ)))) t := by
      have h1 := (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t hlin
      simpa [Function.comp_def, mul_comm] using h1
    have horbit : HasDerivAt (fun u : ℝ ↦ S.realOperator u (x : X)) (S.realOperator t Ax) t := by
      have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨(x : X), hx_dom⟩ ht.1.le).hasDerivAt
        (Ici_mem_nhds ht.1)
      have hgen : S.generator ⟨S.realOperator t (x : X), by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx_dom⟩ =
          S.realOperator t Ax := by
        rw [S.realOperator_generator_map ⟨(x : X), hx_dom⟩]
        exact congrArg (S.realOperator t) (S.complexGenerator_apply hS x).symm
      rwa [hgen] at h1
    refine (hexp.smul horbit).congr_deriv ?_
    simp only [f', map_sub, hS.realOperator_map_smul, smul_sub, smul_smul]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hf_cont hf_deriv hf'_int
  simpa only [f, f', Ax, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul,
    S.realOperator_zero_apply] using hftc.symm

end CommutativityAndFTC

section ContourHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma integral_div_sq_add_sq {a b R : ℝ} (hR : 0 < R) :
    ∫ x in a..b, R / (x ^ 2 + R ^ 2) = Real.arctan (b / R) - Real.arctan (a / R) := by
  have hcont : Continuous (fun x : ℝ ↦ R / (x ^ 2 + R ^ 2)) :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.arctan (t / R))
    (fun x _ ↦ ?_) (hcont.intervalIntegrable a b)
  refine ((Real.hasDerivAt_arctan (x / R)).comp x ((hasDerivAt_id x).div_const R)).congr_deriv ?_
  have hpos : x ^ 2 + R ^ 2 ≠ 0 := by positivity
  field_simp [hR.ne', hpos]
  ring

/-- Boundary integral of `1 / z` around `[a, b] × [-R, R]` enclosing `0` equals `2 π i`. -/
private lemma integral_boundary_rect_inv_eq_two_pi_I {a b R : ℝ} (ha : a < 0) (hb : 0 < b)
    (hR : 0 < R) :
    (∫ x in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) - (∫ x in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) +
      I * (∫ y in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  have hhoriz : (∫ x in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) =
      (2 * (Real.arctan (b / R) - Real.arctan (a / R)) : ℝ) * I := by
    have hcont : ∀ c : ℝ, c ≠ 0 → IntervalIntegrable
        (fun x : ℝ ↦ ((x : ℂ) + (c : ℂ) * I)⁻¹) volume a b := fun c hc ↦
      (Continuous.inv₀ (by fun_prop) fun x h0 ↦
        hc (by simpa using congrArg Complex.im h0)).intervalIntegrable a b
    rw [← intervalIntegral.integral_sub (hcont (-R) (neg_ne_zero.mpr hR.ne')) (hcont R hR.ne')]
    have hpt : ∀ x : ℝ, ((x : ℂ) + (-R : ℝ) * I)⁻¹ - ((x : ℂ) + (R : ℝ) * I)⁻¹ =
        (2 * I) * ((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ) := fun x ↦ by
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := fun h0 ↦
        hR.ne' (by simpa using congrArg Complex.im h0)
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := fun h0 ↦
        hR.ne' (by simpa using congrArg Complex.im h0)
      have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show x ^ 2 + R ^ 2 ≠ 0 by positivity)
      have hprod : ((x : ℂ) - (R : ℂ) * I) * ((x : ℂ) + (R : ℂ) * I) =
          (x : ℂ) ^ 2 + (R : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, inv_sub_inv h1 h2, hprod]
      push_cast; field_simp [h3]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hR]
    push_cast; ring
  have hvert : ∀ c : ℝ, c ≠ 0 →
      ∫ y in (-R)..R, ((c : ℂ) + (y : ℂ) * I)⁻¹ = (2 * Real.arctan (R / c) : ℝ) := by
    intro c hc
    have hpt : ∀ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ =
        ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) := fun y ↦ by
      have h2 : (c : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show c ^ 2 + y ^ 2 ≠ 0 by positivity)
      symm
      refine eq_inv_of_mul_eq_one_left ?_
      push_cast; field_simp [h2]; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun y ↦ by positivity)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ I * ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun y ↦ by positivity))).intervalIntegrable _ _
    have hodd : ∫ y in (-R)..R, y / (c ^ 2 + y ^ 2) = 0 := by
      have h1 := intervalIntegral.integral_comp_neg (a := -R) (b := R)
        (f := fun y : ℝ ↦ y / (c ^ 2 + y ^ 2))
      simp only [neg_neg, neg_sq, neg_div] at h1
      rw [intervalIntegral.integral_neg] at h1
      linarith
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hodd,
      Complex.ofReal_zero, mul_zero, sub_zero]
    congr 1
    have hderiv : ∀ y ∈ uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ Real.arctan (t / c)) (c / (c ^ 2 + y ^ 2)) y := fun y _ ↦ by
      refine ((Real.hasDerivAt_arctan (y / c)).comp y
        ((hasDerivAt_id y).div_const c)).congr_deriv ?_
      have hpos : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hc, hpos]
    have hint : IntervalIntegrable (fun y : ℝ ↦ c / (c ^ 2 + y ^ 2)) volume (-R) R :=
      (continuous_const.div (by fun_prop) fun y ↦ by positivity).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.arctan (t / c))
      hderiv hint, neg_div, Real.arctan_neg]
    ring
  rw [hhoriz, hvert b hb.ne', hvert a ha.ne]
  have h1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hb hR); rw [inv_div] at this; linarith
  have h2 : -Real.arctan (a / R) - Real.arctan (R / a) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
    rw [inv_div, div_neg, neg_div, Real.arctan_neg, Real.arctan_neg] at this; linarith
  have hsum : ((2 * (Real.arctan (b / R) - Real.arctan (a / R)) + 2 * Real.arctan (R / b) -
      2 * Real.arctan (R / a) : ℝ) : ℂ) * I = 2 * (Real.pi : ℂ) * I := by
    rw [show 2 * (Real.arctan (b / R) - Real.arctan (a / R)) + 2 * Real.arctan (R / b) -
      2 * Real.arctan (R / a) = 2 * Real.pi by linarith]; push_cast; ring
  rw [← hsum]; push_cast; ring

/-- The finite Laplace transform `z ↦ ∫₀ᵀ e^{-z t} S(t) x dt` is entire on `ℂ`. -/
private lemma differentiable_finiteLaplace (S : StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (x : X) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x) := by
  intro z₀
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set K : ℝ := M * Real.exp (max ω 0 * T) * ‖x‖
  let F : ℂ → ℝ → X := fun z t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t x
  let F' : ℂ → ℝ → X := fun z t ↦
    (-(t : ℂ) * Complex.exp (-(z * (t : ℂ)))) • S.realOperator t x
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 T)) :=
    Eventually.of_forall fun z ↦ ContinuousOn.aestronglyMeasurable (by
      rw [uIoc_of_le hT]
      exact (show Continuous (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) by
        fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici x).mono fun t ht ↦ ht.1.le))
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
    exact (show Continuous (fun t : ℝ ↦ Complex.exp (-(z₀ * (t : ℂ)))) by
      fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici x).mono fun t ht ↦ ht.1)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 T)) :=
    ContinuousOn.aestronglyMeasurable (by
      rw [uIoc_of_le hT]
      exact (show Continuous (fun t : ℝ ↦ -(t : ℂ) * Complex.exp (-(z₀ * (t : ℂ)))) by
        fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici x).mono fun t ht ↦ ht.1.le))
      measurableSet_uIoc
  let bound : ℝ → ℝ := fun _ ↦ T * Real.exp ((‖z₀‖ + 1) * T) * K
  have hdom : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz; rw [dist_eq_norm] at this
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hexp_le : ‖Complex.exp (-(z * (t : ℂ)))‖ ≤ Real.exp ((‖z₀‖ + 1) * T) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (-(z * (t : ℂ))).re = -z.re * t := by simp
      rw [hre]
      have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      exact (mul_le_mul_of_nonneg_right h1 ht.1.le).trans
        (mul_le_mul hz_norm ht.2 ht.1.le (by positivity))
    have hS_le : ‖S.realOperator t x‖ ≤ K := by
      have hM : 0 ≤ M := le_trans zero_le_one hb.one_le
      have hω : ω * t ≤ max ω 0 * T :=
        (mul_le_mul_of_nonneg_right (le_max_left ω 0) ht.1.le).trans
          (mul_le_mul_of_nonneg_left ht.2 (le_max_right ω 0))
      have h1 : M * Real.exp (ω * t) * ‖x‖ ≤ M * Real.exp (max ω 0 * T) * ‖x‖ := by
        gcongr
      exact ((S.realOperator t).le_opNorm x).trans <|
        (mul_le_mul_of_nonneg_right (hb.bound t ht.1.le) (norm_nonneg _)).trans h1
    dsimp only [F', bound]
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul (mul_le_mul ht.2 hexp_le (norm_nonneg _) hT) hS_le (norm_nonneg _)
      (by positivity)
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine Eventually.of_forall fun t _ z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (t : ℂ))) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).fun_neg
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w * (t : ℂ))))
        (-(t : ℂ) * Complex.exp (-(z * (t : ℂ)))) z := by
      have hcomp := (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp z h1
      simpa [Function.comp_def, mul_comm] using hcomp
    exact h2.smul_const (S.realOperator t x)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas hdom intervalIntegrable_const
    hdiff).2.differentiableAt

/-- For every `z ∈ ρ(A)` and `T ≥ 0`,
`e^{z T} (R(z, A) x - ∫₀ᵀ e^{-z t} S(t) x dt) = R(z, A) (S(T) x)`. -/
private lemma exp_smul_resolvent_sub_finiteLaplace_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet)
    {T : ℝ} (hT : 0 ≤ T) (x : X) :
    Complex.exp (z * T) • (LinearPMap.resolvent (S.complexGenerator hS) z x -
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x) =
      LinearPMap.resolvent (S.complexGenerator hS) z (S.realOperator T x) := by
  let A := S.complexGenerator hS
  let u : A.domain := ⟨LinearPMap.resolvent A z x, LinearPMap.resolvent_mem_domain hz x⟩
  have hu_eq : A u - z • (u : X) = -x := by
    have h1 := LinearPMap.smul_sub_apply_resolvent hz x
    calc A u - z • (u : X) = -(z • (u : X) - A u) := by abel
      _ = -x := by rw [h1]
  have hftc := exp_neg_smul_realOperator_sub_eq_integral S hS z hT u
  rw [hu_eq] at hftc
  simp_rw [map_neg, smul_neg, intervalIntegral.integral_neg] at hftc
  have hsub : (u : X) - ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x =
      Complex.exp (-(z * T)) • S.realOperator T (u : X) := by
    apply eq_of_sub_eq_zero
    calc (u : X) - (∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x) -
            Complex.exp (-(z * T)) • S.realOperator T (u : X)
        = -(Complex.exp (-(z * T)) • S.realOperator T (u : X) - (u : X)) -
            ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x := by abel
      _ = 0 := by rw [hftc]; abel
  calc Complex.exp (z * T) • (LinearPMap.resolvent A z x -
          ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x)
      = Complex.exp (z * T) • (Complex.exp (-(z * T)) • S.realOperator T (u : X)) := by rw [hsub]
    _ = S.realOperator T (u : X) := by
        rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    _ = LinearPMap.resolvent A z (S.realOperator T x) :=
        S.realOperator_resolvent_comm hS hz T x

private lemma norm_one_add_sq_div_le_horiz {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ)
    (hs : s = R ∨ s = -R) :
    ‖(1 : ℂ) + ((x : ℂ) + (s : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
  have hs2 : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by rcases hs with rfl | rfl <;> simp
  have hnum : (1 : ℂ) + ((x : ℂ) + (s : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 =
      ((x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * I)) / (R : ℂ) ^ 2 := by
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp [hRne]; ring_nf; rw [Complex.I_sq, hs2]; ring
  rw [hnum, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hR.le]
  have hs_abs : |s| = R := by
    rcases hs with rfl | rfl
    · exact abs_of_pos hR
    · rw [abs_neg]; exact abs_of_pos hR
  have h2 : ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (s : ℂ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * (s : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |s| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 * R := by linarith
  calc |x| * ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / R ^ 2 ≤ |x| * (3 * R) / R ^ 2 := by gcongr
    _ = 3 * |x| / R := by field_simp [hR.ne']

private lemma norm_one_add_sq_div_le_vert {c y R : ℝ} (hR : 0 < R) (hc : |c| ≤ R)
    (hy : |y| ≤ R) :
    ‖(1 : ℂ) + ((c : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
  have hz_le : ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hc2 : c * c ≤ R * R := by nlinarith [abs_le.mp hc]
    have hy2 : y * y ≤ R * R := by nlinarith [abs_le.mp hy]
    nlinarith
  calc ‖(1 : ℂ) + ((c : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖
      ≤ 1 + ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 / R ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hR.le]
    _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
    _ = 3 := by field_simp [hR.ne']; ring

private lemma integral_neg_mul_exp_le {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) :
    ∫ x in (-δ)..0, (-x) * Real.exp (x * T) ≤ 1 / T ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ (1 - x * T) / T ^ 2 * Real.exp (x * T)
  have hderiv : ∀ x ∈ uIcc (-δ) 0, HasDerivAt F ((-x) * Real.exp (x * T)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t * T) / T ^ 2) (-T / T ^ 2) x :=
      (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).mul_const T)).div_const
        (T ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * T)) (Real.exp (x * T) * T) x := by
      have := (Real.hasDerivAt_exp (x * T)).comp x ((hasDerivAt_id x).mul_const T)
      simpa [Function.comp_def] using this
    refine (h1.mul h2).congr_deriv ?_; field_simp [hT.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((show Continuous (fun x : ℝ ↦ (-x) * Real.exp (x * T)) by fun_prop).intervalIntegrable _ _)]
  have hF0 : F 0 = 1 / T ^ 2 := by simp [F]
  have hFneg : 0 ≤ F (-δ) := by
    dsimp [F]; have : 0 ≤ 1 - (-δ) * T := by nlinarith
    positivity
  linarith

omit [CompleteSpace X] in
private lemma norm_exp_smul_finiteLaplace_le {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) (x : X) :
    ‖Complex.exp (z * T) • ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x‖ ≤
      M * ‖x‖ / (-z.re) := by
  have hM : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hrewrite : Complex.exp (z * T) •
      ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x =
      ∫ t in (0 : ℝ)..T, Complex.exp (z * ((T - t : ℝ) : ℂ)) • S.realOperator t x := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrewrite]
  have hle : ‖∫ t in (0 : ℝ)..T, Complex.exp (z * ((T - t : ℝ) : ℂ)) • S.realOperator t x‖ ≤
      ∫ t in (0 : ℝ)..T, Real.exp (z.re * (T - t)) * (M * ‖x‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall fun t ht ↦ ?_)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    rw [norm_smul, Complex.norm_exp]
    have hre : (z * ((T - t : ℝ) : ℂ)).re = z.re * (T - t) := by simp
    rw [hre]
    have hSt : ‖S.realOperator t x‖ ≤ M * ‖x‖ :=
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (by simpa using hb.bound t ht.1.le) (norm_nonneg x))
    exact mul_le_mul_of_nonneg_left hSt (Real.exp_pos _).le
  refine hle.trans ?_
  rw [intervalIntegral.integral_mul_const]
  have hprim : ∫ t in (0 : ℝ)..T, Real.exp (z.re * (T - t)) =
      (1 - Real.exp (z.re * T)) / (-z.re) := by
    let G : ℝ → ℝ := fun t ↦ Real.exp (z.re * (T - t)) / (-z.re)
    have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt G (Real.exp (z.re * (T - t))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ z.re * (T - u)) (-z.re) t :=
        (((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).const_mul z.re).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (z.re * (T - u)))
          (Real.exp (z.re * (T - t)) * (-z.re)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (z.re * (T - t))).comp t h1
      refine (h2.div_const (-z.re)).congr_deriv ?_
      exact mul_div_cancel_right₀ _ (neg_pos.mpr hz).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp [G, sub_div]
  rw [hprim]
  have h1 : (1 - Real.exp (z.re * T)) / (-z.re) ≤ 1 / (-z.re) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (z.re * T)]) (neg_pos.mpr hz).le
  calc (1 - Real.exp (z.re * T)) / (-z.re) * (M * ‖x‖)
      ≤ (1 / (-z.re)) * (M * ‖x‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = M * ‖x‖ / (-z.re) := by ring

/-- Neumann extension of the resolvent from `[-R, R] i` to the left strip `[-δ, 0] × [-R, R]`. -/
private lemma resolvent_left_strip_bound {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    {R M_R : ℝ} (hMR : 1 ≤ M_R)
    (hbound : ∀ ω ∈ Icc (-R) R,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ M_R)
    {z : ℂ} (hz1 : -(1 / (2 * M_R)) ≤ z.re) (hz2 : z.re ≤ 0) (hzim : |z.im| ≤ R) :
    z ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ 2 * M_R := by
  let A := S.complexGenerator hS
  have hMR_pos : 0 < M_R := zero_lt_one.trans_le hMR
  have him : (z.im : ℂ) * I ∈ A.continuousResolventSet := h_imag z.im
  have hRim : ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖ ≤ M_R := hbound z.im (abs_le.mp hzim)
  have hsub : ‖z - (z.im : ℂ) * I‖ = |z.re| := by
    rw [show z - (z.im : ℂ) * I = (z.re : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real, Real.norm_eq_abs]
  have hsmall : ‖z - (z.im : ℂ) * I‖ * ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖ ≤ 1 / 2 := by
    rw [hsub]
    calc |z.re| * ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖
        ≤ (1 / (2 * M_R)) * M_R :=
          mul_le_mul (abs_le.mpr ⟨hz1, by linarith⟩) hRim (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hMR_pos.ne']
  have hlt : ‖z - (z.im : ℂ) * I‖ * ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖ < 1 :=
    hsmall.trans_lt (by norm_num)
  refine ⟨TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one him hlt, ?_⟩
  have h0 := LinearPMap.norm_resolvent_sub_sum_le him hlt 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h0
  calc ‖LinearPMap.resolvent A z‖
      ≤ ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖ /
          (1 - ‖z - (z.im : ℂ) * I‖ * ‖LinearPMap.resolvent A ((z.im : ℂ) * I)‖) := h0
    _ ≤ M_R / (1 / 2) := div_le_div₀ hMR_pos.le hRim (by norm_num) (by linarith)
    _ = 2 * M_R := by ring

/-- Rectangle contour representation of `2πi S(T) R(0, A) x` as 9 outer boundary integrals. -/
private lemma two_pi_I_smul_realOperator_resolvent_zero_eq {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    {R M_R : ℝ} (hR : 1 ≤ R) (hMR : 1 ≤ M_R)
    (hbound : ∀ ω ∈ Icc (-R) R,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ M_R)
    {T : ℝ} (hT : 0 < T) (x : X) :
    let A := S.complexGenerator hS
    let δ : ℝ := 1 / (2 * M_R)
    let p : ℂ → ℂ := fun z ↦ 1 + z ^ 2 / (R : ℂ) ^ 2
    let H : ℂ → X := fun z ↦ z⁻¹ • (p z • LinearPMap.resolvent A z (S.realOperator T x))
    let H₁ : ℂ → X := fun z ↦ z⁻¹ • ((p z * Complex.exp (z * T)) • LinearPMap.resolvent A z x)
    let H₂ : ℂ → X := fun z ↦ z⁻¹ • ((p z * Complex.exp (z * T)) •
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x)
    (2 * (Real.pi : ℂ) * I) • S.realOperator T (LinearPMap.resolvent A 0 x) =
      (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (-R : ℝ) * I)) -
      (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (R : ℝ) * I)) +
      I • (∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I)) +
      (∫ t in (-δ)..0, H₁ ((t : ℂ) + (-R : ℝ) * I)) -
      (∫ t in (-δ)..0, H₁ ((t : ℂ) + (R : ℝ) * I)) -
      I • (∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I)) -
      (∫ t in (-R)..0, H₂ ((t : ℂ) + (-R : ℝ) * I)) +
      (∫ t in (-R)..0, H₂ ((t : ℂ) + (R : ℝ) * I)) +
      I • (∫ y in (-R)..R, H₂ ((-R : ℝ) + (y : ℂ) * I)) := by
  intro A δ p H H₁ H₂
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hMR_pos : 0 < M_R := zero_lt_one.trans_le hMR
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_R : δ ≤ R := by
    have : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hrect_mem : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, z ∈ A.continuousResolventSet := fun z hz ↦ by
    rcases le_or_gt z.re 0 with hle | hgt
    · exact (resolvent_left_strip_bound hS h_imag hMR hbound hz.1.1 hle (abs_le.mpr hz.2)).1
    · exact S.mem_continuousResolventSet_complexGenerator hS hb hgt
  let F : ℂ → X := fun z ↦ p z • LinearPMap.resolvent A z (S.realOperator T x)
  let F₁ : ℂ → X := fun z ↦ (p z * Complex.exp (z * T)) • LinearPMap.resolvent A z x
  let F₂ : ℂ → X := fun z ↦ (p z * Complex.exp (z * T)) •
      ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x
  have hH_split : ∀ z ∈ A.continuousResolventSet, H z = H₁ z - H₂ z := fun z hz ↦ by
    dsimp only [H, H₁, H₂]
    have h1 := exp_smul_resolvent_sub_finiteLaplace_eq S hS hz hT.le x
    rw [← h1, smul_sub, smul_sub, smul_smul, smul_smul, smul_sub]
  have hF_diff : DifferentiableOn ℂ F (Icc (-δ) R ×ℂ Icc (-R) R) := fun z hz ↦ by
    have h1 : DifferentiableAt ℂ (fun w ↦ LinearPMap.resolvent A w (S.realOperator T x)) z :=
      (ContinuousLinearMap.apply ℂ X (S.realOperator T x)).differentiableAt.comp z
        (LinearPMap.analyticOnNhd_resolvent A z (hrect_mem z hz)).differentiableAt
    exact ((show DifferentiableAt ℂ p z by dsimp [p]; fun_prop).smul h1).differentiableWithinAt
  have hF₁_cont : ContinuousOn F₁ (Icc (-δ) 0 ×ℂ Icc (-R) R) := fun z hz ↦ by
    have hz_mem : z ∈ A.continuousResolventSet :=
      (resolvent_left_strip_bound hS h_imag hMR hbound hz.1.1 hz.1.2 (abs_le.mpr hz.2)).1
    have h1 : ContinuousAt (fun w ↦ LinearPMap.resolvent A w x) z :=
      (ContinuousLinearMap.apply ℂ X x).continuous.continuousAt.comp
        (LinearPMap.analyticOnNhd_resolvent A z hz_mem).continuousAt
    exact ((show ContinuousAt (fun w ↦ p w * Complex.exp (w * T)) z by
      dsimp [p]; fun_prop).smul h1).continuousWithinAt
  have hF₂_diff : Differentiable ℂ F₂ :=
    (show Differentiable ℂ (fun w : ℂ ↦ p w * Complex.exp (w * T)) by dsimp [p]; fun_prop).smul
      (differentiable_finiteLaplace S hT.le x)
  have hsub_rect : Ioo (-δ) R ×ℂ Ioo (-R) R ⊆ Icc (-δ) R ×ℂ Icc (-R) R := fun z hz ↦
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have h0_nhds : Icc (-δ) R ×ℂ Icc (-R) R ∈ 𝓝 (0 : ℂ) :=
    Filter.mem_of_superset
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        (show (0 : ℂ) ∈ Ioo (-δ) R ×ℂ Ioo (-R) R from ⟨⟨neg_lt_zero.mpr hδ_pos, hR_pos⟩,
          ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩⟩))
      hsub_rect
  have hF_diff0 : DifferentiableAt ℂ F 0 := hF_diff.differentiableAt h0_nhds
  set z₁ : ℂ := (-δ : ℝ) + (-R : ℝ) * I
  set z₂ : ℂ := (R : ℝ) + (R : ℝ) * I
  have hz₁_re : z₁.re = -δ := by simp [z₁]
  have hz₁_im : z₁.im = -R := by simp [z₁]
  have hz₂_re : z₂.re = R := by simp [z₂]
  have hz₂_im : z₂.im = R := by simp [z₂]
  have hz12_rect : [[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]] = Icc (-δ) R ×ℂ Icc (-R) R := by
    rw [hz₁_re, hz₂_re, hz₁_im, hz₂_im, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
  have hcauchy_Q := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope F 0) z₁ z₂ {0} (Set.countable_singleton 0)
    (hz12_rect ▸ (continuousOn_dslope h0_nhds).mpr ⟨hF_diff.continuousOn, hF_diff0⟩)
    (fun z hz ↦ by
      rw [differentiableAt_dslope_of_ne hz.2]
      have hz_open : z ∈ Ioo (-δ) R ×ℂ Ioo (-R) R := by
        simpa [hz₁_re, hz₂_re, hz₁_im, hz₂_im, min_eq_left (show -δ ≤ R by linarith),
          max_eq_right (show -δ ≤ R by linarith), min_eq_left (show -R ≤ R by linarith),
          max_eq_right (show -R ≤ R by linarith)] using hz.1
      exact hF_diff.differentiableAt <|
        Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz_open) hsub_rect)
  rw [hz₁_re, hz₂_re, hz₁_im, hz₂_im] at hcauchy_Q
  set w₁ : ℂ := (-R : ℝ) + (-R : ℝ) * I
  set w₂ : ℂ := (-δ : ℝ) + (R : ℝ) * I
  have hw₁_re : w₁.re = -R := by simp [w₁]
  have hw₁_im : w₁.im = -R := by simp [w₁]
  have hw₂_re : w₂.re = -δ := by simp [w₂]
  have hw₂_im : w₂.im = R := by simp [w₂]
  have hH₂_diff : DifferentiableOn ℂ H₂ ([[w₁.re, w₂.re]] ×ℂ [[w₁.im, w₂.im]]) := fun z hz ↦ by
    rw [hw₁_re, hw₂_re, uIcc_of_le (by linarith)] at hz
    have hne : z ≠ 0 := fun h0 ↦ by have := hz.1.2; rw [h0, zero_re] at this; linarith
    exact ((differentiableAt_id.inv hne).smul (hF₂_diff z)).differentiableWithinAt
  have hcauchy_H₂ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H₂ w₁ w₂ hH₂_diff
  rw [hw₁_re, hw₂_re, hw₁_im, hw₂_im] at hcauchy_H₂
  have hne_horiz : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ, (t : ℂ) + (s : ℂ) * I ≠ 0 := fun s hs t h0 ↦
    hs (by simpa using congrArg Complex.im h0)
  have hne_vert : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun c hc y h0 ↦
    hc (by simpa using congrArg Complex.re h0)
  have hint_H_horiz : ∀ s ∈ ({-R, R} : Set ℝ), ∀ a b, -δ ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun t : ℝ ↦ H ((t : ℂ) + (s : ℂ) * I)) volume a b := by
    intro s hs a b ha hab hb'
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
    have hs_mem : s ∈ Icc (-R) R := by rcases hs with rfl | rfl <;> constructor <;> linarith
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]
    exact (Continuous.inv₀ (by fun_prop) (hne_horiz s hsne)).continuousOn.smul
      (hF_diff.continuousOn.comp (by fun_prop : Continuous _).continuousOn fun t ht ↦
        ⟨by
          simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, mem_Icc]
          exact ⟨ha.trans ht.1, ht.2.trans hb'⟩,
         by simpa using hs_mem⟩)
  have hint_H_vert : ∀ c ∈ ({-δ, R} : Set ℝ),
      IntervalIntegrable (fun y : ℝ ↦ H ((c : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    intro c hc
    have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> linarith
    have hc_mem : c ∈ Icc (-δ) R := by rcases hc with rfl | rfl <;> constructor <;> linarith
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
    exact (Continuous.inv₀ (by fun_prop) (hne_vert c hcne)).continuousOn.smul
      (hF_diff.continuousOn.comp (by fun_prop : Continuous _).continuousOn fun y hy ↦
        ⟨by simpa using hc_mem, by simpa using hy⟩)
  have hint_H₁_horiz : ∀ s ∈ ({-R, R} : Set ℝ),
      IntervalIntegrable (fun t : ℝ ↦ H₁ ((t : ℂ) + (s : ℂ) * I)) volume (-δ) 0 := by
    intro s hs
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
    have hs_mem : s ∈ Icc (-R) R := by rcases hs with rfl | rfl <;> constructor <;> linarith
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
    exact (Continuous.inv₀ (by fun_prop) (hne_horiz s hsne)).continuousOn.smul
      (hF₁_cont.comp (by fun_prop : Continuous _).continuousOn fun t ht ↦
        ⟨by simpa using ht, by simpa using hs_mem⟩)
  have hint_H₁_vert :
      IntervalIntegrable (fun y : ℝ ↦ H₁ ((-δ : ℝ) + (y : ℂ) * I)) volume (-R) R := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
    exact (Continuous.inv₀ (by fun_prop)
      (hne_vert (-δ) (neg_ne_zero.mpr hδ_pos.ne'))).continuousOn.smul
      (hF₁_cont.comp (by fun_prop : Continuous _).continuousOn fun y hy ↦
        ⟨by simp [hδ_pos.le], by simpa using hy⟩)
  have hint_H₂_horiz : ∀ s ∈ ({-R, R} : Set ℝ), ∀ a b : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ H₂ ((t : ℂ) + (s : ℂ) * I)) volume a b := by
    intro s hs a b
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
    exact ((Continuous.inv₀ (by fun_prop) (hne_horiz s hsne)).smul
      (hF₂_diff.continuous.comp (by fun_prop))).intervalIntegrable a b
  have hint_H₂_vert : ∀ c : ℝ, c ≠ 0 →
      IntervalIntegrable (fun y : ℝ ↦ H₂ ((c : ℂ) + (y : ℂ) * I)) volume (-R) R := fun c hc ↦
    ((Continuous.inv₀ (by fun_prop) (hne_vert c hc)).smul
      (hF₂_diff.continuous.comp (by fun_prop))).intervalIntegrable (-R) R
  have hint_inv_horiz : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) + (s : ℂ) * I)⁻¹ • F 0) volume (-δ) R := fun s hs ↦
    ((Continuous.inv₀ (by fun_prop) (hne_horiz s hs)).smul continuous_const).intervalIntegrable _ _
  have hint_inv_vert : ∀ c : ℝ, c ≠ 0 →
      IntervalIntegrable (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * I)⁻¹ • F 0) volume (-R) R := fun c hc ↦
    ((Continuous.inv₀ (by fun_prop) (hne_vert c hc)).smul continuous_const).intervalIntegrable _ _
  have hQ_sub : ∀ (a b : ℝ) (γ : ℝ → ℂ), (∀ t ∈ uIcc a b, γ t ≠ 0) →
      IntervalIntegrable (fun t ↦ H (γ t)) volume a b →
      IntervalIntegrable (fun t ↦ (γ t)⁻¹ • F 0) volume a b →
      ∫ t in a..b, dslope F 0 (γ t) =
        (∫ t in a..b, H (γ t)) - (∫ t in a..b, (γ t)⁻¹) • F 0 := by
    intro a b γ hγ hH hi
    rw [intervalIntegral.integral_congr (fun t ht ↦ by
      rw [dslope_of_ne F (hγ t ht), slope_def_module, sub_zero, smul_sub]),
      intervalIntegral.integral_sub hH hi, intervalIntegral.integral_smul_const]
  rw [hQ_sub (-δ) R _ (fun t _ ↦ hne_horiz (-R) (neg_ne_zero.mpr hR_pos.ne') t)
      (hint_H_horiz (-R) (Or.inl rfl) (-δ) R le_rfl (by linarith) le_rfl)
      (hint_inv_horiz (-R) (neg_ne_zero.mpr hR_pos.ne')),
    hQ_sub (-δ) R _ (fun t _ ↦ hne_horiz R hR_pos.ne' t)
      (hint_H_horiz R (Or.inr rfl) (-δ) R le_rfl (by linarith) le_rfl)
      (hint_inv_horiz R hR_pos.ne'),
    hQ_sub (-R) R _ (fun y _ ↦ hne_vert R hR_pos.ne' y)
      (hint_H_vert R (Or.inr rfl)) (hint_inv_vert R hR_pos.ne'),
    hQ_sub (-R) R _ (fun y _ ↦ hne_vert (-δ) (neg_ne_zero.mpr hδ_pos.ne') y)
      (hint_H_vert (-δ) (Or.inl rfl)) (hint_inv_vert (-δ) (neg_ne_zero.mpr hδ_pos.ne'))]
    at hcauchy_Q
  have hF0_eq : F 0 = S.realOperator T (LinearPMap.resolvent A 0 x) := by
    have h0_mem : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
    simpa [F, p] using (S.realOperator_resolvent_comm hS h0_mem T x).symm
  have hB : (2 * (Real.pi : ℂ) * I) • S.realOperator T (LinearPMap.resolvent A 0 x) =
      (∫ t in (-δ)..R, H ((t : ℂ) + (-R : ℝ) * I)) -
      (∫ t in (-δ)..R, H ((t : ℂ) + (R : ℝ) * I)) +
      I • (∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I)) -
      I • (∫ y in (-R)..R, H ((-δ : ℝ) + (y : ℂ) * I)) := by
    rw [← hF0_eq, ← integral_boundary_rect_inv_eq_two_pi_I (neg_lt_zero.mpr hδ_pos) hR_pos hR_pos]
    simp only [sub_smul, add_smul, mul_smul]
    rw [smul_sub, smul_sub] at hcauchy_Q
    apply eq_of_sub_eq_zero
    calc (∫ x in (-δ)..R, ((x : ℂ) + ↑(-R) * I)⁻¹) • F 0 -
            (∫ x in (-δ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) • F 0 +
            I • (∫ y in (-R)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹) • F 0 -
            I • (∫ y in (-R)..R, (↑(-δ) + (y : ℂ) * I)⁻¹) • F 0 -
            ((∫ t in (-δ)..R, H ((t : ℂ) + ↑(-R) * I)) -
              (∫ t in (-δ)..R, H ((t : ℂ) + (R : ℂ) * I)) +
              I • (∫ y in (-R)..R, H ((R : ℂ) + (y : ℂ) * I)) -
              I • (∫ y in (-R)..R, H (↑(-δ) + (y : ℂ) * I)))
        = -(((∫ t in (-δ)..R, H ((t : ℂ) + ↑(-R) * I)) -
              (∫ t in (-δ)..R, ((t : ℂ) + ↑(-R) * I)⁻¹) • F 0) -
            ((∫ t in (-δ)..R, H ((t : ℂ) + (R : ℂ) * I)) -
              (∫ t in (-δ)..R, ((t : ℂ) + (R : ℂ) * I)⁻¹) • F 0) +
            (I • (∫ y in (-R)..R, H ((R : ℂ) + (y : ℂ) * I)) -
              I • (∫ y in (-R)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹) • F 0) -
            (I • (∫ y in (-R)..R, H (↑(-δ) + (y : ℂ) * I)) -
              I • (∫ y in (-R)..R, (↑(-δ) + (y : ℂ) * I)⁻¹) • F 0)) := by abel
      _ = 0 := by rw [hcauchy_Q, neg_zero]
  have hsplit_horiz : ∀ s ∈ ({-R, R} : Set ℝ),
      ∫ t in (-δ)..R, H ((t : ℂ) + (s : ℂ) * I) =
        ((∫ t in (-δ)..0, H₁ ((t : ℂ) + (s : ℂ) * I)) -
          ∫ t in (-δ)..0, H₂ ((t : ℂ) + (s : ℂ) * I)) +
        ∫ t in (0 : ℝ)..R, H ((t : ℂ) + (s : ℂ) * I) := by
    intro s hs
    have hs_abs : |s| = R := by
      rcases hs with rfl | rfl
      · rw [abs_neg]; exact abs_of_pos hR_pos
      · exact abs_of_pos hR_pos
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_H_horiz s hs (-δ) 0 le_rfl (neg_nonpos.mpr hδ_pos.le) hR_pos.le)
      (hint_H_horiz s hs 0 R (neg_nonpos.mpr hδ_pos.le) hR_pos.le le_rfl)]
    congr 1
    rw [← intervalIntegral.integral_sub (hint_H₁_horiz s hs) (hint_H₂_horiz s hs (-δ) 0)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (neg_nonpos.mpr hδ_pos.le)] at ht
    exact hH_split _ (resolvent_left_strip_bound hS h_imag hMR hbound
      (by simpa [δ] using ht.1) (by simpa using ht.2) (by simp [hs_abs])).1
  have hsplit_left : ∫ y in (-R)..R, H ((-δ : ℝ) + (y : ℂ) * I) =
      (∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I)) -
      ∫ y in (-R)..R, H₂ ((-δ : ℝ) + (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub hint_H₁_vert
      (hint_H₂_vert (-δ) (neg_ne_zero.mpr hδ_pos.ne'))]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact hH_split _ (resolvent_left_strip_bound hS h_imag hMR hbound
      (by simp [δ]) (by simp [hδ_pos.le]) (by simpa using abs_le.mpr hy)).1
  have hmerge : ∀ s ∈ ({-R, R} : Set ℝ),
      (∫ t in (-R)..(-δ), H₂ ((t : ℂ) + (s : ℂ) * I)) +
        (∫ t in (-δ)..0, H₂ ((t : ℂ) + (s : ℂ) * I)) =
      ∫ t in (-R)..0, H₂ ((t : ℂ) + (s : ℂ) * I) := fun s hs ↦
    intervalIntegral.integral_add_adjacent_intervals
      (hint_H₂_horiz s hs (-R) (-δ)) (hint_H₂_horiz s hs (-δ) 0)
  rw [hB, hsplit_horiz (-R) (Or.inl rfl), hsplit_horiz R (Or.inr rfl), hsplit_left, smul_sub,
    ← sub_zero (_ - _), ← hcauchy_H₂, ← hmerge (-R) (Or.inl rfl), ← hmerge R (Or.inr rfl)]
  abel

end ContourHelpers

section MainContourBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Korevaar–Newman / Batty–Duyckaerts quantitative rectangle contour estimate**:
for a uniformly bounded complex-linear `C₀`-semigroup `S` on a complex Banach space `X` with
`iℝ ⊆ ρ(A)`, for every `R ≥ 1`, any `M_R ≥ 1` bounding `‖R(iω, A)‖ ≤ M_R` on `[-R, R]`,
`δ = 1 / (2 M_R)`, and every `T > 0`, `x ∈ X`:
`‖S(T) R(0, A) x‖ ≤ (4 M^2 / R + 2 M_R / (R^2 T^2) + 2 R M_R e^{-δ T} / δ) ‖x‖`. -/
theorem norm_realOperator_resolvent_zero_le_contour {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    {R M_R : ℝ} (hR : 1 ≤ R) (hMR : 1 ≤ M_R)
    (hbound : ∀ ω ∈ Icc (-R) R,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ M_R)
    {T : ℝ} (hT : 0 < T) (x : X) :
    ‖S.realOperator T (LinearPMap.resolvent (S.complexGenerator hS) 0 x)‖ ≤
      (4 * M ^ 2 / R + 2 * M_R / (R ^ 2 * T ^ 2) +
        2 * R * M_R * Real.exp (-(1 / (2 * M_R)) * T) / (1 / (2 * M_R))) * ‖x‖ := by
  let A := S.complexGenerator hS
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hMR_pos : 0 < M_R := zero_lt_one.trans_le hMR
  have hM_ge : 1 ≤ M := hb.one_le
  set δ : ℝ := 1 / (2 * M_R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_R : δ ≤ R := by
    have : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  let p : ℂ → ℂ := fun z ↦ 1 + z ^ 2 / (R : ℂ) ^ 2
  let gT : ℂ → X := fun z ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-(z * t)) • S.realOperator t x
  let H : ℂ → X := fun z ↦ z⁻¹ • (p z • LinearPMap.resolvent A z (S.realOperator T x))
  let H₁ : ℂ → X := fun z ↦ z⁻¹ • ((p z * Complex.exp (z * T)) • LinearPMap.resolvent A z x)
  let H₂ : ℂ → X := fun z ↦ z⁻¹ • ((p z * Complex.exp (z * T)) • gT z)
  have h2pi := two_pi_I_smul_realOperator_resolvent_zero_eq hS hb h_imag hR hMR hbound hT x
  have hST_norm : ‖S.realOperator T x‖ ≤ M * ‖x‖ :=
    ((S.realOperator T).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by simpa using hb.bound T hT.le) (norm_nonneg x))
  have hb_H_horiz : ∀ s : ℝ, s = R ∨ s = -R →
      ‖∫ t in (0 : ℝ)..R, H ((t : ℂ) + (s : ℂ) * I)‖ ≤ 3 * M ^ 2 * ‖x‖ / R := by
    intro s hs
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M ^ 2 * ‖x‖ / R ^ 2)
      (a := 0) (b := R) (f := fun t : ℝ ↦ H ((t : ℂ) + (s : ℂ) * I)) fun t ht ↦ by
      rw [uIoc_of_le hR_pos.le] at ht
      have ht_pos : 0 < t := ht.1
      have hz_norm : R ≤ ‖(t : ℂ) + (s : ℂ) * I‖ := by
        have hs_abs : |s| = R := by
          rcases hs with rfl | rfl
          · exact abs_of_pos hR_pos
          · rw [abs_neg]; exact abs_of_pos hR_pos
        simpa [hs_abs] using Complex.abs_im_le_norm ((t : ℂ) + (s : ℂ) * I)
      have hp_le := norm_one_add_sq_div_le_horiz hR_pos (by rw [abs_of_pos ht_pos]; exact ht.2) s hs
      rw [abs_of_pos ht_pos] at hp_le
      have hop := S.norm_resolvent_complexGenerator_le hS hb
        (by simpa using ht_pos : 0 < ((t : ℂ) + (s : ℂ) * I).re)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_zero] at hop
      have hres_le : ‖LinearPMap.resolvent A ((t : ℂ) + (s : ℂ) * I) (S.realOperator T x)‖ ≤
          M ^ 2 * ‖x‖ / t :=
        (((LinearPMap.resolvent A _).le_opNorm _).trans
          (mul_le_mul hop hST_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
      dsimp only [H, p]; rw [norm_smul, norm_smul, norm_inv]
      have hinv_le : ‖(t : ℂ) + (s : ℂ) * I‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR_pos hz_norm
      have hprod_le : ‖1 + ((t : ℂ) + (s : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ *
          ‖LinearPMap.resolvent A ((t : ℂ) + (s : ℂ) * I) (S.realOperator T x)‖ ≤
          (3 * t / R) * (M ^ 2 * ‖x‖ / t) :=
        mul_le_mul hp_le hres_le (norm_nonneg _) (by positivity)
      calc _ ≤ R⁻¹ * ((3 * t / R) * (M ^ 2 * ‖x‖ / t)) :=
            mul_le_mul hinv_le hprod_le (by positivity) (by positivity)
        _ = 3 * M ^ 2 * ‖x‖ / R ^ 2 := by field_simp [hR_pos.ne', ht_pos.ne']
    calc _ ≤ 3 * M ^ 2 * ‖x‖ / R ^ 2 * |R - 0| := h1
      _ = 3 * M ^ 2 * ‖x‖ / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hb_H_right : ‖I • ∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I)‖ ≤ 6 * M ^ 2 * ‖x‖ / R := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M ^ 2 * ‖x‖ / R ^ 2)
      (a := -R) (b := R) (f := fun y : ℝ ↦ H ((R : ℝ) + (y : ℂ) * I)) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hz_norm : R ≤ ‖(R : ℂ) + (y : ℂ) * I‖ := by
        simpa [abs_of_pos hR_pos] using Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * I)
      have hp_le := norm_one_add_sq_div_le_vert hR_pos (by rw [abs_of_pos hR_pos])
        (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hop := S.norm_resolvent_complexGenerator_le hS hb
        (by simpa using hR_pos : 0 < ((R : ℂ) + (y : ℂ) * I).re)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_zero] at hop
      have hres_le : ‖LinearPMap.resolvent A ((R : ℂ) + (y : ℂ) * I) (S.realOperator T x)‖ ≤
          M ^ 2 * ‖x‖ / R :=
        (((LinearPMap.resolvent A _).le_opNorm _).trans
          (mul_le_mul hop hST_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
      dsimp only [H, p]; rw [norm_smul, norm_smul, norm_inv]
      calc _ ≤ R⁻¹ * (3 * (M ^ 2 * ‖x‖ / R)) := by gcongr
        _ = 3 * M ^ 2 * ‖x‖ / R ^ 2 := by field_simp [hR_pos.ne']
    calc _ ≤ 3 * M ^ 2 * ‖x‖ / R ^ 2 * |R - (-R)| := h1
      _ = 6 * M ^ 2 * ‖x‖ / R := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp [hR_pos.ne']; ring
  have hb_H₂_horiz : ∀ s : ℝ, s = R ∨ s = -R →
      ‖∫ t in (-R)..0, H₂ ((t : ℂ) + (s : ℂ) * I)‖ ≤ 3 * M * ‖x‖ / R := by
    intro s hs
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M * ‖x‖ / R ^ 2)
      (a := -R) (b := 0) (f := fun t : ℝ ↦ H₂ ((t : ℂ) + (s : ℂ) * I)) fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht
      rcases lt_or_eq_of_le ht.2 with ht_neg | rfl
      · have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
        have hz_norm : R ≤ ‖(t : ℂ) + (s : ℂ) * I‖ := by
          have hs_abs : |s| = R := by
            rcases hs with rfl | rfl
            · exact abs_of_pos hR_pos
            · rw [abs_neg]; exact abs_of_pos hR_pos
          simpa [hs_abs] using Complex.abs_im_le_norm ((t : ℂ) + (s : ℂ) * I)
        have hp_le := norm_one_add_sq_div_le_horiz hR_pos (abs_le.mpr ⟨ht.1.le, by linarith⟩) s hs
        rw [abs_of_neg ht_neg] at hp_le
        have hg_le := norm_exp_smul_finiteLaplace_le hb hT.le
          (by simpa using ht_neg : ((t : ℂ) + (s : ℂ) * I).re < 0) x
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero] at hg_le
        have hrew : H₂ ((t : ℂ) + (s : ℂ) * I) =
            (((t : ℂ) + (s : ℂ) * I)⁻¹ * p ((t : ℂ) + (s : ℂ) * I)) •
              (Complex.exp (((t : ℂ) + (s : ℂ) * I) * T) • gT ((t : ℂ) + (s : ℂ) * I)) := by
          dsimp only [H₂]; rw [smul_smul, smul_smul, mul_assoc]
        rw [hrew, norm_smul, norm_mul, norm_inv]
        have h1 : ‖(t : ℂ) + (s : ℂ) * I‖⁻¹ * ‖p ((t : ℂ) + (s : ℂ) * I)‖ ≤
            R⁻¹ * (3 * (-t) / R) :=
          mul_le_mul (inv_anti₀ hR_pos hz_norm) hp_le (norm_nonneg _) (by positivity)
        calc _ ≤ (R⁻¹ * (3 * (-t) / R)) * (M * ‖x‖ / (-t)) :=
              mul_le_mul h1 hg_le (norm_nonneg _) (by positivity)
          _ = 3 * M * ‖x‖ / R ^ 2 := by
              field_simp [hR_pos.ne', ht_neg.ne]
      · have hp0 : p ((0 : ℝ) + (s : ℂ) * I) = 0 := by
          dsimp [p]; have hs2 : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by rcases hs with rfl | rfl <;> simp
          have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
          field_simp [hRne]; ring_nf; rw [Complex.I_sq, hs2]; ring
        have hzero : H₂ ((0 : ℝ) + (s : ℂ) * I) = 0 := by
          dsimp only [H₂]; rw [hp0, zero_mul, zero_smul, smul_zero]
        rw [hzero, norm_zero]
        positivity
    calc _ ≤ 3 * M * ‖x‖ / R ^ 2 * |0 - (-R)| := h1
      _ = 3 * M * ‖x‖ / R := by rw [zero_sub, neg_neg, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hb_H₂_left : ‖I • ∫ y in (-R)..R, H₂ ((-R : ℝ) + (y : ℂ) * I)‖ ≤ 6 * M * ‖x‖ / R := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M * ‖x‖ / R ^ 2)
      (a := -R) (b := R) (f := fun y : ℝ ↦ H₂ ((-R : ℝ) + (y : ℂ) * I)) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hz_norm : R ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        simpa [abs_neg, abs_of_pos hR_pos] using
          Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (y : ℂ) * I)
      have hp_le := norm_one_add_sq_div_le_vert hR_pos (by rw [abs_neg, abs_of_pos hR_pos])
        (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hg_le := norm_exp_smul_finiteLaplace_le hb hT.le
        (by simpa using neg_lt_zero.mpr hR_pos : (((-R : ℝ) : ℂ) + (y : ℂ) * I).re < 0) x
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, neg_neg] at hg_le
      have hrew : H₂ (((-R : ℝ) : ℂ) + (y : ℂ) * I) =
          ((((-R : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ * p (((-R : ℝ) : ℂ) + (y : ℂ) * I)) •
            (Complex.exp ((((-R : ℝ) : ℂ) + (y : ℂ) * I) * T) •
              gT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
        dsimp only [H₂]; rw [smul_smul, smul_smul, mul_assoc]
      rw [hrew, norm_smul, norm_mul, norm_inv]
      calc _ ≤ (R⁻¹ * 3) * (M * ‖x‖ / R) := by gcongr
        _ = 3 * M * ‖x‖ / R ^ 2 := by field_simp [hR_pos.ne']
    calc _ ≤ 3 * M * ‖x‖ / R ^ 2 * |R - (-R)| := h1
      _ = 6 * M * ‖x‖ / R := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp [hR_pos.ne']; ring
  have hb_H₁_horiz : ∀ s : ℝ, s = R ∨ s = -R →
      ‖∫ t in (-δ)..0, H₁ ((t : ℂ) + (s : ℂ) * I)‖ ≤ 6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) := by
    intro s hs
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ (6 * M_R * ‖x‖ / R ^ 2) * ((-t) * Real.exp (t * T))) volume (-δ) 0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-δ) 0
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦ H₁ ((t : ℂ) + (s : ℂ) * I)) (a := -δ) (b := 0) (by linarith)
      (Eventually.of_forall fun t ht ↦ ?_) hint_g
    · refine hle.trans ?_
      rw [intervalIntegral.integral_const_mul]
      calc _ ≤ (6 * M_R * ‖x‖ / R ^ 2) * (1 / T ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_neg_mul_exp_le hδ_pos.le hT) (by positivity)
        _ = 6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) := by ring
    · have hz_norm : R ≤ ‖(t : ℂ) + (s : ℂ) * I‖ := by
        have hs_abs : |s| = R := by
          rcases hs with rfl | rfl
          · exact abs_of_pos hR_pos
          · rw [abs_neg]; exact abs_of_pos hR_pos
        simpa [hs_abs] using Complex.abs_im_le_norm ((t : ℂ) + (s : ℂ) * I)
      have hp_le := norm_one_add_sq_div_le_horiz (x := t) hR_pos
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) s hs
      rw [abs_of_nonpos ht.2] at hp_le
      have hres_le : ‖LinearPMap.resolvent A ((t : ℂ) + (s : ℂ) * I) x‖ ≤ 2 * M_R * ‖x‖ :=
        ((LinearPMap.resolvent A _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
          (resolvent_left_strip_bound hS h_imag hMR hbound (by simpa [δ] using ht.1.le)
            (by simpa using ht.2) (by rcases hs with rfl | rfl <;> simp [abs_of_pos hR_pos])).2
          (norm_nonneg x)
      have hexp_n : ‖Complex.exp (((t : ℂ) + (s : ℂ) * I) * T)‖ = Real.exp (t * T) := by
        rw [Complex.norm_exp]; simp
      have hnt : 0 ≤ -t := neg_nonneg.mpr ht.2
      dsimp only [H₁, p]; rw [norm_smul, norm_smul, norm_inv, norm_mul, hexp_n]
      calc _ ≤ R⁻¹ * ((3 * (-t) / R * Real.exp (t * T)) * (2 * M_R * ‖x‖)) := by gcongr
        _ = (6 * M_R * ‖x‖ / R ^ 2) * ((-t) * Real.exp (t * T)) := by field_simp [hR_pos.ne']; ring
  have hb_H₁_left : ‖I • ∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I)‖ ≤
      12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 6 * M_R * Real.exp (-δ * T) * ‖x‖ / δ)
      (a := -R) (b := R) (f := fun y : ℝ ↦ H₁ ((-δ : ℝ) + (y : ℂ) * I)) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hz_norm : δ ≤ ‖((-δ : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        simpa [abs_neg, abs_of_pos hδ_pos] using
          Complex.abs_re_le_norm (((-δ : ℝ) : ℂ) + (y : ℂ) * I)
      have hp_le := norm_one_add_sq_div_le_vert hR_pos
        (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le_R) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hres_le : ‖LinearPMap.resolvent A (((-δ : ℝ) : ℂ) + (y : ℂ) * I) x‖ ≤ 2 * M_R * ‖x‖ :=
        ((LinearPMap.resolvent A _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
          (resolvent_left_strip_bound hS h_imag hMR hbound (by simp [δ]) (by simp [hδ_pos.le])
            (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩)).2 (norm_nonneg x)
      have hexp_n : ‖Complex.exp ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * T)‖ = Real.exp (-δ * T) := by
        rw [Complex.norm_exp]; simp
      dsimp only [H₁, p]; rw [norm_smul, norm_smul, norm_inv, norm_mul, hexp_n]
      calc _ ≤ δ⁻¹ * ((3 * Real.exp (-δ * T)) * (2 * M_R * ‖x‖)) := by gcongr
        _ = 6 * M_R * Real.exp (-δ * T) * ‖x‖ / δ := by field_simp [hδ_pos.ne']; ring
    calc _ ≤ 6 * M_R * Real.exp (-δ * T) * ‖x‖ / δ * |R - (-R)| := h1
      _ = 12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  have h2pi_norm : 2 * Real.pi * ‖S.realOperator T (LinearPMap.resolvent A 0 x)‖ =
      ‖(2 * (Real.pi : ℂ) * I) • S.realOperator T (LinearPMap.resolvent A 0 x)‖ := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  have htri : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : X,
      ‖a₁ - a₂ + a₃ + a₄ - a₅ - a₆ - a₇ + a₈ + a₉‖ ≤
        ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ + ‖a₉‖ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
    linarith [norm_add_le (a₁ - a₂ + a₃ + a₄ - a₅ - a₆ - a₇ + a₈) a₉,
      norm_add_le (a₁ - a₂ + a₃ + a₄ - a₅ - a₆ - a₇) a₈,
      norm_sub_le (a₁ - a₂ + a₃ + a₄ - a₅ - a₆) a₇,
      norm_sub_le (a₁ - a₂ + a₃ + a₄ - a₅) a₆,
      norm_sub_le (a₁ - a₂ + a₃ + a₄) a₅,
      norm_add_le (a₁ - a₂ + a₃) a₄,
      norm_add_le (a₁ - a₂) a₃,
      norm_sub_le a₁ a₂]
  have hM2_div : 12 * M * ‖x‖ / R ≤ 12 * M ^ 2 * ‖x‖ / R := by
    have : M ≤ M ^ 2 := by nlinarith
    gcongr
  have hsum_le : ‖(2 * (Real.pi : ℂ) * I) • S.realOperator T (LinearPMap.resolvent A 0 x)‖ ≤
      (24 * M ^ 2 / R + 12 * M_R / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) / δ) * ‖x‖ := by
    have h2pi' : (2 * (Real.pi : ℂ) * I) • S.realOperator T (LinearPMap.resolvent A 0 x) =
        (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (-R : ℝ) * I)) -
        (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (R : ℝ) * I)) +
        I • (∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I)) +
        (∫ t in (-δ)..0, H₁ ((t : ℂ) + (-R : ℝ) * I)) -
        (∫ t in (-δ)..0, H₁ ((t : ℂ) + (R : ℝ) * I)) -
        I • (∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I)) -
        (∫ t in (-R)..0, H₂ ((t : ℂ) + (-R : ℝ) * I)) +
        (∫ t in (-R)..0, H₂ ((t : ℂ) + (R : ℝ) * I)) +
        I • (∫ y in (-R)..R, H₂ ((-R : ℝ) + (y : ℂ) * I)) := h2pi
    rw [h2pi']
    have htri' := htri
      (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (-R : ℝ) * I))
      (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (R : ℝ) * I))
      (I • ∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I))
      (∫ t in (-δ)..0, H₁ ((t : ℂ) + (-R : ℝ) * I))
      (∫ t in (-δ)..0, H₁ ((t : ℂ) + (R : ℝ) * I))
      (I • ∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I))
      (∫ t in (-R)..0, H₂ ((t : ℂ) + (-R : ℝ) * I))
      (∫ t in (-R)..0, H₂ ((t : ℂ) + (R : ℝ) * I))
      (I • ∫ y in (-R)..R, H₂ ((-R : ℝ) + (y : ℂ) * I))
    have hb1 := hb_H_horiz (-R) (Or.inr rfl)
    have hb2 := hb_H_horiz R (Or.inl rfl)
    have hb4 := hb_H₁_horiz (-R) (Or.inr rfl)
    have hb5 := hb_H₁_horiz R (Or.inl rfl)
    have hb7 := hb_H₂_horiz (-R) (Or.inr rfl)
    have hb8 := hb_H₂_horiz R (Or.inl rfl)
    have hstep1 : ‖(∫ t in (0 : ℝ)..R, H ((t : ℂ) + (-R : ℝ) * I)) -
        (∫ t in (0 : ℝ)..R, H ((t : ℂ) + (R : ℝ) * I)) +
        I • (∫ y in (-R)..R, H ((R : ℝ) + (y : ℂ) * I)) +
        (∫ t in (-δ)..0, H₁ ((t : ℂ) + (-R : ℝ) * I)) -
        (∫ t in (-δ)..0, H₁ ((t : ℂ) + (R : ℝ) * I)) -
        I • (∫ y in (-R)..R, H₁ ((-δ : ℝ) + (y : ℂ) * I)) -
        (∫ t in (-R)..0, H₂ ((t : ℂ) + (-R : ℝ) * I)) +
        (∫ t in (-R)..0, H₂ ((t : ℂ) + (R : ℝ) * I)) +
        I • (∫ y in (-R)..R, H₂ ((-R : ℝ) + (y : ℂ) * I))‖ ≤
        3 * M ^ 2 * ‖x‖ / R + 3 * M ^ 2 * ‖x‖ / R + 6 * M ^ 2 * ‖x‖ / R +
        6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) + 6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ +
        3 * M * ‖x‖ / R + 3 * M * ‖x‖ / R + 6 * M * ‖x‖ / R := by
      linarith [htri', hb1, hb2, hb_H_right, hb4, hb5, hb_H₁_left, hb7, hb8, hb_H₂_left]
    have hstep2 : 3 * M ^ 2 * ‖x‖ / R + 3 * M ^ 2 * ‖x‖ / R + 6 * M ^ 2 * ‖x‖ / R +
        6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) + 6 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ +
        3 * M * ‖x‖ / R + 3 * M * ‖x‖ / R + 6 * M * ‖x‖ / R =
        12 * M ^ 2 * ‖x‖ / R + 12 * M * ‖x‖ / R + 12 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ := by ring
    have hstep3 : 12 * M ^ 2 * ‖x‖ / R + 12 * M ^ 2 * ‖x‖ / R +
        12 * M_R * ‖x‖ / (R ^ 2 * T ^ 2) + 12 * R * M_R * Real.exp (-δ * T) * ‖x‖ / δ =
        (24 * M ^ 2 / R + 12 * M_R / (R ^ 2 * T ^ 2) +
          12 * R * M_R * Real.exp (-δ * T) / δ) * ‖x‖ := by ring
    linarith [hstep1, hstep2, hstep3, hM2_div]
  have hpi6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h6 : 6 * ‖S.realOperator T (LinearPMap.resolvent A 0 x)‖ ≤
      (24 * M ^ 2 / R + 12 * M_R / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) / δ) * ‖x‖ :=
    (mul_le_mul_of_nonneg_right hpi6 (norm_nonneg _)).trans (h2pi_norm ▸ hsum_le)
  have hdiv6 : ‖S.realOperator T (LinearPMap.resolvent A 0 x)‖ ≤
      ((24 * M ^ 2 / R + 12 * M_R / (R ^ 2 * T ^ 2) +
        12 * R * M_R * Real.exp (-δ * T) / δ) * ‖x‖) / 6 := by
    linarith
  exact hdiv6.trans_eq (by dsimp [A, δ]; ring)

end MainContourBound

end StronglyContinuousSemigroup

end TauCeti.Semigroups

end
