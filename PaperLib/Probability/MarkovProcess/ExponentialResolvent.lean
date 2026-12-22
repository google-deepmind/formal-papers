module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponentially-Sampled Resolvents and Switched Semigroup Limits for Markov Processes

This module develops the scalar Laplace resolvent, the Fubini integration-by-parts identity for
cumulative time integrals sampled at independent exponential times, the continuous-time Markov
semigroup resolvent operator, exponential stopping identities on product and continuous-path
spaces, and the asymptotic stationarity theorem for exponentially-switched Markov semigroups:

1. **Scalar Laplace resolvent and exponential-law sampling**
   (`ProbabilityTheory.laplaceResolventScalar`): definition on `(0, ∞)`, linearity, constant
   evaluation `c / λ` for `λ > 0`, connection to `ProbabilityTheory.expMeasure λ`, and the Fubini
   integration-by-parts identity equating the exponential-time expectation of `∫ s in 0..t, g s`
   with `laplaceResolventScalar λ g`.
2. **Continuous-time Markov semigroup resolvent and exponential stopping**
   (`ProbabilityTheory.semigroupResolventFun`): pointwise resolvent `R_λ f(x)`, linearity,
   uniform bounds `|R_λ f(x)| ≤ M / λ`, invariant-measure identity `∫ R_λ f ∂π = (∫ f ∂π) / λ`,
   initial-distribution exponential stopping identity on `μ₀.prod (expMeasure λ)`, and the
   continuous-path exponential stopping corollary on `C(ℝ≥0, S)`.
3. **Exponentially-switched Markov semigroups and stationary limit**
   (`ProbabilityTheory.switchedSemigroupExpectation`): marginal expectation at time `t` when
   evolving under semigroup `P₁` up to an independent exponential switching time `τ ~ expMeasure λ`
   and under semigroup `P₂` thereafter, representation as an `expMeasure λ`-integral, initial value
   at `t = 0`, and convergence to the stationary limit `f_bar` as `t → ∞` whenever `P₂` is
   ergodic with asymptotic expectation `f_bar`.
4. **Reset-semigroup resolvent, examples, and boundary cases**: exact resolvent formula for
   `ProbabilityTheory.resetSemigroup ν`, concrete two-state switched-semigroup convergence on
   `Bool`, and a nonpositive-rate boundary example showing failure of `c / λ` when `λ ≤ 0`.

## Main declarations

* `ProbabilityTheory.laplaceResolventScalar`, `ProbabilityTheory.laplaceResolventScalar_def`,
  `ProbabilityTheory.laplaceResolventScalar_zero`, `ProbabilityTheory.laplaceResolventScalar_add`,
  `ProbabilityTheory.laplaceResolventScalar_const_mul`,
  `ProbabilityTheory.laplaceResolventScalar_const`,
  `ProbabilityTheory.laplaceResolventScalar_nonneg`,
  `ProbabilityTheory.abs_laplaceResolventScalar_le`,
  `ProbabilityTheory.integral_expMeasure_eq_mul_laplaceResolventScalar`,
  `ProbabilityTheory.laplaceResolventScalar_eq_inv_mul_integral_expMeasure`,
  `ProbabilityTheory.integral_expMeasure_Ioc_integral_eq_laplaceResolventScalar`,
  `ProbabilityTheory.integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar`,
  `ProbabilityTheory.integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar_of_bounded`.
* `ProbabilityTheory.semigroupResolventFun`, `ProbabilityTheory.semigroupResolventFun_def`,
  `ProbabilityTheory.semigroupResolventFun_apply`,
  `ProbabilityTheory.semigroupResolventFun_eq_laplaceResolventScalar`,
  `ProbabilityTheory.semigroupResolventFun_eq_inv_mul_integral_expMeasure`,
  `ProbabilityTheory.semigroupResolventFun_zero`, `ProbabilityTheory.semigroupResolventFun_add`,
  `ProbabilityTheory.semigroupResolventFun_const_mul`,
  `ProbabilityTheory.semigroupResolventFun_const`,
  `ProbabilityTheory.semigroupResolventFun_nonneg`,
  `ProbabilityTheory.abs_semigroupResolventFun_le`,
  `ProbabilityTheory.integral_prod_expMeasure_semigroup`,
  `ProbabilityTheory.integral_expMeasure_integral_semigroup`,
  `ProbabilityTheory.integral_semigroupResolventFun_invariant`,
  `ProbabilityTheory.integral_prod_expMeasure_pathLaw`.
* `ProbabilityTheory.switchedSemigroupExpectation`,
  `ProbabilityTheory.switchedSemigroupExpectation_def`,
  `ProbabilityTheory.switchedSemigroupExpectation_apply`,
  `ProbabilityTheory.switchedSemigroupExpectation_zero`,
  `ProbabilityTheory.switchedSemigroupExpectation_eq_integral_expMeasure`,
  `ProbabilityTheory.tendsto_switchedSemigroupExpectation_atTop`.
* `ProbabilityTheory.semigroupResolventFun_const_id`,
  `ProbabilityTheory.semigroupResolventFun_resetSemigroup`,
  `ProbabilityTheory.switchedSemigroupExpectation_resetSemigroup_bool`,
  `ProbabilityTheory.laplaceResolventScalar_const_of_nonpos`.

## References

* Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, David Weston, *Probabilistic Measures
  for Biological Adaptation and Resilience*, arXiv:2307.06974 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Scalar Laplace Resolvent and Exponential-Law Sampling -/

section ScalarResolvent

/-- **Scalar Laplace resolvent** of a real trajectory `g : ℝ → ℝ` at rate `lam : ℝ`:
`laplaceResolventScalar lam g = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t`. -/
@[expose] def laplaceResolventScalar (lam : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t

/-- Definitional unfolding of `ProbabilityTheory.laplaceResolventScalar`. -/
theorem laplaceResolventScalar_def (lam : ℝ) (g : ℝ → ℝ) :
    laplaceResolventScalar lam g = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * g t := rfl

/-- The scalar Laplace resolvent of the zero trajectory vanishes. -/
@[simp, grind =]
theorem laplaceResolventScalar_zero (lam : ℝ) :
    laplaceResolventScalar lam (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
  simp [laplaceResolventScalar_def]

/-- Additivity of the scalar Laplace resolvent for exponentially integrable trajectories. -/
theorem laplaceResolventScalar_add {lam : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * g₁ t) (Ioi (0 : ℝ)))
    (hg₂ : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * g₂ t) (Ioi (0 : ℝ))) :
    laplaceResolventScalar lam (fun t ↦ g₁ t + g₂ t) =
      laplaceResolventScalar lam g₁ + laplaceResolventScalar lam g₂ := by
  simp only [laplaceResolventScalar_def, mul_add]
  exact integral_add hg₁ hg₂

/-- Homogeneity of the scalar Laplace resolvent under constant scalar multiplication. -/
theorem laplaceResolventScalar_const_mul (lam c : ℝ) (g : ℝ → ℝ) :
    laplaceResolventScalar lam (fun t ↦ c * g t) = c * laplaceResolventScalar lam g := by
  simp only [laplaceResolventScalar_def]
  have h : (fun t ↦ Real.exp (-(lam * t)) * (c * g t)) =
      fun t ↦ c * (Real.exp (-(lam * t)) * g t) := funext fun t ↦ by ring
  rw [h, integral_const_mul]

/-- Expectation against `expMeasure lam` (`0 < lam`) equals `lam * laplaceResolventScalar lam g`. -/
theorem integral_expMeasure_eq_mul_laplaceResolventScalar {lam : ℝ} (hlam : 0 < lam)
    (g : ℝ → ℝ) :
    ∫ t, g t ∂(expMeasure lam) = lam * laplaceResolventScalar lam g := by
  rw [integral_expMeasure_eq_integral_Ioi hlam, laplaceResolventScalar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  ring

/-- For `0 < lam`, `laplaceResolventScalar lam g = lam⁻¹ * ∫ t, g t ∂(expMeasure lam)`. -/
theorem laplaceResolventScalar_eq_inv_mul_integral_expMeasure {lam : ℝ} (hlam : 0 < lam)
    (g : ℝ → ℝ) :
    laplaceResolventScalar lam g = lam⁻¹ * ∫ t, g t ∂(expMeasure lam) := by
  rw [integral_expMeasure_eq_mul_laplaceResolventScalar hlam, inv_mul_cancel_left₀ hlam.ne']

/-- For `0 < lam`, the scalar Laplace resolvent of the constant function `c` equals `c / lam`. -/
theorem laplaceResolventScalar_const {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    laplaceResolventScalar lam (fun _ : ℝ ↦ c) = c / lam := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [laplaceResolventScalar_eq_inv_mul_integral_expMeasure hlam, integral_const, smul_eq_mul,
    probReal_univ, one_mul, div_eq_inv_mul, mul_comm]

/-- Nonnegativity of `laplaceResolventScalar` for trajectories nonnegative on `(0, ∞)`. -/
theorem laplaceResolventScalar_nonneg {lam : ℝ} {g : ℝ → ℝ} (hg : ∀ t > 0, 0 ≤ g t) :
    0 ≤ laplaceResolventScalar lam g := by
  rw [laplaceResolventScalar_def]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (hg t ht)

private lemma integrable_expMeasure_of_bounded_Ioi {lam M : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hbdd : ∀ t > 0, |g t| ≤ M) :
    Integrable g (expMeasure lam) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  refine (integrable_expMeasure_iff_integrableOn_Ioi hlam g).mpr ?_
  have hdom : IntegrableOn (fun t ↦ (lam * Real.exp (-(lam * t))) • M) (Ioi (0 : ℝ)) :=
    (integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ M)).mp (integrable_const M)
  have hsm : AEStronglyMeasurable (fun t ↦ (lam * Real.exp (-(lam * t))) • g t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((by fun_prop : Measurable fun t ↦ lam * Real.exp (-(lam * t))).aestronglyMeasurable).smul hm
  refine hdom.mono' hsm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
    abs_of_pos (mul_pos hlam (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left (hbdd t ht) (mul_nonneg hlam.le (Real.exp_pos _).le)

/-- Uniform bound on `|laplaceResolventScalar lam g|` for bounded trajectories when `0 < lam`. -/
theorem abs_laplaceResolventScalar_le {lam M : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hbdd : ∀ t > 0, |g t| ≤ M) :
    |laplaceResolventScalar lam g| ≤ M / lam := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hint_g : Integrable g (expMeasure lam) :=
    integrable_expMeasure_of_bounded_Ioi hlam hm hbdd
  rw [laplaceResolventScalar_eq_inv_mul_integral_expMeasure hlam, abs_mul,
    abs_of_pos (inv_pos.mpr hlam), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam.le)
  calc |∫ t, g t ∂(expMeasure lam)|
      ≤ ∫ t, ‖g t‖ ∂(expMeasure lam) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, M ∂(expMeasure lam) := by
        refine integral_mono_ae hint_g.norm (integrable_const M) ?_
        filter_upwards [ae_pos_expMeasure lam] with t ht
        rw [Real.norm_eq_abs]
        exact hbdd t ht
    _ = M := by simp

/-- **Fubini Laplace Integration-by-Parts Identity (Ioc form)**: for `0 < lam` and an
exponentially weighted integrable measurable observable `g`, the expectation of
`∫ s in Ioc 0 t, g s` at an independent exponential time `t ~ expMeasure lam` equals
`laplaceResolventScalar lam g`. -/
theorem integral_expMeasure_Ioc_integral_eq_laplaceResolventScalar {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hint : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * |g s|) (Ioi (0 : ℝ))) :
    ∫ t, (∫ s in Ioc (0 : ℝ) t, g s) ∂(expMeasure lam) = laplaceResolventScalar lam g := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let μ : Measure ℝ := expMeasure lam
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S_tri := measurableSet_le measurable_snd measurable_fst
  let H : ℝ × ℝ → ℝ := S_tri.indicator (fun p : ℝ × ℝ ↦ g p.2)
  have hH_meas : AEStronglyMeasurable H (μ.prod ν) :=
    (hm.comp_snd (μ := μ)).indicator hS_meas
  have hH_int : Integrable H (μ.prod ν) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hslice : (fun t ↦ H (t, s)) = (Ici s).indicator (fun _ ↦ g s) := by
        ext t
        dsimp only [H, S_tri]
        by_cases hst : s ≤ t <;> simp [hst]
      rw [hslice]
      exact (integrable_const (g s)).indicator measurableSet_Ici
    · have hnorm_eq : ∀ᵐ s ∂ν, (∫ t, ‖H (t, s)‖ ∂μ) = Real.exp (-(lam * s)) * |g s| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hslice : (fun t ↦ ‖H (t, s)‖) = (Ici s).indicator (fun _ ↦ |g s|) := by
          ext t
          dsimp only [H, S_tri]
          by_cases hst : s ≤ t <;> simp [hst, Real.norm_eq_abs]
        rw [hslice, integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
          Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := μ) (a := s)).symm, ← Measure.real,
          measureReal_Ioi_expMeasure hlam s, ite_eq_left_iff.mpr fun hnot ↦ absurd hs.le hnot]
      exact hint.congr (hnorm_eq.mono fun s hs ↦ hs.symm)
  have h_left : ∀ t : ℝ, (∫ s in Ioc (0 : ℝ) t, g s) = ∫ s, H (t, s) ∂ν := by
    intro t
    have h_ioc : (∫ s in Ioc (0 : ℝ) t, g s) =
        ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) t).indicator g s := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    rw [h_ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [H, S_tri]
    by_cases hst : s ≤ t <;> simp [hs, hst]
  have h_right : ∀ᵐ s ∂ν, (∫ t, H (t, s) ∂μ) = Real.exp (-(lam * s)) * g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hslice : (fun t ↦ H (t, s)) = (Ici s).indicator (fun _ ↦ g s) := by
      ext t
      dsimp only [H, S_tri]
      by_cases hst : s ≤ t <;> simp [hst]
    rw [hslice, integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
      Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := μ) (a := s)).symm, ← Measure.real,
      measureReal_Ioi_expMeasure hlam s, ite_eq_left_iff.mpr fun hnot ↦ absurd hs.le hnot]
  calc ∫ t, (∫ s in Ioc (0 : ℝ) t, g s) ∂μ
      = ∫ t, (∫ s, H (t, s) ∂ν) ∂μ := by simp_rw [h_left]
    _ = ∫ p, H p ∂(μ.prod ν) := (integral_prod H hH_int).symm
    _ = ∫ s, (∫ t, H (t, s) ∂μ) ∂ν := integral_prod_symm H hH_int
    _ = ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * g s := integral_congr_ae h_right
    _ = laplaceResolventScalar lam g := rfl

/-- **Fubini Laplace Integration-by-Parts Identity (interval-integral form)**: for `0 < lam`
and an exponentially weighted integrable measurable observable `g`,
`∫ t, (∫ s in (0 : ℝ)..t, g s) ∂(expMeasure lam) = laplaceResolventScalar lam g`. -/
theorem integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hint : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * |g s|) (Ioi (0 : ℝ))) :
    ∫ t, (∫ s in (0 : ℝ)..t, g s) ∂(expMeasure lam) = laplaceResolventScalar lam g := by
  have hae : ∀ᵐ t ∂(expMeasure lam), (∫ s in (0 : ℝ)..t, g s) = ∫ s in Ioc (0 : ℝ) t, g s := by
    filter_upwards [ae_pos_expMeasure lam] with t ht
    exact intervalIntegral.integral_of_le ht.le
  rw [integral_congr_ae hae]
  exact integral_expMeasure_Ioc_integral_eq_laplaceResolventScalar hlam hm hint

/-- Bounded-observable specialization of
`integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar`. -/
theorem integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar_of_bounded
    {lam M : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hbdd : ∀ s > 0, |g s| ≤ M) :
    ∫ t, (∫ s in (0 : ℝ)..t, g s) ∂(expMeasure lam) = laplaceResolventScalar lam g := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hint : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) * |g s|) (Ioi (0 : ℝ)) := by
    have h1 := (integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)
    have h2 : IntegrableOn (fun s ↦ M * lam⁻¹ * ((lam * Real.exp (-(lam * s))) • (1 : ℝ)))
        (Ioi (0 : ℝ)) := h1.const_mul (M * lam⁻¹)
    have hsm : AEStronglyMeasurable (fun s ↦ Real.exp (-(lam * s)) * |g s|)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((by fun_prop : Measurable fun s ↦ Real.exp (-(lam * s))).aestronglyMeasurable).mul hm.norm
    refine h2.mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, smul_eq_mul, mul_one]
    have hcoeff : M * lam⁻¹ * (lam * Real.exp (-(lam * s))) = Real.exp (-(lam * s)) * M := by
      field_simp [hlam.ne']
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (hbdd s hs) (Real.exp_pos _).le
  exact integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar hlam hm hint

end ScalarResolvent

/-! ### 2. Continuous-Time Markov Semigroup Resolvent and Exponential Stopping -/

section SemigroupResolvent

variable {S : Type*} [MeasurableSpace S]

/-- **Continuous-time Markov semigroup resolvent** of `f : S → ℝ` at rate `lam : ℝ`:
`semigroupResolventFun P lam f x` integrates `Real.exp (-(lam * t)) * ∫ y, f y ∂(P t x)`
over `t ∈ Ioi (0 : ℝ)`. -/
@[expose] def semigroupResolventFun (P : ℝ → Kernel S S) (lam : ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (∫ y, f y ∂(P t x))

/-- Definitional unfolding of `ProbabilityTheory.semigroupResolventFun`. -/
theorem semigroupResolventFun_def (P : ℝ → Kernel S S) (lam : ℝ) (f : S → ℝ) :
    semigroupResolventFun P lam f =
      fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (∫ y, f y ∂(P t x)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.semigroupResolventFun`. -/
theorem semigroupResolventFun_apply (P : ℝ → Kernel S S) (lam : ℝ) (f : S → ℝ) (x : S) :
    semigroupResolventFun P lam f x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (∫ y, f y ∂(P t x)) := rfl

/-- Representation of `semigroupResolventFun` in terms of `laplaceResolventScalar`. -/
theorem semigroupResolventFun_eq_laplaceResolventScalar (P : ℝ → Kernel S S) (lam : ℝ)
    (f : S → ℝ) (x : S) :
    semigroupResolventFun P lam f x =
      laplaceResolventScalar lam (fun t ↦ ∫ y, f y ∂(P t x)) := rfl

/-- Representation of `semigroupResolventFun` as an `expMeasure lam` integral for `0 < lam`. -/
theorem semigroupResolventFun_eq_inv_mul_integral_expMeasure (P : ℝ → Kernel S S) {lam : ℝ}
    (hlam : 0 < lam) (f : S → ℝ) (x : S) :
    semigroupResolventFun P lam f x =
      lam⁻¹ * ∫ t, (∫ y, f y ∂(P t x)) ∂(expMeasure lam) :=
  laplaceResolventScalar_eq_inv_mul_integral_expMeasure hlam _

/-- The semigroup resolvent of the zero observable vanishes. -/
@[simp]
theorem semigroupResolventFun_zero (P : ℝ → Kernel S S) (lam : ℝ) (x : S) :
    semigroupResolventFun P lam (fun _ : S ↦ (0 : ℝ)) x = 0 := by
  simp [semigroupResolventFun_apply]

/-- Additivity of `semigroupResolventFun` for bounded measurable observables under a Markov
semigroup when `0 < lam`. -/
theorem semigroupResolventFun_add {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P) {lam : ℝ}
    (hlam : 0 < lam) {f₁ f₂ : S → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hbdd₁ : ∃ M₁, ∀ y, |f₁ y| ≤ M₁) (hbdd₂ : ∃ M₂, ∀ y, |f₂ y| ≤ M₂) (x : S)
    (hm₁ : AEStronglyMeasurable (fun t ↦ ∫ y, f₁ y ∂(P t x)) (volume.restrict (Ioi (0 : ℝ))))
    (hm₂ : AEStronglyMeasurable (fun t ↦ ∫ y, f₂ y ∂(P t x)) (volume.restrict (Ioi (0 : ℝ)))) :
    semigroupResolventFun P lam (fun y ↦ f₁ y + f₂ y) x =
      semigroupResolventFun P lam f₁ x + semigroupResolventFun P lam f₂ x := by
  obtain ⟨M₁, hM₁⟩ := hbdd₁
  obtain ⟨M₂, hM₂⟩ := hbdd₂
  have hpoint : ∀ t > 0, (∫ y, (f₁ y + f₂ y) ∂(P t x)) =
      (∫ y, f₁ y ∂(P t x)) + ∫ y, f₂ y ∂(P t x) := fun t ht ↦ by
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
    refine integral_add ?_ ?_
    · exact Integrable.of_bound hf₁.aestronglyMeasurable M₁ (ae_of_all _ hM₁)
    · exact Integrable.of_bound hf₂.aestronglyMeasurable M₂ (ae_of_all _ hM₂)
  have hint₁ : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ y, f₁ y ∂(P t x)) (Ioi (0 : ℝ)) := by
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have hg1 := integrable_expMeasure_of_bounded_Ioi hlam hm₁ fun t ht ↦ by
      have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
      calc |∫ y, f₁ y ∂(P t x)| ≤ ∫ y, ‖f₁ y‖ ∂(P t x) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : S, M₁ ∂(P t x) :=
            integral_mono (Integrable.of_bound hf₁.aestronglyMeasurable M₁ (ae_of_all _ hM₁)).norm
              (integrable_const M₁) hM₁
        _ = M₁ := by simp
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam _).mp hg1).const_mul lam⁻¹
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul]; field_simp [hlam.ne']
  have hint₂ : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ y, f₂ y ∂(P t x)) (Ioi (0 : ℝ)) := by
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have hg2 := integrable_expMeasure_of_bounded_Ioi hlam hm₂ fun t ht ↦ by
      have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
      calc |∫ y, f₂ y ∂(P t x)| ≤ ∫ y, ‖f₂ y‖ ∂(P t x) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : S, M₂ ∂(P t x) :=
            integral_mono (Integrable.of_bound hf₂.aestronglyMeasurable M₂ (ae_of_all _ hM₂)).norm
              (integrable_const M₂) hM₂
        _ = M₂ := by simp
    have h2 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam _).mp hg2).const_mul lam⁻¹
    refine IntegrableOn.congr_fun h2 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul]; field_simp [hlam.ne']
  rw [semigroupResolventFun_eq_laplaceResolventScalar,
    semigroupResolventFun_eq_laplaceResolventScalar,
    semigroupResolventFun_eq_laplaceResolventScalar,
    ← laplaceResolventScalar_add hint₁ hint₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp only
  rw [hpoint t ht]

/-- Homogeneity of `semigroupResolventFun` under constant scalar multiplication of `f`. -/
theorem semigroupResolventFun_const_mul (P : ℝ → Kernel S S) (lam c : ℝ) (f : S → ℝ) (x : S) :
    semigroupResolventFun P lam (fun y ↦ c * f y) x = c * semigroupResolventFun P lam f x := by
  simp only [semigroupResolventFun_eq_laplaceResolventScalar, integral_const_mul]
  exact laplaceResolventScalar_const_mul lam c _

/-- For `0 < lam` and a Markov semigroup `P`, the resolvent of a constant function `c` is
`c / lam`. -/
theorem semigroupResolventFun_const {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P) {lam : ℝ}
    (hlam : 0 < lam) (c : ℝ) (x : S) :
    semigroupResolventFun P lam (fun _ : S ↦ c) x = c / lam := by
  rw [semigroupResolventFun_eq_laplaceResolventScalar, ← laplaceResolventScalar_const hlam c]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
  simp

/-- Nonnegativity of `semigroupResolventFun` for pointwise nonnegative observables. -/
theorem semigroupResolventFun_nonneg (P : ℝ → Kernel S S) (lam : ℝ) {f : S → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : S) :
    0 ≤ semigroupResolventFun P lam f x :=
  laplaceResolventScalar_nonneg fun _ _ ↦ integral_nonneg hf

/-- Uniform bound `|semigroupResolventFun P lam f x| ≤ M / lam` for bounded measurable `f` when
`0 < lam`. -/
theorem abs_semigroupResolventFun_le {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P) {lam M : ℝ}
    (hlam : 0 < lam) {f : S → ℝ} (hf : Measurable f) (hbdd : ∀ y, |f y| ≤ M) (x : S)
    (hm : AEStronglyMeasurable (fun t ↦ ∫ y, f y ∂(P t x)) (volume.restrict (Ioi (0 : ℝ)))) :
    |semigroupResolventFun P lam f x| ≤ M / lam := by
  refine abs_laplaceResolventScalar_le hlam hm fun t ht ↦ ?_
  have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
  calc |∫ y, f y ∂(P t x)|
      ≤ ∫ y, ‖f y‖ ∂(P t x) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : S, M ∂(P t x) :=
        integral_mono (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbdd)).norm
          (integrable_const M) hbdd
    _ = M := by simp

private lemma integrable_prod_expMeasure_semigroup {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {lam M : ℝ} (hlam : 0 < lam)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∀ y, |f y| ≤ M)
    (hm : Measurable (fun p : ℝ × S ↦ ∫ y, f y ∂(P p.1 p.2))) :
    Integrable (fun p : S × ℝ ↦ ∫ y, f y ∂(P p.2 p.1)) (μ₀.prod (expMeasure lam)) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hm' : Measurable (fun p : S × ℝ ↦ ∫ y, f y ∂(P p.2 p.1)) := hm.comp measurable_swap
  refine Integrable.of_bound hm'.aestronglyMeasurable M ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ₀)
    (ν := expMeasure lam)).ae (ae_pos_expMeasure lam)] with p (hp : 0 < p.2)
  have : IsMarkovKernel (P p.2) := hP.isMarkovKernel hp.le
  rw [Real.norm_eq_abs]
  calc |∫ y, f y ∂(P p.2 p.1)|
      ≤ ∫ y, ‖f y‖ ∂(P p.2 p.1) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : S, M ∂(P p.2 p.1) :=
        integral_mono (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbdd)).norm
          (integrable_const M) hbdd
    _ = M := by simp

/-- **Initial-Distribution Exponential Stopping Identity (product form)**: for a finite initial
measure `μ₀` and an independent exponential random time `τ ~ expMeasure lam` (`0 < lam`),
`∫ p : S × ℝ, (∫ y, f y ∂(P p.2 p.1)) ∂(μ₀.prod (expMeasure lam)) =`
`lam * ∫ x, semigroupResolventFun P lam f x ∂μ₀`. -/
theorem integral_prod_expMeasure_semigroup {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {lam : ℝ} (hlam : 0 < lam)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (hm : Measurable (fun p : ℝ × S ↦ ∫ y, f y ∂(P p.1 p.2))) :
    ∫ p : S × ℝ, (∫ y, f y ∂(P p.2 p.1)) ∂(μ₀.prod (expMeasure lam)) =
      lam * ∫ x, semigroupResolventFun P lam f x ∂μ₀ := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  have hint := integrable_prod_expMeasure_semigroup hP (μ₀ := μ₀) hlam hf hM hm
  rw [integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  exact integral_expMeasure_eq_mul_laplaceResolventScalar hlam _

/-- **Initial-Distribution Exponential Stopping Identity (iterated form)**: for `0 < lam`,
`∫ t, (∫ x, (∫ y, f y ∂(P t x)) ∂μ₀) ∂(expMeasure lam) =`
`lam * ∫ x, semigroupResolventFun P lam f x ∂μ₀`. -/
theorem integral_expMeasure_integral_semigroup {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {lam : ℝ} (hlam : 0 < lam)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (hm : Measurable (fun p : ℝ × S ↦ ∫ y, f y ∂(P p.1 p.2))) :
    ∫ t, (∫ x, (∫ y, f y ∂(P t x)) ∂μ₀) ∂(expMeasure lam) =
      lam * ∫ x, semigroupResolventFun P lam f x ∂μ₀ := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  have hint := integrable_prod_expMeasure_semigroup hP (μ₀ := μ₀) hlam hf hM hm
  rw [← integral_prod_symm _ hint]
  exact integral_prod_expMeasure_semigroup hP hlam hf ⟨M, hM⟩ hm

/-- **Invariant-measure resolvent identity**: if `π` is an invariant finite measure for `P`
and `0 < lam`, then `∫ x, semigroupResolventFun P lam f x ∂π = (∫ x, f x ∂π) / lam`. -/
theorem integral_semigroupResolventFun_invariant {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {π : Measure S} [IsFiniteMeasure π] (hinv : ∀ t ≥ 0, (P t).Invariant π)
    {lam : ℝ} (hlam : 0 < lam) {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (hm : Measurable (fun p : ℝ × S ↦ ∫ y, f y ∂(P p.1 p.2))) :
    ∫ x, semigroupResolventFun P lam f x ∂π = (∫ x, f x ∂π) / lam := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  have hmul : lam * ∫ x, semigroupResolventFun P lam f x ∂π = ∫ x, f x ∂π := by
    rw [← integral_expMeasure_integral_semigroup hP hlam hf ⟨M, hM⟩ hm]
    have hae : ∀ᵐ t ∂(expMeasure lam), (∫ x, (∫ y, f y ∂(P t x)) ∂π) = ∫ x, f x ∂π := by
      filter_upwards [ae_pos_expMeasure lam] with t ht
      have : IsMarkovKernel (P t) := hP.isMarkovKernel ht.le
      have hf_comp : Integrable f ((P t) ∘ₘ π) := by
        rw [(hinv t ht.le).def]
        exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
      have hcomp : (P t) ∘ₘ π = ((P t) ∘ₖ Kernel.const Unit π) () :=
        Measure.comp_eq_comp_const_apply
      have h1 : ∫ x, (∫ y, f y ∂(P t x)) ∂π = ∫ y, f y ∂((P t) ∘ₘ π) := by
        rw [hcomp] at hf_comp ⊢
        simpa only [Kernel.const_apply] using (Kernel.integral_comp hf_comp).symm
      rw [h1, (hinv t ht.le).def]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [div_eq_inv_mul, ← hmul, inv_mul_cancel_left₀ hlam.ne']

/-- **Continuous-path exponential stopping corollary**: for a measurable family `P_path` of
probability measures on `C(ℝ≥0, S)` with jointly measurable evaluation `(t, ω) ↦ ω t.toNNReal`
and an initial finite measure `μ₀`, evaluating a bounded measurable observable `f` along `ω(τ)` at
an independent exponential time `τ ~ expMeasure lam` (`0 < lam`) equals `lam` times the
`μ₀`-integral of the pathwise Laplace resolvent. -/
theorem integral_prod_expMeasure_pathLaw [TopologicalSpace S]
    [MeasurableSpace C(ℝ≥0, S)]
    {P_path : S → Measure C(ℝ≥0, S)} (hprob : ∀ x, IsProbabilityMeasure (P_path x))
    (hmeas_P : Measurable P_path)
    (heval : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦ p.2 p.1.toNNReal))
    {μ₀ : Measure S} [IsFiniteMeasure μ₀]
    {lam : ℝ} (hlam : 0 < lam) {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M) :
    ∫ p : S × ℝ, (∫ ω, f (ω p.2.toNNReal) ∂(P_path p.1)) ∂(μ₀.prod (expMeasure lam)) =
      lam * ∫ x, laplaceResolventScalar lam (fun t ↦ ∫ ω, f (ω t.toNNReal) ∂(P_path x)) ∂μ₀ := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  let κ : Kernel (S × ℝ) C(ℝ≥0, S) := ⟨fun p ↦ P_path p.1, hmeas_P.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ hprob p.1⟩
  let G : (S × ℝ) × C(ℝ≥0, S) → ℝ := fun q ↦ f (q.2 q.1.2.toNNReal)
  have hG : Measurable G := hf.comp (heval.comp (measurable_fst.snd.prodMk measurable_snd))
  have hΦ_meas : Measurable (fun p : S × ℝ ↦ ∫ ω, f (ω p.2.toNNReal) ∂(P_path p.1)) :=
    (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hΦ_int : Integrable (fun p : S × ℝ ↦ ∫ ω, f (ω p.2.toNNReal) ∂(P_path p.1))
      (μ₀.prod (expMeasure lam)) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable M (ae_of_all _ fun p ↦ ?_)
    have := hprob p.1
    rw [Real.norm_eq_abs]
    have hω_meas : Measurable (fun ω : C(ℝ≥0, S) ↦ f (ω p.2.toNNReal)) :=
      hf.comp (heval.comp (measurable_const.prodMk measurable_id))
    calc |∫ ω, f (ω p.2.toNNReal) ∂(P_path p.1)|
        ≤ ∫ ω, ‖f (ω p.2.toNNReal)‖ ∂(P_path p.1) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : C(ℝ≥0, S), M ∂(P_path p.1) :=
          integral_mono (Integrable.of_bound hω_meas.aestronglyMeasurable M
            (ae_of_all _ fun ω ↦ hM (ω p.2.toNNReal))).norm
            (integrable_const M) fun ω ↦ hM (ω p.2.toNNReal)
      _ = M := by simp
  rw [integral_prod _ hΦ_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  exact integral_expMeasure_eq_mul_laplaceResolventScalar hlam _

end SemigroupResolvent

/-! ### 3. Exponentially-Switched Markov Semigroups and Stationary Limit -/

section SwitchedSemigroup

variable {S : Type*} [MeasurableSpace S]

/-- **Switched Markov semigroup marginal expectation**: starting from initial distribution `μ₀`,
the system evolves under semigroup `P₁` until an independent exponential switching time
`τ ~ expMeasure lam`, and thereafter evolves under semigroup `P₂`. At deterministic time `t`, the
expected value of `f` is
`e^{-lam * t} E_{μ₀}[P₁(t) f] + ∫₀ᵗ lam e^{-lam * s} E_{μ₀}[P₁(s) P₂(t - s) f] ds`. -/
@[expose] def switchedSemigroupExpectation (P₁ P₂ : ℝ → Kernel S S) (μ₀ : Measure S)
    (lam : ℝ) (f : S → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(lam * t)) * (∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀) +
    ∫ s in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * s))) *
      (∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀)

/-- Definitional unfolding of `ProbabilityTheory.switchedSemigroupExpectation`. -/
theorem switchedSemigroupExpectation_def (P₁ P₂ : ℝ → Kernel S S) (μ₀ : Measure S)
    (lam : ℝ) (f : S → ℝ) :
    switchedSemigroupExpectation P₁ P₂ μ₀ lam f = fun t ↦
      Real.exp (-(lam * t)) * (∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀) +
        ∫ s in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * s))) *
          (∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.switchedSemigroupExpectation`. -/
@[simp, grind =]
theorem switchedSemigroupExpectation_apply (P₁ P₂ : ℝ → Kernel S S) (μ₀ : Measure S)
    (lam : ℝ) (f : S → ℝ) (t : ℝ) :
    switchedSemigroupExpectation P₁ P₂ μ₀ lam f t =
      Real.exp (-(lam * t)) * (∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀) +
        ∫ s in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * s))) *
          (∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀) := rfl

/-- At time `t = 0`, if `P₁ 0 = Kernel.id`, the switched semigroup expectation reduces to the
initial expectation `∫ x, f x ∂μ₀`. -/
theorem switchedSemigroupExpectation_zero {P₁ : ℝ → Kernel S S} (P₂ : ℝ → Kernel S S)
    (hP₁_zero : P₁ 0 = Kernel.id) (μ₀ : Measure S) (lam : ℝ) {f : S → ℝ} (hf : Measurable f) :
    switchedSemigroupExpectation P₁ P₂ μ₀ lam f 0 = ∫ x, f x ∂μ₀ := by
  simp only [switchedSemigroupExpectation_apply, mul_zero, neg_zero, Real.exp_zero, one_mul,
    Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, hP₁_zero, Kernel.id_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact integral_dirac' f x hf.stronglyMeasurable

/-- **Exponential-switching integral representation**: for `0 < lam` and `0 ≤ t`,
`switchedSemigroupExpectation P₁ P₂ μ₀ lam f t` equals the expectation with respect to
`τ ~ expMeasure lam` of the conditional post-switch trajectory expectation. -/
theorem switchedSemigroupExpectation_eq_integral_expMeasure {P₁ P₂ : ℝ → Kernel S S}
    (hP₁ : IsMarkovSemigroup P₁) (hP₂ : IsMarkovSemigroup P₂)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (hm : AEStronglyMeasurable
      (fun s ↦ ∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀)
      (volume.restrict (Ioc (0 : ℝ) t))) :
    switchedSemigroupExpectation P₁ P₂ μ₀ lam f t =
      ∫ τ, (if t ≤ τ then ∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀
        else ∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - τ) z)) ∂(P₁ τ x)) ∂μ₀) ∂(expMeasure lam) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  let A : ℝ := ∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀
  let B : ℝ → ℝ := fun s ↦ ∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀
  have hB_bdd : ∀ s ∈ Ioc (0 : ℝ) t, |B s| ≤ μ₀.real univ * |M| := fun s hs ↦ by
    have : IsMarkovKernel (P₁ s) := hP₁.isMarkovKernel hs.1.le
    have : IsMarkovKernel (P₂ (t - s)) := hP₂.isMarkovKernel (sub_nonneg.mpr hs.2)
    have hM' : ∀ y, |f y| ≤ |M| := fun y ↦ (hM y).trans (le_abs_self M)
    have h1 : ∀ z, |∫ y, f y ∂(P₂ (t - s) z)| ≤ |M| := fun z ↦
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')).norm
          (integrable_const |M|) hM').trans_eq (by simp)
    have h2 : ∀ x, |∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)| ≤ |M| := fun x ↦
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (Integrable.of_bound
          (hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).aestronglyMeasurable |M|
          (ae_of_all _ h1)).norm (integrable_const |M|) h1).trans_eq (by simp)
    exact (abs_integral_le_integral_abs).trans <|
      (integral_mono (Integrable.of_bound
        ((hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).integral_kernel
          (κ := P₁ s)).aestronglyMeasurable |M| (ae_of_all _ h2)).norm
        (integrable_const |M|) h2).trans_eq (by simp)
  have h_Ioc_int : IntegrableOn (fun τ ↦ (lam * Real.exp (-(lam * τ))) * B τ) (Ioc (0 : ℝ) t) := by
    have hdom : IntegrableOn (fun τ ↦ (lam * Real.exp (-(lam * τ))) * (μ₀.real univ * |M|))
        (Ioc (0 : ℝ) t) := by
      have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
        (integrable_const 1)).mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi (0 : ℝ))
      have h2 := h1.mul_const (μ₀.real univ * |M|)
      refine IntegrableOn.congr_fun h2 (fun τ _ ↦ ?_) measurableSet_Ioc
      rw [smul_eq_mul, mul_one]
    have hsm : AEStronglyMeasurable (fun τ ↦ (lam * Real.exp (-(lam * τ))) * B τ)
        (volume.restrict (Ioc (0 : ℝ) t)) :=
      ((by fun_prop : Measurable fun τ ↦ lam * Real.exp (-(lam * τ))).aestronglyMeasurable).mul hm
    refine hdom.mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hlam (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left (hB_bdd τ hτ) (mul_nonneg hlam.le (Real.exp_pos _).le)
  have h_Ioi_int : IntegrableOn (fun τ ↦ (lam * Real.exp (-(lam * τ))) * A) (Ioi t) := by
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).mono_set (Ioi_subset_Ioi ht)
    have h2 := h1.mul_const A
    refine IntegrableOn.congr_fun h2 (fun τ _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_one]
  have h_Ioc_eq : (∫ τ in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * τ))) *
      (if t ≤ τ then A else B τ)) = ∫ τ in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * τ))) * B τ := by
    have hae : Ioo (0 : ℝ) t =ᵐ[volume] Ioc (0 : ℝ) t := Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set hae]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hτ.2)]
  have h_Ioi_eq : (∫ τ in Ioi t, (lam * Real.exp (-(lam * τ))) *
      (if t ≤ τ then A else B τ)) = Real.exp (-(lam * t)) * A := by
    have h1 : (∫ τ in Ioi t, (lam * Real.exp (-(lam * τ))) * (if t ≤ τ then A else B τ)) =
        ∫ τ in Ioi t, (lam * Real.exp (-(lam * τ))) * A := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : t < τ) ↦ ?_
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hτ.le hnot]
    rw [h1, integral_mul_const]
    congr 1
    have hind : (∫ τ in Ioi (0 : ℝ),
        (lam * Real.exp (-(lam * τ))) • (Ioi t).indicator (fun _ ↦ (1 : ℝ)) τ) =
        ∫ τ in Ioi t, lam * Real.exp (-(lam * τ)) := by
      have h_pull : (∫ τ in Ioi (0 : ℝ),
          (lam * Real.exp (-(lam * τ))) • (Ioi t).indicator (fun _ ↦ (1 : ℝ)) τ) =
          ∫ τ in Ioi (0 : ℝ), (Ioi t).indicator (fun τ ↦ lam * Real.exp (-(lam * τ))) τ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        dsimp only [Set.indicator]
        split_ifs <;> simp [smul_eq_mul]
      rw [h_pull, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht)]
    rw [← hind, ← integral_expMeasure_eq_integral_Ioi hlam,
      integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      measureReal_Ioi_expMeasure hlam t, ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]
  have h_Ioc_int' : IntegrableOn (fun τ ↦ (lam * Real.exp (-(lam * τ))) *
      (if t ≤ τ then A else B τ)) (Ioc (0 : ℝ) t) := by
    have hae : Ioo (0 : ℝ) t =ᵐ[volume] Ioc (0 : ℝ) t := Ioo_ae_eq_Ioc
    rw [IntegrableOn, ← Measure.restrict_congr_set hae] at h_Ioc_int ⊢
    refine IntegrableOn.congr_fun h_Ioc_int (fun τ hτ ↦ ?_) measurableSet_Ioo
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hτ.2)]
  have h_Ioi_int' : IntegrableOn (fun τ ↦ (lam * Real.exp (-(lam * τ))) *
      (if t ≤ τ then A else B τ)) (Ioi t) := by
    refine IntegrableOn.congr_fun h_Ioi_int (fun τ (hτ : t < τ) ↦ ?_) measurableSet_Ioi
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hτ.le hnot]
  have hsmul_eq : (∫ τ in Ioi (0 : ℝ), (lam * Real.exp (-(lam * τ))) •
      (if t ≤ τ then A else B τ)) =
      ∫ τ in Ioi (0 : ℝ), (lam * Real.exp (-(lam * τ))) * (if t ≤ τ then A else B τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [smul_eq_mul]
  rw [integral_expMeasure_eq_integral_Ioi hlam, hsmul_eq, ← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_Ioc_int' h_Ioi_int',
    h_Ioc_eq, h_Ioi_eq, switchedSemigroupExpectation_apply, add_comm]

/-- **Stationary limit of exponentially-switched Markov semigroups**: if `0 < lam`, `μ₀` is a
probability measure, `f` is bounded measurable, and the post-switch semigroup `P₂` is ergodic
with asymptotic expectation `f_bar` (`∫ y, f y ∂(P₂ u z) → f_bar` as `u → ∞` for every `z : S`),
then `switchedSemigroupExpectation P₁ P₂ μ₀ lam f t → f_bar` as `t → ∞`. -/
theorem tendsto_switchedSemigroupExpectation_atTop {P₁ P₂ : ℝ → Kernel S S}
    (hP₁ : IsMarkovSemigroup P₁) (hP₂ : IsMarkovSemigroup P₂)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {lam : ℝ} (hlam : 0 < lam)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (hm : ∀ t ≥ 0, AEStronglyMeasurable
      (fun s ↦ ∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀)
      (volume.restrict (Ioi (0 : ℝ))))
    {f_bar : ℝ} (herg : ∀ z : S, Tendsto (fun u ↦ ∫ y, f y ∂(P₂ u z)) atTop (𝓝 f_bar)) :
    Tendsto (switchedSemigroupExpectation P₁ P₂ μ₀ lam f) atTop (𝓝 f_bar) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ y, |f y| ≤ |M| := fun y ↦ (hM y).trans (le_abs_self M)
  let A : ℝ → ℝ := fun t ↦ ∫ x, (∫ y, f y ∂(P₁ t x)) ∂μ₀
  let g : ℝ → ℝ → ℝ := fun t s ↦ ∫ x, (∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) ∂μ₀
  have hA_bdd : ∀ t ≥ 0, |A t| ≤ |M| := fun t ht ↦ by
    have : IsMarkovKernel (P₁ t) := hP₁.isMarkovKernel ht
    have h1 : ∀ x, |∫ y, f y ∂(P₁ t x)| ≤ |M| := fun x ↦
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')).norm
          (integrable_const |M|) hM').trans_eq (by simp)
    exact (abs_integral_le_integral_abs).trans <|
      (integral_mono (Integrable.of_bound
        (hf.stronglyMeasurable.integral_kernel (κ := P₁ t)).aestronglyMeasurable |M|
        (ae_of_all _ h1)).norm (integrable_const |M|) h1).trans_eq (by simp)
  have hg_bdd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → |g t s| ≤ |M| := fun t s hs hst ↦ by
    have : IsMarkovKernel (P₁ s) := hP₁.isMarkovKernel hs
    have : IsMarkovKernel (P₂ (t - s)) := hP₂.isMarkovKernel (sub_nonneg.mpr hst)
    have h1 : ∀ z, |∫ y, f y ∂(P₂ (t - s) z)| ≤ |M| := fun z ↦
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')).norm
          (integrable_const |M|) hM').trans_eq (by simp)
    have h2 : ∀ x, |∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)| ≤ |M| := fun x ↦
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (Integrable.of_bound
          (hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).aestronglyMeasurable |M|
          (ae_of_all _ h1)).norm (integrable_const |M|) h1).trans_eq (by simp)
    exact (abs_integral_le_integral_abs).trans <|
      (integral_mono (Integrable.of_bound
        ((hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).integral_kernel
          (κ := P₁ s)).aestronglyMeasurable |M| (ae_of_all _ h2)).norm
        (integrable_const |M|) h2).trans_eq (by simp)
  have hterm1 : Tendsto (fun t ↦ Real.exp (-(lam * t)) * A t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun t ↦ Real.exp (-(lam * t)) * |M|) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t ↦ Real.exp (-(lam * t))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
        have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hlin
        refine hcomp.congr fun t ↦ ?_
        ring_nf
      simpa using hexp.mul_const |M|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hA_bdd t ht) (Real.exp_pos _).le
  let F : ℝ → ℝ → ℝ := fun t s ↦
    (Ioc (0 : ℝ) t).indicator (fun s ↦ (lam * Real.exp (-(lam * s))) * g t s) s
  let bound : ℝ → ℝ := fun s ↦ (lam * Real.exp (-(lam * s))) * |M|
  let F_lim : ℝ → ℝ := fun s ↦ (lam * Real.exp (-(lam * s))) * f_bar
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsm : AEStronglyMeasurable (fun s ↦ (lam * Real.exp (-(lam * s))) * g t s)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((by fun_prop : Measurable fun s ↦ lam * Real.exp (-(lam * s))).aestronglyMeasurable).mul
        (hm t ht)
    exact hsm.indicator measurableSet_Ioc
  have hF_bound : ∀ᶠ t in atTop,
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖F t s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ _
    refine ae_of_all _ fun s ↦ ?_
    dsimp only [F, bound, Set.indicator]
    split_ifs with hs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hlam (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (hg_bdd _ s hs.1.le hs.2)
        (mul_nonneg hlam.le (Real.exp_pos _).le)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (abs_nonneg M)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).mul_const |M|
    refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [bound]; rw [smul_eq_mul, mul_one]
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun t ↦ F t s) atTop (𝓝 (F_lim s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hg_tendsto : Tendsto (fun t ↦ g t s) atTop (𝓝 f_bar) := by
      have h_mid : ∀ x : S, Tendsto
          (fun t ↦ ∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) atTop (𝓝 f_bar) := by
        intro x
        have : IsMarkovKernel (P₁ s) := hP₁.isMarkovKernel hs.le
        have h_inner_lim : ∀ z : S,
            Tendsto (fun t ↦ ∫ y, f y ∂(P₂ (t - s) z)) atTop (𝓝 f_bar) := fun z ↦ by
          have hsub : Tendsto (fun t : ℝ ↦ t - s) atTop atTop := by
            simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
          exact (herg z).comp hsub
        have h_inner_meas : ∀ᶠ t in atTop, AEStronglyMeasurable
            (fun z ↦ ∫ y, f y ∂(P₂ (t - s) z)) (P₁ s x) :=
          Eventually.of_forall fun t ↦
            (hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).aestronglyMeasurable
        have h_inner_bdd : ∀ᶠ t in atTop,
            ∀ᵐ z ∂(P₁ s x), ‖∫ y, f y ∂(P₂ (t - s) z)‖ ≤ |M| := by
          filter_upwards [eventually_ge_atTop s] with t hst
          have : IsMarkovKernel (P₂ (t - s)) := hP₂.isMarkovKernel (sub_nonneg.mpr hst)
          refine ae_of_all _ fun z ↦ ?_
          rw [Real.norm_eq_abs]
          exact (abs_integral_le_integral_abs).trans <|
            (integral_mono (Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')).norm
              (integrable_const |M|) hM').trans_eq (by simp)
        have h_dom := tendsto_integral_filter_of_dominated_convergence (fun _ : S ↦ |M|)
          h_inner_meas h_inner_bdd (integrable_const |M|) (ae_of_all _ h_inner_lim)
        simpa using h_dom
      have : IsMarkovKernel (P₁ s) := hP₁.isMarkovKernel hs.le
      have h_mid_meas : ∀ᶠ t in atTop, AEStronglyMeasurable
          (fun x ↦ ∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)) μ₀ :=
        Eventually.of_forall fun t ↦
          ((hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).integral_kernel
            (κ := P₁ s)).aestronglyMeasurable
      have h_mid_bdd : ∀ᶠ t in atTop,
          ∀ᵐ x ∂μ₀, ‖∫ z, (∫ y, f y ∂(P₂ (t - s) z)) ∂(P₁ s x)‖ ≤ |M| := by
        filter_upwards [eventually_ge_atTop s] with t hst
        have : IsMarkovKernel (P₂ (t - s)) := hP₂.isMarkovKernel (sub_nonneg.mpr hst)
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs]
        have h1 : ∀ z, |∫ y, f y ∂(P₂ (t - s) z)| ≤ |M| := fun z ↦
          (abs_integral_le_integral_abs).trans <|
            (integral_mono (Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')).norm
              (integrable_const |M|) hM').trans_eq (by simp)
        exact (abs_integral_le_integral_abs).trans <|
          (integral_mono (Integrable.of_bound
            (hf.stronglyMeasurable.integral_kernel (κ := P₂ (t - s))).aestronglyMeasurable |M|
            (ae_of_all _ h1)).norm (integrable_const |M|) h1).trans_eq (by simp)
      have h_dom2 := tendsto_integral_filter_of_dominated_convergence (fun _ : S ↦ |M|)
        h_mid_meas h_mid_bdd (integrable_const |M|) (ae_of_all _ h_mid)
      simpa [g] using h_dom2
    have h_ev : ∀ᶠ t in atTop, F t s = (lam * Real.exp (-(lam * s))) * g t s := by
      filter_upwards [eventually_ge_atTop s] with t hst
      dsimp only [F]
      exact Set.indicator_of_mem (⟨hs, hst⟩ : s ∈ Ioc (0 : ℝ) t) _
    exact (hg_tendsto.const_mul (lam * Real.exp (-(lam * s)))).congr'
      (h_ev.mono fun _ h ↦ h.symm)
  have hterm2_int : Tendsto (fun t ↦ ∫ s in Ioi (0 : ℝ), F t s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), F_lim s)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  have hlim_val : (∫ s in Ioi (0 : ℝ), F_lim s) = f_bar := by
    have h1 : (∫ s in Ioi (0 : ℝ), F_lim s) =
        (∫ s in Ioi (0 : ℝ), (lam * Real.exp (-(lam * s))) • (1 : ℝ)) * f_bar := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [F_lim]; rw [smul_eq_mul, mul_one]
    rw [h1, ← integral_expMeasure_eq_integral_Ioi hlam, integral_const, smul_eq_mul,
      probReal_univ, one_mul, one_mul]
  rw [hlim_val] at hterm2_int
  have hterm2 : Tendsto (fun t ↦ ∫ s in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * s))) * g t s)
      atTop (𝓝 f_bar) := by
    refine hterm2_int.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hsum_lim : Tendsto (switchedSemigroupExpectation P₁ P₂ μ₀ lam f) atTop (𝓝 (0 + f_bar)) :=
    hterm1.add hterm2
  simpa only [zero_add] using hsum_lim

end SwitchedSemigroup

/-! ### 4. Reset-Semigroup Resolvent, Examples, and Boundary Cases -/

section Witnesses

variable {S : Type*} [MeasurableSpace S]

/-- Closed-form resolvent of the trivial identity semigroup `fun _ ↦ Kernel.id`:
`semigroupResolventFun (fun _ ↦ Kernel.id) lam f x = f x / lam` for `0 < lam`. -/
theorem semigroupResolventFun_const_id {lam : ℝ} (hlam : 0 < lam) {f : S → ℝ} (hf : Measurable f)
    (x : S) :
    semigroupResolventFun (fun _ : ℝ ↦ (Kernel.id : Kernel S S)) lam f x = f x / lam := by
  have h1 : (fun t : ℝ ↦ ∫ y, f y ∂((fun _ : ℝ ↦ (Kernel.id : Kernel S S)) t x)) =
      fun _ : ℝ ↦ f x := funext fun _ ↦ by
    rw [Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]
  rw [semigroupResolventFun_eq_laplaceResolventScalar, h1]
  exact laplaceResolventScalar_const hlam (f x)

/-- **Closed-form resolvent of the rate-`1` reset semigroup**: for a probability measure `ν`,
`0 < lam`, and bounded measurable `f`,
`semigroupResolventFun (resetSemigroup ν) lam f x = (f x + (∫ y, f y ∂ν) / lam) / (lam + 1)`. -/
theorem semigroupResolventFun_resetSemigroup {ν : Measure S} [IsProbabilityMeasure ν]
    {lam : ℝ} (hlam : 0 < lam) {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ y, |f y| ≤ M)
    (x : S) :
    semigroupResolventFun (resetSemigroup ν) lam f x =
      (f x + (∫ y, f y ∂ν) / lam) / (lam + 1) := by
  obtain ⟨M, hM⟩ := hbdd
  have hlam1 : 0 < lam + 1 := by linarith
  have hpoint : ∀ t > 0, (∫ y, f y ∂(resetSemigroup ν t x)) =
      Real.exp (-t) * f x + (1 - Real.exp (-t)) * ∫ y, f y ∂ν := fun t ht ↦ by
    have h1t : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-t)) • ν) :=
      ⟨by rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hdir : Integrable f (ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x) :=
      Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
    have hν' : Integrable f (ENNReal.ofReal (1 - Real.exp (-t)) • ν) :=
      Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
    rw [resetSemigroup_apply, integral_add_measure hdir hν', integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos (-t)).le,
      ENNReal.toReal_ofReal h1t, smul_eq_mul, smul_eq_mul,
      integral_dirac' f x hf.stronglyMeasurable]
  have hres_eq : semigroupResolventFun (resetSemigroup ν) lam f x =
      laplaceResolventScalar lam
        (fun t ↦ Real.exp (-t) * f x + (1 - Real.exp (-t)) * ∫ y, f y ∂ν) := by
    rw [semigroupResolventFun_eq_laplaceResolventScalar]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only; rw [hpoint t ht]
  have h_exp_int : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    have : IsProbabilityMeasure (expMeasure (lam + 1)) := isProbabilityMeasure_expMeasure hlam1
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam1 (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul (lam + 1)⁻¹
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_one, ← Real.exp_add]
    have harg : -((lam + 1) * t) = -(lam * t) + -t := by ring
    rw [harg]
    field_simp [hlam1.ne']
  have h_one_int : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * (1 : ℝ)) (Ioi (0 : ℝ)) := by
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul lam⁻¹
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_one]; field_simp [hlam.ne']
  have h_lap_exp : laplaceResolventScalar lam (fun t ↦ Real.exp (-t)) = 1 / (lam + 1) := by
    rw [← laplaceResolventScalar_const hlam1 1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_one, ← Real.exp_add]
    congr 1; ring
  have hint1 : IntegrableOn
      (fun t ↦ Real.exp (-(lam * t)) * (Real.exp (-t) * f x)) (Ioi (0 : ℝ)) := by
    have h1 := h_exp_int.mul_const (f x)
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ by ring) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun t ↦ Real.exp (-(lam * t)) * ((1 - Real.exp (-t)) * ∫ y, f y ∂ν)) (Ioi (0 : ℝ)) := by
    have hsub : IntegrableOn
        (fun t ↦ Real.exp (-(lam * t)) * (1 : ℝ) - Real.exp (-(lam * t)) * Real.exp (-t))
        (Ioi (0 : ℝ)) := h_one_int.sub h_exp_int
    have h1 := hsub.mul_const (∫ y, f y ∂ν)
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ by ring) measurableSet_Ioi
  have h_neg_exp_int : IntegrableOn
      (fun t ↦ Real.exp (-(lam * t)) * (-1 * Real.exp (-t))) (Ioi (0 : ℝ)) := by
    have h1 := h_exp_int.const_mul (-1 : ℝ)
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ by ring) measurableSet_Ioi
  rw [hres_eq, laplaceResolventScalar_add hint1 hint2,
    show (fun t ↦ Real.exp (-t) * f x) = (fun t ↦ f x * Real.exp (-t)) from
      funext fun t ↦ mul_comm _ _,
    laplaceResolventScalar_const_mul, h_lap_exp,
    show (fun t ↦ (1 - Real.exp (-t)) * ∫ y, f y ∂ν) =
      (fun t ↦ (∫ y, f y ∂ν) * ((1 : ℝ) + (-1 : ℝ) * Real.exp (-t))) from
        funext fun t ↦ by ring,
    laplaceResolventScalar_const_mul,
    laplaceResolventScalar_add h_one_int h_neg_exp_int,
    laplaceResolventScalar_const_mul, laplaceResolventScalar_const hlam 1, h_lap_exp]
  field_simp [hlam.ne', hlam1.ne']
  ring

/-- **Nontrivial two-state switched-semigroup witness on `Bool`**: switching from the frozen
identity semigroup `fun _ ↦ Kernel.id` to the reset semigroup `resetSemigroup (Measure.dirac false)`
at rate `1` starting from `Measure.dirac true` drives the expected value of `f` to `f false` as
`t → ∞`, whereas keeping `P₂ = fun _ ↦ Kernel.id` preserves `f true`. -/
theorem switchedSemigroupExpectation_resetSemigroup_bool (f : Bool → ℝ) :
    Tendsto (switchedSemigroupExpectation (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool))
      (resetSemigroup (Measure.dirac false)) (Measure.dirac true) 1 f) atTop (𝓝 (f false)) ∧
    Tendsto (switchedSemigroupExpectation (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool))
      (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) (Measure.dirac true) 1 f)
      atTop (𝓝 (f true)) := by
  have hP₁ : IsMarkovSemigroup (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) :=
    isMarkovSemigroup_const_id
  have hP₂ : IsMarkovSemigroup (resetSemigroup (Measure.dirac false)) :=
    isMarkovSemigroup_resetSemigroup (Measure.dirac false)
  have hf : Measurable f := Measurable.of_discrete
  have hbdd : ∃ M, ∀ y : Bool, |f y| ≤ M := ⟨max |f false| |f true|, fun y ↦ by
    cases y <;> simp⟩
  have h_erg_reset : ∀ z : Bool,
      Tendsto (fun u ↦ ∫ y, f y ∂(resetSemigroup (Measure.dirac false) u z))
        atTop (𝓝 (f false)) := by
    intro z
    have hev : ∀ᶠ u : ℝ in atTop,
        (∫ y, f y ∂(resetSemigroup (Measure.dirac false) u z)) =
          Real.exp (-u) * f z + (1 - Real.exp (-u)) * f false := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have h1u : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-u)) • Measure.dirac z) := ⟨by simp⟩
      have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-u)) • Measure.dirac false) := ⟨by simp⟩
      have hdir1 : Integrable f (ENNReal.ofReal (Real.exp (-u)) • Measure.dirac z) :=
        Integrable.of_finite
      have hdir2 : Integrable f (ENNReal.ofReal (1 - Real.exp (-u)) • Measure.dirac false) :=
        Integrable.of_finite
      rw [resetSemigroup_apply, integral_add_measure hdir1 hdir2, integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos (-u)).le,
        ENNReal.toReal_ofReal h1u, smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun u : ℝ ↦ (-1 : ℝ) * u) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) tendsto_id
      have hcomp : Tendsto (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      refine hcomp.congr fun u ↦ ?_
      ring_nf
    have h1lim : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) * f false) atTop
        (𝓝 ((1 - 0) * f false)) :=
      (tendsto_const_nhds.sub hexp).mul_const (f false)
    have hsum : Tendsto (fun u : ℝ ↦ Real.exp (-u) * f z + (1 - Real.exp (-u)) * f false)
        atTop (𝓝 (f false)) := by
      simpa only [zero_mul, sub_zero, one_mul, zero_add] using (hexp.mul_const (f z)).add h1lim
    exact hsum.congr' (hev.mono fun _ h ↦ h.symm)
  have hm_reset : ∀ t ≥ 0, AEStronglyMeasurable
      (fun s ↦ ∫ x, (∫ z, (∫ y, f y ∂(resetSemigroup (Measure.dirac false) (t - s) z))
        ∂((fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) s x)) ∂(Measure.dirac true))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro t _
    have heq : (fun s ↦ ∫ x, (∫ z, (∫ y, f y ∂(resetSemigroup (Measure.dirac false) (t - s) z))
        ∂((fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) s x)) ∂(Measure.dirac true)) =
        fun s ↦ max (Real.exp (-(t - s))) 0 * f true +
          max (1 - Real.exp (-(t - s))) 0 * f false := by
      ext s
      have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-(t - s))) • Measure.dirac true) :=
        ⟨by simp⟩
      have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-(t - s))) • Measure.dirac false) :=
        ⟨by simp⟩
      have hdir1 : Integrable f (ENNReal.ofReal (Real.exp (-(t - s))) • Measure.dirac true) :=
        Integrable.of_finite
      have hdir2 : Integrable f (ENNReal.ofReal (1 - Real.exp (-(t - s))) • Measure.dirac false) :=
        Integrable.of_finite
      simp only [Kernel.id_apply, integral_dirac]
      rw [resetSemigroup_apply, integral_add_measure hdir1 hdir2, integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
        smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    rw [heq]
    exact (by fun_prop : Measurable fun s ↦ max (Real.exp (-(t - s))) 0 * f true +
      max (1 - Real.exp (-(t - s))) 0 * f false).aestronglyMeasurable
  refine ⟨tendsto_switchedSemigroupExpectation_atTop hP₁ hP₂ zero_lt_one hf hbdd hm_reset
    h_erg_reset, ?_⟩
  have h_id_ev : ∀ᶠ t : ℝ in atTop,
      switchedSemigroupExpectation (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool))
        (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) (Measure.dirac true) 1 f t = f true := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [switchedSemigroupExpectation_apply, one_mul, Kernel.id_apply, integral_dirac]
    have h1 : (∫ s in Ioc (0 : ℝ) t, Real.exp (-s) * f true) =
        (∫ s in Ioc (0 : ℝ) t, Real.exp (-s) • (1 : ℝ)) * f true := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [smul_eq_mul, mul_one]
    have h2 : (∫ s in Ioc (0 : ℝ) t, Real.exp (-s) • (1 : ℝ)) = 1 - Real.exp (-t) := by
      have hcompl : (expMeasure 1).real (Ioc (0 : ℝ) t) = 1 - Real.exp (-t) := by
        have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
        have hunion : Ioc (0 : ℝ) t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi ht
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        have hsum : (expMeasure 1).real (Ioc (0 : ℝ) t) + (expMeasure 1).real (Ioi t) =
            (expMeasure 1).real (Ioi (0 : ℝ)) := by
          rw [← measureReal_union hdisj measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _),
            hunion]
        rw [measureReal_Ioi_expMeasure zero_lt_one t, measureReal_Ioi_expMeasure zero_lt_one 0,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot),
          one_mul, mul_zero, neg_zero, Real.exp_zero] at hsum
        linarith
      rw [← hcompl, ← mul_one ((expMeasure 1).real (Ioc (0 : ℝ) t)), ← smul_eq_mul,
        ← integral_indicator_const (1 : ℝ) measurableSet_Ioc,
        integral_expMeasure_eq_integral_Ioi zero_lt_one]
      have h_pull : (∫ s in Ioi (0 : ℝ),
          (1 * Real.exp (-(1 * s))) • (Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) s) =
          ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) t).indicator (fun s ↦ Real.exp (-s) • (1 : ℝ)) s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp only [Set.indicator]
        split_ifs <;> simp [smul_eq_mul]
      rw [h_pull, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    rw [h1, h2]
    ring
  exact tendsto_const_nhds.congr' (h_id_ev.mono fun _ h ↦ h.symm)

/-- **Nonpositive-rate boundary witness**: for `lam ≤ 0` and `c ≠ 0`, the constant trajectory
`fun _ ↦ c` is not exponentially integrable on `(0, ∞)`, so `laplaceResolventScalar lam (fun _ ↦ c)`
evaluates by Bochner convention to `0`, failing `lam * laplaceResolventScalar lam _ = c`. -/
theorem laplaceResolventScalar_const_of_nonpos {lam c : ℝ} (hlam : lam ≤ 0) (hc : c ≠ 0) :
    laplaceResolventScalar lam (fun _ : ℝ ↦ c) = 0 ∧
      lam * laplaceResolventScalar lam (fun _ : ℝ ↦ c) ≠ c := by
  have hnot_int : ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * c) (Ioi (0 : ℝ)) := by
    intro hint
    have hle : (∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal |c|) ≤
        ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * c‖ₑ := by
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have heq : ‖Real.exp (-(lam * t)) * c‖ₑ =
          ENNReal.ofReal (Real.exp (-(lam * t)) * |c|) := by
        rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.exp_pos _).le, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [heq]
      have hexp1 : 1 ≤ Real.exp (-(lam * t)) :=
        Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlam ht.le))
      exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg c])
    rw [setLIntegral_const, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'] at hle
    exact not_lt_of_ge hle hint.2
  have hzero : laplaceResolventScalar lam (fun _ : ℝ ↦ c) = 0 :=
    integral_undef hnot_int
  refine ⟨hzero, ?_⟩
  rw [hzero, mul_zero]
  exact hc.symm

end Witnesses

end ProbabilityTheory

