module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Fourier Inversion on the Integer Lattice and the Lattice Local Central Limit Theorem

This module develops reusable Fourier-analytic infrastructure for integer-valued random variables
and the lattice local central limit theorem on `ℤ`:

1. **Compact Fourier inversion on `ℤ` (`[-π, π]`)**: exact orthogonality of `t ↦ exp(i t k)` on
   `[-π, π]` and the Fubini Fourier-inversion representation of point probabilities
   `P({ω | Y ω = x})` in terms of `charFun (P.map (fun ω ↦ (Y ω : ℝ)))`.
2. **Gaussian density Fourier representation and quantitative lattice error bound**: exact Fourier
   inversion for the centered Gaussian density `(2πv)^(-1/2) exp(-u^2 / (2v))` (`v > 0`) and the
   uniform-in-`x` change-of-variables error bound comparing `√n · P({ω | Y ω = x})` against the
   scaled Gaussian density via the characteristic function discrepancy on `[-π√n, π√n]` plus the
   Gaussian frequency tail.
3. **Lattice local CLT predicates and Fourier-analytic sufficient criterion**: `BddAbove` guard for
   the supremum over `ℤ`, the predicates `SatisfiesLatticeLocalCLTWith` and
   `SatisfiesLatticeLocalCLT` with full definitional/equivalence APIs and uniqueness of variance,
   and the dominated-convergence criterion `satisfiesLatticeLocalCLTWith_of_charFun_and_tail`.
4. **Nontrivial positive and negative witnesses**: refutation for the constant-zero sequence on any
   probability space and a concrete positive witness on the nontrivial product space `ℕ → Fin 4`
   realizing the lazy symmetric random walk of variance `1 / 2`.

## Main declarations

* `ProbabilityTheory.intervalIntegral_cexp_I_mul_intCast`,
  `ProbabilityTheory.setIntegral_Icc_cexp_I_mul_intCast`: integer Fourier orthogonality on
  `[-π, π]`.
* `ProbabilityTheory.ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun`,
  `ProbabilityTheory.ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun`,
  `ProbabilityTheory.measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun_re`,
  `ProbabilityTheory.measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun_re`: compact Fourier
  inversion for point masses of integer-valued random variables.
* `ProbabilityTheory.ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp`,
  `ProbabilityTheory.abs_sqrt_mul_measureReal_sub_gaussian_le`: Gaussian Fourier inversion and
  uniform-in-`x` quantitative lattice local error bound.
* `ProbabilityTheory.bddAbove_range_abs_sqrt_mul_measureReal_sub_gaussian`,
  `ProbabilityTheory.SatisfiesLatticeLocalCLTWith`,
  `ProbabilityTheory.satisfiesLatticeLocalCLTWith_iff_forall_eventually`,
  `ProbabilityTheory.SatisfiesLatticeLocalCLTWith.unique_variance`,
  `ProbabilityTheory.SatisfiesLatticeLocalCLT`,
  `ProbabilityTheory.satisfiesLatticeLocalCLTWith_of_charFun_and_tail`,
  `ProbabilityTheory.satisfiesLatticeLocalCLT_of_charFun_and_tail`: lattice local CLT predicates,
  uniform characterization, variance uniqueness, and general Fourier-analytic criterion.
* `ProbabilityTheory.not_satisfiesLatticeLocalCLT_zero`,
  `ProbabilityTheory.exists_satisfiesLatticeLocalCLTWith_nontrivial`: negative and nontrivial
  positive witnesses.

## References

* Aldo Procacci, Benedetto Scoppola, *On the local central limit theorem for interacting spin
  systems*, arXiv:2308.06178 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Compact Fourier Inversion on `ℤ` -/

/-- Orthogonality of integer characters on `[-π, π]` as an interval integral:
`∫ t in (-π)..π, exp (i t k) = 2π` for `k = 0` and `0` for `k ≠ 0`. -/
theorem intervalIntegral_cexp_I_mul_intCast (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hk_ne : (Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) t := by
      intro t _
      have hlin :
          HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (k : ℂ)) (Complex.I * (k : ℂ)) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (k : ℂ)
      simpa [F, mul_div_cancel_right₀ _ hk_ne] using (hlin.cexp).div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) volume (-Real.pi) Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ) * (k : ℂ)) := by
      have harg : Complex.I * (Real.pi : ℂ) * (k : ℂ) =
          Complex.I * ((-Real.pi : ℝ) : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

/-- Orthogonality of integer characters on `Set.Icc (-π) π`:
`∫ t in Set.Icc (-π) π, exp (i t k) = 2π` for `k = 0` and `0` for `k ≠ 0`. -/
theorem setIntegral_Icc_cexp_I_mul_intCast (k : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact intervalIntegral_cexp_I_mul_intCast k

private lemma charFun_map_intCast_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Y : Ω → ℤ} (hY : Measurable Y) (t : ℝ) :
    charFun (P.map (fun ω ↦ (Y ω : ℝ))) t =
      ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (Y ω : ℂ)) ∂P := by
  have hcast : Measurable (fun ω : Ω ↦ (Y ω : ℝ)) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp hY
  rw [charFun_apply_real, integral_map hcast.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Complex.ofReal_intCast]
  congr 1
  ring

private lemma norm_cexp_I_mul_real (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Compact Fourier inversion on `Set.Icc (-π) π` for point probabilities of an integer-valued
random variable `Y : Ω → ℤ` on a probability space `(Ω, P)`. -/
theorem ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (x : ℤ) :
    (P.real {ω | Y ω = x} : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
            charFun (P.map (fun ω ↦ (Y ω : ℝ))) t := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let F : ℝ → Ω → ℂ := fun t ω ↦ Complex.exp (Complex.I * (t : ℂ) * ((Y ω - x : ℤ) : ℂ))
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × Ω ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × Ω ↦ ((Y p.2 - x : ℤ) : ℂ)) :=
      (measurable_of_countable (fun k : ℤ ↦ ((k - x : ℤ) : ℂ))).comp (hY.comp measurable_snd)
    exact Complex.continuous_exp.measurable.comp ((measurable_const.mul h1).mul h2)
  have hF_int : Integrable (Function.uncurry F) (μI.prod P) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    have hnorm : ‖F p.1 p.2‖ = 1 := by
      dsimp only [F]
      rw [show Complex.I * (p.1 : ℂ) * ((Y p.2 - x : ℤ) : ℂ) =
          Complex.I * ((p.1 * ((Y p.2 - x : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_cexp_I_mul_real]
    exact hnorm.le
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hleft : ∀ t : ℝ,
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * charFun (P.map (fun ω ↦ (Y ω : ℝ))) t =
        ∫ ω, F t ω ∂P := fun t ↦ by
    rw [charFun_map_intCast_eq_integral P hY t, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hright : ∀ ω : Ω,
      ∫ t, F t ω ∂μI = ({ω' : Ω | Y ω' = x}).indicator (fun _ ↦ (2 * Real.pi : ℂ)) ω := fun ω ↦ by
    change ∫ t in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * (t : ℂ) * ((Y ω - x : ℤ) : ℂ)) = _
    rw [setIntegral_Icc_cexp_I_mul_intCast (Y ω - x)]
    by_cases hω : Y ω = x
    · simp [hω]
    · have hne : Y ω - x ≠ 0 := sub_ne_zero.mpr hω
      simp [hne, hω]
  have hEq : ∫ t in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * charFun (P.map (fun ω ↦ (Y ω : ℝ))) t =
      (P.real {ω | Y ω = x} : ℂ) * (2 * Real.pi : ℂ) := by
    calc ∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * charFun (P.map (fun ω ↦ (Y ω : ℝ))) t
        = ∫ t, ∫ ω, F t ω ∂P ∂μI := by simp_rw [hleft]; rfl
      _ = ∫ ω, ∫ t, F t ω ∂μI ∂P := hswap
      _ = ∫ ω, ({ω' : Ω | Y ω' = x}).indicator (fun _ ↦ (2 * Real.pi : ℂ)) ω ∂P := by
            simp_rw [hright]
      _ = (P.real {ω | Y ω = x} : ℂ) * (2 * Real.pi : ℂ) := by
            have hmeas_eq : MeasurableSet {ω' : Ω | Y ω' = x} := hY (measurableSet_singleton x)
            rw [integral_indicator hmeas_eq, setIntegral_const, Complex.real_smul]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hEq, mul_comm ((P.real {ω | Y ω = x} : ℂ)), inv_mul_cancel_left₀ h2pi]

/-- Compact Fourier inversion on `(-π)..π` for point probabilities of an integer-valued random
variable `Y : Ω → ℤ` on a probability space `(Ω, P)`. -/
theorem ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (x : ℤ) :
    (P.real {ω | Y ω = x} : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
            charFun (P.map (fun ω ↦ (Y ω : ℝ))) t := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun P hY x

/-- Real-part compact Fourier inversion on `(-π)..π` for point probabilities of an integer-valued
random variable `Y : Ω → ℤ`. -/
theorem measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun_re
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (x : ℤ) :
    P.real {ω | Y ω = x} =
      (2 * Real.pi)⁻¹ *
        (∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
            charFun (P.map (fun ω ↦ (Y ω : ℝ))) t).re := by
  have h := congrArg Complex.re
    (ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun P hY x)
  rw [Complex.ofReal_re] at h
  rw [h, show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- Real-part compact Fourier inversion on `Set.Icc (-π) π` for point probabilities of an
integer-valued random variable `Y : Ω → ℤ`. -/
theorem measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun_re
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) (x : ℤ) :
    P.real {ω | Y ω = x} =
      (2 * Real.pi)⁻¹ *
        (∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
            charFun (P.map (fun ω ↦ (Y ω : ℝ))) t).re := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun_re P hY x

/-! ### Gaussian Density Fourier Representation and Quantitative Lattice Error Bound -/

private lemma integrable_exp_neg_mul_sq_div_two {v : ℝ} (hv : 0 < v) :
    Integrable (fun s : ℝ ↦ Real.exp (-(v * s ^ 2 / 2))) := by
  have h := integrable_exp_neg_mul_sq (half_pos hv)
  refine h.congr (ae_of_all _ fun s ↦ ?_)
  simp only [show -(v / 2) * s ^ 2 = -(v * s ^ 2 / 2) by ring]

/-- Fourier inversion representation of the centered Gaussian density of variance `v > 0`:
`(2πv)^(-1/2) exp(-u^2 / (2v)) = (2π)^(-1) ∫ s, exp(-i s u) exp(-v s^2 / 2)`. -/
theorem ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp
    {v : ℝ} (hv : 0 < v) (u : ℝ) :
    (((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-u ^ 2 / (2 * v)) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ,
          Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ)) *
            Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)) := by
  have hb : 0 < (((v / 2 : ℝ) : ℂ)).re := by simpa using half_pos hv
  have hf := fourierIntegral_gaussian hb (-(u : ℂ))
  have hint_eq :
      (∫ s : ℝ,
        Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ)) *
          Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))) =
        ∫ s : ℝ,
          Complex.exp (Complex.I * (-(u : ℂ)) * (s : ℂ)) *
            Complex.exp (-(((v / 2 : ℝ) : ℂ)) * (s : ℂ) ^ 2) := by
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact congrArg₂ (· * ·) (by congr 1; ring) (by congr 1; push_cast; ring)
  rw [hint_eq, hf]
  have hpi_v_pos : 0 < 2 * Real.pi / v := by positivity
  have hpow : ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    rw [show ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) = ((2 * Real.pi / v : ℝ) : ℂ) by
        push_cast; field_simp [hv.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpi_v_pos.le, Real.sqrt_eq_rpow]
  have hscalar : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v) =
      1 / Real.sqrt (2 * Real.pi * v) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt h2pi_pos.le
    rw [Real.sqrt_div h2pi_pos.le, Real.sqrt_mul h2pi_pos.le, one_div]
    field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr h2pi_pos).ne', (Real.sqrt_pos.mpr hv).ne']
    linarith [hsq]
  have hexp_eq :
      Complex.exp (-(-(u : ℂ)) ^ 2 / (4 * ((v / 2 : ℝ) : ℂ))) =
        ((Real.exp (-u ^ 2 / (2 * v)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hpow, hexp_eq, ← mul_assoc,
    show (2 * (Real.pi : ℂ))⁻¹ * ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) by push_cast; rfl,
    hscalar]
  push_cast
  rfl

/-- Quantitative lattice local error bound: for any probability space `(Ω, P)`, measurable
`Y : Ω → ℤ`, `1 ≤ n`, `0 < v`, and `x : ℤ`, the discrepancy between `√n · P({Y = x})` and the
rescaled centered Gaussian density `(2πv)^(-1/2) exp(-x^2 / (2nv))` is bounded uniformly in `x` by
the scaled characteristic-function `L¹` error on `[-π√n, π√n]` plus the complementary Gaussian
frequency tail. -/
theorem abs_sqrt_mul_measureReal_sub_gaussian_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) (x : ℤ) :
    |Real.sqrt (n : ℝ) * P.real {ω | Y ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))| ≤
      (2 * Real.pi)⁻¹ *
        (∫ s in Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)),
          ‖charFun (P.map (fun ω ↦ (Y ω : ℝ))) (s / Real.sqrt (n : ℝ)) -
            Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))‖) +
      (2 * Real.pi)⁻¹ *
        ∫ s in (Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))ᶜ,
          Real.exp (-(v * s ^ 2 / 2)) := by
  set r : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
  set φ : ℝ → ℂ := fun t ↦ charFun (P.map (fun ω ↦ (Y ω : ℝ))) t
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))
  set u : ℝ := (x : ℝ) / r
  set e : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))
  have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s ↦ by
    dsimp only [e]
    rw [show -Complex.I * (s : ℂ) * (u : ℂ) = Complex.I * ((-(s * u) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real]
  have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-(v * s ^ 2 / 2)) := fun s ↦ by
    dsimp only [g]
    rw [show -((v * s ^ 2 / 2 : ℝ) : ℂ) = ((-(v * s ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hLHS_repr :
      ((r * P.real {ω | Y ω = x} : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ s in I, e s * φ (s / r) := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * φ t)
      (a := -Real.pi * r) (b := Real.pi * r) (c := r) hr_ne
    rw [mul_div_cancel_right₀ _ hr_ne, mul_div_cancel_right₀ _ hr_ne] at hcomp
    have hinv := ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun P hY x
    have hmul : ((r * P.real {ω | Y ω = x} : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ *
          (r • ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * φ t) := by
      rw [Complex.ofReal_mul, hinv, Complex.real_smul]; ring
    rw [hmul, ← hcomp, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hr_pos]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [e, u]; congr 2; push_cast; ring
  have hRHS_repr :
      (((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v)) : ℝ) :
          ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, e s * g s := by
    have hu_sq : -u ^ 2 / (2 * v) = -((x : ℝ) ^ 2) / (2 * (n : ℝ) * v) := by
      dsimp only [u]; rw [div_pow, hr_sq]; field_simp [hn_pos.ne', hv.ne']
    rw [← hu_sq]
    exact ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hv u
  have heg_int : Integrable (fun s : ℝ ↦ e s * g s) := by
    refine (integrable_exp_neg_mul_sq_div_two hv).mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul, he_norm, one_mul, hg_norm]
  have hsplit : ∫ s : ℝ, e s * g s = (∫ s in I, e s * g s) + ∫ s in Iᶜ, e s * g s :=
    (MeasureTheory.integral_add_compl measurableSet_Icc heg_int).symm
  have heφ_intOn : IntegrableOn (fun s : ℝ ↦ e s * φ (s / r)) I :=
    ((by fun_prop : Continuous e).mul
      (continuous_charFun.comp (continuous_id.div_const r))).continuousOn.integrableOn_Icc
  have hdiff :
      ((r * P.real {ω | Y ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v)) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ((∫ s in I, e s * (φ (s / r) - g s)) - ∫ s in Iᶜ, e s * g s) := by
    rw [Complex.ofReal_sub, hLHS_repr, hRHS_repr, hsplit, ← mul_sub]
    congr 1
    rw [sub_add_eq_sub_sub, ← integral_sub heφ_intOn heg_int.integrableOn]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    ring
  have hnorm_eq :
      |r * P.real {ω | Y ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))| =
        ‖((r * P.real {ω | Y ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖∫ s in I, e s * (φ (s / r) - g s)‖ ≤ ∫ s in I, ‖φ (s / r) - g s‖ := by
    calc ‖∫ s in I, e s * (φ (s / r) - g s)‖
        ≤ ∫ s in I, ‖e s * (φ (s / r) - g s)‖ := norm_integral_le_integral_norm _
      _ = ∫ s in I, ‖φ (s / r) - g s‖ :=
          setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [norm_mul, he_norm, one_mul]
  have h2 : ‖∫ s in Iᶜ, e s * g s‖ ≤ ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) := by
    calc ‖∫ s in Iᶜ, e s * g s‖
        ≤ ∫ s in Iᶜ, ‖e s * g s‖ := norm_integral_le_integral_norm _
      _ = ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) :=
          setIntegral_congr_fun measurableSet_Icc.compl fun s _ ↦ by
            rw [norm_mul, he_norm, one_mul, hg_norm]
  have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  calc |r * P.real {ω | Y ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|
      = ‖(2 * (Real.pi : ℂ))⁻¹ *
          ((∫ s in I, e s * (φ (s / r) - g s)) - ∫ s in Iᶜ, e s * g s)‖ := by
        rw [hnorm_eq, hdiff]
    _ = (2 * Real.pi)⁻¹ * ‖(∫ s in I, e s * (φ (s / r) - g s)) - ∫ s in Iᶜ, e s * g s‖ := by
        rw [norm_mul, hpref]
    _ ≤ (2 * Real.pi)⁻¹ * (‖∫ s in I, e s * (φ (s / r) - g s)‖ + ‖∫ s in Iᶜ, e s * g s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ *
          ((∫ s in I, ‖φ (s / r) - g s‖) + ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = (2 * Real.pi)⁻¹ * (∫ s in I, ‖φ (s / r) - g s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) := by ring

/-! ### Lattice Local CLT Predicates and General Fourier Criterion -/

/-- For any finite measure `μ`, integer-valued function `Y : Ω → ℤ`, `n : ℕ`, and `v : ℝ`, the
range of the pointwise lattice local CLT discrepancies over `x : ℤ` is bounded above. -/
theorem bddAbove_range_abs_sqrt_mul_measureReal_sub_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℤ) (n : ℕ) (v : ℝ) :
    BddAbove (Set.range fun x : ℤ ↦
      |Real.sqrt (n : ℝ) * μ.real {ω | Y ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|) := by
  refine ⟨Real.sqrt (n : ℝ) * μ.real Set.univ + 1 / Real.sqrt (2 * Real.pi * v), ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : |Real.sqrt (n : ℝ) * μ.real {ω | Y ω = x}| ≤ Real.sqrt (n : ℝ) * μ.real Set.univ := by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (Real.sqrt_nonneg _)
  have h2 : |(1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))| ≤
      1 / Real.sqrt (2 * Real.pi * v) := by
    rw [abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    by_cases hv : v ≤ 0
    · have hsqrt : Real.sqrt (2 * Real.pi * v) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv)
      simp [hsqrt]
    · push Not at hv
      exact mul_le_of_le_one_right (one_div_nonneg.mpr (Real.sqrt_nonneg _)) <|
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- An integer-valued sequence `S : ℕ → Ω → ℤ` satisfies the lattice local central limit theorem
with variance `v` under `μ` if `0 < v` and the uniform discrepancy
`⨆ x : ℤ, |√n · μ({ω | S n ω = x}) - (2πv)^(-1/2) exp(-x^2 / (2nv))|` tends to `0` as `n → ∞`. -/
def SatisfiesLatticeLocalCLTWith {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (v : ℝ) : Prop :=
  0 < v ∧
    Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
      |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
        (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|)
      atTop (𝓝 0)

theorem satisfiesLatticeLocalCLTWith_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (v : ℝ) :
    SatisfiesLatticeLocalCLTWith μ S v =
      (0 < v ∧
        Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
          |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
            (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|)
          atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem satisfiesLatticeLocalCLTWith_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) (v : ℝ) :
    SatisfiesLatticeLocalCLTWith μ S v ↔
      0 < v ∧
        Tendsto (fun n : ℕ ↦ ⨆ x : ℤ,
          |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
            (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|)
          atTop (𝓝 0) := by
  rfl

/-- Uniform-`ε` characterization of `SatisfiesLatticeLocalCLTWith` on any finite measure space. -/
theorem satisfiesLatticeLocalCLTWith_iff_forall_eventually
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {v : ℝ} :
    SatisfiesLatticeLocalCLTWith μ S v ↔
      0 < v ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))| < ε := by
  rw [satisfiesLatticeLocalCLTWith_iff, Metric.tendsto_atTop]
  constructor
  · rintro ⟨hv, hlim⟩
    refine ⟨hv, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hlim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hsup_lt : (⨆ y : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = y} -
          (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((y : ℝ) ^ 2) / (2 * (n : ℝ) * v))|) < ε := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    exact (le_ciSup (bddAbove_range_abs_sqrt_mul_measureReal_sub_gaussian μ (S n) n v) x).trans_lt
      hsup_lt
  · rintro ⟨hv, hε_all⟩
    refine ⟨hv, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hε_all (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsup_nonneg : 0 ≤ ⨆ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))| :=
      le_ciSup_of_le (bddAbove_range_abs_sqrt_mul_measureReal_sub_gaussian μ (S n) n v) 0
        (abs_nonneg _)
    have hsup_le : (⨆ x : ℤ,
        |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|) ≤
        ε / 2 :=
      ciSup_le fun x ↦ (hN n hn x).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith

/-- The variance parameter in `SatisfiesLatticeLocalCLTWith` is uniquely determined on any finite
measure space. -/
theorem SatisfiesLatticeLocalCLTWith.unique_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : ℕ → Ω → ℤ} {v₁ v₂ : ℝ}
    (h₁ : SatisfiesLatticeLocalCLTWith μ S v₁) (h₂ : SatisfiesLatticeLocalCLTWith μ S v₂) :
    v₁ = v₂ := by
  have hlim : ∀ {v : ℝ}, SatisfiesLatticeLocalCLTWith μ S v →
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * μ.real {ω | S n ω = 0}) atTop
        (𝓝 (1 / Real.sqrt (2 * Real.pi * v))) := by
    intro v hv
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((satisfiesLatticeLocalCLTWith_iff_forall_eventually.mp hv).2 ε hε)
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn 0⟩
  have heq : 1 / Real.sqrt (2 * Real.pi * v₁) = 1 / Real.sqrt (2 * Real.pi * v₂) :=
    tendsto_nhds_unique (hlim h₁) (hlim h₂)
  have hsqrt : Real.sqrt (2 * Real.pi * v₁) = Real.sqrt (2 * Real.pi * v₂) := by
    simpa [one_div] using congrArg Inv.inv heq
  have hprod : 2 * Real.pi * v₁ = 2 * Real.pi * v₂ := by
    calc 2 * Real.pi * v₁ = (Real.sqrt (2 * Real.pi * v₁)) ^ 2 :=
          (Real.sq_sqrt (mul_nonneg (by positivity) h₁.1.le)).symm
      _ = (Real.sqrt (2 * Real.pi * v₂)) ^ 2 := by rw [hsqrt]
      _ = 2 * Real.pi * v₂ := Real.sq_sqrt (mul_nonneg (by positivity) h₂.1.le)
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hprod

/-- An integer-valued sequence `S : ℕ → Ω → ℤ` satisfies the lattice local central limit theorem
under `μ` if there exists `v > 0` such that `SatisfiesLatticeLocalCLTWith μ S v`. -/
def SatisfiesLatticeLocalCLT {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) : Prop :=
  ∃ v : ℝ, SatisfiesLatticeLocalCLTWith μ S v

theorem satisfiesLatticeLocalCLT_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) :
    SatisfiesLatticeLocalCLT μ S = (∃ v : ℝ, SatisfiesLatticeLocalCLTWith μ S v) := by
  rfl

@[simp, grind =]
theorem satisfiesLatticeLocalCLT_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℤ) :
    SatisfiesLatticeLocalCLT μ S ↔ ∃ v : ℝ, SatisfiesLatticeLocalCLTWith μ S v := by
  rfl

private lemma tendsto_setIntegral_tail_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) atTop (𝓝 0) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(a * s ^ 2))) :=
    (integrable_exp_neg_mul_sq ha).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hmeas : ∀ M : ℝ, MeasurableSet {s : ℝ | M ≤ |s|} := fun M ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hrewrite : (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) =
      fun M : ℝ ↦ ∫ s : ℝ, ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s := by
    ext M; exact (integral_indicator (hmeas M)).symm
  rw [hrewrite, ← integral_zero (ℝ) (ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ Real.exp (-(a * s ^ 2))) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun M ↦ hint.aestronglyMeasurable.indicator (hmeas M)
  · exact Eventually.of_forall fun M ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s)]
      exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s
  · refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |s|] with M hM
    exact (Set.indicator_of_notMem (show s ∉ {s : ℝ | M ≤ |s|} from not_le.mpr hM) _).symm

/-- Fourier-analytic sufficient criterion for the lattice local central limit theorem: if
`S : ℕ → Ω → ℤ` is measurable on a probability space `(Ω, μ)`, its rescaled characteristic
functions converge pointwise to `exp(-v s^2 / 2)` (`0 < v`), and the high-frequency `L¹` tails on
`{s ∈ [-π√n, π√n] | M ≤ |s|}` are uniformly arbitrarily small, then
`SatisfiesLatticeLocalCLTWith μ S v`. -/
theorem satisfiesLatticeLocalCLTWith_of_charFun_and_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} (hS : ∀ n, Measurable (S n)) {v : ℝ} (hv : 0 < v)
    (hchar : ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦ charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)))
        atTop (𝓝 (Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)))))
    (htail : ∀ ε > 0, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
          M ≤ |s|},
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤ ε) :
    SatisfiesLatticeLocalCLTWith μ S v := by
  rw [satisfiesLatticeLocalCLTWith_iff_forall_eventually]
  refine ⟨hv, fun ε hε ↦ ?_⟩
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ))
  have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-(v * s ^ 2 / 2)) := fun s ↦ by
    dsimp only [g]
    rw [show -((v * s ^ 2 / 2 : ℝ) : ℂ) = ((-(v * s ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hpiε_pos : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  obtain ⟨M₁, hM₁_pos, hM₁_tail⟩ := htail (Real.pi * ε / 2) (half_pos hpiε_pos)
  have hgauss_tail := tendsto_setIntegral_tail_exp_neg_mul_sq (half_pos hv)
  have hgauss_small : ∀ᶠ M : ℝ in atTop,
      ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 := by
    have hgt := (Metric.tendsto_atTop.mp hgauss_tail) (Real.pi * ε / 4) (by positivity)
    obtain ⟨M₂, hM₂⟩ := hgt
    refine Filter.eventually_atTop.mpr ⟨M₂, fun M hM ↦ ?_⟩
    have hdist := hM₂ M hM
    rw [Real.dist_eq, sub_zero] at hdist
    have hrew : (fun s : ℝ ↦ Real.exp (-(v * s ^ 2 / 2))) =
        fun s : ℝ ↦ Real.exp (-(v / 2 * s ^ 2)) := by
      ext s; congr 1; ring
    rw [hrew]
    exact (le_abs_self _).trans_lt hdist
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hgauss_small
  set M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_max_left _ _)
  have hM_gauss : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 :=
    hM₂ M (le_max_right _ _)
  -- Dominated convergence on the compact window `[-M, M]`
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ s in Set.Icc (-M) M,
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)) - g s‖)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ) (μ := volume.restrict (Set.Icc (-M) M))]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ)) ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun s : ℝ ↦
          ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)) - g s‖) :=
        ((continuous_charFun.comp (continuous_id.div_const _)).sub (by fun_prop)).norm
      exact hcont.aestronglyMeasurable
    · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · intro n
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hφ1 : ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤ 1 :=
        norm_charFun_le_one _
      have hg1 : ‖g s‖ ≤ 1 := by
        rw [hg_norm]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, hv])
      linarith [norm_sub_le (charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))) (g s)]
    · refine ae_of_all _ fun s ↦ ?_
      simpa [g] using ((hchar s).sub (tendsto_const_nhds (x := g s))).norm
  have hmid_small : ∀ᶠ n : ℕ in atTop,
      ∫ s in Set.Icc (-M) M,
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)) - g s‖ <
        Real.pi * ε / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdct) (Real.pi * ε / 2) (half_pos hpiε_pos)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hpi_sqrt_ge : ∀ᶠ n : ℕ in atTop, M ≤ Real.pi * Real.sqrt (n : ℝ) :=
    (Tendsto.const_mul_atTop Real.pi_pos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M
  filter_upwards [Filter.eventually_ge_atTop 1, hM₁_tail, hmid_small, hpi_sqrt_ge] with
    n hn htail_n hmid_n hMR_n
  intro x
  set r : ℝ := Real.sqrt (n : ℝ)
  set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
  set φn : ℝ → ℂ := fun s ↦ charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / r)
  have hbound := abs_sqrt_mul_measureReal_sub_gaussian_le μ (hS n) hn hv x
  set A : Set ℝ := {s ∈ I | |s| < M}
  set B : Set ℝ := {s ∈ I | M ≤ |s|}
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun s hsA hsB ↦ not_le.mpr hsA.2 hsB.2
  have hAB_union : A ∪ B = I := by
    ext s; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (lt_or_ge |s| M).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hge ↦ Or.inr ⟨h, hge⟩)⟩
  have hdiff_cont : Continuous (fun s : ℝ ↦ ‖φn s - g s‖) :=
    ((continuous_charFun.comp (continuous_id.div_const r)).sub (by fun_prop)).norm
  have hφn_cont : Continuous (fun s : ℝ ↦ ‖φn s‖) :=
    (continuous_charFun.comp (continuous_id.div_const r)).norm
  have hdiff_intI : IntegrableOn (fun s : ℝ ↦ ‖φn s - g s‖) I :=
    hdiff_cont.continuousOn.integrableOn_Icc
  have hsplit_I : ∫ s in I, ‖φn s - g s‖ =
      (∫ s in A, ‖φn s - g s‖) + ∫ s in B, ‖φn s - g s‖ := by
    rw [← hAB_union, setIntegral_union hAB_disj hB_meas
      (hdiff_intI.mono_set (fun s hs ↦ hs.1)) (hdiff_intI.mono_set (fun s hs ↦ hs.1))]
  have hA_le : ∫ s in A, ‖φn s - g s‖ ≤ ∫ s in Set.Icc (-M) M, ‖φn s - g s‖ :=
    setIntegral_mono_set hdiff_cont.continuousOn.integrableOn_Icc
      (ae_of_all _ fun s ↦ norm_nonneg _) (Eventually.of_forall fun s hs ↦ abs_le.mp hs.2.le)
  have hB_tri : ∫ s in B, ‖φn s - g s‖ ≤
      (∫ s in B, ‖φn s‖) + ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ ‖φn s‖) B :=
      hφn_cont.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(v * s ^ 2 / 2))) B :=
      (integrable_exp_neg_mul_sq_div_two hv).integrableOn
    calc ∫ s in B, ‖φn s - g s‖
        ≤ ∫ s in B, (‖φn s‖ + Real.exp (-(v * s ^ 2 / 2))) :=
          setIntegral_mono_on (hdiff_intI.mono_set fun s hs ↦ hs.1) (h1.add h2) hB_meas fun s _ ↦ by
            rw [← hg_norm s]; exact norm_sub_le (φn s) (g s)
      _ = (∫ s in B, ‖φn s‖) + ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) := integral_add h1 h2
  have hB_φ : ∫ s in B, ‖φn s‖ ≤ Real.pi * ε / 2 := by
    have hint_B1 : IntegrableOn (fun s : ℝ ↦ ‖φn s‖) {s ∈ I | M₁ ≤ |s|} :=
      hφn_cont.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have hsub : B ⊆ {s ∈ I | M₁ ≤ |s|} := fun s hs ↦ ⟨hs.1, (le_max_left M₁ M₂).trans hs.2⟩
    exact (setIntegral_mono_set hint_B1 (ae_of_all _ fun s ↦ norm_nonneg _)
      (Eventually.of_forall hsub)).trans htail_n
  have hB_gauss : ∫ s in B, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 := by
    have hsub : B ⊆ {s : ℝ | M ≤ |s|} := fun s hs ↦ hs.2
    exact (setIntegral_mono_set (integrable_exp_neg_mul_sq_div_two hv).integrableOn
      (ae_of_all _ fun s ↦ (Real.exp_pos _).le) (Eventually.of_forall hsub)).trans_lt hM_gauss
  have hIc_sub : Iᶜ ⊆ {s : ℝ | M ≤ |s|} := by
    intro s hs
    simp only [I, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
    rcases hs with hlt | hgt
    · have : Real.pi * r < |s| := by
        rw [abs_of_neg (by linarith [Real.pi_pos, Real.sqrt_nonneg (n : ℝ)])]; linarith
      exact hMR_n.trans this.le
    · exact hMR_n.trans (hgt.le.trans (le_abs_self s))
  have hIc_gauss : ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) < Real.pi * ε / 4 :=
    (setIntegral_mono_set (integrable_exp_neg_mul_sq_div_two hv).integrableOn
      (ae_of_all _ fun s ↦ (Real.exp_pos _).le) (Eventually.of_forall hIc_sub)).trans_lt hM_gauss
  have hsum_lt :
      (∫ s in I, ‖φn s - g s‖) + ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) < 2 * Real.pi * ε := by
    linarith [hsplit_I, hA_le, hmid_n, hB_tri, hB_φ, hB_gauss, hIc_gauss, hpiε_pos]
  calc |Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} -
          (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v))|
      ≤ (2 * Real.pi)⁻¹ * (∫ s in I, ‖φn s - g s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2)) := hbound
    _ = (2 * Real.pi)⁻¹ * ((∫ s in I, ‖φn s - g s‖) + ∫ s in Iᶜ, Real.exp (-(v * s ^ 2 / 2))) := by
        ring
    _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = ε := by field_simp [Real.pi_ne_zero]

/-- Existential convenience corollary of `satisfiesLatticeLocalCLTWith_of_charFun_and_tail`. -/
theorem satisfiesLatticeLocalCLT_of_charFun_and_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} (hS : ∀ n, Measurable (S n)) {v : ℝ} (hv : 0 < v)
    (hchar : ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦ charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ)))
        atTop (𝓝 (Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)))))
    (htail : ∀ ε > 0, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
          M ≤ |s|},
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤ ε) :
    SatisfiesLatticeLocalCLT μ S :=
  ⟨v, satisfiesLatticeLocalCLTWith_of_charFun_and_tail hS hv hchar htail⟩

/-! ### Nontrivial Positive and Negative Witnesses -/

/-- Negative witness: on any probability space `(Ω, μ)`, the constant-zero sequence fails the
lattice local central limit theorem because `√n · μ({0 = 0}) = √n → +∞`. -/
theorem not_satisfiesLatticeLocalCLT_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ SatisfiesLatticeLocalCLT μ (fun _ _ ↦ (0 : ℤ)) := by
  rintro ⟨v, hv⟩
  obtain ⟨_, hε⟩ := satisfiesLatticeLocalCLTWith_iff_forall_eventually.mp hv
  have h1 : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < 1 / Real.sqrt (2 * Real.pi * v) + 1 := by
    filter_upwards [hε 1 zero_lt_one] with n hn
    have h0 := hn 0
    simp only [Set.ofPred_true, probReal_univ, mul_one, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero] at h0
    linarith [(abs_lt.mp h0).2]
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (2 * Real.pi * v) + 1 ≤ Real.sqrt (n : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n, hlt, hge⟩ := (h1.and hlarge).exists
  exact not_lt.mpr hge hlt

private def lazyWalkStep : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 0
  | 3 => 0

private noncomputable def lazyWalkStepMeasure : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_lazyWalkStepMeasure :
    IsProbabilityMeasure lazyWalkStepMeasure := by
  constructor
  simp [lazyWalkStepMeasure, ENNReal.inv_mul_cancel]

private lemma charFun_lazyWalkStepMeasure (t : ℝ) :
    charFun (lazyWalkStepMeasure.map (fun a : Fin 4 ↦ (lazyWalkStep a : ℝ))) t =
      (((1 + Real.cos t) / 2 : ℝ) : ℂ) := by
  rw [charFun_apply_real,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  simp only [lazyWalkStepMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [integral_count, Fin.sum_univ_four]
  simp only [lazyWalkStep, Int.cast_one, Int.cast_neg, Int.cast_zero, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_zero, mul_one, mul_neg, mul_zero, zero_mul,
    Complex.exp_zero, Complex.real_smul]
  have hcos : Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) =
      2 * Complex.cos (t : ℂ) := by
    rw [Complex.cos]; ring
  push_cast
  linear_combination (4 : ℂ)⁻¹ * hcos

private lemma tendsto_half_one_add_cos_pow (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2) ^ n)
      atTop (𝓝 (Real.exp (-(s ^ 2 / 4)))) := by
  by_cases hs : s = 0
  · subst hs; simp
  have hxn_zero : Tendsto (fun n : ℕ ↦ s / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hhalf_zero : Tendsto (fun n : ℕ ↦ s / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_div, mul_comm] using hxn_zero.div_const (2 : ℝ)
  have hhalf_ne : ∀ᶠ n : ℕ in atTop, s / (2 * Real.sqrt (n : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_ne_zero hs (mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')
  have hhalf_nhds : Tendsto (fun n : ℕ ↦ s / (2 * Real.sqrt (n : ℝ))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf_zero hhalf_ne
  have hsin_ratio :
      Tendsto (fun n : ℕ ↦ Real.sin (s / (2 * Real.sqrt (n : ℝ))) / (s / (2 * Real.sqrt (n : ℝ))))
        atTop (𝓝 1) := by
    have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp hhalf_nhds
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hcomp
  let y : ℕ → ℝ := fun n ↦ (Real.sin (s / (2 * Real.sqrt (n : ℝ)))) ^ 2
  have hy_zero : Tendsto y atTop (𝓝 0) := by
    simpa [y] using ((Real.continuous_sin.tendsto 0).comp hhalf_zero).pow 2
  have hy_pos : ∀ᶠ n : ℕ in atTop, 0 < y n := by
    have hsmall : ∀ᶠ n : ℕ in atTop, |s / (2 * Real.sqrt (n : ℝ))| < Real.pi := by
      have h := (continuous_abs.tendsto 0).comp hhalf_zero
      rw [abs_zero] at h; exact h.eventually (gt_mem_nhds Real.pi_pos)
    filter_upwards [hhalf_ne, hsmall] with n hne hlt
    have hsin_ne : Real.sin (s / (2 * Real.sqrt (n : ℝ))) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hsp :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by rwa [abs_of_neg hneg] at hlt)
        rw [Real.sin_neg] at hsp; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by rwa [abs_of_pos hpos] at hlt)).ne'
    exact sq_pos_of_ne_zero hsin_ne
  have hneg_y_nhds : Tendsto (fun n : ℕ ↦ -y n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hy_zero.neg)
      (hy_pos.mono fun _ hn ↦ neg_ne_zero.mpr hn.ne')
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (1 - y n) / y n) atTop (𝓝 (-1)) := by
    have hder := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
    have hcomp : Tendsto (fun n : ℕ ↦ -((-y n)⁻¹ • (Real.log (1 + -y n) - Real.log 1)))
        atTop (𝓝 (-1)) := by
      simpa using (hder.comp hneg_y_nhds).neg
    refine hcomp.congr' (hy_pos.mono fun n _ ↦ ?_)
    simp only [smul_eq_mul, Real.log_one, sub_zero]
    rw [sub_eq_add_neg, div_eq_inv_mul, inv_neg]; ring
  have hny : Tendsto (fun n : ℕ ↦ (n : ℝ) * y n) atTop (𝓝 (s ^ 2 / 4)) := by
    have hsq := (hsin_ratio.pow 2).const_mul (s ^ 2 / 4)
    rw [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [y]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hs, hn_pos.ne']; ring
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * Real.log (1 - y n))) atTop
        (𝓝 (Real.exp (-(s ^ 2 / 4)))) := by
    have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - y n)) atTop (𝓝 (-(s ^ 2 / 4))) := by
      have hm := hny.mul hlog_ratio
      rw [mul_neg_one] at hm
      exact hm.congr' (hy_pos.mono fun n hn ↦ by field_simp [hn.ne'])
    exact (Real.continuous_exp.tendsto _).comp hprod
  refine hexp_lim.congr' ?_
  filter_upwards [hy_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hcos_id : (1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2 = 1 - y n := by
    have h := Real.sin_sq_eq_half_sub (s / (2 * Real.sqrt (n : ℝ)))
    have h2 : 2 * (s / (2 * Real.sqrt (n : ℝ))) = s / Real.sqrt (n : ℝ) := by ring
    rw [h2] at h; dsimp only [y]; linarith
  rw [hcos_id, ← Real.rpow_natCast, Real.rpow_def_of_pos (sub_pos.mpr hn), mul_comm]

/-- Positive non-vacuity witness on the nontrivial product probability space `ℕ → Fin 4`: the lazy
symmetric random walk with steps in `{-1, 0, 1}` (`P(1) = P(-1) = 1/4`, `P(0) = 1/2`) satisfies the
lattice local central limit theorem with variance `1 / 2`. -/
theorem exists_satisfiesLatticeLocalCLTWith_nontrivial :
    Nontrivial (ℕ → Fin 4) ∧
      ∃ (μ : Measure (ℕ → Fin 4)) (_ : IsProbabilityMeasure μ) (S : ℕ → (ℕ → Fin 4) → ℤ),
        (∀ n, Measurable (S n)) ∧ SatisfiesLatticeLocalCLTWith μ S (1 / 2) := by
  have : IsProbabilityMeasure lazyWalkStepMeasure := isProbabilityMeasure_lazyWalkStepMeasure
  let μ : Measure (ℕ → Fin 4) := Measure.infinitePi (fun _ : ℕ ↦ lazyWalkStepMeasure)
  let S : ℕ → (ℕ → Fin 4) → ℤ := fun n ω ↦ ∑ k ∈ Finset.range n, lazyWalkStep (ω k)
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦
      (measurable_of_countable lazyWalkStep).comp (measurable_pi_apply k)
  have hchar_eq : ∀ n : ℕ, ∀ t : ℝ,
      charFun (μ.map (fun ω ↦ (S n ω : ℝ))) t = (((1 + Real.cos t) / 2 : ℝ) : ℂ) ^ n := by
    intro n t
    let X : ℕ → (ℕ → Fin 4) → ℝ := fun k ω ↦ (lazyWalkStep (ω k) : ℝ)
    have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦
      (measurable_of_countable (fun a : Fin 4 ↦ (lazyWalkStep a : ℝ))).comp (measurable_pi_apply k)
    have hindep : iIndepFun X μ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ lazyWalkStepMeasure)
        (X := fun _ (a : Fin 4) ↦ (lazyWalkStep a : ℝ))
        (fun _ ↦ measurable_of_countable _)
    have hfun_eq : (fun ω : ℕ → Fin 4 ↦ (S n ω : ℝ)) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω := by
      ext ω; simp [S, X]
    rw [hfun_eq]
    have hprod := congrFun
      ((hindep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        (fun k _ ↦ (hX_meas k).aemeasurable)) t
    rw [hprod, Finset.prod_apply]
    have hterm : ∀ k ∈ Finset.range n,
        charFun (μ.map (X k)) t = (((1 + Real.cos t) / 2 : ℝ) : ℂ) := fun k _ ↦ by
      have hmap : μ.map (X k) = lazyWalkStepMeasure.map (fun a : Fin 4 ↦ (lazyWalkStep a : ℝ)) := by
        have hcomp :
            X k = (fun a : Fin 4 ↦ (lazyWalkStep a : ℝ)) ∘ (fun ω : ℕ → Fin 4 ↦ ω k) := rfl
        rw [hcomp, ← Measure.map_map
          (measurable_of_countable (fun a : Fin 4 ↦ (lazyWalkStep a : ℝ)))
          (measurable_pi_apply k), Measure.infinitePi_map_eval]
      rw [hmap, charFun_lazyWalkStepMeasure]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  refine ⟨inferInstance, μ, inferInstance, S, hS_meas, ?_⟩
  refine satisfiesLatticeLocalCLTWith_of_charFun_and_tail hS_meas (by norm_num : (0 : ℝ) < 1 / 2)
    ?_ ?_
  · intro s
    have hlim := (Complex.continuous_ofReal.tendsto _).comp (tendsto_half_one_add_cos_pow s)
    have htarget : ((Real.exp (-(s ^ 2 / 4)) : ℝ) : ℂ) =
        Complex.exp (-((1 / 2 * s ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [htarget] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [Function.comp_def, hchar_eq n (s / Real.sqrt (n : ℝ))]
    push_cast; rfl
  · intro ε hε
    have ha_pos : 0 < (Real.pi ^ 2)⁻¹ := by positivity
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_tail_exp_neg_mul_sq ha_pos))
      ε hε
    set M : ℝ := max M₀ 1
    refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hM_bound : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2)) ≤ ε := by
      have hdist := hM₀ M (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hdist
      exact ((le_abs_self _).trans_lt hdist).le
    set B : Set ℝ := {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
      M ≤ |s|}
    have hB_meas : MeasurableSet B :=
      measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
    have hB_int_lhs : IntegrableOn
        (fun s : ℝ ↦ ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖) B :=
      (continuous_charFun.comp
        (continuous_id.div_const _)).norm.continuousOn.integrableOn_Icc.mono_set fun s hs ↦ hs.1
    have hB_int_rhs : IntegrableOn (fun s : ℝ ↦ Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2))) B :=
      ((integrable_exp_neg_mul_sq ha_pos).congr (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
    have hpt : ∀ s ∈ B,
        ‖charFun (μ.map (fun ω ↦ (S n ω : ℝ))) (s / Real.sqrt (n : ℝ))‖ ≤
          Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2)) := by
      intro s hs
      have hts : |s / Real.sqrt (n : ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        exact abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2⟩
      have hcos_nonneg : 0 ≤ (1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2 := by
        linarith [Real.neg_one_le_cos (s / Real.sqrt (n : ℝ))]
      have hcos_le : (1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2 ≤
          Real.exp (-((Real.pi ^ 2)⁻¹ * (s / Real.sqrt (n : ℝ)) ^ 2)) := by
        have hstep := Real.cos_le_one_sub_mul_cos_sq hts
        have hlin : (1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2 ≤
            1 - (Real.pi ^ 2)⁻¹ * (s / Real.sqrt (n : ℝ)) ^ 2 := by
          rw [div_eq_mul_inv 2 (Real.pi ^ 2)] at hstep; linarith
        exact hlin.trans (by simpa [sub_eq_add_neg, add_comm] using
          Real.add_one_le_exp (-((Real.pi ^ 2)⁻¹ * (s / Real.sqrt (n : ℝ)) ^ 2)))
      rw [hchar_eq n (s / Real.sqrt (n : ℝ)), norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcos_nonneg]
      calc ((1 + Real.cos (s / Real.sqrt (n : ℝ))) / 2) ^ n
          ≤ (Real.exp (-((Real.pi ^ 2)⁻¹ * (s / Real.sqrt (n : ℝ)) ^ 2))) ^ n :=
            pow_le_pow_left₀ hcos_nonneg hcos_le n
        _ = Real.exp ((n : ℝ) * -((Real.pi ^ 2)⁻¹ * (s / Real.sqrt (n : ℝ)) ^ 2)) := by
            rw [← exp_natCast_mul]
        _ = Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2)) := by
            congr 1; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    have hmono1 := setIntegral_mono_on hB_int_lhs hB_int_rhs hB_meas hpt
    have hmono2 : ∫ s in B, Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2)) ≤
        ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-((Real.pi ^ 2)⁻¹ * s ^ 2)) :=
      setIntegral_mono_set
        ((integrable_exp_neg_mul_sq ha_pos).congr (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
        (ae_of_all _ fun s ↦ (Real.exp_pos _).le) (Eventually.of_forall fun s hs ↦ hs.2)
    exact (hmono1.trans hmono2).trans hM_bound

end ProbabilityTheory
