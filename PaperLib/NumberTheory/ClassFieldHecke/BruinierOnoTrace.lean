module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoOrbit

import PaperLib.NumberTheory.Farey.Neighbors
import PaperLib.NumberTheory.Modular.FordCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bruinier–Ono Algebraic Formula for the Partition Function

This module completes the unconditional proof under standard Lean axioms of the Bruinier–Ono
partition trace formula
`TauCeti.bruinierOnoPClass_tsum_eq`: for every $n \ge 1$,
$$
  \sum_{q \in \mathcal{Q}_n} \mathcal{P}(\tau_q) = (24n - 1)\,p(n).
$$

Combining the orbit unfolding `bruinierOnoPClass_finsum_eq_tsum_salie` and the global primitive
`partPrimitive n` from `PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoOrbit` with
Rademacher's Ford-circle contour integration:

1. **Half-integer vertical-line Fourier inversion**: evaluates
   $\int_{-\infty}^{\infty} \exp\bigl(A(1 + iu) + B/(1 + iu)\bigr) (1 + iu)^{-5/2}\,du$
   via complex Gaussian integration by parts, Fourier inversion on $\mathbb{R}$, and the power
   series of `maassPhi`: equals $\frac{\sqrt{\pi A}}{B}\Phi(2\sqrt{AB})$ for $A > 0, B > 0$,
   and vanishes identically for $A \le 0, B > 0$.
2. **Ford-circle arc transformation and tail estimates**: applies `eta_transform_and_norm`,
   `inv_etaMultiplier_mul_exp`, and `hasSum_partition_mul_pow` along each Ford circle arc
   $\tau(u) = h/k + i / (k^2 (1 + iu))$, evaluates the full-line integral to the exact
   Salié–Maass summand, and bounds the left/right tails by $O(k^{-1} N^{-3/2})$ using
   $(1 + u^2)^{-5/4} \le 2^{5/4} (1 + u)^{-5/2}$ and $k + k_i > N$.
3. **Farey–Ford dissection and main theorem**: telescopes `partPrimitive n` across the Farey
   sequence of order $N$, sums the main terms via `salie_selberg_sum`, shows the total error is
   $O(N^{-1/2}) \to 0$, and concludes `bruinierOnoPClass_tsum_eq` by uniqueness of limits.
-/

public section

open Complex Filter Finset MeasureTheory Real Set Topology UpperHalfPlane
open PaperLib.NumberTheory.ClassFieldHecke
open scoped BigOperators FourierTransform Nat UpperHalfPlane

namespace TauCeti

/-! ### 1. Half-Integer Laplace and Vertical-Line Fourier-Inversion Integrals -/

private lemma cpow_ofReal_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (r : ℂ) :
    ((a : ℂ) * z) ^ r = (a : ℂ) ^ r * z ^ r := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero haC hz), Complex.log_ofReal_mul ha hz,
    Complex.ofReal_log ha.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero haC,
    ← Complex.cpow_def_of_ne_zero hz]

private lemma arg_ne_pi_of_re_pos {z : ℂ} (hz : 0 < z.re) : z.arg ≠ Real.pi :=
  ne_of_lt ((Complex.arg_le_pi_div_two_iff.mpr (.inl hz.le)).trans_lt (half_lt_self Real.pi_pos))

private lemma one_add_I_mul_re_pos (u : ℝ) : 0 < ((1 : ℂ) + Complex.I * (u : ℂ)).re := by
  simp

private lemma one_add_I_mul_ne_zero (u : ℝ) : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma norm_one_add_I_mul (u : ℝ) :
    ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ = Real.sqrt (1 + u ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring_nf

private lemma norm_one_add_I_mul_cpow_neg_half (m : ℕ) (u : ℝ) :
    ‖((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))‖ =
      (1 + u ^ 2) ^ (-((m : ℝ) / 2 + 5 / 4)) := by
  have hcast : -((m : ℂ) + 5 / 2) = ((-((m : ℝ) + 5 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_cpow_real, norm_one_add_I_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma norm_one_add_I_mul_cpow_neg_half_le (m : ℕ) (u : ℝ) :
    ‖((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))‖ ≤ (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := by
  rw [norm_one_add_I_mul_cpow_neg_half]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u])
    (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma rpow_one_add_sq_le_inv (u : ℝ) :
    (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) ≤ (1 + u ^ 2)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by norm_num)

private lemma integrable_rpow_one_add_sq :
    Integrable fun u : ℝ ↦ (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
  · exact (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (by positivity)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_one_add_sq_le_inv u

private lemma integrableOn_pow_cexp_neg_sq (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (-z * (x : ℂ) ^ 2)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (m : ℝ) * Real.exp (-z.re * x ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hz (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
    Real.rpow_natCast]
  have hre : (-z * (x : ℂ) ^ 2).re = -z.re * x ^ 2 := by
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
      Complex.neg_re]
  rw [hre]

private lemma tendsto_pow_cexp_neg_sq_atTop (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (-z * (x : ℂ) ^ 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlin : Tendsto (fun x : ℝ ↦ (z.re)⁻¹ ^ m * ((z.re * x) ^ m * Real.exp (-(z.re * x))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop hz)).const_mul ((z.re)⁻¹ ^ m)
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hxsq : x ≤ x ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx0, Complex.norm_exp]
  have hre : (-z * (x : ℂ) ^ 2).re = -z.re * x ^ 2 := by
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
      Complex.neg_re]
  rw [hre]
  have hinv : (z.re)⁻¹ ^ m * ((z.re * x) ^ m * Real.exp (-(z.re * x))) =
      x ^ m * Real.exp (-z.re * x) := by
    rw [← mul_assoc, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz.ne', one_pow, one_mul,
      neg_mul]
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx0 m)

private lemma integral_Ioi_pow_two_mul_cexp_neg_sq (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (2 * k) * Complex.exp (-z * (x : ℂ) ^ 2)) =
      (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k + 1) * (k ! : ℝ)) *
        Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-((k : ℂ) + 1 / 2)) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  induction k with
  | zero =>
    have hbase := integral_gaussian_complex_Ioi hz
    simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      Nat.cast_zero]
    rw [hbase]
    have hdiv : ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
      rw [div_eq_mul_inv, cpow_ofReal_mul Real.pi_pos (inv_ne_zero hz0),
        Complex.inv_cpow z _ (arg_ne_pi_of_re_pos hz), ← Complex.cpow_neg,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow Real.pi_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hdiv]
    push_cast; ring
  | succ k ih =>
    let G : ℝ → ℂ := fun x ↦ -((2 * z)⁻¹) * (x : ℂ) ^ (2 * k + 1) * Complex.exp (-z * (x : ℂ) ^ 2)
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt G
          ((x : ℂ) ^ (2 * (k + 1)) * Complex.exp (-z * (x : ℂ) ^ 2) -
            (((2 * k + 1 : ℕ) : ℂ) / (2 * z)) *
              ((x : ℂ) ^ (2 * k) * Complex.exp (-z * (x : ℂ) ^ 2))) x := by
      intro x _
      have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℂ) * (x : ℂ) ^ (2 * k)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow (2 * k + 1)
      have hsq : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ) ^ 2) (-2 * z * (x : ℂ)) x := by
        have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow 2
        simpa [mul_assoc, mul_left_comm, mul_comm] using h2.const_mul (-z)
      have hmul := (hp.const_mul (-((2 * z)⁻¹))).mul hsq.cexp
      refine hmul.congr_deriv ?_
      have hpow : (x : ℂ) ^ (2 * (k + 1)) = (x : ℂ) ^ (2 * k + 1) * (x : ℂ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      rw [hpow]
      field_simp [hz0]
      ring
    have hint1 := integrableOn_pow_cexp_neg_sq (2 * (k + 1)) hz
    have hint2 := (integrableOn_pow_cexp_neg_sq (2 * k) hz).const_mul
      (((2 * k + 1 : ℕ) : ℂ) / (2 * z))
    have htend : Tendsto G atTop (𝓝 0) := by
      have h1 := (tendsto_pow_cexp_neg_sq_atTop (2 * k + 1) hz).const_mul (-((2 * z)⁻¹))
      rw [mul_zero] at h1
      exact h1.congr fun x ↦ by simp only [G, mul_assoc]
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero, integral_sub hint1 hint2, integral_const_mul] at hibp
    have hstep :
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (2 * (k + 1)) * Complex.exp (-z * (x : ℂ) ^ 2)) =
          (((2 * k + 1 : ℕ) : ℂ) / (2 * z)) *
            (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (2 * k) * Complex.exp (-z * (x : ℂ) ^ 2)) :=
      sub_eq_zero.mp hibp
    rw [hstep, ih]
    have hzpow : z ^ (-((k : ℂ) + 1 / 2)) / z = z ^ (-(((k + 1 : ℕ) : ℂ) + 1 / 2)) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one z, ← Complex.cpow_add _ _ hz0]
      congr 1; push_cast; ring
    have hfac :
        (((2 * k + 1 : ℕ) : ℝ) / 2) *
            ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k + 1) * (k ! : ℝ)) *
              Real.sqrt Real.pi) =
          (Nat.factorial (2 * (k + 1)) : ℝ) /
              ((2 : ℝ) ^ (2 * (k + 1) + 1) * ((k + 1)! : ℝ)) * Real.sqrt Real.pi := by
      have h1 : (2 * (k + 1))! = (2 * k + 2) * ((2 * k + 1) * (2 * k)!) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have h2 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [h1, h2, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      push_cast; field_simp [hk1, hkf]; ring
    calc (((2 * k + 1 : ℕ) : ℂ) / (2 * z)) *
            ((((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k + 1) * (k ! : ℝ)) *
              Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-((k : ℂ) + 1 / 2)))
        = (((((2 * k + 1 : ℕ) : ℝ) / 2) *
            ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k + 1) * (k ! : ℝ)) *
              Real.sqrt Real.pi) : ℝ) : ℂ) * (z ^ (-((k : ℂ) + 1 / 2)) / z) := by
            push_cast; field_simp [hz0]
      _ = _ := by rw [hfac, hzpow]

private lemma integral_Ioi_rpow_cexp_neg (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), ((t ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) =
      (((Nat.factorial (2 * m + 3) : ℝ) / ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ)) *
        Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-((m : ℂ) + 5 / 2)) := by
  let g : ℝ → ℂ := fun t ↦ ((t ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two
  rw [← hsub]
  have hcongr :
      (∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ))) =
        (2 : ℂ) * ∫ x in Ioi (0 : ℝ),
          (x : ℂ) ^ (2 * (m + 2)) * Complex.exp (-z * (x : ℂ) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have hrpow : (x ^ (2 : ℝ)) ^ ((m : ℝ) + 3 / 2) = x ^ (2 * m + 3) := by
      rw [← Real.rpow_mul hx0.le, show (2 : ℝ) * ((m : ℝ) + 3 / 2) = ((2 * m + 3 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
    have hx1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    rw [Complex.real_smul, hx1]
    simp only [g]
    rw [hrpow, hx2]
    push_cast
    rw [show 2 * (m + 2) = (2 * m + 3) + 1 by omega, pow_succ]
    ring
  rw [hcongr, integral_Ioi_pow_two_mul_cexp_neg_sq (m + 2) hz, ← mul_assoc]
  have hpow_eq : z ^ (-(((m + 2 : ℕ) : ℂ) + 1 / 2)) = z ^ (-((m : ℂ) + 5 / 2)) := by
    congr 1; push_cast; ring
  rw [hpow_eq]
  congr 1
  have hfac :
      (2 : ℝ) * ((Nat.factorial (2 * (m + 2)) : ℝ) /
          ((2 : ℝ) ^ (2 * (m + 2) + 1) * ((m + 2)! : ℝ)) * Real.sqrt Real.pi) =
        (Nat.factorial (2 * m + 3) : ℝ) / ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ)) *
          Real.sqrt Real.pi := by
    have h1 : (2 * (m + 2))! = (2 * m + 4) * (2 * m + 3)! := by
      rw [show 2 * (m + 2) = (2 * m + 3) + 1 by omega, Nat.factorial_succ]
    have h2 : (m + 2)! = (m + 2) * (m + 1)! := Nat.factorial_succ (m + 1)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [h1, h2, show 2 * (m + 2) + 1 = (2 * m + 3) + 2 by omega, pow_add]
    push_cast
    field_simp [hm2, hmf]
    ring
  exact_mod_cast hfac

private lemma integral_cexp_mul_cpow_neg_half (m : ℕ) (A : ℝ) :
    (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))) =
      if 0 ≤ A then
        ((2 * Real.pi * ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ) /
          ((Nat.factorial (2 * m + 3) : ℝ) * Real.sqrt Real.pi)) *
          A ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ)
      else 0 := by
  let c : ℝ := (2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ) /
    ((Nat.factorial (2 * m + 3) : ℝ) * Real.sqrt Real.pi)
  let f : ℝ → ℂ := fun t ↦
    if 0 ≤ t then ((c * t ^ ((m : ℝ) + 3 / 2) * Real.exp (-t) : ℝ) : ℂ) else 0
  have hexp_pos : (0 : ℝ) < (m : ℝ) + 3 / 2 := by positivity
  have hzero_rpow : (0 : ℝ) ^ ((m : ℝ) + 3 / 2) = 0 := Real.zero_rpow hexp_pos.ne'
  have hf_cont : Continuous f := by
    refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun t ht ↦ ?_
    · refine Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le)).mul
          (by fun_prop))
    · subst ht; simp [hzero_rpow]
  have hf_int_Ioi : IntegrableOn
      (fun t : ℝ ↦ ((c * t ^ ((m : ℝ) + 3 / 2) * Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    have hr := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (m : ℝ) + 3 / 2)
      (by linarith) zero_lt_one
    have hr' : IntegrableOn (fun t : ℝ ↦ c * t ^ ((m : ℝ) + 3 / 2) * Real.exp (-t)) (Ioi 0) :=
      IntegrableOn.congr_fun (hr.const_mul c) (fun _ _ ↦ by simp only [Real.rpow_one]; ring)
        measurableSet_Ioi
    exact hr'.ofReal
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hf_int_Ioi.congr_fun (fun t ht ↦ by simp [f, ht.le]) measurableSet_Ioi⟩
    refine (integrableOn_zero (s := Iic (0 : ℝ))).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [f, hzero_rpow]
    · simp [f, hlt.not_ge]
  have hFf : ∀ w : ℝ,
      (𝓕 f) w = ((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I) ^ (-((m : ℂ) + 5 / 2)) := by
    intro w
    rw [Real.fourier_eq]
    have hsmul : (∫ t : ℝ, 𝐞 (-inner ℝ t w) • f t) =
        ∫ t : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      push_cast; congr 2; ring
    have hint_all : Integrable fun t : ℝ ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t := by
      refine hf_int.norm.mono'
        ((by fun_prop : Continuous _).aestronglyMeasurable.mul hf_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero, one_mul]
    have hzero : ∫ t in Iic (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp [f, hzero_rpow]
      · simp [f, hlt.not_ge]
    rw [hsmul, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, hzero, zero_add]
    have hIoi : (∫ t in Ioi (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t) =
        (c : ℂ) * ∫ t in Ioi (0 : ℝ),
          ((t ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) *
            Complex.exp (-((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I) * (t : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [f, ht.le, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [show Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) *
            ((c : ℂ) * ((t ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) * Complex.exp (-(t : ℂ))) =
          (c : ℂ) * (((t ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) *
              Complex.exp (-(t : ℂ)))) by ring, ← Complex.exp_add]
      congr 3; ring
    have hzre : (0 : ℝ) < ((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I).re := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hIoi, integral_Ioi_rpow_cexp_neg m hzre, ← mul_assoc]
    have hcancel : (c : ℂ) *
        (((Nat.factorial (2 * m + 3) : ℝ) / ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ)) *
          Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
      have hreal : c * ((Nat.factorial (2 * m + 3) : ℝ) /
          ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ)) * Real.sqrt Real.pi) = 1 := by
        dsimp only [c]
        have h1 : (Nat.factorial (2 * m + 3) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h3 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [h1, h2, h3]
      exact_mod_cast hreal
    rw [hcancel, one_mul]
  have hFf_int : Integrable (𝓕 f) := by
    have hdom : Integrable (fun w : ℝ ↦ (1 + (2 * Real.pi * w) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcont_Ff : Continuous (𝓕 f) := by
      rw [funext hFf]
      refine Continuous.cpow (by fun_prop) continuous_const fun w ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.mul_re, Complex.mul_im]))
    refine hdom.mono' hcont_Ff.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [hFf, show (1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I =
        (1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) by push_cast; ring]
    exact (norm_one_add_I_mul_cpow_neg_half_le m (2 * Real.pi * w)).trans
      (rpow_one_add_sq_le_inv (2 * Real.pi * w))
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) A
  rw [Real.fourierInv_eq] at hinv
  have hinv' : (∫ w : ℝ, Complex.exp (2 * (Real.pi : ℂ) * (A : ℂ) * (w : ℂ) * Complex.I) *
      ((1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)) ^ (-((m : ℂ) + 5 / 2))) = f A := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [hFf, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [show (1 : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (w : ℂ)) =
        (1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I by ring]
    congr 2; ring
  have hscale :
      (∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))) = (2 * (Real.pi : ℂ)) * f A := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul] at hcomp
    have hrew : (∫ w : ℝ, Complex.exp ((A : ℂ) * (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ))) *
        ((1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)) ^ (-((m : ℂ) + 5 / 2))) = f A := by
      rw [← hinv']
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; push_cast; congr 2; ring
    rw [hrew] at hcomp
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    calc _ = (2 * (Real.pi : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) *
            ∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
              ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))) := by
            push_cast; field_simp [h2pi]
      _ = (2 * (Real.pi : ℂ)) * f A := by rw [← hcomp]
  have hfactor :
      (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2))) =
      Complex.exp (A : ℂ) *
        ∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
          ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [mul_add, mul_one, Complex.exp_add, mul_assoc]
  rw [hfactor, hscale]
  by_cases hA : 0 ≤ A
  · simp only [f, hA, ↓reduceIte]
    have hexp : Complex.exp (A : ℂ) * Complex.exp (-(A : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    push_cast
    calc Complex.exp (A : ℂ) *
          (2 * (Real.pi : ℂ) * ((c : ℂ) * ((A ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ) *
            Complex.exp (-(A : ℂ))))
        = (Complex.exp (A : ℂ) * Complex.exp (-(A : ℂ))) *
          (2 * (Real.pi : ℂ) * (c : ℂ) * ((A ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hexp, one_mul]; simp only [c]; push_cast; ring
  · simp [f, hA]

private lemma hasSum_maassPhi {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun m : ℕ ↦ (4 * ((m + 1 : ℕ) : ℝ) / (Nat.factorial (2 * m + 3) : ℝ)) *
      x ^ (2 * m + 2)) (maassPhi x) := by
  have h1 := ((Real.hasSum_cosh x).sub ((Real.hasSum_sinh x).div_const x)).mul_left (2 : ℝ)
  have hshift := (hasSum_nat_add_iff' (f := fun j : ℕ ↦
      2 * (x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) -
        x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) / x)) 1).mpr h1
  have h0 : (∑ i ∈ Finset.range 1,
      2 * (x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ) -
        x ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ) / x)) = 0 := by
    simp [div_self hx]
  rw [h0, sub_zero, ← maassPhi_def] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  have hfac : (2 * m + 3)! = (2 * m + 3) * (2 * m + 2)! := Nat.factorial_succ (2 * m + 2)
  have hf2 : ((2 * m + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
    hfac, show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ]
  push_cast; field_simp [hx, hf2, hf3]; ring

/-- The vertical-line kernel $\exp(A(1 + iu) + B/(1 + iu)) (1 + iu)^{-5/2}$. -/
private noncomputable def etaFordKernel (A B : ℝ) (u : ℝ) : ℂ :=
  Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
      (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) *
    ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ))

private lemma continuous_etaFordKernel (A B : ℝ) : Continuous (etaFordKernel A B) := by
  refine Continuous.mul ?_ ?_
  · refine Complex.continuous_exp.comp ((by fun_prop : Continuous _).add ?_)
    exact Continuous.div continuous_const (by fun_prop) one_add_I_mul_ne_zero
  · exact Continuous.cpow (by fun_prop) continuous_const fun u ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_I_mul_re_pos u))

private lemma norm_etaFordKernel_le (A : ℝ) {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    ‖etaFordKernel A B u‖ ≤ Real.exp (A + B) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := by
  simp only [etaFordKernel, norm_mul, Complex.norm_exp]
  have hpow : ‖((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ))‖ =
      (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := by
    simpa using norm_one_add_I_mul_cpow_neg_half 0 u
  rw [hpow]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Complex.add_re]
  have hre1 : ((A : ℂ) * (1 + Complex.I * (u : ℂ))).re = A := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre2 : ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))).re = B / (1 + u ^ 2) := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    ring
  rw [hre1, hre2]
  linarith [div_le_self hB (by nlinarith [sq_nonneg u] : (1 : ℝ) ≤ 1 + u ^ 2)]

private lemma integrable_etaFordKernel (A : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (etaFordKernel A B) :=
  (integrable_rpow_one_add_sq.const_mul (Real.exp (A + B))).mono'
    (continuous_etaFordKernel A B).aestronglyMeasurable
    (Eventually.of_forall (norm_etaFordKernel_le A hB))

private lemma integral_etaFordKernel (A : ℝ) {B : ℝ} (hB : 0 < B) :
    (∫ u : ℝ, etaFordKernel A B u) =
      if 0 < A then
        ((Real.sqrt (Real.pi * A) / B * maassPhi (2 * Real.sqrt (A * B)) : ℝ) : ℂ)
      else 0 := by
  let F : ℕ → ℝ → ℂ := fun m u ↦
    ((B ^ m / (m ! : ℝ) : ℝ) : ℂ) *
      (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2)))
  have hpt : ∀ u : ℝ, HasSum (fun m : ℕ ↦ F m u) (etaFordKernel A B u) := fun u ↦ by
    have hexp : HasSum
        (fun m : ℕ ↦ ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) ^ m / (m ! : ℂ))
        (Complex.exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ)))) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ)))
    have hmul := hexp.mul_left (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
      ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ)))
    have hlim :
        Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
            ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ)) *
            Complex.exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) =
          etaFordKernel A B u := by
      simp only [etaFordKernel, Complex.exp_add]; ring
    rw [← hlim]
    refine hmul.congr_fun fun m ↦ ?_
    have hw0 := one_add_I_mul_ne_zero u
    have hpow : ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ)) *
        (((1 : ℂ) + Complex.I * (u : ℂ)) ^ m)⁻¹ =
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-((m : ℂ) + 5 / 2)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hw0]
      congr 1; ring
    dsimp only [F]
    rw [← hpow, div_pow, div_eq_mul_inv ((B : ℂ) ^ m), div_eq_mul_inv _ ((m ! : ℂ)),
      div_eq_mul_inv (B ^ m : ℝ)]
    push_cast; ring
  have hF_norm : ∀ m : ℕ, ∀ u : ℝ,
      ‖F m u‖ ≤ (B ^ m / (m ! : ℝ) * Real.exp A) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := fun m u ↦ by
    simp only [F, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ B ^ m / (m ! : ℝ)), Complex.norm_exp]
    have hre : ((A : ℂ) * (1 + Complex.I * (u : ℂ))).re = A := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_one_add_I_mul_cpow_neg_half_le m u) (by positivity)
  have hF_cont : ∀ m : ℕ, Continuous (F m) := fun m ↦ by
    refine Continuous.mul continuous_const (Continuous.mul (by fun_prop) ?_)
    exact Continuous.cpow (by fun_prop) continuous_const fun u ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_I_mul_re_pos u))
  have hF_int : ∀ m : ℕ, Integrable (F m) := fun m ↦
    (integrable_rpow_one_add_sq.const_mul (B ^ m / (m ! : ℝ) * Real.exp A)).mono'
      (hF_cont m).aestronglyMeasurable (Eventually.of_forall (hF_norm m))
  have hF_sum : Summable fun m : ℕ ↦ ∫ u : ℝ, ‖F m u‖ := by
    have hbound : Summable fun m : ℕ ↦
        (B ^ m / (m ! : ℝ) * Real.exp A) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) :=
      (((NormedSpace.expSeries_div_hasSum_exp B).summable).mul_right (Real.exp A)).mul_right _
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hbound
    calc ∫ u : ℝ, ‖F m u‖
        ≤ ∫ u : ℝ, (B ^ m / (m ! : ℝ) * Real.exp A) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) :=
          integral_mono (hF_int m).norm (integrable_rpow_one_add_sq.const_mul _) (hF_norm m)
      _ = _ := MeasureTheory.integral_const_mul _ _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hfun : (fun u : ℝ ↦ ∑' m : ℕ, F m u) = etaFordKernel A B :=
    funext fun u ↦ (hpt u).tsum_eq
  rw [← hfun, ← hswap]
  have hterm_int : ∀ m : ℕ, (∫ u : ℝ, F m u) =
      ((B ^ m / (m ! : ℝ) : ℝ) : ℂ) *
        (if 0 ≤ A then
          ((2 * Real.pi * ((2 : ℝ) ^ (2 * m + 3) * ((m + 1)! : ℝ) /
            ((Nat.factorial (2 * m + 3) : ℝ) * Real.sqrt Real.pi)) *
            A ^ ((m : ℝ) + 3 / 2) : ℝ) : ℂ)
        else 0) := fun m ↦ by
    simp only [F, MeasureTheory.integral_const_mul, integral_cexp_mul_cpow_neg_half]
  simp_rw [hterm_int]
  by_cases hA : 0 < A
  · rw [ite_eq_left hA]
    have hx : 2 * Real.sqrt (A * B) ≠ 0 := by positivity
    have hsum := Complex.hasSum_ofReal.mpr
      ((hasSum_maassPhi hx).mul_left (Real.sqrt (Real.pi * A) / B))
    rw [← hsum.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [ite_eq_left hA.le, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt (by positivity)
    have hpow2 : (2 * Real.sqrt (A * B)) ^ (2 * m + 2) =
        (2 : ℝ) ^ (2 * m + 2) * (A ^ (m + 1) * B ^ (m + 1)) := by
      have hs : Real.sqrt (A * B) ^ (2 * m + 2) = (A * B) ^ (m + 1) := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, hsq]
      rw [mul_pow, hs, mul_pow]
    have hArpow : A ^ ((m : ℝ) + 3 / 2) = A ^ (m + 1) * Real.sqrt A := by
      rw [show (m : ℝ) + 3 / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        Real.rpow_add hA, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hsqrt_piA : Real.sqrt (Real.pi * A) = Real.sqrt Real.pi * Real.sqrt A :=
      Real.sqrt_mul Real.pi_pos.le A
    have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hfac1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf3 : ((2 * m + 3)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hpow2, hArpow, hsqrt_piA, hfac1, show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ,
      pow_succ B m]
    field_simp [hmf, hf3, hsp, hB.ne']
    rw [hpi]; ring
  · rw [ite_eq_right hA]
    rcases eq_or_lt_of_le (le_of_not_gt hA) with rfl | hlt
    · have hz : ∀ m : ℕ, (0 : ℝ) ^ ((m : ℝ) + 3 / 2) = 0 := fun m ↦ Real.zero_rpow (by positivity)
      simp [hz]
    · simp [hlt.not_ge]

/-! ### 2. Tail Integral Bounds and Ford-Circle Arc Transformation -/

private lemma integral_Ioi_rpow_one_add_sq_le {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in Ioi a, (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) ≤
      (2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + a) ^ (-(3 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ -(2 / 3) * (1 + u) ^ (-(3 / 2 : ℝ))
  have hderiv : ∀ u ∈ Ici a, HasDerivAt g ((1 + u) ^ (-(5 / 2 : ℝ))) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h1 := ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu1.ne')
    refine (h1.const_mul (-(2 / 3 : ℝ))).congr_deriv ?_
    dsimp only [id]; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by ring]; ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa [g] using h1.const_mul (-(2 / 3 : ℝ))
  have hnn : ∀ u ∈ Ioi a, 0 ≤ (1 + u) ^ (-(5 / 2 : ℝ)) := fun u hu ↦
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _
  have hint_dom := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  have hpt : ∀ u ∈ Ioi a,
      (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * (1 + u) ^ (-(5 / 2 : ℝ)) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ha (le_of_lt hu)
    have h1 : (1 + u) ^ 2 / 2 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have hpos : 0 < (1 + u) ^ 2 / 2 := by positivity
    calc (1 + u ^ 2) ^ (-(5 / 4 : ℝ))
        ≤ ((1 + u) ^ 2 / 2) ^ (-(5 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)
      _ = ((1 + u) ^ 2) ^ (-(5 / 4 : ℝ)) / (2 : ℝ) ^ (-(5 / 4 : ℝ)) :=
          Real.div_rpow (by positivity) (by positivity) _
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) * (1 + u) ^ (-(5 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm,
            show (1 + u) ^ 2 = (1 + u) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)]
          congr 2; ring
  calc ∫ u in Ioi a, (1 + u ^ 2) ^ (-(5 / 4 : ℝ))
      ≤ ∫ u in Ioi a, (2 : ℝ) ^ (5 / 4 : ℝ) * (1 + u) ^ (-(5 / 2 : ℝ)) :=
        setIntegral_mono_on integrable_rpow_one_add_sq.integrableOn
          (hint_dom.const_mul _) measurableSet_Ioi hpt
    _ = (2 : ℝ) ^ (5 / 4 : ℝ) * ∫ u in Ioi a, (1 + u) ^ (-(5 / 2 : ℝ)) :=
        MeasureTheory.integral_const_mul _ _
    _ = (2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + a) ^ (-(3 / 2 : ℝ)) := by
        rw [hval]; simp only [g]; ring

private lemma integral_Iic_neg_rpow_one_add_sq_le {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in Iic (-a), (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) ≤
      (2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + a) ^ (-(3 / 2 : ℝ)) := by
  have heq : (∫ u in Iic (-a), (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) =
      ∫ u in Ioi a, (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := by
    rw [← integral_comp_neg_Ioi a (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(5 / 4 : ℝ)))]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
  rw [heq]
  exact integral_Ioi_rpow_one_add_sq_le ha

private lemma summable_partition_exp_neg_two_pi :
    Summable fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m := by
  have hr : ‖(Real.exp (-2 * Real.pi) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  refine (Complex.reCLM.summable (hasSum_partition_mul_pow hr).summable).congr fun m ↦ ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private noncomputable def partTailConst (n : ℕ) : ℝ :=
  Real.exp (2 * Real.pi * (n : ℝ)) *
    (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
    ((2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3))

private lemma partTailConst_nonneg (n : ℕ) : 0 ≤ partTailConst n := by
  unfold partTailConst
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ by positivity))
    (by positivity)

private noncomputable def fordArc (h : ℤ) (k : ℕ) (u : ℝ) : ℂ :=
  (h : ℂ) / (k : ℂ) + Complex.I / ((k : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))

private lemma im_fordArc_pos (h : ℤ) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    0 < (fordArc h k u).im := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : Complex.I / ((k : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ))) =
      ((u : ℂ) + Complex.I) / (((k : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) := by
    have hreal : (((k : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hkC) (one_add_I_mul_ne_zero u)) hreal]
    push_cast; linear_combination -(k : ℂ) ^ 2 * (u : ℂ) * Complex.I_sq
  rw [fordArc, Complex.add_im, h1, Complex.div_ofReal_im]
  have hhc : ((h : ℂ) / (k : ℂ)).im = 0 := by
    rw [show (h : ℂ) / (k : ℂ) = (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  rw [hhc, zero_add]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
  positivity

private lemma hasDerivAt_fordArc (h : ℤ) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    HasDerivAt (fordArc h k) (1 / ((k : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)) u := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : HasDerivAt (fun t : ℝ ↦ (k : ℂ) ^ 2 * (1 + Complex.I * (t : ℂ)))
      ((k : ℂ) ^ 2 * Complex.I) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) Complex.I u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_add 1
    simpa using h1.const_mul ((k : ℂ) ^ 2)
  have hinv := (hden.inv (mul_ne_zero (pow_ne_zero 2 hkC) (one_add_I_mul_ne_zero u))).const_mul
    Complex.I
  have hadd := hinv.const_add ((h : ℂ) / (k : ℂ))
  refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [fordArc, div_eq_mul_inv])).congr_deriv ?_
  field_simp [hkC, one_add_I_mul_ne_zero u]
  linear_combination -Complex.I_sq

private lemma fordArc_eq_tangency_left {h₁ h : ℤ} {k₁ k : ℕ} (hk₁ : 1 ≤ k₁) (hk : 1 ≤ k)
    (hdet : h * (k₁ : ℤ) - h₁ * (k : ℤ) = 1) :
    fordArc h k (-(k₁ : ℝ) / (k : ℝ)) =
      (ModularGroup.fordTangencyPoint h₁ (k₁ : ℤ) h (k : ℤ)
        (Int.natCast_pos.mpr hk₁) (Int.natCast_pos.mpr hk) : ℂ) := by
  rw [ModularGroup.coe_fordTangencyPoint, fordArc]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (k₁ : ℂ) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (k₁ : ℝ) ^ 2 + (k : ℝ) ^ 2).ne'
  have hlin_ne : (k : ℂ) - Complex.I * (k₁ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.natCast_im, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
    linarith [Nat.cast_pos (α := ℝ).mpr hk]
  have hrew : (1 : ℂ) + Complex.I * ((-(k₁ : ℝ) / (k : ℝ) : ℝ) : ℂ) =
      ((k : ℂ) - Complex.I * (k₁ : ℂ)) / (k : ℂ) := by
    push_cast; field_simp [hkC]; ring
  rw [hrew]
  have hdetC : (h : ℂ) * (k₁ : ℂ) - (h₁ : ℂ) * (k : ℂ) = 1 := by exact_mod_cast hdet
  push_cast; field_simp [hkC, hlin_ne, hsum_ne]
  linear_combination ((k : ℂ) * (k₁ : ℂ) - Complex.I * (k₁ : ℂ) ^ 2) * hdetC +
    (k : ℂ) * (k₁ : ℂ) * Complex.I_sq

private lemma fordArc_eq_tangency_right {h h₂ : ℤ} {k k₂ : ℕ} (hk : 1 ≤ k) (hk₂ : 1 ≤ k₂)
    (hdet : h₂ * (k : ℤ) - h * (k₂ : ℤ) = 1) :
    fordArc h k ((k₂ : ℝ) / (k : ℝ)) =
      (ModularGroup.fordTangencyPoint h (k : ℤ) h₂ (k₂ : ℤ)
        (Int.natCast_pos.mpr hk) (Int.natCast_pos.mpr hk₂) : ℂ) := by
  rw [ModularGroup.coe_fordTangencyPoint, fordArc]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (k : ℂ) ^ 2 + (k₂ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) ^ 2 + (k₂ : ℝ) ^ 2).ne'
  have hlin_ne : (k : ℂ) + Complex.I * (k₂ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.natCast_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith [Nat.cast_pos (α := ℝ).mpr hk]
  have hrew : (1 : ℂ) + Complex.I * (((k₂ : ℝ) / (k : ℝ) : ℝ) : ℂ) =
      ((k : ℂ) + Complex.I * (k₂ : ℂ)) / (k : ℂ) := by
    push_cast; field_simp [hkC]
  rw [hrew]
  have hdetC : (h₂ : ℂ) * (k : ℂ) - (h : ℂ) * (k₂ : ℂ) = 1 := by exact_mod_cast hdet
  push_cast; field_simp [hkC, hlin_ne, hsum_ne]
  linear_combination (-(k : ℂ) * (k₂ : ℂ) - Complex.I * (k₂ : ℂ) ^ 2) * hdetC +
    (-(k : ℂ) * (k₂ : ℂ)) * Complex.I_sq

private lemma partIntegrand_fordArc_mul_deriv {n k k₁ : ℕ} {h h₁ : ℤ}
    (hk : 1 ≤ k) (hdet : h * (k₁ : ℤ) - h₁ * (k : ℤ) = 1) (u : ℝ) :
    partIntegrand n (fordArc h k u) * (1 / ((k : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)) =
      (starRingEnd ℂ (etaGaussSum h k) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
          ((12 * k : ℕ) : ℂ))) *
      ((Real.sqrt (k : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
      (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (k₁ : ℂ) / (k : ℂ)) *
        etaFordKernel (Real.pi / 12 - 2 * Real.pi * (m : ℝ))
          (Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2)) u) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w : ℂ := (1 : ℂ) + Complex.I * (u : ℂ)
  have hw_re : 0 < w.re := one_add_I_mul_re_pos u
  have hw0 : w ≠ 0 := one_add_I_mul_ne_zero u
  set z : ℂ := ((k : ℂ) * w)⁻¹
  have hkw_re : 0 < ((k : ℂ) * w).re := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]; exact mul_pos hkR hw_re
  have hz_re : 0 < z.re := by
    rw [Complex.inv_re]
    exact div_pos hkw_re (Complex.normSq_pos.mpr (mul_ne_zero hkC hw0))
  have htau : fordArc h k u = ((h : ℂ) + Complex.I * z) / (k : ℂ) := by
    simp only [fordArc, z, w]; field_simp [hkC, hw0]
  let h' : ℤ := -(k₁ : ℤ)
  have hdet' : (k : ℤ) * (-h₁) - h * h' = 1 := by dsimp [h']; linarith
  have heta := (eta_transform_and_norm hk hdet').2 z hz_re
  have hinv_mult := inv_etaMultiplier_mul_exp hk hdet'
  set τ' : ℂ := ((h' : ℂ) + Complex.I / z) / (k : ℂ)
  have hτ'_eq : τ' = (-(k₁ : ℂ) / (k : ℂ) - (u : ℂ)) + Complex.I := by
    simp only [τ', h', z, w, Int.cast_neg, Int.cast_natCast, div_inv_eq_mul]
    field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
  set q' : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ')
  have hq'_eq : q' =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) / (k : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * w) := by
    simp only [q', hτ'_eq, w, ← Complex.exp_add]; congr 1
    field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
  have hq'_norm : ‖q'‖ < 1 := by
    rw [hq'_eq, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) / (k : ℂ)).re = 0 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) / (k : ℂ) =
        ((-2 * Real.pi * (k₁ : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-2 * (Real.pi : ℂ) * w).re = -2 * Real.pi := by
      simp [w, Complex.mul_re, Complex.mul_im]
    rw [hre1, hre2, Real.exp_zero, one_mul, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  have heta' : ModularForm.eta τ' =
      (Complex.exp ((Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) / 12 * w)) * eulerFunction q' := by
    rw [ModularForm.eta, eulerFunction_eq_tprod hq'_norm]
    have htprod : ∏' m : ℕ, (1 - ModularForm.eta_q m τ') = ∏' m : ℕ, (1 - q' ^ (m + 1)) :=
      tprod_congr fun m ↦ by rw [ModularForm.eta_q_eq_pow]
    rw [htprod]
    congr 1
    rw [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    simp only [τ', z, w, div_inv_eq_mul]
    push_cast; field_simp [hkC]; ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring
  have hz_cpow : (z ^ (-(1 / 2 : ℂ)))⁻¹ = ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ * w ^ (-(1 / 2 : ℂ)) := by
    have h1 : z ^ (-(1 / 2 : ℂ)) = (((k : ℂ) * w) ^ (-(1 / 2 : ℂ)))⁻¹ :=
      Complex.inv_cpow ((k : ℂ) * w) _ (arg_ne_pi_of_re_pos hkw_re)
    rw [h1, inv_inv, show (k : ℂ) = ((k : ℝ) : ℂ) by simp, cpow_ofReal_mul hkR hw0,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hkR.le, Real.rpow_neg hkR.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hw_cpow : w ^ (-(1 / 2 : ℂ)) * (w ^ 2)⁻¹ = w ^ (-(5 / 2 : ℂ)) := by
    rw [← Complex.cpow_natCast w 2, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hw0]
    congr 1; norm_num
  have hexp_main :
      Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * fordArc h k u / 12) *
          (Complex.exp (-(Real.pi : ℂ) / 12 * w))⁻¹ =
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
          ((12 * k : ℕ) : ℂ)) *
        Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * w +
          ((Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2) : ℝ) : ℂ) / w) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hw0' : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := hw0
    simp only [fordArc, w]; push_cast; field_simp [hkC, hw0']; ring_nf; rw [Complex.I_sq]; ring
  have hpart :
      partIntegrand n (fordArc h k u) * (1 / ((k : ℂ) ^ 2 * w ^ 2)) =
        (starRingEnd ℂ (etaGaussSum h k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ))) *
        ((Real.sqrt (k : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
        (etaFordKernel (Real.pi / 12) (Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2)) u *
          (eulerFunction q')⁻¹) := by
    rw [partIntegrand_def, htau, heta, ← htau, heta', etaFordKernel]
    have he1 : (Complex.exp ((Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)))⁻¹ =
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hdiv1 : ∀ a b c d e f : ℂ,
        a / (b * c * (d * e * f)) * (1 / ((k : ℂ) ^ 2 * w ^ 2)) =
        (b⁻¹ * d⁻¹) * (a * e⁻¹) * (c⁻¹ * ((k : ℂ) ^ 2 * w ^ 2)⁻¹) * f⁻¹ := fun _ _ _ _ _ _ ↦ by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hdiv1, he1, hinv_mult, hexp_main, hz_cpow]
    calc _ = (starRingEnd ℂ (etaGaussSum h k) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
              ((12 * k : ℕ) : ℂ))) *
          (((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ * ((k : ℂ) ^ 2)⁻¹) *
          (Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * w +
            ((Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2) : ℝ) : ℂ) / w) *
            (w ^ (-(1 / 2 : ℂ)) * (w ^ 2)⁻¹) * (eulerFunction q')⁻¹) := by rw [mul_inv]; ring
      _ = _ := by rw [hw_cpow]; push_cast; rw [mul_inv]
  rw [hpart]
  congr 1
  rw [← (hasSum_partition_mul_pow hq'_norm).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [hq'_eq, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  simp only [etaFordKernel, w]
  have hexp_m :
      Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * (1 + Complex.I * (u : ℂ)) +
          ((Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2) : ℝ) : ℂ) /
            ((1 : ℂ) + Complex.I * (u : ℂ))) *
        Complex.exp ((m : ℂ) * (-2 * (Real.pi : ℂ) * (1 + Complex.I * (u : ℂ)))) =
      Complex.exp (((Real.pi / 12 - 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (u : ℂ)) +
          ((Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2) : ℝ) : ℂ) /
            ((1 : ℂ) + Complex.I * (u : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hphase_m :
      (m : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) / (k : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (k₁ : ℂ) / (k : ℂ) := by ring
  rw [hphase_m]
  linear_combination ((Fintype.card (Nat.Partition m) : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (k₁ : ℂ) / (k : ℂ)) *
    ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(5 / 2 : ℂ))) * hexp_m

private noncomputable def salieMainTerm (n k : ℕ) (h : ℤ) : ℂ :=
  (starRingEnd ℂ (etaGaussSum h k) *
    Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
      ((12 * k : ℕ) : ℂ))) *
  (((Real.sqrt ((k : ℝ) / 12) * ((24 * n - 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
    (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k : ℝ))) : ℂ))

private lemma norm_partPrimitive_sub_salieMainTerm_le {n N k₁ k k₂ : ℕ} {h₁ h h₂ : ℤ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hk₁ : 1 ≤ k₁) (hk : 1 ≤ k) (hk₂ : 1 ≤ k₂)
    (hdet1 : h * (k₁ : ℤ) - h₁ * (k : ℤ) = 1) (hdet2 : h₂ * (k : ℤ) - h * (k₂ : ℤ) = 1)
    (hN1 : N < k + k₁) (hN2 : N < k + k₂) :
    ‖(partPrimitive n (ModularGroup.fordTangencyPoint h (k : ℤ) h₂ (k₂ : ℤ)
          (Int.natCast_pos.mpr hk) (Int.natCast_pos.mpr hk₂) : ℂ) -
        partPrimitive n (ModularGroup.fordTangencyPoint h₁ (k₁ : ℤ) h (k : ℤ)
          (Int.natCast_pos.mpr hk₁) (Int.natCast_pos.mpr hk) : ℂ)) -
      salieMainTerm n k h‖ ≤
      2 * partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDR : (0 : ℝ) < ((24 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℂ := starRingEnd ℂ (etaGaussSum h k) *
    Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
      ((12 * k : ℕ) : ℂ))
  let B : ℝ := Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2)
  have hB : 0 < B := by positivity [Real.pi_pos]
  let g : ℕ → ℝ → ℂ := fun m u ↦
    (Fintype.card (Nat.Partition m) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (k₁ : ℂ) / (k : ℂ)) *
      etaFordKernel (Real.pi / 12 - 2 * Real.pi * (m : ℝ)) B u
  let F : ℝ → ℂ := fun u ↦
    partIntegrand n (fordArc h k u) * (1 / ((k : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2))
  have hα_norm : ‖α‖ = 1 := by
    let h' : ℤ := -(k₁ : ℤ)
    have hdet' : (k : ℤ) * (-h₁) - h * h' = 1 := by dsimp [h']; linarith
    have hgn : ‖starRingEnd ℂ (etaGaussSum h k)‖ = 1 := by
      rw [← inv_etaMultiplier_mul_exp hk hdet', norm_mul, norm_inv,
        (eta_transform_and_norm hk hdet').1, inv_one, one_mul,
        show -(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ) =
          ((-Real.pi * (h' : ℝ) / ((12 * k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [α, norm_mul, hgn, one_mul,
      show -(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) / ((12 * k : ℕ) : ℂ) =
        ((-Real.pi * ((24 * n - 1 : ℕ) : ℝ) * (h : ℝ) / ((12 * k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hAB : Real.pi / 12 + B ≤ 2 * Real.pi * (n : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hB_le : B ≤ Real.pi * ((24 * n - 1 : ℕ) : ℝ) / 12 := by
      dsimp only [B]
      rw [show Real.pi * ((24 * n - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 2) =
        (Real.pi * ((24 * n - 1 : ℕ) : ℝ) / 12) / (k : ℝ) ^ 2 by ring]
      exact div_le_self (by positivity [Real.pi_pos]) hk1
    have hD_cast : ((24 * n - 1 : ℕ) : ℝ) = 24 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 24 * n)]; push_cast; ring
    rw [hD_cast] at hB_le; linarith
  have hg_norm : ∀ m : ℕ, ∀ u : ℝ,
      ‖g m u‖ ≤ ((Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
        (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) := fun m u ↦ by
    simp only [g, norm_mul, Complex.norm_natCast,
      show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (k₁ : ℂ) / (k : ℂ) =
        ((-2 * Real.pi * (m : ℝ) * (k₁ : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hker := norm_etaFordKernel_le (Real.pi / 12 - 2 * Real.pi * (m : ℝ)) hB.le u
    have hexp : Real.exp (Real.pi / 12 - 2 * Real.pi * (m : ℝ) + B) ≤
        Real.exp (-2 * Real.pi) ^ m * Real.exp (2 * Real.pi * (n : ℝ)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (Fintype.card (Nat.Partition m) : ℝ) *
            ‖etaFordKernel (Real.pi / 12 - 2 * Real.pi * (m : ℝ)) B u‖
        ≤ (Fintype.card (Nat.Partition m) : ℝ) *
            (Real.exp (Real.pi / 12 - 2 * Real.pi * (m : ℝ) + B) *
              (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) := by gcongr
      _ ≤ (Fintype.card (Nat.Partition m) : ℝ) *
            ((Real.exp (-2 * Real.pi) ^ m * Real.exp (2 * Real.pi * (n : ℝ))) *
              (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) := by gcongr
      _ = _ := by ring
  have hg_int : ∀ m : ℕ, Integrable (g m) := fun m ↦
    (integrable_etaFordKernel (Real.pi / 12 - 2 * Real.pi * (m : ℝ)) hB.le).const_mul _
  have hg_sum : Summable fun m : ℕ ↦ ∫ u : ℝ, ‖g m u‖ := by
    have hbound := summable_partition_exp_neg_two_pi.mul_right
      (Real.exp (2 * Real.pi * (n : ℝ)) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(5 / 4 : ℝ)))
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hbound
    calc ∫ u : ℝ, ‖g m u‖
        ≤ ∫ u : ℝ, ((Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
            (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) :=
          integral_mono (hg_int m).norm
            ((integrable_rpow_one_add_sq.const_mul _).const_mul _) (hg_norm m)
      _ = _ := by rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hF_eq : ∀ u : ℝ, F u = α * ((Real.sqrt (k : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * ∑' m, g m u :=
    fun u ↦ partIntegrand_fordArc_mul_deriv hk hdet1 u
  have hF_norm : ∀ u : ℝ,
      ‖F u‖ ≤ (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        (Real.exp (2 * Real.pi * (n : ℝ)) *
          (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
        (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := fun u ↦ by
    rw [hF_eq u, norm_mul, norm_mul, hα_norm, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsn : Summable (fun m ↦ ‖g m u‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hg_norm m u)
        (summable_partition_exp_neg_two_pi.mul_right _)
    have hts : ‖∑' m, g m u‖ ≤
        (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
          (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) := by
      calc ‖∑' m, g m u‖ ≤ ∑' m, ‖g m u‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' m, ((Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
              (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) :=
            hsn.tsum_le_tsum (fun m ↦ hg_norm m u) (summable_partition_exp_neg_two_pi.mul_right _)
        _ = _ := tsum_mul_right
    calc (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ * ‖∑' m, g m u‖
        ≤ (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
            ((∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m) *
              (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + u ^ 2) ^ (-(5 / 4 : ℝ)))) := by gcongr
      _ = _ := by ring
  have hF_cont : Continuous F := by
    have hcont_pi : Continuous (fun u : ℝ ↦ partIntegrand n (fordArc h k u)) := by
      refine continuous_iff_continuousAt.mpr fun u ↦ ?_
      have hdiff : DifferentiableOn ℂ (partIntegrand n) {w : ℂ | 0 < w.im} := by
        intro w hw
        have h1 : DifferentiableAt ℂ
            (fun τ : ℂ ↦ Complex.exp (-(Real.pi : ℂ) * Complex.I *
              ((24 * n - 1 : ℕ) : ℂ) * τ / 12)) w := by fun_prop
        have h2 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw
        have h3 := ModularForm.eta_ne_zero hw
        exact (h1.div h2 h3).differentiableWithinAt.congr
          (fun τ _ ↦ by rw [partIntegrand_def]; rfl) (by rw [partIntegrand_def]; rfl)
      have hc1 : ContinuousAt (partIntegrand n) (fordArc h k u) :=
        (hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (im_fordArc_pos h hk u))).continuousAt
      exact hc1.comp (hasDerivAt_fordArc h hk u).continuousAt
    refine hcont_pi.mul (Continuous.div continuous_const (by fun_prop) fun u ↦ ?_)
    exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 2 (one_add_I_mul_ne_zero u))
  have hF_int : Integrable F :=
    (integrable_rpow_one_add_sq.const_mul _).mono' hF_cont.aestronglyMeasurable
      (Eventually.of_forall hF_norm)
  have hfull : (∫ u : ℝ, F u) = salieMainTerm n k h := by
    rw [show F = fun u ↦ α * ((Real.sqrt (k : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * ∑' m, g m u from
      funext hF_eq, MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum]
    have hterm : ∀ m : ℕ, (∫ u : ℝ, g m u) =
        if m = 0 then
          ((Real.sqrt (Real.pi * (Real.pi / 12)) / B *
            maassPhi (2 * Real.sqrt ((Real.pi / 12) * B)) : ℝ) : ℂ)
        else 0 := fun m ↦ by
      simp only [g, MeasureTheory.integral_const_mul, integral_etaFordKernel _ hB]
      rcases m with _ | m
      · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_div, Complex.exp_zero,
          mul_one, Fintype.card_unique, Nat.cast_one, one_mul, ↓reduceIte]
        rw [ite_eq_left (by positivity [Real.pi_pos])]
      · have hneg : ¬ (0 < Real.pi / 12 - 2 * Real.pi * ((m + 1 : ℕ) : ℝ)) := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [Real.pi_pos]
        rw [ite_eq_right hneg]; simp
    simp_rw [hterm, tsum_ite_eq]
    rw [salieMainTerm, mul_assoc]
    congr 1
    have harg : 2 * Real.sqrt ((Real.pi / 12) * B) =
        Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k : ℝ)) := by
      have hprod : (Real.pi / 12) * B =
          (Real.pi / (12 * (k : ℝ))) ^ 2 * ((24 * n - 1 : ℕ) : ℝ) := by dsimp only [B]; ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [Real.pi_pos])]; ring
    have hcoeff : (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        (Real.sqrt (Real.pi * (Real.pi / 12)) / B) =
        (Real.sqrt ((k : ℝ) / 12) * ((24 * n - 1 : ℕ) : ℝ))⁻¹ := by
      have hpi12 : Real.sqrt (Real.pi * (Real.pi / 12)) = Real.pi / Real.sqrt 12 := by
        rw [show Real.pi * (Real.pi / 12) = Real.pi ^ 2 / 12 by ring, Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq Real.pi_pos.le]
      have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      have hsk12 : Real.sqrt ((k : ℝ) / 12) = Real.sqrt (k : ℝ) / Real.sqrt 12 :=
        Real.sqrt_div hkR.le 12
      have hsp12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
      rw [hpi12, hsk12]; dsimp only [B]
      field_simp [hsp12, hsk, hkR.ne', hDR.ne', Real.pi_ne_zero]; linarith [hs12]
    rw [harg, Complex.ofReal_mul (Real.sqrt (Real.pi * (Real.pi / 12)) / B), ← mul_assoc,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, hcoeff, Complex.ofReal_inv]
  have hftc :
      partPrimitive n (ModularGroup.fordTangencyPoint h (k : ℤ) h₂ (k₂ : ℤ)
          (Int.natCast_pos.mpr hk) (Int.natCast_pos.mpr hk₂) : ℂ) -
        partPrimitive n (ModularGroup.fordTangencyPoint h₁ (k₁ : ℤ) h (k : ℤ)
          (Int.natCast_pos.mpr hk₁) (Int.natCast_pos.mpr hk) : ℂ) =
        ∫ u in (-(k₁ : ℝ) / (k : ℝ))..((k₂ : ℝ) / (k : ℝ)), F u := by
    rw [← fordArc_eq_tangency_right hk hk₂ hdet2, ← fordArc_eq_tangency_left hk₁ hk hdet1]
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ partPrimitive n (fordArc h k u))
      (fun u _ ↦ (hasDerivAt_partPrimitive hn (im_fordArc_pos h hk u)).comp u
        (hasDerivAt_fordArc h hk u))
      (hF_cont.intervalIntegrable _ _)
  set a : ℝ := (k₁ : ℝ) / (k : ℝ)
  set b : ℝ := (k₂ : ℝ) / (k : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : -a ≤ b := by linarith
  have hsplit : (∫ u in (-a)..b, F u) - ∫ u : ℝ, F u =
      -(∫ u in Iic (-a), F u) - ∫ u in Ioi b, F u := by
    rw [intervalIntegral.integral_of_le hab]
    have h1 : (∫ u : ℝ, F u) = (∫ u in Iic b, F u) + ∫ u in Ioi b, F u := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := b),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hF_int.integrableOn hF_int.integrableOn]
    have h2 : (∫ u in Iic b, F u) = (∫ u in Iic (-a), F u) + ∫ u in Ioc (-a) b, F u := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hF_int.integrableOn hF_int.integrableOn, Iic_union_Ioc_eq_Iic hab]
    rw [h1, h2]; ring
  have htail_bd : ∀ (k' : ℕ), N < k + k' →
      (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        (Real.exp (2 * Real.pi * (n : ℝ)) *
          (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
        ((2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + (k' : ℝ) / (k : ℝ)) ^ (-(3 / 2 : ℝ))) ≤
      partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := fun k' hNk' ↦ by
    have hsum_pos : (0 : ℝ) < (k : ℝ) + (k' : ℝ) := by positivity
    have h1add : (1 + (k' : ℝ) / (k : ℝ)) ^ (-(3 / 2 : ℝ)) =
        (k : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [show 1 + (k' : ℝ) / (k : ℝ) = ((k : ℝ) + (k' : ℝ)) / (k : ℝ) by field_simp [hkR.ne'],
        Real.div_rpow hsum_pos.le hkR.le, Real.rpow_neg hsum_pos.le, Real.rpow_neg hkR.le,
        div_inv_eq_mul, inv_mul_eq_div]
    have hk_cancel : (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ)⁻¹ := by
      have hkpow : Real.sqrt (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_add hkR]; norm_num
      rw [hkpow, ← Real.rpow_neg hkR.le, ← Real.rpow_add hkR,
        show -(5 / 2 : ℝ) + 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hN_le : (N : ℝ) ^ (3 / 2 : ℝ) ≤ ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNk'.le) (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    rw [h1add]
    have hrew : (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        (Real.exp (2 * Real.pi * (n : ℝ)) *
          (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
        ((2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) *
          ((k : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ))) =
        partTailConst n / ((k : ℝ) * ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ)) := by
      have h1 : (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
          (Real.exp (2 * Real.pi * (n : ℝ)) *
            (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
          ((2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) *
            ((k : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ))) =
          partTailConst n * ((Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ (3 / 2 : ℝ)) /
            ((k : ℝ) + (k' : ℝ)) ^ (3 / 2 : ℝ) := by unfold partTailConst; ring
      rw [h1, hk_cancel, div_eq_mul_inv (partTailConst n * _), div_eq_mul_inv (partTailConst n),
        mul_inv]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (partTailConst_nonneg n) (mul_pos hkR hN_pos)
      (mul_le_mul_of_nonneg_left hN_le hkR.le)
  have htail_set : ∀ (S : Set ℝ) (k' : ℕ), MeasurableSet S → N < k + k' →
      (∫ u in S, (1 + u ^ 2) ^ (-(5 / 4 : ℝ))) ≤
        (2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + (k' : ℝ) / (k : ℝ)) ^ (-(3 / 2 : ℝ)) →
      ‖∫ u in S, F u‖ ≤ partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) :=
    fun S k' hS hNk' hI ↦ by
      have hCnn : 0 ≤ (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
          (Real.exp (2 * Real.pi * (n : ℝ)) *
            (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ by positivity))
      calc ‖∫ u in S, F u‖
          ≤ ∫ u in S, ‖F u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in S, (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
              (Real.exp (2 * Real.pi * (n : ℝ)) *
                (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
              (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) :=
            setIntegral_mono_on hF_int.norm.integrableOn
              (integrable_rpow_one_add_sq.const_mul _).integrableOn hS fun u _ ↦ hF_norm u
        _ = (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
              (Real.exp (2 * Real.pi * (n : ℝ)) *
                (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
              ∫ u in S, (1 + u ^ 2) ^ (-(5 / 4 : ℝ)) := MeasureTheory.integral_const_mul _ _
        _ ≤ (Real.sqrt (k : ℝ) * (k : ℝ) ^ 2)⁻¹ *
              (Real.exp (2 * Real.pi * (n : ℝ)) *
                (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-2 * Real.pi) ^ m)) *
              ((2 : ℝ) ^ (5 / 4 : ℝ) * (2 / 3) * (1 + (k' : ℝ) / (k : ℝ)) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hI hCnn
        _ ≤ partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := htail_bd k' hNk'
  have hleft := htail_set (Iic (-a)) k₁ measurableSet_Iic hN1
    (integral_Iic_neg_rpow_one_add_sq_le ha0)
  have hright := htail_set (Ioi b) k₂ measurableSet_Ioi hN2 (integral_Ioi_rpow_one_add_sq_le hb0)
  rw [hftc, ← hfull, show (-(k₁ : ℝ) / (k : ℝ)) = -a by simp only [a]; ring, hsplit]
  calc ‖-(∫ u in Iic (-a), F u) - ∫ u in Ioi b, F u‖
      ≤ ‖-(∫ u in Iic (-a), F u)‖ + ‖∫ u in Ioi b, F u‖ := norm_sub_le _ _
    _ = ‖∫ u in Iic (-a), F u‖ + ‖∫ u in Ioi b, F u‖ := by rw [norm_neg]
    _ ≤ partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) +
          partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := add_le_add hleft hright
    _ = 2 * partTailConst n / ((k : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := by ring

/-! ### 3. Farey–Ford Dissection, Salié–Selberg Summation, and Main Trace Formula -/

private noncomputable def fareyTangency (N j : ℕ) : ℍ :=
  if j < Rat.fareyCard N then
    ModularGroup.fordTangencyPoint
      (Rat.fareyElem N j).num ((Rat.fareyElem N j).den : ℤ)
      (Rat.fareyElem N (j + 1)).num ((Rat.fareyElem N (j + 1)).den : ℤ)
      (Int.natCast_pos.mpr (Rat.fareyElem N j).pos)
      (Int.natCast_pos.mpr (Rat.fareyElem N (j + 1)).pos)
  else
    let ξ₀ := ModularGroup.fordTangencyPoint
      (Rat.fareyElem N 0).num ((Rat.fareyElem N 0).den : ℤ)
      (Rat.fareyElem N 1).num ((Rat.fareyElem N 1).den : ℤ)
      (Int.natCast_pos.mpr (Rat.fareyElem N 0).pos)
      (Int.natCast_pos.mpr (Rat.fareyElem N 1).pos)
    ⟨(ξ₀ : ℂ) + 1, by simpa using ξ₀.im_pos⟩

private def fareyPair (N j : ℕ) : Σ _ : ℕ, ℕ :=
  let r := Rat.fareyElem N (j + 1)
  ⟨r.den - 1, r.num.natAbs % r.den⟩

private def fareyIndexSet (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range N).sigma fun c ↦ (Finset.range (c + 1)).filter fun h ↦ Nat.Coprime h (c + 1)

private lemma fareyPair_mem {N j : ℕ} (hN : 1 ≤ N) (hj : j ∈ Finset.range (Rat.fareyCard N)) :
    fareyPair N j ∈ fareyIndexSet N := by
  rw [Finset.mem_range] at hj
  set r := Rat.fareyElem N (j + 1)
  have hden_pos : 1 ≤ r.den := r.pos
  have hden_le : r.den ≤ N := Rat.fareyElem_den_le hN (Nat.succ_le_of_lt hj)
  refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by change r.den - 1 < N; omega), ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  change r.num.natAbs % r.den < r.den - 1 + 1 ∧ Nat.Coprime (r.num.natAbs % r.den) (r.den - 1 + 1)
  rw [Nat.sub_add_cancel hden_pos]
  exact ⟨Nat.mod_lt _ hden_pos, by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact r.reduced⟩

private lemma fareyElem_succ_num_bounds {N j : ℕ} (hN : 1 ≤ N) (hj : j < Rat.fareyCard N) :
    let r := Rat.fareyElem N (j + 1)
    1 ≤ r.num ∧ r.num ≤ (r.den : ℤ) ∧ (1 < r.den → r.num.natAbs < r.den) := by
  set r := Rat.fareyElem N (j + 1)
  have hr_pos : 0 < r := by
    rw [← Rat.fareyElem_zero N]
    exact Rat.strictMonoOn_fareyElem hN (Set.mem_Iic.mpr (Nat.zero_le _))
      (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj)) (Nat.succ_pos j)
  have h1 : 1 ≤ r.num := by have := Rat.num_pos.mpr hr_pos; omega
  have h2 : r.num ≤ (r.den : ℤ) := by
    simpa using (Rat.le_iff r 1).mp (Rat.fareyElem_le_one N (j + 1))
  refine ⟨h1, h2, fun hgt ↦ ?_⟩
  by_contra hge
  have heq : r.num.natAbs = r.den := by omega
  have hcop := r.reduced; rw [heq, Nat.coprime_self] at hcop; omega

private lemma fareyPair_injOn {N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (fareyPair N) (Finset.range (Rat.fareyCard N)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  obtain ⟨hnum1_pos, hnum1_le, hlt1⟩ := fareyElem_succ_num_bounds hN hj₁
  obtain ⟨hnum2_pos, hnum2_le, hlt2⟩ := fareyElem_succ_num_bounds hN hj₂
  have hden_sub : (Rat.fareyElem N (j₁ + 1)).den - 1 = (Rat.fareyElem N (j₂ + 1)).den - 1 :=
    congrArg Sigma.fst heq
  have hden_eq : (Rat.fareyElem N (j₁ + 1)).den = (Rat.fareyElem N (j₂ + 1)).den := by
    have := (Rat.fareyElem N (j₁ + 1)).pos; have := (Rat.fareyElem N (j₂ + 1)).pos; omega
  have hmod_eq : (Rat.fareyElem N (j₁ + 1)).num.natAbs % (Rat.fareyElem N (j₁ + 1)).den =
      (Rat.fareyElem N (j₂ + 1)).num.natAbs % (Rat.fareyElem N (j₂ + 1)).den :=
    congrArg Sigma.snd heq
  have hnum_eq : (Rat.fareyElem N (j₁ + 1)).num = (Rat.fareyElem N (j₂ + 1)).num := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Rat.fareyElem N (j₁ + 1)).pos) with h1 | hgt1
    · have h2 : (Rat.fareyElem N (j₂ + 1)).den = 1 := hden_eq ▸ h1.symm; omega
    · rw [Nat.mod_eq_of_lt (hlt1 hgt1), Nat.mod_eq_of_lt (hlt2 (hden_eq ▸ hgt1))] at hmod_eq
      omega
  have hidx : j₁ + 1 = j₂ + 1 :=
    (Rat.strictMonoOn_fareyElem hN).injOn (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj₁))
      (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj₂)) (Rat.ext hnum_eq hden_eq)
  omega

private lemma fareyPair_surjOn {N : ℕ} (hN : 1 ≤ N) :
    Set.SurjOn (fareyPair N) (Finset.range (Rat.fareyCard N)) (fareyIndexSet N) := by
  have hcard : (fareyIndexSet N).card ≤ (Finset.range (Rat.fareyCard N)).card := by
    rw [fareyIndexSet, Finset.card_sigma, Finset.card_range, Rat.fareyCard_eq_sum_totient]
    refine le_of_eq (Finset.sum_nbij (fun c ↦ c + 1)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos c, Nat.succ_le_of_lt (Finset.mem_range.mp hc)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun c hc ↦ ⟨c - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); omega)),
        by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); dsimp; omega⟩)
      fun c _ ↦ by rw [Nat.totient_eq_card_coprime]; congr 1; ext h; simp [Nat.coprime_comm])
  intro p hp
  obtain ⟨j, hj, hjp⟩ := Finset.surj_on_of_inj_on_of_card_le (fun j _ ↦ fareyPair N j)
    (fun j hj ↦ fareyPair_mem hN hj) (fun j₁ j₂ hj₁ hj₂ h ↦ fareyPair_injOn hN hj₁ hj₂ h)
    hcard p hp
  exact ⟨j, hj, hjp.symm⟩

private lemma salieMainTerm_fareyPair_eq {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hj : j < Rat.fareyCard N) :
    salieMainTerm n (Rat.fareyElem N (j + 1)).den (Rat.fareyElem N (j + 1)).num =
      salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ) := by
  obtain ⟨hnum_pos, hnum_le, hlt⟩ := fareyElem_succ_num_bounds hN hj
  have hden_eq : (fareyPair N j).1 + 1 = (Rat.fareyElem N (j + 1)).den :=
    Nat.sub_add_cancel (Rat.fareyElem N (j + 1)).pos
  rw [hden_eq]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Rat.fareyElem N (j + 1)).pos) with h1 | hgt1
  · have hnum1 : (Rat.fareyElem N (j + 1)).num = 1 := by omega
    have hmod0 : (fareyPair N j).2 = 0 := by
      change (Rat.fareyElem N (j + 1)).num.natAbs % (Rat.fareyElem N (j + 1)).den = 0
      rw [← h1, Nat.mod_one]
    rw [hmod0, salieMainTerm, salieMainTerm]
    congr 1
    have hshift := conj_etaGaussSum_mul_exp_add_k (0 : ℤ) (Rat.fareyElem N (j + 1)).pos hn
    rw [zero_add, ← h1, Nat.cast_one] at hshift
    rw [hnum1, ← h1]
    exact hshift
  · have hnum_eq : ((fareyPair N j).2 : ℤ) = (Rat.fareyElem N (j + 1)).num := by
      dsimp only [fareyPair]; rw [Nat.mod_eq_of_lt (hlt hgt1)]; omega
    rw [hnum_eq]

private lemma fareyTangency_term_approx {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hj : j < Rat.fareyCard N) :
    ‖(partPrimitive n (fareyTangency N (j + 1) : ℂ) -
        partPrimitive n (fareyTangency N j : ℂ)) -
      salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ)‖ ≤
      2 * partTailConst n / ((((fareyPair N j).1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  set r₀ := Rat.fareyElem N j
  set r₁ := Rat.fareyElem N (j + 1)
  have hcons01 : Rat.IsConsecutiveFarey N r₀ r₁ :=
    Rat.isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨j, hj, rfl, rfl⟩
  have hdet01 : r₁.num * (r₀.den : ℤ) - r₀.num * (r₁.den : ℤ) = 1 := by
    simpa [Int.areFareyNeighbors_iff, Rat.reducedPair_fst, Rat.reducedPair_snd] using
      hcons01.areFareyNeighbors_reducedPair
  have hN1 : N < r₁.den + r₀.den := by linarith [hcons01.lt_add_den]
  have hden_eq : (fareyPair N j).1 + 1 = r₁.den := Nat.sub_add_cancel r₁.pos
  rw [← salieMainTerm_fareyPair_eq hn hN hj, hden_eq]
  have hξj : fareyTangency N j =
      ModularGroup.fordTangencyPoint r₀.num (r₀.den : ℤ) r₁.num (r₁.den : ℤ)
        (Int.natCast_pos.mpr r₀.pos) (Int.natCast_pos.mpr r₁.pos) := by
    simp only [fareyTangency, ite_eq_left hj]; rfl
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj1
  · set r₂ := Rat.fareyElem N (j + 2)
    have hcons12 : Rat.IsConsecutiveFarey N r₁ r₂ :=
      Rat.isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨j + 1, hj1, rfl, rfl⟩
    have hdet12 : r₂.num * (r₁.den : ℤ) - r₁.num * (r₂.den : ℤ) = 1 := by
      simpa [Int.areFareyNeighbors_iff, Rat.reducedPair_fst, Rat.reducedPair_snd] using
        hcons12.areFareyNeighbors_reducedPair
    have hξj1 : fareyTangency N (j + 1) =
        ModularGroup.fordTangencyPoint r₁.num (r₁.den : ℤ) r₂.num (r₂.den : ℤ)
          (Int.natCast_pos.mpr r₁.pos) (Int.natCast_pos.mpr r₂.pos) := by
      simp only [fareyTangency, ite_eq_left hj1]; rfl
    rw [hξj, hξj1]
    exact norm_partPrimitive_sub_salieMainTerm_le hn hN r₀.pos r₁.pos r₂.pos hdet01 hdet12 hN1
      hcons12.lt_add_den
  · have hr₁_one : r₁ = 1 := by
      rw [show r₁ = Rat.fareyElem N (Rat.fareyCard N) by rw [← hj1]]
      exact Rat.fareyElem_fareyCard hN
    have hr₁_num : r₁.num = 1 := by simp [hr₁_one]
    have hr₁_den : r₁.den = 1 := by simp [hr₁_one]
    have hdet12 : ((N + 1 : ℕ) : ℤ) * (r₁.den : ℤ) - r₁.num * (N : ℤ) = 1 := by
      rw [hr₁_num, hr₁_den]; push_cast; ring
    have hξM : (fareyTangency N (j + 1) : ℂ) =
        (ModularGroup.fordTangencyPoint r₁.num (r₁.den : ℤ) ((N + 1 : ℕ) : ℤ) (N : ℤ)
          (Int.natCast_pos.mpr r₁.pos) (Int.natCast_pos.mpr hN) : ℂ) := by
      have h0 : Rat.fareyElem N 0 = 0 := Rat.fareyElem_zero N
      have h1 : Rat.fareyElem N 1 = 1 / (N : ℚ) := Rat.fareyElem_one hN
      have h1_num : (1 / (N : ℚ)).num = 1 := by rw [one_div, Rat.inv_natCast_num_of_pos hN]
      have h1_den : (1 / (N : ℚ)).den = N := by rw [one_div, Rat.inv_natCast_den_of_pos hN]
      have hnotlt : ¬ (j + 1 < Rat.fareyCard N) := by omega
      simp only [fareyTangency, ite_eq_right hnotlt, ModularGroup.coe_fordTangencyPoint,
        h0, h1, Rat.num_zero, Rat.den_zero, h1_num, h1_den, hr₁_num, hr₁_den]
      have hden_ne : (1 : ℂ) + (N : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + (N : ℝ) ^ 2).ne'
      push_cast; field_simp [hden_ne]; ring
    rw [hξj, hξM]
    exact norm_partPrimitive_sub_salieMainTerm_le hn hN r₀.pos r₁.pos hN hdet01 hdet12 hN1
      (by omega)

private lemma norm_partition_sub_partialSum_le {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ‖((24 * n - 1 : ℕ) : ℂ) * (Fintype.card (Nat.Partition n) : ℂ) -
      ∑ c ∈ Finset.range N, salieSum (c + 1) n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * ((c + 1 : ℕ) : ℝ))) : ℂ)‖ ≤
      ((24 * n - 1 : ℕ) : ℝ) * (2 * partTailConst n) / Real.sqrt (N : ℝ) := by
  have hM : 1 ≤ Rat.fareyCard N := Rat.fareyCard_pos hN
  have htel :
      (Fintype.card (Nat.Partition n) : ℂ) =
        ∑ j ∈ Finset.range (Rat.fareyCard N),
          (partPrimitive n (fareyTangency N (j + 1) : ℂ) -
            partPrimitive n (fareyTangency N j : ℂ)) := by
    rw [Finset.sum_range_sub (fun j ↦ partPrimitive n (fareyTangency N j : ℂ)) (Rat.fareyCard N)]
    have hξ0 : fareyTangency N 0 =
        ModularGroup.fordTangencyPoint
          (Rat.fareyElem N 0).num ((Rat.fareyElem N 0).den : ℤ)
          (Rat.fareyElem N 1).num ((Rat.fareyElem N 1).den : ℤ)
          (Int.natCast_pos.mpr (Rat.fareyElem N 0).pos)
          (Int.natCast_pos.mpr (Rat.fareyElem N 1).pos) := by
      have hM0 : 0 < Rat.fareyCard N := hM
      simp only [fareyTangency, ite_eq_left hM0]
    have hξM : (fareyTangency N (Rat.fareyCard N) : ℂ) = (fareyTangency N 0 : ℂ) + 1 := by
      rw [hξ0]; simp only [fareyTangency, ite_eq_right (lt_irrefl (Rat.fareyCard N))]
    rw [hξM, partPrimitive_add_one]
  have hmain_sum :
      (∑ j ∈ Finset.range (Rat.fareyCard N),
        salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ)) =
      (((24 * n - 1 : ℕ) : ℂ)⁻¹) *
        ∑ c ∈ Finset.range N, salieSum (c + 1) n *
          (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) /
            (6 * ((c + 1 : ℕ) : ℝ))) : ℂ) := by
    have hbij :
        (∑ j ∈ Finset.range (Rat.fareyCard N),
          salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ)) =
        ∑ p ∈ fareyIndexSet N, salieMainTerm n (p.1 + 1) (p.2 : ℤ) :=
      Finset.sum_nbij (fareyPair N) (fun _ hj ↦ fareyPair_mem hN hj) (fareyPair_injOn hN)
        (fareyPair_surjOn hN) fun _ _ ↦ rfl
    rw [hbij, fareyIndexSet, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [salieMainTerm, ← Finset.sum_mul, Int.cast_natCast]
    rw [salie_selberg_sum (Nat.succ_pos c) hn]
    have hsk : ((Real.sqrt (((c + 1 : ℕ) : ℝ) / 12) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hD : ((24 * n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hsk, hD]
  have herr_sum :
      (∑ j ∈ Finset.range (Rat.fareyCard N),
        2 * partTailConst n / ((((fareyPair N j).1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))) ≤
      2 * partTailConst n / Real.sqrt (N : ℝ) := by
    have hbij :
        (∑ j ∈ Finset.range (Rat.fareyCard N),
          2 * partTailConst n / ((((fareyPair N j).1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))) =
        ∑ p ∈ fareyIndexSet N,
          2 * partTailConst n / (((p.1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) :=
      Finset.sum_nbij (fareyPair N) (fun _ hj ↦ fareyPair_mem hN hj) (fareyPair_injOn hN)
        (fareyPair_surjOn hN) fun _ _ ↦ rfl
    rw [hbij, fareyIndexSet, Finset.sum_sigma]
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc ∑ c ∈ Finset.range N,
            ∑ _h ∈ (Finset.range (c + 1)).filter (fun h ↦ Nat.Coprime h (c + 1)),
              2 * partTailConst n / (((c + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))
        = ∑ c ∈ Finset.range N,
            (((Finset.range (c + 1)).filter (fun h ↦ Nat.Coprime h (c + 1))).card : ℝ) *
              (2 * partTailConst n / (((c + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))) := by
          refine Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Finset.range N,
            ((c + 1 : ℕ) : ℝ) *
              (2 * partTailConst n / (((c + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))) := by
          gcongr with c _
          · exact div_nonneg (mul_nonneg (by norm_num) (partTailConst_nonneg n)) (by positivity)
          · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (c + 1))
      _ = ∑ _c ∈ Finset.range N, (2 * partTailConst n / (N : ℝ) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hc0 : ((c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
          field_simp [hc0]
      _ = (N : ℝ) * (2 * partTailConst n / (N : ℝ) ^ (3 / 2 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * partTailConst n / Real.sqrt (N : ℝ) := by
          have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNR, Real.rpow_one,
              Real.sqrt_eq_rpow]
          rw [hN32]
          field_simp [hNR.ne', (Real.sqrt_pos.mpr hNR).ne']
  have hdiff_le :
      ‖(Fintype.card (Nat.Partition n) : ℂ) -
        (((24 * n - 1 : ℕ) : ℂ)⁻¹) *
          ∑ c ∈ Finset.range N, salieSum (c + 1) n *
            (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) /
              (6 * ((c + 1 : ℕ) : ℝ))) : ℂ)‖ ≤
        2 * partTailConst n / Real.sqrt (N : ℝ) := by
    rw [htel, ← hmain_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range (Rat.fareyCard N),
            ((partPrimitive n (fareyTangency N (j + 1) : ℂ) -
                partPrimitive n (fareyTangency N j : ℂ)) -
              salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ))‖
        ≤ ∑ j ∈ Finset.range (Rat.fareyCard N),
            ‖(partPrimitive n (fareyTangency N (j + 1) : ℂ) -
                partPrimitive n (fareyTangency N j : ℂ)) -
              salieMainTerm n ((fareyPair N j).1 + 1) ((fareyPair N j).2 : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (Rat.fareyCard N),
            2 * partTailConst n / ((((fareyPair N j).1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ fareyTangency_term_approx hn hN (Finset.mem_range.mp hj)
      _ ≤ 2 * partTailConst n / Real.sqrt (N : ℝ) := herr_sum
  have hD : ((24 * n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_eq :
      ((24 * n - 1 : ℕ) : ℂ) * (Fintype.card (Nat.Partition n) : ℂ) -
        ∑ c ∈ Finset.range N, salieSum (c + 1) n *
          (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) /
            (6 * ((c + 1 : ℕ) : ℝ))) : ℂ) =
      ((24 * n - 1 : ℕ) : ℂ) *
        ((Fintype.card (Nat.Partition n) : ℂ) -
          (((24 * n - 1 : ℕ) : ℂ)⁻¹) *
            ∑ c ∈ Finset.range N, salieSum (c + 1) n *
              (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) /
                (6 * ((c + 1 : ℕ) : ℝ))) : ℂ)) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  rw [hmul_eq, norm_mul, Complex.norm_natCast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)

/-- **Bruinier–Ono algebraic trace formula for the partition function**: for every $n \ge 1$,
$$
  \sum_{q \in \mathcal{Q}_n} \mathcal{P}(\tau_q) = (24n - 1)\,p(n).
$$ -/
theorem bruinierOnoPClass_tsum_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ᶠ q : BruinierOnoClassSet n, bruinierOnoPClass hn q) =
      ((24 * n - 1 : ℕ) : ℂ) * (Nat.card (Nat.Partition n) : ℂ) := by
  obtain ⟨hsum_pnat, hfinsum⟩ := bruinierOnoPClass_finsum_eq_tsum_salie hn
  rw [hfinsum, Nat.card_eq_fintype_card]
  let a : ℕ → ℂ := fun c ↦
    salieSum (c + 1) n *
      (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * ((c + 1 : ℕ) : ℝ))) : ℂ)
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun c ↦ ⟨c + 1, Nat.succ_pos c⟩
      invFun := fun k ↦ k.val - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.property) }
  have hsum_nat : Summable a := (e.summable_iff).mpr hsum_pnat
  have htend1 : Tendsto (fun N : ℕ ↦ ∑ c ∈ Finset.range N, a c) atTop
      (𝓝 (∑' k : ℕ+, salieSum k.val n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (k.val : ℝ))) : ℂ))) := by
    rw [← e.tsum_eq]
    exact hsum_nat.hasSum.tendsto_sum_nat
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ c ∈ Finset.range N, a c) atTop
      (𝓝 (((24 * n - 1 : ℕ) : ℂ) * (Fintype.card (Nat.Partition n) : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto
        (fun N : ℕ ↦ ((24 * n - 1 : ℕ) : ℝ) * (2 * partTailConst n) / Real.sqrt (N : ℝ))
        atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hsqrt).const_mul
          (((24 * n - 1 : ℕ) : ℝ) * (2 * partTailConst n))
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
    exact norm_partition_sub_partialSum_le hn hN
  exact tendsto_nhds_unique htend1 htend2

end TauCeti
