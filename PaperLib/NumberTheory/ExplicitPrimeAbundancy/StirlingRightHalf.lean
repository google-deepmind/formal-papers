module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Right-Half-Plane Stirling and Digamma Bounds

This module refines the sectorial digamma and Stirling estimates of `TauCeti` on the open right
half-plane $\mathrm{Re}\, s > 0$, using the Pythagorean lower bound
$\|s + t\|^2 \ge \|s\|^2 + t^2$ for $t \ge 0$ and a two-step Euler–Maclaurin antiderivative with
the third Bernoulli polynomial $B_3(\{t\}) = \{t\}^3 - \frac{3}{2}\{t\}^2 + \frac{1}{2}\{t\}$.

## Main declarations

- `Nat.ExplicitPrimeAbundancy.norm_digamma_sub_asymp_le_of_re_pos`: for $\mathrm{Re}\, s > 0$,
  $\|\psi(s) - \log s + \frac{1}{2s} + \frac{1}{12 s^2}\| \le \frac{1}{25 \|s\|^3}$.
- `Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos`: for $\mathrm{Re}\, s > 0$,
  $\|\log \Gamma(s) - ((s - \frac{1}{2})\log s - s + \frac{\log(2\pi)}{2} + \frac{1}{12 s})\|
    \le \frac{1}{25 \|s\|^2}$.
- `Nat.ExplicitPrimeAbundancy.re_digamma_le_log_norm_of_half_le_re`: for $\mathrm{Re}\, s \ge
  \frac{1}{2}$ and $\|s\| \ge 1$, $\mathrm{Re}\, \psi(s) \le \log \|s\|$.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace Nat.ExplicitPrimeAbundancy

private lemma norm_sq_add_ofReal_ge {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖s‖ ^ 2 + t ^ 2 ≤ ‖s + t‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

private lemma add_ofReal_re_pos {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    0 < (s + t).re := by
  simp only [add_re, ofReal_re]
  linarith

private lemma add_ofReal_ne_zero {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    s + t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at hre
  linarith

private lemma mem_slitPlane_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hs)

private lemma abs_arg_le_half_pi_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    |s.arg| ≤ Real.pi / 2 :=
  (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)).le

private lemma nonpole_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma abs_bernoulliThree_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u| ≤ 1 / 20 := by
  set v : ℝ := u - 1 / 2
  have hv_sq : v ^ 2 ≤ 1 / 4 := by dsimp [v]; nlinarith
  have hfac : u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u = v * (v ^ 2 - 1 / 4) := by
    dsimp [v]; ring
  rw [hfac, ← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20), sq_abs]
  have hid : (1 / 20 : ℝ) ^ 2 - (v * (v ^ 2 - 1 / 4)) ^ 2 =
      (1 / 12 - v ^ 2) ^ 2 * (1 / 3 - v ^ 2) + 2 / 10800 := by ring
  nlinarith [sq_nonneg (1 / 12 - v ^ 2)]

private lemma tendsto_log_add_sub_sum_inv_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have hrec : ∀ N : ℕ, Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ =
      digamma s - (digamma (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + ((N + 1 : ℕ) : ℂ))) -
        (Complex.log (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + N)) := by
    intro N
    have h := Complex.digamma_apply_add_nat (nonpole_of_re_pos hs) (N + 1)
    rw [Nat.range_succ_eq_Icc_zero] at h
    linear_combination h
  simp_rw [hrec]
  have h1 : Tendsto (fun N : ℕ ↦ digamma (s + ((N + 1 : ℕ) : ℂ)) -
      Complex.log (s + ((N + 1 : ℕ) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ N : ℕ, ‖digamma (s + ((N + 1 : ℕ) : ℂ)) -
        Complex.log (s + ((N + 1 : ℕ) : ℂ))‖ ≤ 5 / ((N : ℝ) + 1) := by
      intro N
      have hre : 0 < (s + ((N + 1 : ℕ) : ℂ)).re := by
        simpa [Nat.cast_add, Nat.cast_one] using
          add_ofReal_re_pos hs (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      have harg : |(s + ((N + 1 : ℕ) : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
        have := abs_arg_le_half_pi_of_re_pos hre
        linarith
      have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le
        (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg
      rw [Real.cos_pi_div_two] at hbd
      have hnorm : (N : ℝ) + 1 ≤ ‖s + ((N + 1 : ℕ) : ℂ)‖ := by
        have hre_le : s.re + ((N : ℝ) + 1) ≤ ‖s + ((N + 1 : ℕ) : ℂ)‖ := by
          simpa [add_re, natCast_re, Nat.cast_add, Nat.cast_one] using
            Complex.re_le_norm (s + ((N + 1 : ℕ) : ℂ))
        linarith
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc ‖digamma (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + ((N + 1 : ℕ) : ℂ))‖
          ≤ (1 + 4 / (1 - 0) ^ 2) / ‖s + ((N + 1 : ℕ) : ℂ)‖ := hbd
        _ = 5 / ‖s + ((N + 1 : ℕ) : ℂ)‖ := by norm_num
        _ ≤ 5 / ((N : ℝ) + 1) := by gcongr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
    simpa using (tendsto_const_nhds (x := (5 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun N : ℕ ↦ Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
      Complex.log (s + N)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun N : ℕ ↦ (1 : ℂ) + (s + N)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ ↦ (s + N)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
          (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := s.re))))
        rw [norm_inv]
        have hre : s.re + (N : ℝ) ≤ ‖s + N‖ := by
          simpa using Complex.re_le_norm (s + N)
        have hpos : 0 < s.re + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
        simpa [one_div, add_comm] using inv_anti₀ hpos hre
      simpa using tendsto_const_nhds.add hinv
    have h1slit : (1 : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
    have hlog := (Complex.hasDerivAt_log h1slit).continuousAt.tendsto.comp hratio
    rw [Complex.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hreN : 0 < (s + (N : ℂ)).re := by
      simpa [Complex.ofReal_natCast] using add_ofReal_re_pos hs hNpos.le
    have hsN0 : s + (N : ℂ) ≠ 0 := by
      simpa [Complex.ofReal_natCast] using add_ofReal_ne_zero hs hNpos.le
    have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hreN))
    have hreQ : 0 < (1 + (s + (N : ℂ))⁻¹).re := by
      have h1 : 0 < ((s + (N : ℂ))⁻¹).re := by
        rw [Complex.inv_re]
        exact _root_.div_pos hreN (Complex.normSq_pos.mpr hsN0)
      rw [add_re, one_re]
      linarith
    have harg2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hreQ))
    have hmul : (s + (N : ℂ)) * (1 + (s + (N : ℂ))⁻¹) = s + ((N + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp [hsN0]
      ring
    have hQ0 : (1 : ℂ) + (s + (N : ℂ))⁻¹ ≠ 0 := by
      intro h
      have hre0 := congrArg Complex.re h
      rw [zero_re] at hre0
      linarith
    have hlog_mul := Complex.log_mul hsN0 hQ0
      ⟨by linarith [harg1.1, harg2.1], by linarith [harg1.2, harg2.2]⟩
    rw [hmul] at hlog_mul
    dsimp only [Function.comp_apply]
    linear_combination -hlog_mul
  simpa using ((tendsto_const_nhds (x := digamma s)).sub h1).sub h2

private lemma integral_fract_unit_step {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (1 / 2 : ℂ) * ((s + k)⁻¹ - (s + ((k + 1 : ℕ) : ℂ))⁻¹) +
        (1 / 12 : ℂ) * (((s + ((k + 1 : ℕ) : ℂ)) ^ 2)⁻¹ - ((s + k) ^ 2)⁻¹) +
        ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 := by
  set a : ℝ := (k : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have hne : ∀ t ∈ uIcc a b, s + t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact add_ofReal_ne_zero hs ((Nat.cast_nonneg k).trans ht.1)
  have hfract_ae : ∀ t ∈ Ioo a b, Int.fract t = t - a := by
    intro t ht
    have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa [a] using ht.1.le,
      by simpa [b, a, Nat.cast_add, Nat.cast_one] using ht.2⟩
    rw [Int.fract, hfl, Int.cast_natCast]
  have hcongr1 : ∫ t : ℝ in a..b, ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      ∫ t : ℝ in a..b, ((t - a : ℝ) : ℂ) / (s + t) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hmem] with t htb ht
    rw [uIoc_of_le hab] at ht
    rw [hfract_ae t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩]
  have hcongr2 : ∫ t : ℝ in a..b,
        (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
          (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 =
      ∫ t : ℝ in a..b,
        ((((t - a) ^ 3 - (3 / 2 : ℝ) * (t - a) ^ 2 +
          (1 / 2 : ℝ) * (t - a) : ℝ) : ℂ)) / (s + t) ^ 4 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hmem] with t htb ht
    rw [uIoc_of_le hab] at ht
    rw [hfract_ae t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩]
  rw [hcongr1, hcongr2]
  set G : ℝ → ℂ := fun t ↦
    (1 / 2 : ℂ) * (s + t)⁻¹ -
      (((t - a : ℝ) : ℂ) ^ 2 - ((t - a : ℝ) : ℂ)) / (2 * (s + t) ^ 2) -
      (1 / 12 : ℂ) * ((s + t) ^ 2)⁻¹ -
      ((((t - a : ℝ) : ℂ) ^ 3 - (3 / 2 : ℂ) * ((t - a : ℝ) : ℂ) ^ 2 +
        (1 / 2 : ℂ) * ((t - a : ℝ) : ℂ)) / (3 * (s + t) ^ 3))
  have hG_deriv : ∀ t ∈ uIcc a b, HasDerivAt G
      (-(((t - a : ℝ) : ℂ) / (s + t) ^ 2) +
        ((((t - a) ^ 3 - (3 / 2 : ℝ) * (t - a) ^ 2 +
          (1 / 2 : ℝ) * (t - a) : ℝ) : ℂ)) / (s + t) ^ 4) t := by
    intro t ht
    have hst : s + (t : ℂ) ≠ 0 := hne t ht
    have hdt : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hdu : HasDerivAt (fun x : ℝ ↦ ((x - a : ℝ) : ℂ)) 1 t := by
      simpa using (hdt.sub_const (a : ℂ))
    have hds : HasDerivAt (fun x : ℝ ↦ s + (x : ℂ)) 1 t := by
      simpa using hdt.const_add s
    have h1 := (hds.inv hst).const_mul (1 / 2 : ℂ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (((x - a : ℝ) : ℂ) ^ 2 - ((x - a : ℝ) : ℂ)) /
        (2 * (s + (x : ℂ)) ^ 2)) _ t :=
      ((hdu.pow 2).sub hdu).div ((hds.pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hst))
    have h3 := ((hds.pow 2).inv (pow_ne_zero 2 hst)).const_mul (1 / 12 : ℂ)
    have h4 : HasDerivAt (fun x : ℝ ↦
        ((((x - a : ℝ) : ℂ) ^ 3 - (3 / 2 : ℂ) * ((x - a : ℝ) : ℂ) ^ 2 +
          (1 / 2 : ℂ) * ((x - a : ℝ) : ℂ)) / (3 * (s + (x : ℂ)) ^ 3))) _ t :=
      ((((hdu.pow 3).sub ((hdu.pow 2).const_mul (3 / 2 : ℂ))).add
        (hdu.const_mul (1 / 2 : ℂ))).div ((hds.pow 3).const_mul 3)
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hst)))
    have hsum := ((h1.sub h2).sub h3).sub h4
    refine hsum.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
    push_cast
    field_simp [hst]
    ring
  have hint_l : IntervalIntegrable (fun t : ℝ ↦ ((t - a : ℝ) : ℂ) / (s + t) ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).div
      (((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow 2)) ?_
    intro t ht
    exact pow_ne_zero 2 (hne t ht)
  have hint_r : IntervalIntegrable (fun t : ℝ ↦
      ((((t - a) ^ 3 - (3 / 2 : ℝ) * (t - a) ^ 2 +
        (1 / 2 : ℝ) * (t - a) : ℝ) : ℂ)) / (s + t) ^ 4) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).div
      (((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow 4)) ?_
    intro t ht
    exact pow_ne_zero 4 (hne t ht)
  have hneg : IntervalIntegrable (fun t : ℝ ↦ -(((t - a : ℝ) : ℂ) / (s + t) ^ 2)) volume a b :=
    hint_l.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hneg.add hint_r)
  rw [intervalIntegral.integral_add hneg hint_r, intervalIntegral.integral_neg] at hftc
  have hGb : G b = (1 / 2 : ℂ) * (s + ((k + 1 : ℕ) : ℂ))⁻¹ -
      (1 / 12 : ℂ) * ((s + ((k + 1 : ℕ) : ℂ)) ^ 2)⁻¹ := by
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    dsimp [G]
    rw [hba]
    dsimp [b]
    norm_num
  have hGa : G a = (1 / 2 : ℂ) * (s + k)⁻¹ - (1 / 12 : ℂ) * ((s + k) ^ 2)⁻¹ := by
    dsimp [G, a]
    norm_num
  rw [hGb, hGa] at hftc
  linear_combination -hftc

private lemma intervalIntegrable_fract_pow_div {s : ℂ} (hs : 0 < s.re) (n p N : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t ^ p : ℝ) : ℂ) / (s + t) ^ n)
      volume 0 (N : ℝ) := by
  have hmeas : Measurable (fun t : ℝ ↦ ((Int.fract t ^ p : ℝ) : ℂ) / (s + t) ^ n) := by
    refine (Complex.continuous_ofReal.measurable.comp (measurable_fract.pow_const p)).div ?_
    exact (continuous_const.add Complex.continuous_ofReal).measurable.pow_const n
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  refine Integrable.mono' (g := fun _ : ℝ ↦ (‖s‖ ^ n)⁻¹)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
  rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
  have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hfr1 : Int.fract t ≤ 1 := (Int.fract_lt_one t).le
  have hpow : |Int.fract t ^ p| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hfr0 p)]
    exact pow_le_one₀ hfr0 hfr1
  have hnorm_ge : ‖s‖ ≤ ‖s + t‖ := by
    have hsq := norm_sq_add_ofReal_ge hs ht.1
    nlinarith [norm_nonneg s, norm_nonneg (s + t), sq_nonneg t]
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; rw [h] at hs; simp at hs)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |Int.fract t ^ p| / ‖s + t‖ ^ n
      ≤ 1 / ‖s + t‖ ^ n := by gcongr
    _ ≤ 1 / ‖s‖ ^ n := by gcongr
    _ = (‖s‖ ^ n)⁻¹ := one_div _

private lemma integral_fract_zero_to_N {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (1 / 2 : ℂ) * (s⁻¹ - (s + N)⁻¹) +
        (1 / 12 : ℂ) * (((s + N) ^ 2)⁻¹ - (s ^ 2)⁻¹) +
        ∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmem : (N : ℝ) ∈ uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [uIcc_of_le (hN.trans hN1)]; exact ⟨hN, hN1⟩
    have hsplit1 : ∫ t : ℝ in (0 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) +
        ∫ t : ℝ in (N : ℝ)..((N + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 := by
      have hint := intervalIntegrable_fract_pow_div hs 2 1 (N + 1)
      simpa only [pow_one] using (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hmem))
        (hint.mono_set (uIcc_subset_uIcc_right hmem))).symm
    have hsplit2 : ∫ t : ℝ in (0 : ℝ)..((N + 1 : ℕ) : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 =
      (∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4) +
        ∫ t : ℝ in (N : ℝ)..((N + 1 : ℕ) : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 := by
      have h3 := intervalIntegrable_fract_pow_div hs 4 3 (N + 1)
      have h2 := (intervalIntegrable_fract_pow_div hs 4 2 (N + 1)).const_mul (3 / 2 : ℂ)
      have h1 := (intervalIntegrable_fract_pow_div hs 4 1 (N + 1)).const_mul (1 / 2 : ℂ)
      have hint : IntervalIntegrable (fun t : ℝ ↦
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4) volume 0 ((N + 1 : ℕ) : ℝ) := by
        refine ((h3.sub h2).add h1).congr fun t _ ↦ ?_
        push_cast
        ring
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hmem))
        (hint.mono_set (uIcc_subset_uIcc_right hmem))).symm
    rw [hsplit1, hsplit2, ih, integral_fract_unit_step hs N]
    ring

private lemma integral_inv_sq_add_sq_sq {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..M, ((r ^ 2 + t ^ 2) ^ 2)⁻¹ =
      M / (2 * r ^ 2 * (r ^ 2 + M ^ 2)) + Real.arctan (M / r) / (2 * r ^ 3) := by
  set F : ℝ → ℝ := fun t ↦
    t / (2 * r ^ 2 * (r ^ 2 + t ^ 2)) + Real.arctan (t / r) / (2 * r ^ 3)
  have hderiv : ∀ t ∈ uIcc 0 M, HasDerivAt F (((r ^ 2 + t ^ 2) ^ 2)⁻¹) t := by
    intro t _
    have hden : r ^ 2 + t ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x / (2 * r ^ 2 * (r ^ 2 + x ^ 2))) _ t :=
      (hasDerivAt_id t).div (((hasDerivAt_pow 2 t).const_add (r ^ 2)).const_mul (2 * r ^ 2))
        (by positivity)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / r) / (2 * r ^ 3)) _ t :=
      ((Real.hasDerivAt_arctan (t / r)).comp t ((hasDerivAt_id t).div_const r)).div_const
        (2 * r ^ 3)
    refine (h1.add h2).congr_deriv ?_
    simp only [id_eq]
    have hr0 : r ≠ 0 := hr.ne'
    have h2r : 1 + (t / r) ^ 2 = (r ^ 2 + t ^ 2) / r ^ 2 := by field_simp
    rw [h2r]
    field_simp [hr0, hden]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((r ^ 2 + t ^ 2) ^ 2)⁻¹) volume 0 M :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t _ ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  exact hftc

/-- Third-order explicit digamma bound on the open right half-plane $\mathrm{Re}\, s > 0$:
$\|\psi(s) - \log s + \frac{1}{2s} + \frac{1}{12 s^2}\| \le \frac{1}{25 \|s\|^3}$. -/
theorem norm_digamma_sub_asymp_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖digamma s - Complex.log s + (2 * s)⁻¹ + (12 * s ^ 2)⁻¹‖ ≤ 1 / (25 * ‖s‖ ^ 3) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hslit : s ∈ slitPlane := mem_slitPlane_of_re_pos hs
  have hlim := ((((tendsto_log_add_sub_sum_inv_re_pos hs).sub_const (Complex.log s)).add_const
    (2 * s)⁻¹).add_const (12 * s ^ 2)⁻¹).norm
  have hN_inv : Tendsto (fun N : ℕ ↦ (2 * ((N : ℝ) + s.re))⁻¹ + (12 * ((N : ℝ) + s.re) ^ 2)⁻¹ +
      (1 / 20 : ℝ) * ((N : ℝ) / (2 * ‖s‖ ^ 2 * (‖s‖ ^ 2 + (N : ℝ) ^ 2))) +
      1 / (25 * ‖s‖ ^ 3)) atTop (𝓝 (0 + 0 + 0 + 1 / (25 * ‖s‖ ^ 3))) := by
    have ht1 : Tendsto (fun N : ℕ ↦ (2 * ((N : ℝ) + s.re))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    have ht2 : Tendsto (fun N : ℕ ↦ (12 * ((N : ℝ) + s.re) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (by norm_num))
    have ht3 : Tendsto (fun N : ℕ ↦ (1 / 20 : ℝ) *
        ((N : ℝ) / (2 * ‖s‖ ^ 2 * (‖s‖ ^ 2 + (N : ℝ) ^ 2)))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_
        (show Tendsto (fun N : ℕ ↦ (40 * ‖s‖ ^ 2 * (N : ℝ))⁻¹) atTop (𝓝 0) by
          exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [inv_eq_one_div, show (1 / 20 : ℝ) *
          ((N : ℝ) / (2 * ‖s‖ ^ 2 * (‖s‖ ^ 2 + (N : ℝ) ^ 2))) =
        (N : ℝ) / (40 * ‖s‖ ^ 2 * (‖s‖ ^ 2 + (N : ℝ) ^ 2)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hnorm_pos]
    exact ((ht1.add ht2).add ht3).add tendsto_const_nhds
  simp only [zero_add] at hN_inv
  refine le_of_tendsto_of_tendsto' hlim hN_inv fun N ↦ ?_
  have heq : Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ - Complex.log s +
      (2 * s)⁻¹ + (12 * s ^ 2)⁻¹ =
      -(2 * (s + N))⁻¹ + (12 * (s + N) ^ 2)⁻¹ +
        ∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
            (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4 := by
    rw [Complex.sum_inv_add_eq_log_sub_integral_fract hslit N, integral_fract_zero_to_N hs N]
    have hsN0 : s + N ≠ 0 := add_ofReal_ne_zero hs (Nat.cast_nonneg N)
    have hrat : -s⁻¹ + (2 * s)⁻¹ + (12 * s ^ 2)⁻¹ +
        (1 / 2 : ℂ) * (s⁻¹ - (s + N)⁻¹) +
        (1 / 12 : ℂ) * (((s + N) ^ 2)⁻¹ - (s ^ 2)⁻¹) =
        -(2 * (s + N))⁻¹ + (12 * (s + N) ^ 2)⁻¹ := by
      field_simp [hs0, hsN0]
      ring
    linear_combination hrat
  rw [heq]
  have hre_sN : (N : ℝ) + s.re ≤ ‖s + N‖ := by
    have hre := Complex.re_le_norm (s + N)
    simp only [add_re, natCast_re] at hre
    linarith
  have hre_pos : 0 < (N : ℝ) + s.re := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hint_bd : ‖∫ t : ℝ in (0 : ℝ)..(N : ℝ),
        (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
          (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4‖ ≤
      (1 / 20 : ℝ) * ((N : ℝ) / (2 * ‖s‖ ^ 2 * (‖s‖ ^ 2 + (N : ℝ) ^ 2))) +
        1 / (25 * ‖s‖ ^ 3) := by
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦ (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
        (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4)
      (a := (0 : ℝ)) (b := (N : ℝ)) (Nat.cast_nonneg N)
      (g := fun t : ℝ ↦ (1 / 20 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ 2)⁻¹)
      (h := by
        filter_upwards with t ht
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have hb3 := abs_bernoulliThree_le (Int.fract_nonneg t) (Int.fract_lt_one t).le
        have hsq := norm_sq_add_ofReal_ge hs ht.1.le
        have h4 : (‖s‖ ^ 2 + t ^ 2) ^ 2 ≤ ‖s + t‖ ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hsq 2
        calc |Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 + (1 / 2 : ℝ) * Int.fract t| /
              ‖s + t‖ ^ 4
            ≤ (1 / 20 : ℝ) / ‖s + t‖ ^ 4 := by gcongr
          _ ≤ (1 / 20 : ℝ) / (‖s‖ ^ 2 + t ^ 2) ^ 2 := by gcongr
          _ = (1 / 20 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ 2)⁻¹ := by rw [div_eq_mul_inv])
      (ContinuousOn.intervalIntegrable (μ := volume) (continuousOn_const.mul
        (ContinuousOn.inv₀ (by fun_prop) fun t _ ↦ by positivity)))
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq_sq hnorm_pos (N : ℝ)] at hle_int
    have harctan : Real.arctan ((N : ℝ) / ‖s‖) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hpi : Real.pi < 32 / 10 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hconst : (1 / 20 : ℝ) * (Real.arctan ((N : ℝ) / ‖s‖) / (2 * ‖s‖ ^ 3)) ≤
        1 / (25 * ‖s‖ ^ 3) := by
      have h1 : (1 / 20 : ℝ) * (Real.arctan ((N : ℝ) / ‖s‖) / (2 * ‖s‖ ^ 3)) ≤
          (1 / 20 : ℝ) * ((Real.pi / 2) / (2 * ‖s‖ ^ 3)) := by gcongr
      have h2 : (1 / 20 : ℝ) * ((Real.pi / 2) / (2 * ‖s‖ ^ 3)) ≤
          (1 / 20 : ℝ) * (((32 / 10 : ℝ) / 2) / (2 * ‖s‖ ^ 3)) := by gcongr
      calc _ ≤ _ := h1.trans h2
        _ = 1 / (25 * ‖s‖ ^ 3) := by ring
    linarith
  have h1 : ‖-(2 * (s + N))⁻¹‖ ≤ (2 * ((N : ℝ) + s.re))⁻¹ := by
    rw [norm_neg, norm_inv, norm_mul, Complex.norm_two]
    exact inv_anti₀ (by positivity) (by linarith)
  have h2 : ‖(12 * (s + N) ^ 2)⁻¹‖ ≤ (12 * ((N : ℝ) + s.re) ^ 2)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow]
    exact inv_anti₀ (by positivity) (by gcongr)
  calc _ ≤ ‖-(2 * (s + N))⁻¹ + (12 * (s + N) ^ 2)⁻¹‖ +
          ‖∫ t : ℝ in (0 : ℝ)..(N : ℝ),
            (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
              (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4‖ := norm_add_le _ _
    _ ≤ ‖-(2 * (s + N))⁻¹‖ + ‖(12 * (s + N) ^ 2)⁻¹‖ +
          ‖∫ t : ℝ in (0 : ℝ)..(N : ℝ),
            (((Int.fract t ^ 3 - (3 / 2 : ℝ) * Int.fract t ^ 2 +
              (1 / 2 : ℝ) * Int.fract t : ℝ) : ℂ)) / (s + t) ^ 4‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

private lemma integral_rpow_neg_three_halves {r M : ℝ} (hr : 0 < r) :
    ∫ t : ℝ in (0 : ℝ)..M, ((r ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ =
      M / (r ^ 2 * Real.sqrt (r ^ 2 + M ^ 2)) := by
  set F : ℝ → ℝ := fun t ↦ t / (r ^ 2 * Real.sqrt (r ^ 2 + t ^ 2))
  have hderiv : ∀ t ∈ uIcc 0 M, HasDerivAt F (((r ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹) t := by
    intro t _
    have hpos : 0 < r ^ 2 + t ^ 2 := by positivity
    have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (r ^ 2 + x ^ 2))
        ((2 * t) / (2 * Real.sqrt (r ^ 2 + t ^ 2))) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ r ^ 2 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (r ^ 2)
      refine ((hasDerivAt_sqrt hpos.ne').comp t h1).congr_deriv ?_
      ring
    have hF : HasDerivAt F _ t :=
      (hasDerivAt_id t).div (hsq.const_mul (r ^ 2)) (by positivity)
    refine hF.congr_deriv ?_
    simp only [id_eq]
    have hrpow : (r ^ 2 + t ^ 2) ^ (3 / 2 : ℝ) = (r ^ 2 + t ^ 2) * Real.sqrt (r ^ 2 + t ^ 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_sq : Real.sqrt (r ^ 2 + t ^ 2) ^ 2 = r ^ 2 + t ^ 2 := Real.sq_sqrt hpos.le
    have hsqrt_ne : Real.sqrt (r ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hr.ne', hpos.ne', hsqrt_ne]
    nlinarith [hsq_sq]
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((r ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹) volume 0 M :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
      (ContinuousOn.rpow_const (by fun_prop) fun t _ ↦ Or.inl (by positivity))
      fun t _ ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  exact hftc

/-- Second-order explicit Stirling bound on the open right half-plane $\mathrm{Re}\, s > 0$:
$\|\log\Gamma(s) - ((s - \frac{1}{2})\log s - s + \frac{\log(2\pi)}{2} + \frac{1}{12 s})\|
\le \frac{1}{25 \|s\|^2}$. -/
theorem norm_logGamma_sub_asymp_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s +
      (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹)‖ ≤ 1 / (25 * ‖s‖ ^ 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set R : ℂ → ℂ := fun z ↦
    TauCeti.logGamma z - ((z - 1 / 2) * Complex.log z - z +
      (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹)
  have hR_deriv : ∀ z : ℂ, 0 < z.re →
      HasDerivAt R (digamma z - Complex.log z + (2 * z)⁻¹ + (12 * z ^ 2)⁻¹) z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
    have hzslit : z ∈ slitPlane := mem_slitPlane_of_re_pos hz
    have hd_lg : HasDerivAt TauCeti.logGamma (digamma z) z := by
      have hdiff : DifferentiableAt ℂ TauCeti.logGamma z :=
        (TauCeti.differentiableOn_logGamma z hzslit).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hzslit)
      rw [← TauCeti.deriv_logGamma hzslit]
      exact hdiff.hasDerivAt
    have hd_log : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hzslit
    have hd_sub : HasDerivAt (fun w : ℂ ↦ w - 1 / 2) 1 z := (hasDerivAt_id' z).sub_const _
    have hd_mul := hd_sub.mul hd_log
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (12 * w)⁻¹) (-(12 : ℂ) / (12 * z) ^ 2) z := by
      have h := ((hasDerivAt_id' z).const_mul (12 : ℂ)).inv (mul_ne_zero (by norm_num) hz0)
      exact h.congr_deriv (by ring)
    have htot := hd_lg.sub (((hd_mul.sub (hasDerivAt_id' z)).add
      (hasDerivAt_const z ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))).add hd_inv)
    refine htot.congr_deriv ?_
    field_simp [hz0]
    ring
  have hlim : Tendsto (fun M : ℝ ↦ R (s + M)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ᶠ M : ℝ in atTop, ‖R (s + M)‖ ≤ 3 / (M + s.re) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
      have hre : 0 < (s + M).re := add_ofReal_re_pos hs (by linarith)
      have hsM0 : s + M ≠ 0 := add_ofReal_ne_zero hs (by linarith)
      have hst := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre.le hsM0
      have hre_le : M + s.re ≤ ‖s + M‖ := by
        have := Complex.re_le_norm (s + M)
        simp only [add_re, ofReal_re] at this
        linarith
      have hpos : 0 < M + s.re := by linarith
      have hRsplit : R (s + M) = TauCeti.stirlingRemainder (s + M) - (12 * (s + M))⁻¹ := by
        dsimp [R]; rw [TauCeti.stirlingRemainder_def]; ring
      rw [hRsplit]
      calc ‖TauCeti.stirlingRemainder (s + M) - (12 * (s + M))⁻¹‖
          ≤ ‖TauCeti.stirlingRemainder (s + M)‖ + ‖(12 * (s + M))⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 / (6 * ‖s + M‖) + (12 * ‖s + M‖)⁻¹ := by
            gcongr; rw [norm_inv, norm_mul, Complex.norm_ofNat]
        _ = (1 / 4 : ℝ) / ‖s + M‖ := by ring
        _ ≤ 3 / (M + s.re) := by
            have h3 : (1 / 4 : ℝ) / ‖s + M‖ ≤ 3 / ‖s + M‖ := by gcongr; norm_num
            exact h3.trans (by gcongr)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hnorm_lim : Tendsto (fun M : ℝ ↦ ‖R s - R (s + M)‖) atTop (𝓝 ‖R s‖) := by
    simpa using ((tendsto_const_nhds (x := R s)).sub hlim).norm
  refine le_of_tendsto hnorm_lim ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
  have hderiv_ray : ∀ t ∈ uIcc 0 M, HasDerivAt (fun x : ℝ ↦ R (s + x))
      (digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le hM] at ht
    have hre : 0 < (s + t).re := add_ofReal_re_pos hs ht.1
    have hC : HasDerivAt (fun z : ℂ ↦ R (s + z))
        (digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹)
        (t : ℂ) := by
      have hc := (hR_deriv (s + t) hre).comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).const_add s)
      exact hc.congr_deriv (by ring)
    exact hC.comp_ofReal
  have hcont_ray : ContinuousOn (fun t : ℝ ↦
      digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹)
      (uIcc 0 M) := by
    rw [uIcc_of_le hM]
    have hre_Icc : ∀ t ∈ Icc (0 : ℝ) M, 0 < (s + t).re := fun t ht ↦ add_ofReal_re_pos hs ht.1
    have hdig : ContinuousOn (fun t : ℝ ↦ digamma (s + t)) (Icc 0 M) := by
      intro t ht
      have hslit : s + t ∈ slitPlane := mem_slitPlane_of_re_pos (hre_Icc t ht)
      have hdiff : ContinuousAt (deriv TauCeti.logGamma) ((fun x : ℝ ↦ s + (x : ℂ)) t) :=
        (TauCeti.analyticOnNhd_logGamma (s + t) hslit).deriv.continuousAt
      have hline : ContinuousAt (fun x : ℝ ↦ s + (x : ℂ)) t := by fun_prop
      have heq : (fun x : ℝ ↦ digamma (s + x)) =ᶠ[𝓝 t]
          fun x : ℝ ↦ deriv TauCeti.logGamma (s + x) := by
        have hopen : IsOpen {x : ℝ | s + (x : ℂ) ∈ slitPlane} :=
          Complex.isOpen_slitPlane.preimage (by fun_prop)
        filter_upwards [hopen.mem_nhds hslit] with x hx
        exact (TauCeti.deriv_logGamma hx).symm
      exact ((ContinuousAt.comp (g := deriv TauCeti.logGamma)
        (f := fun x : ℝ ↦ s + (x : ℂ)) hdiff hline).congr heq.symm).continuousWithinAt
    have hlog : ContinuousOn (fun t : ℝ ↦ Complex.log (s + t)) (Icc 0 M) := by
      intro t ht
      have hdiff : ContinuousAt Complex.log ((fun x : ℝ ↦ s + (x : ℂ)) t) :=
        (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (hre_Icc t ht))).continuousAt
      have hline : ContinuousAt (fun x : ℝ ↦ s + (x : ℂ)) t := by fun_prop
      exact (ContinuousAt.comp (g := Complex.log)
        (f := fun x : ℝ ↦ s + (x : ℂ)) hdiff hline).continuousWithinAt
    have hinv1 : ContinuousOn (fun t : ℝ ↦ (2 * (s + t))⁻¹) (Icc 0 M) :=
      ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        mul_ne_zero two_ne_zero (add_ofReal_ne_zero hs ht.1)
    have hinv2 : ContinuousOn (fun t : ℝ ↦ (12 * (s + t) ^ 2)⁻¹) (Icc 0 M) :=
      ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (add_ofReal_ne_zero hs ht.1))
    exact ((hdig.sub hlog).add hinv1).add hinv2
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ray hcont_ray.intervalIntegrable
  have heq : R s - R (s + M) = -(∫ t : ℝ in (0 : ℝ)..M,
      (digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹)) := by
    have h0 : R (s + (0 : ℝ)) = R s := by simp
    rw [h0] at hftc
    rw [hftc]
    ring
  rw [heq, norm_neg]
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ ↦
      digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹) hM
    (g := fun t : ℝ ↦ (1 / 25 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹)
    (h := by
      filter_upwards with t ht
      have hre : 0 < (s + t).re := add_ofReal_re_pos hs ht.1.le
      have hbd := norm_digamma_sub_asymp_le_of_re_pos hre
      have hsq := norm_sq_add_ofReal_ge hs ht.1.le
      have h3 : (‖s‖ ^ 2 + t ^ 2) ^ (3 / 2 : ℝ) ≤ ‖s + t‖ ^ 3 := by
        have hpos : 0 ≤ ‖s‖ ^ 2 + t ^ 2 := by positivity
        have hsqrt : Real.sqrt (‖s‖ ^ 2 + t ^ 2) ≤ ‖s + t‖ :=
          Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
        rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num, mul_comm,
          Real.rpow_mul hpos, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 3
      calc ‖digamma (s + t) - Complex.log (s + t) + (2 * (s + t))⁻¹ + (12 * (s + t) ^ 2)⁻¹‖
          ≤ 1 / (25 * ‖s + t‖ ^ 3) := hbd
        _ ≤ 1 / (25 * (‖s‖ ^ 2 + t ^ 2) ^ (3 / 2 : ℝ)) := by gcongr
        _ = (1 / 25 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by ring)
    (ContinuousOn.intervalIntegrable (μ := volume) (continuousOn_const.mul
      (ContinuousOn.inv₀ (ContinuousOn.rpow_const (by fun_prop) fun t _ ↦ Or.inl (by positivity))
        fun t _ ↦ by positivity)))
  rw [intervalIntegral.integral_const_mul, integral_rpow_neg_three_halves hnorm_pos] at hle_int
  have hfrac : M / (‖s‖ ^ 2 * Real.sqrt (‖s‖ ^ 2 + M ^ 2)) ≤ 1 / ‖s‖ ^ 2 := by
    have hMle : M ≤ Real.sqrt (‖s‖ ^ 2 + M ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hnorm_pos]
  calc _ ≤ (1 / 25 : ℝ) * (M / (‖s‖ ^ 2 * Real.sqrt (‖s‖ ^ 2 + M ^ 2))) := hle_int
    _ ≤ (1 / 25 : ℝ) * (1 / ‖s‖ ^ 2) := by gcongr
    _ = 1 / (25 * ‖s‖ ^ 2) := by ring

/-- Upper bound on the real part of digamma for $\mathrm{Re}\, s \ge \frac{1}{2}$ and
$\|s\| \ge 1$: $\mathrm{Re}\,\psi(s) \le \log \|s\|$. -/
theorem re_digamma_le_log_norm_of_half_le_re {s : ℂ} (hre : 1 / 2 ≤ s.re) (hnorm : 1 ≤ ‖s‖) :
    (digamma s).re ≤ Real.log ‖s‖ := by
  have hs : 0 < s.re := by linarith
  have hbd := norm_digamma_sub_asymp_le_of_re_pos hs
  have hre_bd : (digamma s - Complex.log s + (2 * s)⁻¹ + (12 * s ^ 2)⁻¹).re ≤
      1 / (25 * ‖s‖ ^ 3) := (Complex.re_le_norm _).trans hbd
  have h1 : ((2 * s)⁻¹).re = s.re / (2 * ‖s‖ ^ 2) := by
    rw [inv_re, Complex.sq_norm]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, map_mul, normSq_ofNat]
    ring
  have h2 : -((12 * s ^ 2)⁻¹).re ≤ 1 / (12 * ‖s‖ ^ 2) := by
    have habs := Complex.abs_re_le_norm ((12 * s ^ 2)⁻¹)
    rw [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow] at habs
    rw [one_div]
    linarith [(abs_le.mp habs).1]
  have h3 : 1 / (25 * ‖s‖ ^ 3) ≤ 1 / (25 * ‖s‖ ^ 2) := by
    gcongr
    nlinarith
  have hlog_re : (Complex.log s).re = Real.log ‖s‖ := Complex.log_re s
  simp only [add_re, sub_re, hlog_re] at hre_bd
  have h4 : 1 / (4 * ‖s‖ ^ 2) ≤ s.re / (2 * ‖s‖ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos (zero_lt_one.trans_le hnorm)]
  have hpos : 0 < ‖s‖ ^ 2 := by positivity
  have h5 : (1 / (12 * ‖s‖ ^ 2) : ℝ) + 1 / (25 * ‖s‖ ^ 2) ≤ 1 / (4 * ‖s‖ ^ 2) := by
    rw [show (1 / (12 * ‖s‖ ^ 2) : ℝ) + 1 / (25 * ‖s‖ ^ 2) = 37 / (300 * ‖s‖ ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Nat.ExplicitPrimeAbundancy
