module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

/-!
# Arbitrary-Order Digamma Asymptotics and the Riemann–Siegel Phase Derivative

This module develops the arbitrary-order Euler–Maclaurin asymptotic expansion of
`Complex.digamma` on the open right half-plane $\mathrm{Re}\, s > 0$, passes to the imaginary axis
$s = iy$ ($y > 0$), and applies Schwarz reflection, Euler's reflection formula, and the duplication
formula to obtain the arbitrary-order asymptotic expansion of the derivative $\theta'(t)$ of the
Riemann–Siegel phase function `ExplicitPrimeAbundancy.riemannSiegelTheta`.

## Main declarations

- `PaperLib.Complex.digammaAsympMain`, `PaperLib.Complex.digammaAsympMain_def`,
  `PaperLib.Complex.digammaAsympMain_zero`, `PaperLib.Complex.digammaAsympMain_succ`:
  the order-$r$ main asymptotic term
  $\log s - \frac{1}{2s} - \sum_{j=1}^r \frac{B_{2j}}{2j \, s^{2j}}$.
- `PaperLib.Complex.exists_norm_digamma_sub_asymp_le_of_re_pos`: arbitrary-order Euler–Maclaurin
  bound $\|\psi(s) - \mathrm{digammaAsympMain}\, r\, s\| \le C_r / \|s\|^{2r+1}$ for
  $\mathrm{Re}\, s > 0$.
- `PaperLib.Complex.exists_abs_re_digamma_mul_I_sub_asymp_le`: imaginary-axis boundary limit for
  $\mathrm{Re}\, \psi(iy)$ ($y > 0$).
- `PaperLib.Complex.re_digamma_quarter_add_half_mul_I`: exact identity expressing
  $\mathrm{Re}\, \psi(\frac{1}{4} + \frac{it}{2})$ in terms of $\mathrm{Re}\, \psi(2it)$,
  $\mathrm{Re}\, \psi(it)$, and $\frac{\pi}{2 \cosh(\pi t)}$.
- `PaperLib.RiemannSiegel.hasDerivAt_riemannSiegelTheta`,
  `PaperLib.RiemannSiegel.continuous_deriv_riemannSiegelTheta`: derivative formula and continuity
  of $\theta'$.
- `PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff`,
  `PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_def`,
  `PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_one`,
  `PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_neg`: coefficients
  $(1 - 2^{1 - 2j}) (-1)^j B_{2j} / (4j)$ and their strict negativity for $j \ge 1$.
- `PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp`,
  `PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def`,
  `PaperLib.RiemannSiegel.exists_abs_deriv_riemannSiegelTheta_sub_asymp_le`: arbitrary-order
  asymptotic expansion and $O(t^{-(2r+1)})$ bound for $\theta'(t)$ ($t \ge 1$).

## References

* Artur Kawalec, *On the series expansion of the secondary zeta function about $s=1$ and its
  coefficients*, arXiv:2603.21555 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Real MeasureTheory Filter Topology Set

namespace PaperLib.Complex

/-- Order-$r$ Euler–Maclaurin asymptotic main term for the digamma function:
$\log s - \frac{1}{2s} - \sum_{j=1}^r \frac{B_{2j}}{2j\, s^{2j}}$. -/
noncomputable def digammaAsympMain (r : ℕ) (s : ℂ) : ℂ :=
  Complex.log s - (2 * s)⁻¹ -
    ∑ j ∈ Finset.Icc 1 r, (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * s ^ (2 * j))

/-- Defining formula for `PaperLib.Complex.digammaAsympMain`. -/
theorem digammaAsympMain_def (r : ℕ) (s : ℂ) :
    digammaAsympMain r s =
      Complex.log s - (2 * s)⁻¹ -
        ∑ j ∈ Finset.Icc 1 r, (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * s ^ (2 * j)) := by rfl

/-- Zeroth-order value of `PaperLib.Complex.digammaAsympMain`. -/
@[simp, grind =]
theorem digammaAsympMain_zero (s : ℂ) :
    digammaAsympMain 0 s = Complex.log s - (2 * s)⁻¹ := by
  simp [digammaAsympMain_def]

/-- Step recurrence for `PaperLib.Complex.digammaAsympMain` from order `r` to `r + 1`. -/
theorem digammaAsympMain_succ (r : ℕ) (s : ℂ) :
    digammaAsympMain (r + 1) s =
      digammaAsympMain r s -
        (bernoulli (2 * (r + 1)) : ℂ) / ((2 * (r + 1) : ℕ) * s ^ (2 * (r + 1))) := by
  rw [digammaAsympMain_def, digammaAsympMain_def,
    show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  ring

private lemma add_ofReal_re_pos {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    0 < (s + t).re := by
  simp only [add_re, ofReal_re]; linarith

private lemma add_ofReal_ne_zero {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) : s + t ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp only [add_re, ofReal_re, zero_re] at hre
  linarith

private lemma nonpole_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm; have hre := congrArg Complex.re hm; simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma norm_sq_add_ofReal_ge {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖s‖ ^ 2 + t ^ 2 ≤ ‖s + t‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]; nlinarith

private lemma norm_add_ofReal_ge {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖s‖ ≤ ‖s + t‖ := by
  have hsq := norm_sq_add_ofReal_ge hs ht
  nlinarith [norm_nonneg s, norm_nonneg (s + t), sq_nonneg t]

private lemma norm_pow_add_ofReal_ge_half {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t)
    (r : ℕ) : (‖s‖ + t) ^ (2 * r + 2) / 2 ^ (r + 1) ≤ ‖s + t‖ ^ (2 * r + 2) := by
  have hsq : (‖s‖ + t) ^ 2 / 2 ≤ ‖s + t‖ ^ 2 := by
    have h1 : (‖s‖ + t) ^ 2 ≤ 2 * (‖s‖ ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (‖s‖ - t)]
    linarith [norm_sq_add_ofReal_ge hs ht]
  have hpow := pow_le_pow_left₀ (by positivity) hsq (r + 1)
  rw [div_pow, ← pow_mul, ← pow_mul] at hpow
  simpa [show 2 * (r + 1) = 2 * r + 2 by ring] using hpow

private lemma continuousAt_digamma_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt Complex.digamma z := by
  have hlg : AnalyticAt ℂ TauCeti.logGamma z := TauCeti.analyticOnNhd_logGamma z hz
  have heq : ∀ᶠ w in 𝓝 z, Complex.digamma w = deriv TauCeti.logGamma w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact (TauCeti.deriv_logGamma hw).symm
  exact hlg.deriv.continuousAt.congr (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_inv_add_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ (s + N)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := s.re))))
  rw [norm_inv]
  have hre : s.re + (N : ℝ) ≤ ‖s + N‖ := by simpa using Complex.re_le_norm (s + N)
  have hpos : 0 < s.re + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  simpa [one_div, add_comm] using inv_anti₀ hpos hre

private lemma tendsto_log_add_sub_sum_inv_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have hrec (N : ℕ) : Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ =
      digamma s - (digamma (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + ((N + 1 : ℕ) : ℂ))) -
        (Complex.log (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + N)) := by
    have h := Complex.digamma_apply_add_nat (nonpole_of_re_pos hs) (N + 1)
    rw [Nat.range_succ_eq_Icc_zero] at h; linear_combination h
  simp_rw [hrec]
  have h1 : Tendsto (fun N : ℕ ↦ digamma (s + ((N + 1 : ℕ) : ℂ)) -
      Complex.log (s + ((N + 1 : ℕ) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim5 : Tendsto (fun N : ℕ ↦ (5 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (5 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim5
    have hre : 0 < (s + ((N + 1 : ℕ) : ℂ)).re := by
      simpa [Nat.cast_add, Nat.cast_one] using
        add_ofReal_re_pos hs (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have harg : |(s + ((N + 1 : ℕ) : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
      linarith [(Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le]
    have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg
    rw [Real.cos_pi_div_two] at hbd
    have hnorm : (N : ℝ) + 1 ≤ ‖s + ((N + 1 : ℕ) : ℂ)‖ := by
      have hle : s.re + ((N : ℝ) + 1) ≤ ‖s + ((N + 1 : ℕ) : ℂ)‖ := by
        simpa [add_re, natCast_re, Nat.cast_add, Nat.cast_one] using
          Complex.re_le_norm (s + ((N + 1 : ℕ) : ℂ))
      linarith
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc ‖digamma (s + ((N + 1 : ℕ) : ℂ)) - Complex.log (s + ((N + 1 : ℕ) : ℂ))‖
        ≤ (1 + 4 / (1 - 0) ^ 2) / ‖s + ((N + 1 : ℕ) : ℂ)‖ := hbd
      _ = 5 / ‖s + ((N + 1 : ℕ) : ℂ)‖ := by norm_num
      _ ≤ 5 / ((N : ℝ) + 1) := by gcongr
  have h2 : Tendsto (fun N : ℕ ↦ Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
      Complex.log (s + N)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun N : ℕ ↦ (1 : ℂ) + (s + N)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_add_nat_of_re_pos hs)
    have hlog := (Complex.hasDerivAt_log (by simp [mem_slitPlane_iff] : (1 : ℂ) ∈ slitPlane))
      |>.continuousAt.tendsto.comp hratio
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
      rw [add_re, one_re, Complex.inv_re]
      linarith [_root_.div_pos hreN (Complex.normSq_pos.mpr hsN0)]
    have harg2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hreQ))
    have hmul : (s + (N : ℂ)) * (1 + (s + (N : ℂ))⁻¹) = s + ((N + 1 : ℕ) : ℂ) := by
      push_cast; field_simp [hsN0]; ring
    have hQ0 : (1 : ℂ) + (s + (N : ℂ))⁻¹ ≠ 0 := fun h ↦ by
      have hre0 := congrArg Complex.re h; rw [zero_re] at hre0; linarith
    have hlog_mul := Complex.log_mul hsN0 hQ0
      ⟨by linarith [harg1.1, harg2.1], by linarith [harg1.2, harg2.2]⟩
    rw [hmul] at hlog_mul
    dsimp only [Function.comp_apply]
    linear_combination -hlog_mul
  simpa using ((tendsto_const_nhds (x := digamma s)).sub h1).sub h2

private lemma exists_bound_bernoulliFun_Icc (m : ℕ) :
    ∃ M > 0, ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun m u| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_bernoulliFun m).continuousOn
  refine ⟨max B 1, by positivity, fun u hu ↦ ?_⟩
  have hBu : |bernoulliFun m u| ≤ B := by simpa [Real.norm_eq_abs] using hB u hu
  exact hBu.trans (le_max_left B 1)

private lemma intervalIntegrable_bernoulliFun_fract_div {s : ℂ} (hs : 0 < s.re) (m N : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (bernoulliFun m (Int.fract t) : ℂ) / (s + t) ^ (m + 1))
      volume 0 (N : ℝ) := by
  obtain ⟨M, _, hM⟩ := exists_bound_bernoulliFun_Icc m
  have hmeas : Measurable
      (fun t : ℝ ↦ (bernoulliFun m (Int.fract t) : ℂ) / (s + t) ^ (m + 1)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_bernoulliFun m).measurable.comp measurable_fract)).div
      ((continuous_const.add Complex.continuous_ofReal).measurable.pow_const (m + 1))
  refine MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
    (g := fun _ : ℝ ↦ M / ‖s‖ ^ (m + 1)) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    hmeas.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
  rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; rw [h] at hs; simp at hs)
  have hnorm_ge : ‖s‖ ≤ ‖s + t‖ := norm_add_ofReal_ge hs ht.1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |bernoulliFun m (Int.fract t)| / ‖s + t‖ ^ (m + 1)
      ≤ M / ‖s + t‖ ^ (m + 1) := by
        gcongr; exact hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    _ ≤ M / ‖s‖ ^ (m + 1) := by gcongr

private lemma integral_bernoulliFun_fract_step {s : ℂ} (hs : 0 < s.re) {m : ℕ}
    (hm : 1 ≤ m) (k : ℕ) :
    ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        (bernoulliFun m (Int.fract t) : ℂ) / (s + t) ^ (m + 1) =
      (bernoulli (m + 1) : ℂ) / (m + 1 : ℕ) *
        (((s + ((k + 1 : ℕ) : ℂ)) ^ (m + 1))⁻¹ - ((s + k) ^ (m + 1))⁻¹) +
        ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (bernoulliFun (m + 1) (Int.fract t) : ℂ) / (s + t) ^ (m + 2) := by
  set a : ℝ := (k : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have hne : ∀ t ∈ uIcc a b, s + t ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht; exact add_ofReal_ne_zero hs ((Nat.cast_nonneg k).trans ht.1)
  have hcongr (j : ℕ) :
      ∫ t : ℝ in a..b, (bernoulliFun j (Int.fract t) : ℂ) / (s + t) ^ (j + 1) =
        ∫ t : ℝ in a..b, (bernoulliFun j (t - a) : ℂ) / (s + t) ^ (j + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ b} = 0)] with t htb ht
    rw [uIoc_of_le hab] at ht
    have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa [a] using ht.1.le,
      by simpa [b, a, Nat.cast_add, Nat.cast_one] using lt_of_le_of_ne ht.2 htb⟩
    rw [Int.fract, hfl, Int.cast_natCast]
  rw [hcongr m, hcongr (m + 1)]
  set G : ℝ → ℂ := fun t ↦
    (bernoulliFun (m + 1) (t - a) : ℂ) / (((m + 1 : ℕ) : ℂ) * (s + t) ^ (m + 1))
  have hG_deriv : ∀ t ∈ uIcc a b, HasDerivAt G
      ((bernoulliFun m (t - a) : ℂ) / (s + t) ^ (m + 1) -
        (bernoulliFun (m + 1) (t - a) : ℂ) / (s + t) ^ (m + 2)) t := fun t ht ↦ by
    have hst : s + (t : ℂ) ≠ 0 := hne t ht
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hbp : HasDerivAt (fun x : ℝ ↦ (bernoulliFun (m + 1) (x - a) : ℂ))
        (((m + 1 : ℕ) : ℂ) * (bernoulliFun m (t - a) : ℂ)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ bernoulliFun (m + 1) (x - a))
          (((m + 1 : ℕ) : ℝ) * bernoulliFun m (t - a)) t := by
        simpa only [Function.comp_def, id_eq, mul_one, Nat.add_sub_cancel] using
          (hasDerivAt_bernoulliFun (m + 1) (t - a)).comp t ((hasDerivAt_id t).sub_const a)
      simpa using h1.ofReal_comp
    have hden : HasDerivAt (fun x : ℝ ↦ ((m + 1 : ℕ) : ℂ) * (s + (x : ℂ)) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * (s + (t : ℂ)) ^ m)) t := by
      have hds : HasDerivAt (fun x : ℝ ↦ s + (x : ℂ)) 1 t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_add s
      simpa [Nat.add_sub_cancel] using (hds.pow (m + 1)).const_mul ((m + 1 : ℕ) : ℂ)
    refine (hbp.div hden (mul_ne_zero hm1 (pow_ne_zero (m + 1) hst))).congr_deriv ?_
    have hpow1 : (s + (t : ℂ)) ^ (m + 1) = (s + (t : ℂ)) ^ m * (s + (t : ℂ)) := pow_succ _ m
    have hpow2 : (s + (t : ℂ)) ^ (m + 2) = (s + (t : ℂ)) ^ m * (s + (t : ℂ)) ^ 2 := by
      rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ]; ring
    have hpm0 : (s + (t : ℂ)) ^ m ≠ 0 := pow_ne_zero m hst
    rw [hpow2, hpow1]; field_simp [hm1, hst, hpm0]
  have hint (j : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ (bernoulliFun j (t - a) : ℂ) / (s + t) ^ (j + 1)) volume a b :=
    ContinuousOn.intervalIntegrable ((Complex.continuous_ofReal.comp_continuousOn
      ((continuous_bernoulliFun j).comp (continuous_id.sub continuous_const)).continuousOn).div
      ((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow (j + 1))
      fun t ht ↦ pow_ne_zero (j + 1) (hne t ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((hint m).sub (hint (m + 1)))
  rw [intervalIntegral.integral_sub (hint m) (hint (m + 1))] at hftc
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  have hGb : G b = (bernoulli (m + 1) : ℂ) / (m + 1 : ℕ) *
      ((s + ((k + 1 : ℕ) : ℂ)) ^ (m + 1))⁻¹ := by
    dsimp [G]
    rw [hba, bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero,
      Complex.ofReal_ratCast]
    dsimp [b]; rw [div_eq_mul_inv, mul_inv]; ring
  have hGa : G a = (bernoulli (m + 1) : ℂ) / (m + 1 : ℕ) * ((s + k) ^ (m + 1))⁻¹ := by
    dsimp [G]
    rw [sub_self, bernoulliFun_eval_zero, Complex.ofReal_ratCast]
    dsimp [a]; rw [div_eq_mul_inv, mul_inv]; ring
  rw [hGb, hGa] at hftc
  linear_combination hftc

private lemma integral_bernoulliFun_fract_zero_to_N {s : ℂ} (hs : 0 < s.re) {m : ℕ}
    (hm : 1 ≤ m) (N : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..(N : ℝ),
        (bernoulliFun m (Int.fract t) : ℂ) / (s + t) ^ (m + 1) =
      (bernoulli (m + 1) : ℂ) / (m + 1 : ℕ) *
        (((s + N) ^ (m + 1))⁻¹ - (s ^ (m + 1))⁻¹) +
        ∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (bernoulliFun (m + 1) (Int.fract t) : ℂ) / (s + t) ^ (m + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : (N : ℝ) ∈ uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [uIcc_of_le (by positivity)]; exact ⟨Nat.cast_nonneg N, by push_cast; linarith⟩
    have hsplit (j : ℕ) :
        ∫ t : ℝ in (0 : ℝ)..((N + 1 : ℕ) : ℝ),
            (bernoulliFun j (Int.fract t) : ℂ) / (s + t) ^ (j + 1) =
          (∫ t : ℝ in (0 : ℝ)..(N : ℝ),
              (bernoulliFun j (Int.fract t) : ℂ) / (s + t) ^ (j + 1)) +
            ∫ t : ℝ in (N : ℝ)..((N + 1 : ℕ) : ℝ),
              (bernoulliFun j (Int.fract t) : ℂ) / (s + t) ^ (j + 1) := by
      have hint := intervalIntegrable_bernoulliFun_fract_div hs j (N + 1)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hmem))
        (hint.mono_set (uIcc_subset_uIcc_right hmem))).symm
    rw [hsplit m, hsplit (m + 1), ih, integral_bernoulliFun_fract_step hs hm N]; ring

private lemma euler_maclaurin_digamma_partial {s : ℂ} (hs : 0 < s.re) (d N : ℕ) :
    Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ -
        (Complex.log s - (2 * s)⁻¹ -
          ∑ n ∈ Finset.Icc 2 (d + 1), (bernoulli n : ℂ) / ((n : ℕ) * s ^ n)) =
      -(2 * (s + N))⁻¹ +
        (∑ n ∈ Finset.Icc 2 (d + 1), (bernoulli n : ℂ) / ((n : ℕ) * (s + N) ^ n)) +
        ∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (bernoulliFun (d + 1) (Int.fract t) : ℂ) / (s + t) ^ (d + 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hsN0 : s + N ≠ 0 := add_ofReal_ne_zero hs (Nat.cast_nonneg N)
  induction d with
  | zero =>
    have hIcc : Finset.Icc 2 1 = ∅ := by simp
    simp only [Nat.zero_add, hIcc, Finset.sum_empty, sub_zero, add_zero]
    rw [Complex.sum_inv_add_eq_log_sub_integral_fract
      (Complex.mem_slitPlane_iff.mpr (Or.inl hs)) N]
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ ((s + (t : ℂ)) ^ 2)⁻¹) (uIcc (0 : ℝ) N) := by
      rw [uIcc_of_le (Nat.cast_nonneg N)]
      exact ((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow 2).inv₀
        fun t ht ↦ pow_ne_zero 2 (add_ofReal_ne_zero hs ht.1)
    have hinv_int : ∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ = s⁻¹ - (s + N)⁻¹ := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) N,
          HasDerivAt (fun x : ℝ ↦ -(s + (x : ℂ))⁻¹) (((s + (t : ℂ)) ^ 2)⁻¹) t := fun t ht ↦ by
        rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
        have hds : HasDerivAt (fun x : ℝ ↦ s + (x : ℂ)) 1 t := by
          simpa using Complex.ofRealCLM.hasDerivAt.const_add s
        refine (hds.inv (add_ofReal_ne_zero hs ht.1)).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable]
      simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_natCast]; ring
    have hfract_split :
        ∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
          (∫ t : ℝ in (0 : ℝ)..(N : ℝ), (bernoulliFun 1 (Int.fract t) : ℂ) / (s + t) ^ 2) +
            (1 / 2 : ℂ) * ∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (intervalIntegrable_bernoulliFun_fract_div hs 1 N)
        ((hcont_inv.intervalIntegrable).const_mul (1 / 2 : ℂ))]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [bernoulliFun_one]; push_cast; ring
    rw [hfract_split, hinv_int]; field_simp [hs0, hsN0]; ring
  | succ d ih =>
    have hstep := integral_bernoulliFun_fract_zero_to_N hs (by omega : 1 ≤ d + 1) N
    have hIcc : Finset.Icc 2 (d + 2) = insert (d + 2) (Finset.Icc 2 (d + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show d + 1 + 1 = d + 2 by omega, hIcc,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hdiv1 : (bernoulli (d + 2) : ℂ) / ((d + 2 : ℕ) * s ^ (d + 2)) =
        (bernoulli (d + 2) : ℂ) / (d + 2 : ℕ) * (s ^ (d + 2))⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hdiv2 : (bernoulli (d + 2) : ℂ) / ((d + 2 : ℕ) * (s + N) ^ (d + 2)) =
        (bernoulli (d + 2) : ℂ) / (d + 2 : ℕ) * ((s + N) ^ (d + 2))⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hdiv1, hdiv2]
    rw [show d + 2 = d + 1 + 1 by rfl, hstep] at ih
    rw [show d + 1 + 1 = d + 2 by rfl, show d + 1 + 2 = d + 3 by rfl] at ih
    linear_combination ih

private lemma sum_Icc_two_bernoulli_eq (r : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Icc 2 (2 * r + 1), (bernoulli n : ℂ) / ((n : ℕ) * z ^ n) =
      ∑ j ∈ Finset.Icc 1 r, (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * z ^ (2 * j)) := by
  have hfilt :
      ∑ n ∈ Finset.Icc 2 (2 * r + 1), (bernoulli n : ℂ) / ((n : ℕ) * z ^ n) =
        ∑ n ∈ (Finset.Icc 2 (2 * r + 1)).filter Even,
          (bernoulli n : ℂ) / ((n : ℕ) * z ^ n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (2 * r + 1)) Even]
    have hodd_zero :
        ∑ n ∈ (Finset.Icc 2 (2 * r + 1)).filter (fun n ↦ ¬Even n),
          (bernoulli n : ℂ) / ((n : ℕ) * z ^ n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp hn.2) (by omega)]
      simp
    rw [hodd_zero, add_zero]
  rw [hfilt]
  refine Finset.sum_nbij' (fun n ↦ n / 2) (fun j ↦ 2 * j)
    (fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]; obtain ⟨k, hk⟩ := hn.2; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩)
    (fun n hn ↦ by rw [Finset.mem_filter] at hn; obtain ⟨k, hk⟩ := hn.2; omega)
    (fun j _ ↦ by omega)
    (fun n hn ↦ by
      rw [Finset.mem_filter] at hn; obtain ⟨k, hk⟩ := hn.2
      rw [show 2 * (n / 2) = n by omega])

private lemma integral_one_div_add_pow_le {a : ℝ} (ha : 0 < a) (m N : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((a + t) ^ (m + 2))⁻¹ ≤
      1 / ((m + 1 : ℕ) * a ^ (m + 1)) := by
  set F : ℝ → ℝ := fun t ↦ -(((m + 1 : ℕ) : ℝ) * (a + t) ^ (m + 1))⁻¹
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) N, HasDerivAt F (((a + t) ^ (m + 2))⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have hat : 0 < a + t := by linarith [ht.1]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hp : HasDerivAt (fun x : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (a + x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (a + t) ^ m)) t := by
      simpa [Nat.add_sub_cancel] using
        (((hasDerivAt_id t).const_add a).pow (m + 1)).const_mul ((m + 1 : ℕ) : ℝ)
    refine (hp.inv (by positivity)).neg.congr_deriv ?_
    have hpow1 : (a + t) ^ (m + 1) = (a + t) ^ m * (a + t) := pow_succ _ m
    have hpow2 : (a + t) ^ (m + 2) = (a + t) ^ m * (a + t) ^ 2 := by
      rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ]; ring
    rw [hpow2, hpow1]; field_simp [hm1, hat.ne', pow_ne_zero m hat.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((a + t) ^ (m + 2))⁻¹) volume 0 (N : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (Nat.cast_nonneg N)]
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      have hat_pos : 0 < a + t := by linarith [ht.1]
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) * (a + (N : ℝ)) ^ (m + 1))⁻¹ := by
    have haN_pos : 0 < a + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    positivity
  dsimp [F]; rw [add_zero, neg_sub_neg]
  calc (((m + 1 : ℕ) : ℝ) * a ^ (m + 1))⁻¹ -
        (((m + 1 : ℕ) : ℝ) * (a + (N : ℝ)) ^ (m + 1))⁻¹
      ≤ (((m + 1 : ℕ) : ℝ) * a ^ (m + 1))⁻¹ := sub_le_self _ hnonneg
    _ = 1 / ((m + 1 : ℕ) * a ^ (m + 1)) := (one_div _).symm

/-- Arbitrary-order Euler–Maclaurin bound for `Complex.digamma` on `{s : ℂ | 0 < s.re}`:
for every $r \in \mathbb{N}$ there exists $C > 0$ such that
$\|\psi(s) - \mathrm{digammaAsympMain}\, r\, s\| \le C / \|s\|^{2r+1}$
whenever $\mathrm{Re}\, s > 0$. -/
theorem exists_norm_digamma_sub_asymp_le_of_re_pos (r : ℕ) :
    ∃ C > 0, ∀ {s : ℂ}, 0 < s.re →
      ‖digamma s - digammaAsympMain r s‖ ≤ C / ‖s‖ ^ (2 * r + 1) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_bernoulliFun_Icc (2 * r + 1)
  refine ⟨M * 2 ^ (r + 1) / ((2 * r + 1 : ℕ) : ℝ), by positivity, fun {s} hs ↦ ?_⟩
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hlim := ((tendsto_log_add_sub_sum_inv_re_pos hs).sub_const (digammaAsympMain r s)).norm
  have hbd_lim : Tendsto (fun N : ℕ ↦
      ‖-(2 * (s + N))⁻¹ +
        ∑ n ∈ Finset.Icc 2 (2 * r + 1), (bernoulli n : ℂ) / ((n : ℕ) * (s + N) ^ n)‖ +
      M * 2 ^ (r + 1) / ((2 * r + 1 : ℕ) : ℝ) / ‖s‖ ^ (2 * r + 1))
      atTop (𝓝 (0 + M * 2 ^ (r + 1) / ((2 * r + 1 : ℕ) : ℝ) / ‖s‖ ^ (2 * r + 1))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_norm]
    have hinv := tendsto_inv_add_nat_of_re_pos hs
    have ht1 : Tendsto (fun N : ℕ ↦ -(2 * (s + N))⁻¹) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ -(2 * (s + N))⁻¹) = fun N : ℕ ↦ (-(1 / 2 : ℂ)) * (s + N)⁻¹ := by
        ext N; rw [mul_inv]; ring
      rw [heq]; simpa using hinv.const_mul (-(1 / 2 : ℂ))
    have ht2 : Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 2 (2 * r + 1), (bernoulli n : ℂ) / ((n : ℕ) * (s + N) ^ n))
        atTop (𝓝 0) := by
      have hterm : ∀ n ∈ Finset.Icc 2 (2 * r + 1),
          Tendsto (fun N : ℕ ↦ (bernoulli n : ℂ) / ((n : ℕ) * (s + N) ^ n)) atTop (𝓝 0) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hpow : Tendsto (fun N : ℕ ↦ ((s + N)⁻¹) ^ n) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : n ≠ 0)] using hinv.pow n
        have heq : (fun N : ℕ ↦ (bernoulli n : ℂ) / ((n : ℕ) * (s + N) ^ n)) =
            fun N : ℕ ↦ ((bernoulli n : ℂ) / (n : ℕ)) * ((s + N)⁻¹) ^ n := by
          ext N; rw [inv_pow]; ring
        rw [heq]; simpa using hpow.const_mul ((bernoulli n : ℂ) / (n : ℕ))
      simpa using tendsto_finsetSum _ hterm
    simpa using (ht1.add ht2).norm
  rw [zero_add] at hbd_lim
  refine le_of_tendsto_of_tendsto' hlim hbd_lim fun N ↦ ?_
  have heq := euler_maclaurin_digamma_partial hs (2 * r) N
  rw [sum_Icc_two_bernoulli_eq r s, ← digammaAsympMain_def] at heq
  rw [heq]
  have hint_bd : ‖∫ t : ℝ in (0 : ℝ)..(N : ℝ),
      (bernoulliFun (2 * r + 1) (Int.fract t) : ℂ) / (s + t) ^ (2 * r + 2)‖ ≤
      M * 2 ^ (r + 1) / ((2 * r + 1 : ℕ) : ℝ) / ‖s‖ ^ (2 * r + 1) := by
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦ (bernoulliFun (2 * r + 1) (Int.fract t) : ℂ) / (s + t) ^ (2 * r + 2))
      (a := (0 : ℝ)) (b := (N : ℝ)) (Nat.cast_nonneg N)
      (g := fun t : ℝ ↦ (M * 2 ^ (r + 1)) * ((‖s‖ + t) ^ (2 * r + 2))⁻¹)
      (h := by
        filter_upwards with t ht
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have hb := hM (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        have hden := norm_pow_add_ofReal_ge_half hs ht.1.le r
        have hsum_pos : 0 < ‖s‖ + t := by linarith [ht.1.le]
        have hpos_den : 0 < (‖s‖ + t) ^ (2 * r + 2) / 2 ^ (r + 1) := by positivity
        calc |bernoulliFun (2 * r + 1) (Int.fract t)| / ‖s + t‖ ^ (2 * r + 2)
            ≤ M / ‖s + t‖ ^ (2 * r + 2) := by gcongr
          _ ≤ M / ((‖s‖ + t) ^ (2 * r + 2) / 2 ^ (r + 1)) := by gcongr
          _ = (M * 2 ^ (r + 1)) * ((‖s‖ + t) ^ (2 * r + 2))⁻¹ := by
              rw [div_div_eq_mul_div, div_eq_mul_inv])
      (ContinuousOn.intervalIntegrable (μ := volume) (continuousOn_const.mul
        (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
          rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
          exact pow_ne_zero _ (by linarith [ht.1] : 0 < ‖s‖ + t).ne')))
    rw [intervalIntegral.integral_const_mul] at hle_int
    calc ‖∫ t : ℝ in (0 : ℝ)..(N : ℝ),
          (bernoulliFun (2 * r + 1) (Int.fract t) : ℂ) / (s + t) ^ (2 * r + 2)‖
        ≤ (M * 2 ^ (r + 1)) *
            (∫ t : ℝ in (0 : ℝ)..(N : ℝ), ((‖s‖ + t) ^ (2 * r + 2))⁻¹) := hle_int
      _ ≤ (M * 2 ^ (r + 1)) * (1 / (((2 * r + 1 : ℕ) : ℝ) * ‖s‖ ^ (2 * r + 1))) :=
          mul_le_mul_of_nonneg_left
            (integral_one_div_add_pow_le hnorm_pos (2 * r) N) (by positivity)
      _ = M * 2 ^ (r + 1) / ((2 * r + 1 : ℕ) : ℝ) / ‖s‖ ^ (2 * r + 1) := by ring
  exact (norm_add_le _ _).trans (add_le_add le_rfl hint_bd)

private lemma re_digammaAsympMain_mul_I (r : ℕ) {y : ℝ} (hy : 0 < y) :
    (digammaAsympMain r ((y : ℂ) * I)).re =
      Real.log y -
        ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * y ^ (2 * j)) := by
  rw [digammaAsympMain_def, sub_re, sub_re, Complex.log_re]
  have hnorm : ‖(y : ℂ) * I‖ = y := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_I, mul_one]
  have hinv_re : ((2 * ((y : ℂ) * I))⁻¹).re = 0 := by rw [Complex.inv_re]; simp
  have hsum_re :
      (∑ j ∈ Finset.Icc 1 r,
          (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * ((y : ℂ) * I) ^ (2 * j))).re =
        ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * y ^ (2 * j)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hpow_I : ((y : ℂ) * I) ^ (2 * j) = ((y ^ (2 * j) : ℝ) : ℂ) * (-1 : ℂ) ^ j := by
      rw [mul_pow, pow_mul I 2 j, I_sq, Complex.ofReal_pow]
    have hterm : (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * ((y : ℂ) * I) ^ (2 * j)) =
        (((-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * y ^ (2 * j)) : ℝ) : ℂ) := by
      rw [hpow_I]; push_cast; rw [← Complex.ofReal_ratCast]
      have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hy0 : (y : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne')
      have hm1 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hj0, hy0, hm1]
      linear_combination ((bernoulli (2 * j) : ℝ) : ℂ) * (-hsq)
    rw [hterm, Complex.ofReal_re]
  rw [hnorm, hinv_re, sub_zero, hsum_re]

/-- Imaginary-axis boundary limit of `PaperLib.Complex.exists_norm_digamma_sub_asymp_le_of_re_pos`:
for every $r \in \mathbb{N}$ there exists $C > 0$ such that for all $y > 0$,
$|\mathrm{Re}\,\psi(iy) - (\log y - \sum_{j=1}^r (-1)^j B_{2j} / (2j \, y^{2j}))|
\le C / y^{2r+1}$. -/
theorem exists_abs_re_digamma_mul_I_sub_asymp_le (r : ℕ) :
    ∃ C > 0, ∀ {y : ℝ}, 0 < y →
      |(digamma ((y : ℂ) * I)).re - (Real.log y -
        ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * y ^ (2 * j)))| ≤
        C / y ^ (2 * r + 1) := by
  obtain ⟨C, hCpos, hbd⟩ := exists_norm_digamma_sub_asymp_le_of_re_pos r
  refine ⟨C, hCpos, fun {y} hy ↦ ?_⟩
  set w : ℂ := (y : ℂ) * I
  have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [w, hy.ne']))
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hcont_main : ContinuousAt (digammaAsympMain r) w := by
    have hlog : ContinuousAt Complex.log w := (Complex.hasDerivAt_log hw_slit).continuousAt
    have hinv : ContinuousAt (fun z : ℂ ↦ (2 * z)⁻¹) w :=
      (continuousAt_const.mul continuousAt_id).inv₀ (mul_ne_zero two_ne_zero hw0)
    have hsum : ContinuousAt (fun z : ℂ ↦
        ∑ j ∈ Finset.Icc 1 r, (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * z ^ (2 * j))) w := by
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow _))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw0))
    have heq : digammaAsympMain r = fun z ↦ Complex.log z - (2 * z)⁻¹ -
        ∑ j ∈ Finset.Icc 1 r, (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) * z ^ (2 * j)) :=
      funext (digammaAsympMain_def r)
    rw [heq]; exact (hlog.sub hinv).sub hsum
  have hseq_c : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + w) atTop (𝓝 w) := by
    have hseq : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hseq).add tendsto_const_nhds
  have hsub_cont : ContinuousAt (fun z : ℂ ↦ digamma z - digammaAsympMain r z) w :=
    (continuousAt_digamma_of_mem_slitPlane hw_slit).sub hcont_main
  have hlim : Tendsto (fun n : ℕ ↦
      |(digamma (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + w) -
          digammaAsympMain r (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + w)).re|)
      atTop (𝓝 |(digamma w - digammaAsympMain r w).re|) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hsub_cont.tendsto.comp hseq_c)).abs
  have hle : |(digamma w - digammaAsympMain r w).re| ≤ C / y ^ (2 * r + 1) := by
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    set σ : ℝ := ((n : ℝ) + 1)⁻¹
    have hσ_pos : 0 < σ := by positivity
    have hre_pos : 0 < ((σ : ℂ) + w).re := by simpa [w] using hσ_pos
    have hnorm_ge : y ≤ ‖(σ : ℂ) + w‖ := by
      simpa [w, abs_of_pos hy] using Complex.abs_im_le_norm ((σ : ℂ) + w)
    calc |(digamma ((σ : ℂ) + w) - digammaAsympMain r ((σ : ℂ) + w)).re|
        ≤ ‖digamma ((σ : ℂ) + w) - digammaAsympMain r ((σ : ℂ) + w)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ C / ‖(σ : ℂ) + w‖ ^ (2 * r + 1) := hbd hre_pos
      _ ≤ C / y ^ (2 * r + 1) := by gcongr
  rw [sub_re] at hle; dsimp only [w] at hle; rwa [re_digammaAsympMain_mul_I r hy] at hle

private lemma digamma_star {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma (star s) = star (digamma s) := by
  have hstar : ∀ m : ℕ, star s ≠ -(m : ℂ) := fun m hm ↦ hs m (by simpa using congrArg star hm)
  rw [digamma_eq_gaussSeries hs, digamma_eq_gaussSeries hstar]
  simp only [Complex.star_def, map_add, map_neg, Complex.conj_ofReal]
  congr 1
  have hmap := (summable_gaussSeries s).hasSum.map (starRingEnd ℂ).toAddMonoidHom
    Complex.continuous_conj
  have htsum : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (starRingEnd ℂ s + n))) =
      ∑' n : ℕ, (starRingEnd ℂ).toAddMonoidHom (1 / ((n : ℂ) + 1) - 1 / (s + n)) :=
    tsum_congr fun n ↦ by simp [map_sub, map_add, map_natCast]
  exact htsum.trans hmap.tsum_eq

private lemma re_pi_mul_cot_pi_mul_quarter_sub (t : ℝ) :
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * I))).re =
      Real.pi / Real.cosh (Real.pi * t) := by
  set z₀ : ℂ := (1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * I
  rw [Complex.cot_pi_eq_exp_ratio z₀]
  have hexp_arg : 2 * (Real.pi : ℂ) * I * z₀ =
      ((Real.pi * t : ℝ) : ℂ) + (Real.pi : ℂ) / 2 * I := by
    dsimp [z₀]; push_cast; ring_nf; simp [I_sq]
  set u : ℝ := Real.exp (Real.pi * t)
  have hu_eq : Real.exp (Real.pi * t) = u := rfl
  have hu_pos : 0 < u := Real.exp_pos _
  have hexp_val : Complex.exp (2 * (Real.pi : ℂ) * I * z₀) = (u : ℂ) * I := by
    rw [hexp_arg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_pi_div_two_mul_I]
  have hden_eq : I * (1 - (u : ℂ) * I) = (u : ℂ) + I := by
    calc I * (1 - (u : ℂ) * I) = I - (u : ℂ) * (I * I) := by ring
      _ = (u : ℂ) + I := by rw [I_mul_I]; ring
  have hne : (u : ℂ) + I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hrat : ((u : ℂ) * I + 1) / ((u : ℂ) + I) =
      ((2 * u / (u ^ 2 + 1) : ℝ) : ℂ) + (((u ^ 2 - 1) / (u ^ 2 + 1) : ℝ) : ℂ) * I := by
    have hu2 : (u : ℂ) ^ 2 + 1 ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (by positivity : u ^ 2 + 1 ≠ 0)
    rw [div_eq_iff hne]
    push_cast
    field_simp [hu2]
    ring_nf
    simp [I_sq]
    ring
  rw [hexp_val, hden_eq, hrat]
  have hcosh : Real.cosh (Real.pi * t) = (u ^ 2 + 1) / (2 * u) := by
    rw [Real.cosh_eq, Real.exp_neg, hu_eq]; field_simp [hu_pos.ne']
  simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, mul_zero,
    sub_zero, mul_one, zero_mul]
  rw [hcosh]; field_simp [hu_pos.ne']; ring

/-- Exact identity relating $\mathrm{Re}\,\psi(\frac{1}{4} + \frac{it}{2})$ to
$\mathrm{Re}\,\psi(2it)$, $\mathrm{Re}\,\psi(it)$, and $\frac{\pi}{2 \cosh(\pi t)}$ for $t > 0$. -/
theorem re_digamma_quarter_add_half_mul_I {t : ℝ} (ht : 0 < t) :
    (digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re =
      2 * (digamma ((2 * t : ℂ) * I)).re - (digamma ((t : ℂ) * I)).re -
        3 * Real.log 2 - Real.pi / (2 * Real.cosh (Real.pi * t)) := by
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_nonpole : ∀ m : ℕ, z ≠ -(m : ℂ) := nonpole_of_re_pos (by linarith [hz_re])
  have h2z_nonpole : ∀ m : ℕ, 2 * z ≠ -(m : ℂ) := nonpole_of_re_pos (by simp [hz_re])
  have hstar_nonint : ∀ n : ℤ, star z ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.star_def, Complex.conj_re, hz_re, intCast_re] at hre
    have hzi : (1 : ℤ) = 4 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * (n : ℝ))
    omega
  have hstar_eq : star z = (1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [z]
  have h1sub : 1 - star z = z + 1 / 2 := by apply Complex.ext <;> simp [z]; ring
  have hhalf_re (w : ℂ) : ((1 / 2 : ℂ) * w).re = (1 / 2 : ℝ) * w.re := by simp
  have hstar_re (w : ℂ) : (star w).re = w.re := by simp
  have hlog2 : (Complex.log 2).re = Real.log 2 := by rw [Complex.log_re, Complex.norm_ofNat]
  have hdup1_re : (digamma (2 * z)).re =
      (digamma z).re + (1 / 2 : ℝ) *
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * star z)).re + Real.log 2 := by
    have hre := congrArg Complex.re (Complex.digamma_two_mul h2z_nonpole)
    rw [← h1sub, Complex.digamma_one_sub hstar_nonint, digamma_star hz_nonpole] at hre
    rw [add_re, hhalf_re, add_re, add_re, hstar_re, hlog2] at hre
    linarith
  have hcot := re_pi_mul_cot_pi_mul_quarter_sub t
  rw [← hstar_eq] at hcot
  have h2t_nonpole : ∀ m : ℕ, 2 * ((t : ℂ) * I) ≠ -(m : ℂ) := fun m hm ↦ by
    have him := congrArg Complex.im hm; simp at him; linarith
  have hdup2 := Complex.digamma_two_mul h2t_nonpole
  have hdup2_eq1 : 2 * ((t : ℂ) * I) = (2 * t : ℂ) * I := by ring
  have hdup2_eq2 : (t : ℂ) * I + 1 / 2 = 2 * z := by
    apply Complex.ext
    · simp [z]
      ring
    · simp [z]
      ring
  rw [hdup2_eq1, hdup2_eq2] at hdup2
  have hdup2_re : (digamma ((2 * t : ℂ) * I)).re =
      (1 / 2 : ℝ) * ((digamma ((t : ℂ) * I)).re + (digamma (2 * z)).re) + Real.log 2 := by
    have hre := congrArg Complex.re hdup2
    rw [add_re, hhalf_re, add_re, hlog2] at hre; exact hre
  rw [hcot] at hdup1_re
  have hhalf : (1 / 2 : ℝ) * (Real.pi / Real.cosh (Real.pi * t)) =
      Real.pi / (2 * Real.cosh (Real.pi * t)) := by ring
  linarith [hdup1_re, hdup2_re, hhalf]

end PaperLib.Complex

namespace PaperLib.RiemannSiegel

open ExplicitPrimeAbundancy

/-- Explicit derivative of the Riemann–Siegel phase function `riemannSiegelTheta`:
$\theta'(t) = \frac{1}{2} \mathrm{Re}\,\psi(\frac{1}{4} + \frac{it}{2}) - \frac{1}{2} \log \pi$. -/
theorem hasDerivAt_riemannSiegelTheta (t : ℝ) :
    HasDerivAt riemannSiegelTheta
      ((1 / 2 : ℝ) * (Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re -
        (1 / 2 : ℝ) * Real.log Real.pi) t := by
  have hfun : riemannSiegelTheta = fun x : ℝ ↦
      (TauCeti.logGamma ((1 / 4 : ℂ) + ((x / 2 : ℝ) : ℂ) * I)).im - (x / 2) * Real.log Real.pi :=
    funext riemannSiegelTheta_eq
  rw [hfun]
  set γ : ℝ → ℂ := fun x ↦ (1 / 4 : ℂ) + ((x / 2 : ℝ) : ℂ) * I
  have hγ_slit : γ t ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [γ]))
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have hγ_deriv : HasDerivAt γ ((1 / 2 : ℂ) * I) t := by
    simpa [γ] using (hhalf.ofReal_comp.mul_const I).const_add (1 / 4 : ℂ)
  have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma (γ t)) (γ t) := by
    rw [← TauCeti.deriv_logGamma hγ_slit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hγ_slit)).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ ↦ TauCeti.logGamma (γ x))
      (((1 / 2 : ℂ) * I) * Complex.digamma (γ t)) t := by
    change HasDerivAt (TauCeti.logGamma ∘ γ) (((1 / 2 : ℂ) * I) * Complex.digamma (γ t)) t
    simpa [smul_eq_mul] using hlg.scomp t hγ_deriv
  have him : HasDerivAt (fun x : ℝ ↦ (TauCeti.logGamma (γ x)).im)
      ((1 / 2 : ℝ) * (Complex.digamma (γ t)).re) t := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hval : Complex.imCLM (((1 / 2 : ℂ) * I) * Complex.digamma (γ t)) =
        (1 / 2 : ℝ) * (Complex.digamma (γ t)).re := by simp [Complex.imCLM_apply]
    simpa [Function.comp_def, Complex.imCLM_apply, hval] using h
  exact him.sub (hhalf.mul_const (Real.log Real.pi))

/-- The derivative `deriv riemannSiegelTheta` is continuous on `ℝ`. -/
theorem continuous_deriv_riemannSiegelTheta : Continuous (deriv riemannSiegelTheta) := by
  have hderiv_eq : deriv riemannSiegelTheta = fun t : ℝ ↦
      (1 / 2 : ℝ) * (Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re -
        (1 / 2 : ℝ) * Real.log Real.pi :=
    funext fun t ↦ (hasDerivAt_riemannSiegelTheta t).deriv
  rw [hderiv_eq]
  have hγ : Continuous (fun t : ℝ ↦ (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  have hdig : Continuous (fun t : ℝ ↦ Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hslit : (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    exact ContinuousAt.comp (g := Complex.digamma)
      (f := fun x : ℝ ↦ (1 / 4 : ℂ) + ((x / 2 : ℝ) : ℂ) * I)
      (PaperLib.Complex.continuousAt_digamma_of_mem_slitPlane hslit) (hγ.continuousAt (x := t))
  exact (continuous_const.mul (Complex.continuous_re.comp hdig)).sub continuous_const

/-- Coefficient of $t^{-2j}$ in the asymptotic expansion of $\theta'(t)$:
$(1 - 2^{1 - 2j}) (-1)^j B_{2j} / (4j)$. -/
noncomputable def riemannSiegelThetaDerivCoeff (j : ℕ) : ℝ :=
  (1 - (2 : ℝ) ^ (1 - (2 * j : ℤ))) * (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / (4 * (j : ℝ))

/-- Defining formula for `riemannSiegelThetaDerivCoeff`. -/
theorem riemannSiegelThetaDerivCoeff_def (j : ℕ) :
    riemannSiegelThetaDerivCoeff j =
      (1 - (2 : ℝ) ^ (1 - (2 * j : ℤ))) * (-1 : ℝ) ^ j *
        (bernoulli (2 * j) : ℝ) / (4 * (j : ℝ)) := by rfl

/-- First asymptotic coefficient of $\theta'(t)$: `riemannSiegelThetaDerivCoeff 1 = -(1 / 48)`. -/
theorem riemannSiegelThetaDerivCoeff_one : riemannSiegelThetaDerivCoeff 1 = -(1 / 48) := by
  rw [riemannSiegelThetaDerivCoeff_def]; norm_num [bernoulli_two, zpow_neg]

private lemma neg_one_pow_succ_mul_bernoulli_pos (k : ℕ) :
    0 < (-1 : ℝ) ^ (k + 2) * (bernoulli (2 * (k + 1)) : ℝ) := by
  have hz := hasSum_zeta_nat (k := k + 1) (Nat.succ_ne_zero k)
  have htsum : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * (k + 1)) := by
    calc (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) ^ (2 * (k + 1)) := by simp
      _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * (k + 1)) := hz.summable.le_tsum 1 fun _ _ ↦ by positivity
  rw [hz.tsum_eq] at htsum
  have hpos : 0 < (-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (2 * (k + 1)) *
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) := by linarith
  have hfac : 0 < (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (2 * (k + 1)) /
      ((2 * (k + 1)).factorial : ℝ) := by positivity [Real.pi_pos]
  rw [show (-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (2 * (k + 1)) *
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) =
      ((-1 : ℝ) ^ (k + 2) * (bernoulli (2 * (k + 1)) : ℝ)) *
        ((2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (2 * (k + 1)) /
          ((2 * (k + 1)).factorial : ℝ)) by ring] at hpos
  exact pos_of_mul_pos_left hpos hfac.le

/-- Every positive-index coefficient `riemannSiegelThetaDerivCoeff (k + 1)` is strictly negative. -/
theorem riemannSiegelThetaDerivCoeff_neg {k : ℕ} : riemannSiegelThetaDerivCoeff (k + 1) < 0 := by
  rw [riemannSiegelThetaDerivCoeff_def]
  have hneg : (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * (k + 1)) : ℝ) < 0 := by
    have hpos := neg_one_pow_succ_mul_bernoulli_pos k
    have hsign : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    rw [hsign, neg_mul] at hpos; linarith
  have hpow : (2 : ℝ) ^ (1 - (2 * ((k + 1 : ℕ) : ℤ))) < 1 := by
    simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      (by omega : (1 : ℤ) - (2 * ((k + 1 : ℕ) : ℤ)) < 0)
  rw [mul_assoc]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hpow) hneg) (by positivity)

/-- Order-$r$ asymptotic expansion of $\theta'(t)$:
$\frac{1}{2} \log\left(\frac{t}{2\pi}\right) + \sum_{j=1}^r \frac{c_j}{t^{2j}}$. -/
noncomputable def riemannSiegelThetaDerivAsymp (r : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
    ∑ j ∈ Finset.Icc 1 r, riemannSiegelThetaDerivCoeff j / t ^ (2 * j)

/-- Defining formula for `riemannSiegelThetaDerivAsymp`. -/
theorem riemannSiegelThetaDerivAsymp_def (r : ℕ) (t : ℝ) :
    riemannSiegelThetaDerivAsymp r t =
      (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
        ∑ j ∈ Finset.Icc 1 r, riemannSiegelThetaDerivCoeff j / t ^ (2 * j) := by rfl

/-- Arbitrary-order $O(t^{-(2r+1)})$ asymptotic bound for `deriv riemannSiegelTheta t` on
$t \ge 1$. -/
theorem exists_abs_deriv_riemannSiegelTheta_sub_asymp_le (r : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 1 ≤ t →
      |deriv riemannSiegelTheta t - riemannSiegelThetaDerivAsymp r t| ≤ C / t ^ (2 * r + 1) := by
  obtain ⟨C₁, hC₁pos, hbd⟩ := PaperLib.Complex.exists_abs_re_digamma_mul_I_sub_asymp_le r
  refine ⟨3 / 2 * C₁ + Real.pi * ((2 * r + 1).factorial : ℝ) / 2,
    by positivity [Real.pi_pos], fun {t} ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have h2t_pos : 0 < 2 * t := by linarith
  have hderiv : deriv riemannSiegelTheta t =
      (1 / 2 : ℝ) * (Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re -
        (1 / 2 : ℝ) * Real.log Real.pi :=
    (hasDerivAt_riemannSiegelTheta t).deriv
  set S : ℝ → ℝ := fun y ↦ Real.log y -
    ∑ j ∈ Finset.Icc 1 r, (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * y ^ (2 * j))
  have hS_comb : (1 / 2 : ℝ) * (2 * S (2 * t) - S t - 3 * Real.log 2) -
      (1 / 2 : ℝ) * Real.log Real.pi = riemannSiegelThetaDerivAsymp r t := by
    rw [riemannSiegelThetaDerivAsymp_def]
    have hlog : (1 / 2 : ℝ) * (2 * Real.log (2 * t) - Real.log t - 3 * Real.log 2) -
        (1 / 2 : ℝ) * Real.log Real.pi = (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) := by
      rw [Real.log_mul two_ne_zero ht_pos.ne',
        Real.log_div ht_pos.ne' (mul_ne_zero two_ne_zero Real.pi_pos.ne'),
        Real.log_mul two_ne_zero Real.pi_pos.ne']; ring
    have hsum : (1 / 2 : ℝ) * (-(2 * ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * (2 * t) ^ (2 * j))) +
        ∑ j ∈ Finset.Icc 1 r,
          (-1 : ℝ) ^ j * (bernoulli (2 * j) : ℝ) / ((2 * j : ℕ) * t ^ (2 * j))) =
        ∑ j ∈ Finset.Icc 1 r, riemannSiegelThetaDerivCoeff j / t ^ (2 * j) := by
      rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [riemannSiegelThetaDerivCoeff_def]
      have hzpow : (2 : ℝ) ^ (1 - (2 * j : ℤ)) = 2 / (2 : ℝ) ^ (2 * j) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
          show (2 : ℝ) ^ (2 * (j : ℤ)) = (2 : ℝ) ^ (2 * j) by norm_cast]
      rw [hzpow, mul_pow]
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hj0, pow_ne_zero (2 * j) two_ne_zero, pow_ne_zero (2 * j) ht_pos.ne']
      ring
    dsimp only [S]; linear_combination hlog + hsum
  have hdiff_eq : deriv riemannSiegelTheta t - riemannSiegelThetaDerivAsymp r t =
      ((Complex.digamma ((2 * t : ℂ) * I)).re - S (2 * t)) -
        (1 / 2 : ℝ) * ((Complex.digamma ((t : ℂ) * I)).re - S t) -
        Real.pi / (4 * Real.cosh (Real.pi * t)) := by
    rw [hderiv, PaperLib.Complex.re_digamma_quarter_add_half_mul_I ht_pos, ← hS_comb]; ring
  have h1 : |(Complex.digamma ((2 * t : ℂ) * I)).re - S (2 * t)| ≤ C₁ / t ^ (2 * r + 1) := by
    have hpow_le : t ^ (2 * r + 1) ≤ (2 * t) ^ (2 * r + 1) :=
      pow_le_pow_left₀ ht_pos.le (by linarith) _
    have hcast : ((2 * t : ℝ) : ℂ) * I = (2 * t : ℂ) * I := by push_cast; ring
    rw [← hcast]
    exact (hbd h2t_pos).trans (div_le_div_of_nonneg_left hC₁pos.le (pow_pos ht_pos _) hpow_le)
  have h2 : |(1 / 2 : ℝ) * ((Complex.digamma ((t : ℂ) * I)).re - S t)| ≤
      (1 / 2 : ℝ) * C₁ / t ^ (2 * r + 1) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have ht_bd := hbd ht_pos
    linarith [ht_bd, show (1 / 2 : ℝ) * (C₁ / t ^ (2 * r + 1)) =
      (1 / 2 : ℝ) * C₁ / t ^ (2 * r + 1) from by ring]
  have h3 : |Real.pi / (4 * Real.cosh (Real.pi * t))| ≤
      Real.pi * ((2 * r + 1).factorial : ℝ) / 2 / t ^ (2 * r + 1) := by
    have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
    rw [abs_of_pos (by positivity [Real.pi_pos])]
    have hexp_le : Real.exp (Real.pi * t) / 2 ≤ Real.cosh (Real.pi * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * t))]
    have hpow_exp := Real.pow_div_factorial_le_exp (Real.pi * t) (by positivity [Real.pi_pos])
      (2 * r + 1)
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    have ht_le : t ^ (2 * r + 1) ≤ (Real.pi * t) ^ (2 * r + 1) :=
      pow_le_pow_left₀ ht_pos.le (by nlinarith) _
    have hcosh_lb : t ^ (2 * r + 1) / (2 * ((2 * r + 1).factorial : ℝ)) ≤
        Real.cosh (Real.pi * t) := by
      calc t ^ (2 * r + 1) / (2 * ((2 * r + 1).factorial : ℝ))
          ≤ (Real.pi * t) ^ (2 * r + 1) / (2 * ((2 * r + 1).factorial : ℝ)) := by gcongr
        _ = ((Real.pi * t) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) / 2 := by ring
        _ ≤ Real.exp (Real.pi * t) / 2 := by gcongr
        _ ≤ Real.cosh (Real.pi * t) := hexp_le
    have hpos_lb : 0 < 4 * (t ^ (2 * r + 1) / (2 * ((2 * r + 1).factorial : ℝ))) := by positivity
    calc Real.pi / (4 * Real.cosh (Real.pi * t))
        ≤ Real.pi / (4 * (t ^ (2 * r + 1) / (2 * ((2 * r + 1).factorial : ℝ)))) := by gcongr
      _ = Real.pi * ((2 * r + 1).factorial : ℝ) / 2 / t ^ (2 * r + 1) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; ring
  rw [hdiff_eq]
  have htri := (abs_sub ((Complex.digamma ((2 * t : ℂ) * I)).re - S (2 * t) -
    (1 / 2 : ℝ) * ((Complex.digamma ((t : ℂ) * I)).re - S t))
    (Real.pi / (4 * Real.cosh (Real.pi * t)))).trans (add_le_add
      (abs_sub ((Complex.digamma ((2 * t : ℂ) * I)).re - S (2 * t))
        ((1 / 2 : ℝ) * ((Complex.digamma ((t : ℂ) * I)).re - S t))) le_rfl)
  have hsum_div : C₁ / t ^ (2 * r + 1) + (1 / 2 : ℝ) * C₁ / t ^ (2 * r + 1) +
      Real.pi * ((2 * r + 1).factorial : ℝ) / 2 / t ^ (2 * r + 1) =
      (3 / 2 * C₁ + Real.pi * ((2 * r + 1).factorial : ℝ) / 2) / t ^ (2 * r + 1) := by ring
  linarith [htri, h1, h2, h3, hsum_div]

end PaperLib.RiemannSiegel
