module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.BernoulliPolynomials

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Odd Fermi–Dirac Moments, Hyperbolic Poisson Kernels, and Cotangent–Polygamma Reflection

This module develops three interconnected analytic ingredients on $(0, \infty)$ and $(0, 2\pi)$:

1. **Bose–Einstein and Fermi–Dirac half-line moments**: integrability of $t^k / (e^{c t} - 1)$
   ($k \ge 1$, failing at $k = 0$) and $t^k / (e^{c t} + 1)$ ($k \ge 0$), the zeroth Fermi–Dirac
   integral $\int_0^\infty (e^{c t} + 1)^{-1}\,dt = (\log 2) / c$, and the odd-power moment
   formulas for $\int_0^\infty t^{2 r - 1} / (e^{c t} \mp 1)\,dt$ ($r \ge 1$, $c > 0$) in terms of
   even Bernoulli numbers $B_{2 r}$.
2. **Mittag–Leffler partial-fraction expansion of $\sinh t / (\cosh t - \cos \theta)$ and its
   enveloping Taylor remainder**: the complex cotangent imaginary-part bridge, the lattice
   partial-fraction series over $\mathbb{Z}$, two-sided even Hurwitz–polygamma lattice identities,
   and the positive Mittag–Leffler remainder series giving strict sign alternation and enveloping
   upper bounds for the truncated odd-$t$ power expansion.
3. **Iterated cotangent derivatives, polygamma reflection, and discrete Bernoulli-cosine sums**:
   smoothness and low-order iterated derivatives of $\cot$, higher-order reflection relating
   $\psi^{(m)}(x) + (-1)^{m + 1} \psi^{(m)}(1 - x)$ and $\cot^{(m)}(\pi x)$ off $\mathbb{Z}$,
   strict negativity of $\cot^{(2 r - 1)}(\pi x)$ on $(0, 1)$, midpoint evaluations at $x = 1 / 2$,
   the finite Fourier-cosine representation of $\cot^{(2 r - 1)}(\pi \nu / n)$ via Bernoulli
   polynomials $B_{2 r}(s / n)$, and the strict enveloping asymptotic expansion ($0 < \lambda < 1$)
   for the Fermi–Dirac Laplace integral of $\sinh t / (\cosh t - \cos(2 \pi x))$.

## Main declarations

* `Real.one_sub_two_zpow_pos`, `Real.integrableOn_pow_div_exp_sub_one_Ioi`,
  `Real.not_integrableOn_div_exp_sub_one_Ioi`, `Real.integral_pow_div_exp_sub_one`,
  `Real.integrableOn_div_exp_add_one_Ioi`, `Real.integral_div_exp_add_one_Ioi`,
  `Real.integrableOn_pow_div_exp_add_one_Ioi`, `Real.integral_pow_div_exp_add_one`,
  `Real.integral_pow_div_exp_add_one_pos`: Bose–Einstein and Fermi–Dirac half-line integrability,
  divergence at $k = 0$ for the Bose–Einstein kernel, odd-moment Bernoulli formulas, and positivity.
* `Real.sinh_div_cosh_sub_cos_eq_cot_im`, `Real.hasSum_sinh_div_cosh_sub_cos`,
  `Real.hasSum_one_div_add_intCast_pow`, `Real.summable_inv_add_two_pi_mul_pow`,
  `Real.hasSum_two_div_add_two_pi_mul_pow`, `Real.tsum_two_div_add_two_pi_mul_pow`,
  `Real.sinh_div_cosh_sub_cos_rem_hasSum`, `Real.sinh_div_cosh_sub_cos_rem_pos`,
  `Real.sinh_div_cosh_sub_cos_rem_lt`: Mittag–Leffler partial-fraction series and strict enveloping
  remainder bounds for $\sinh t / (\cosh t - \cos \theta)$.
* `Real.contDiffAt_cot`, `Real.iteratedDeriv_cot_one`,
  `Real.iteratedDeriv_cot_two`, `Real.iteratedDeriv_cot_three`, `Real.polygamma_reflection`,
  `Real.polygamma_odd_reflection`, `Real.iteratedDeriv_cot_odd_neg`,
  `Real.polygamma_odd_one_half`, `Real.iteratedDeriv_cot_odd_pi_div_two`,
  `Real.iteratedDeriv_cot_odd_eq_sum_bernoulli`: cotangent calculus, higher-order polygamma
  reflection, midpoint values, and discrete Bernoulli-polynomial cosine sums.
* `Real.polygamma_odd_add_reflection_eq_tsum`, `Real.tsum_two_div_two_pi_add_pow_eq_cotDeriv`,
  `Real.integral_div_exp_add_one_mul_sinh_term`,
  `Real.integrableOn_sinh_div_cosh_sub_cos_div_exp_add_one_Ioi`,
  `Real.exists_fermiDirac_sinh_div_cosh_sub_cos_expansion`: lattice-to-cotangent bridges and the
  strict enveloping expansion ($0 < \lambda < 1$) for the Fermi–Dirac hyperbolic-Poisson integral.

## References

* Iaroslav V. Blagouchine, *On a generalization of Watson's trigonometric sum (on Dowker's sum
  of order one half)*, arXiv:2407.19223 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Real

/-! ### Shared arithmetic and half-line helpers -/

private lemma factorial_two_mul_eq {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r).factorial : ℝ) = 2 * (r : ℝ) * ((2 * r - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast; ring

private lemma not_eq_intCast_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℤ) :
    x ≠ (k : ℝ) := by
  intro hk
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    linarith

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-a * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) ha).congr_fun
    (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-a * t) = (m.factorial : ℝ) / a ^ (m + 1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) ha
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow ha.le,
    show a ^ ((m : ℝ) + 1) = a ^ (m + 1) by exact_mod_cast rpow_natCast a (m + 1)] at he
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-a * t) =
      ∫ t in Ioi (0 : ℝ), t ^ (m : ℝ) * Real.exp (-(a * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [rpow_natCast, neg_mul]
  rw [hcongr, he, div_eq_inv_mul]

private lemma setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne', volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

/-! ### Bose–Einstein and Fermi–Dirac half-line moments -/

/-- For every `r ≥ 1`, the Dirichlet–Fermi factor `1 - 2 ^ (1 - 2 * r)` is strictly positive. -/
theorem one_sub_two_zpow_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < 1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ)) :=
  sub_pos.mpr (zpow_lt_one_of_neg₀ one_lt_two (by omega))

/-- For `c > 0` and `k ≥ 1`, the Bose–Einstein moment integrand `t ^ k / (exp (c * t) - 1)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_pow_div_exp_sub_one_Ioi {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ ↦ t ^ k / (Real.exp (c * t) - 1)) (Set.Ioi 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmaj := (integrableOn_pow_mul_exp_neg_mul_Ioi m (half_pos hc)).const_mul (2 / c)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (m + 1) / (Real.exp (c * t) - 1)) (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.pow (m + 1)).div
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn)
      fun t ht ↦ sub_ne_zero.mpr (one_lt_exp_iff.mpr (mul_pos hc ht)).ne').aestronglyMeasurable
      measurableSet_Ioi
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 0 < Real.exp (c * t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hc ht))
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg ht.le _) hden.le)]
  have hlow : (c * t / 2) * Real.exp (c * t / 2) ≤ Real.exp (c * t) - 1 := by
    have h1 : c * t / 2 ≤ Real.exp (c * t / 2) - 1 := by linarith [add_one_le_exp (c * t / 2)]
    have h3 : (Real.exp (c * t / 2) - 1) * (Real.exp (c * t / 2) + 1) = Real.exp (c * t) - 1 := by
      have hexp : Real.exp (c * t / 2) * Real.exp (c * t / 2) = Real.exp (c * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination hexp
    nlinarith [Real.exp_pos (c * t / 2)]
  calc
    t ^ (m + 1) / (Real.exp (c * t) - 1)
      ≤ t ^ (m + 1) / ((c * t / 2) * Real.exp (c * t / 2)) :=
        div_le_div_of_nonneg_left (pow_nonneg ht.le _) (by positivity) hlow
    _ = 2 / c * (t ^ m * Real.exp (-(c / 2) * t)) := by
        rw [pow_succ, neg_mul, div_mul_eq_mul_div, Real.exp_neg]
        field_simp [hc.ne', ht.ne', (Real.exp_pos (c * t / 2)).ne']

/-- Sharpness of `k ≥ 1` in `Real.integrableOn_pow_div_exp_sub_one_Ioi`: for `c > 0`, the `k = 0`
Bose–Einstein kernel `1 / (exp (c * t) - 1)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_div_exp_sub_one_Ioi {c : ℝ} (hc : 0 < c) :
    ¬ IntegrableOn (fun t : ℝ ↦ 1 / (Real.exp (c * t) - 1)) (Set.Ioi 0) := by
  intro hint
  let b : ℝ := Real.log 2 / c
  have hb : 0 < b := div_pos (Real.log_pos one_lt_two) hc
  have hint_sub : IntegrableOn (fun t : ℝ ↦ 1 / (Real.exp (c * t) - 1)) (Ioc 0 b) :=
    hint.mono_set fun _ ht ↦ ht.1
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (2 * c)⁻¹ * t⁻¹) (Ioc 0 b) := by
    refine hint_sub.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hct_pos : 0 < c * t := mul_pos hc ht0
    have htc : t * c ≤ Real.log 2 := (le_div_iff₀ hc).mp ht.2
    have hexp_le : Real.exp (c * t) ≤ 2 := by
      rw [← Real.exp_log two_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hupper : Real.exp (c * t) - 1 ≤ 2 * c * t := by
      have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-(c * t))) (Real.exp_nonneg (c * t))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul] at h1
      nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      (2 * c)⁻¹ * t⁻¹ = 1 / (2 * c * t) := by field_simp [hc.ne', ht0.ne']
      _ ≤ 1 / (Real.exp (c * t) - 1) :=
          one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hct_pos)) hupper
  have hinv_Ioc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 b) :=
    IntegrableOn.congr_fun (hinv_int.const_mul (2 * c))
      (g := fun t : ℝ ↦ t⁻¹) (fun t _ ↦ by dsimp only; field_simp [hc.ne']) measurableSet_Ioc
  have hint_iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hinv_Ioc
  rw [intervalIntegrable_inv_iff] at hint_iv
  exact hint_iv.elim hb.ne fun h ↦ h (uIcc_of_le hb.le ▸ ⟨le_rfl, hb.le⟩)

/-- For `c > 0`, the zeroth Fermi–Dirac kernel `1 / (exp (c * t) + 1)` is integrable on `(0, ∞)`.
-/
theorem integrableOn_div_exp_add_one_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ 1 / (Real.exp (c * t) + 1)) (Set.Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_mul_Ioi 0 hc).mono'
    ((continuous_const.div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const)
      fun t ↦ (by positivity : Real.exp (c * t) + 1 ≠ 0)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul, neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

/-- Exact zeroth Fermi–Dirac half-line integral: for `c > 0`,
`∫_{t > 0} 1 / (exp (c * t) + 1) dt = log 2 / c`. -/
theorem integral_div_exp_add_one_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), 1 / (Real.exp (c * t) + 1) = Real.log 2 / c := by
  let F : ℝ → ℝ := fun t ↦ -Real.log (1 + Real.exp (-(c * t))) / c
  have hcont : Continuous F :=
    (((continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).log
        fun t ↦ (add_pos one_pos (Real.exp_pos (-(c * t)))).ne').neg).div_const c
  have hderiv (t : ℝ) : HasDerivAt F (1 / (Real.exp (c * t) + 1)) t := by
    have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-(c * u)))
        (-(Real.exp (-(c * t)) * c)) t := by
      simpa using (((hasDerivAt_id t).const_mul c).neg.exp).const_add 1
    refine (((hexp.log (by positivity)).neg).div_const c).congr_deriv ?_
    rw [Real.exp_neg]
    field_simp [hc.ne', (Real.exp_pos (c * t)).ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop' hc)
    have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-(c * t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp0
    have hlog0 : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-(c * t)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [F] using hlog0.neg.div_const c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun t _ ↦ hderiv t) (integrableOn_div_exp_add_one_Ioi hc) hlim]
  simp only [F, mul_zero, neg_zero, Real.exp_zero, show (1 : ℝ) + 1 = 2 by norm_num]
  ring

/-- **Odd Bose–Einstein half-line moment**: for `r ≥ 1` and `c > 0`,
`∫_{t > 0} t ^ (2 * r - 1) / (exp (c * t) - 1) dt =
  (-1) ^ (r + 1) * (2 * π) ^ (2 * r) * B_{2 r} / (4 * r * c ^ (2 * r))`. -/
theorem integral_pow_div_exp_sub_one {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (c * t) - 1) =
      (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) * (bernoulli (2 * r) : ℝ) /
        (4 * (r : ℝ) * c ^ (2 * r)) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ (2 * r - 1) * Real.exp (-(c * ((n : ℝ) + 1)) * t)
  have hF_int (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    integrableOn_pow_mul_exp_neg_mul_Ioi (2 * r - 1) (by positivity)
  have h2r_sub : 2 * r - 1 + 1 = 2 * r := by omega
  have hF_val (n : ℕ) : ∫ t in Ioi (0 : ℝ), F n t =
      (((2 * r - 1).factorial : ℝ) / c ^ (2 * r)) * (1 / ((n : ℝ) + 1) ^ (2 * r)) := by
    rw [integral_pow_mul_exp_neg_mul_Ioi (2 * r - 1) (by positivity), h2r_sub, mul_pow]; ring
  have hzeta := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (by omega : r ≠ 0))
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * r ≠ 0), div_zero,
    sub_zero, Nat.cast_add, Nat.cast_one] at hzeta
  have hnorm : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    have heq (n : ℕ) : ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ∫ t in Ioi (0 : ℝ), F n t :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_nonneg _))
    simp_rw [heq, hF_val]; exact hzeta.summable.mul_left _
  have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm
  have hcongr : ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (c * t) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hlt1 : Real.exp (-(c * t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc ht))
    have hg := (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left
      (t ^ (2 * r - 1) * Real.exp (-(c * t)))
    have hne : Real.exp (c * t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (one_lt_exp_iff.mpr (mul_pos hc ht)).ne'
    rw [show t ^ (2 * r - 1) * Real.exp (-(c * t)) * (1 - Real.exp (-(c * t)))⁻¹ =
        t ^ (2 * r - 1) / (Real.exp (c * t) - 1) by
          rw [Real.exp_neg]; field_simp [hne, (Real.exp_pos (c * t)).ne']] at hg
    exact (hg.congr_fun fun n ↦ by
      dsimp only [F]; rw [← exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring).tsum_eq
  rw [← hcongr, ← htsum.tsum_eq]
  simp_rw [hF_val, tsum_mul_left, hzeta.tsum_eq]
  have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
    conv_lhs => rw [← h2r_sub, pow_succ']
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [factorial_two_mul_eq hr, mul_pow 2 Real.pi, hpow2]
  field_simp [hc.ne', hr0, hf0]; ring

private lemma pow_div_exp_add_one_eq_sub {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (k : ℕ) :
    t ^ k / (Real.exp (c * t) + 1) =
      t ^ k / (Real.exp (c * t) - 1) - 2 * (t ^ k / (Real.exp (2 * c * t) - 1)) := by
  have hgt1 : 1 < Real.exp (c * t) := one_lt_exp_iff.mpr (mul_pos hc ht)
  have hsub : Real.exp (c * t) - 1 ≠ 0 := by linarith
  have hadd : Real.exp (c * t) + 1 ≠ 0 := by linarith
  have h2 : Real.exp (2 * c * t) - 1 = (Real.exp (c * t) - 1) * (Real.exp (c * t) + 1) := by
    have hsq : Real.exp (2 * c * t) = Real.exp (c * t) * Real.exp (c * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination hsq
  rw [h2]; field_simp [hsub, hadd]; ring

/-- For `c > 0` and `k ≥ 1`, the Fermi–Dirac moment integrand `t ^ k / (exp (c * t) + 1)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_pow_div_exp_add_one_Ioi {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ ↦ t ^ k / (Real.exp (c * t) + 1)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_pow_div_exp_sub_one_Ioi hc hk).sub
    ((integrableOn_pow_div_exp_sub_one_Ioi (mul_pos two_pos hc) hk).const_mul 2))
    (fun _ ht ↦ (pow_div_exp_add_one_eq_sub hc ht k).symm) measurableSet_Ioi

/-- **Odd Fermi–Dirac half-line moment**: for `r ≥ 1` and `c > 0`,
`∫_{t > 0} t ^ (2 * r - 1) / (exp (c * t) + 1) dt =
  (1 - 2 ^ (1 - 2 * r)) * (-1) ^ (r + 1) * (2 * π) ^ (2 * r) * B_{2 r} / (4 * r * c ^ (2 * r))`. -/
theorem integral_pow_div_exp_add_one {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (c * t) + 1) =
      (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
        (bernoulli (2 * r) : ℝ) / (4 * (r : ℝ) * c ^ (2 * r)) := by
  have hk : 1 ≤ 2 * r - 1 := by omega
  have hint1 := integrableOn_pow_div_exp_sub_one_Ioi hc hk
  have hint2 := (integrableOn_pow_div_exp_sub_one_Ioi (mul_pos two_pos hc) hk).const_mul 2
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (c * t) + 1) =
      ∫ t in Ioi (0 : ℝ),
        (t ^ (2 * r - 1) / (Real.exp (c * t) - 1) -
          2 * (t ^ (2 * r - 1) / (Real.exp (2 * c * t) - 1))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ pow_div_exp_add_one_eq_sub hc ht (2 * r - 1)
  rw [hcongr, integral_sub hint1 hint2, integral_const_mul,
    integral_pow_div_exp_sub_one hr hc, integral_pow_div_exp_sub_one hr (mul_pos two_pos hc)]
  have hzpow : (2 : ℝ) ^ (1 - 2 * (r : ℤ)) = 2 / (2 : ℝ) ^ (2 * r) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one,
      show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hzpow, mul_pow 2 c]
  field_simp [hc.ne', hr0]

/-- Strict positivity of the Fermi–Dirac moment `∫_{t > 0} t ^ k / (exp (c * t) + 1) dt` for
`c > 0` and `k ≥ 1`. -/
theorem integral_pow_div_exp_add_one_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t ^ k / (Real.exp (c * t) + 1) :=
  setIntegral_Ioi_pos (integrableOn_pow_div_exp_add_one_Ioi hc hk) fun t (ht : 0 < t) ↦ by
    positivity

/-! ### Mittag–Leffler partial fraction of `sinh t / (cosh t - cos θ)` and Taylor remainder -/

private lemma cosh_sub_cos_pos {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    0 < Real.cosh t - Real.cos θ := by
  have hcosh : 1 < Real.cosh t := by
    rw [Real.cosh_eq]
    have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr ht))
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hid : Real.exp t * (Real.exp t + Real.exp (-t) - 2) = (Real.exp t - 1) ^ 2 := by
      linear_combination hprod
    nlinarith [Real.exp_pos t]
  linarith [cos_le_one θ]

/-- For `t > 0` and `θ : ℝ`, the hyperbolic Poisson kernel `sinh t / (cosh t - cos θ)` equals
`-(Complex.cot ((θ + i t) / 2)).im`. -/
theorem sinh_div_cosh_sub_cos_eq_cot_im {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Real.sinh t / (Real.cosh t - Real.cos θ) =
      -(Complex.cot (((θ : ℂ) + (t : ℂ) * Complex.I) / 2)).im := by
  let u : ℂ := ((θ : ℂ) + (t : ℂ) * Complex.I) / 2
  have h2Iu : 2 * Complex.I * u = -(t : ℂ) + (θ : ℂ) * Complex.I := by
    dsimp only [u]; ring_nf; simp [Complex.I_sq]; ring
  set q : ℂ := Complex.exp (2 * Complex.I * u) with hqdef
  have hq_exp : q = (Real.exp (-t) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    rw [hqdef, h2Iu, Complex.exp_add, ← Complex.ofReal_neg, Complex.ofReal_exp,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm_q : ‖q‖ < 1 := by
    rw [hqdef, h2Iu, Complex.norm_exp]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hnorm_q
  have hden_pos : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos ht θ
  have hdenC : ((Real.cosh t - Real.cos θ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hcot_eq : Complex.cot u =
      ((Real.sin θ / (Real.cosh t - Real.cos θ) : ℝ) : ℂ) +
        ((-Real.sinh t / (Real.cosh t - Real.cos θ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cot_eq_exp_ratio u, ← hqdef]
    have hrhs_comb :
        ((Real.sin θ / (Real.cosh t - Real.cos θ) : ℝ) : ℂ) +
          ((-Real.sinh t / (Real.cosh t - Real.cos θ) : ℝ) : ℂ) * Complex.I =
        ((Real.sin θ : ℂ) - (Real.sinh t : ℂ) * Complex.I) /
          ((Real.cosh t - Real.cos θ : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_neg]
      ring
    rw [hrhs_comb, div_eq_div_iff (mul_ne_zero Complex.I_ne_zero h1q) hdenC, hq_exp,
      Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    have het0 : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    have hsin2 : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
      have h := Real.cos_sq_add_sin_sq θ
      have hC : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast h
      linear_combination hC
    field_simp [het0]
    ring_nf
    rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, hsin2]
    ring
  have him := congrArg Complex.im hcot_eq
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, neg_div] at him
  dsimp only [u] at him; linarith

/-- **Mittag–Leffler partial-fraction expansion of `sinh t / (cosh t - cos θ)`**: for `t > 0` and
`θ : ℝ`,
`sinh t / (cosh t - cos θ) = ∑'_{k ∈ ℤ} 2 * t / (t ^ 2 + (θ + 2 * π * k) ^ 2)`. -/
theorem hasSum_sinh_div_cosh_sub_cos {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasSum (fun k : ℤ ↦ 2 * t / (t ^ 2 + (θ + 2 * Real.pi * (k : ℝ)) ^ 2))
      (Real.sinh t / (Real.cosh t - Real.cos θ)) := by
  let w : ℂ := ((θ : ℂ) + (t : ℂ) * Complex.I) / (2 * Real.pi)
  have hw_im : w.im = t / (2 * Real.pi) := by
    dsimp only [w]
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im]
    simp
  have hw_compl : w ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    rw [hw_im, Complex.intCast_im] at him
    linarith [div_pos ht (mul_pos two_pos Real.pi_pos)]
  have hml := (Equiv.neg ℤ).hasSum_iff.mpr
    (TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hw_compl)
  have hpi_w : (Real.pi : ℂ) * w = ((θ : ℂ) + (t : ℂ) * Complex.I) / 2 := by
    dsimp only [w]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have him_sum := ((Complex.hasSum_im hml).neg).div_const Real.pi
  have hrhs : -((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)).im / Real.pi =
      Real.sinh t / (Real.cosh t - Real.cos θ) := by
    rw [hpi_w, Complex.im_ofReal_mul, neg_div, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      sinh_div_cosh_sub_cos_eq_cot_im ht θ]
  rw [hrhs] at him_sum
  refine him_sum.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  let a : ℝ := θ + 2 * Real.pi * (k : ℝ)
  have hwk : w - ((-k : ℤ) : ℂ) = ((a : ℂ) + (t : ℂ) * Complex.I) / (2 * Real.pi) := by
    dsimp only [w, a]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have hinv_wk : (1 / (w - ((-k : ℤ) : ℂ))).im = -2 * Real.pi * t / (t ^ 2 + a ^ 2) := by
    rw [hwk, one_div_div]
    have hden_pos : 0 < t ^ 2 + a ^ 2 := by positivity
    have hrat : (2 * (Real.pi : ℂ)) / ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((2 * Real.pi * a / (t ^ 2 + a ^ 2) : ℝ) : ℂ) +
          ((-2 * Real.pi * t / (t ^ 2 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hdenC : (t : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hatC : (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
        have him0 := congrArg Complex.im h0; simp at him0; linarith
      push_cast; field_simp [hdenC, hatC]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hrat]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hinv_k : (1 / ((-k : ℤ) : ℂ)).im = 0 := by
    rw [one_div, ← Complex.ofReal_intCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [Complex.add_im, hinv_wk, hinv_k, add_zero]
  dsimp only [a]; field_simp [Real.pi_ne_zero]

/-- **Two-sided even Hurwitz–polygamma lattice identity**: for `r ≥ 1` and `x ∉ ℤ`,
`∑'_{k ∈ ℤ} 1 / (x + k) ^ (2 * r) =
  (ψ^{(2 * r - 1)}(x) + ψ^{(2 * r - 1)}(1 - x)) / (2 * r - 1)!`. -/
theorem hasSum_one_div_add_intCast_pow {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun k : ℤ ↦ 1 / (x + (k : ℝ)) ^ (2 * r))
      ((Real.polygamma (2 * r - 1) x + Real.polygamma (2 * r - 1) (1 - x)) /
        ((2 * r - 1).factorial : ℝ)) := by
  have hm : 1 ≤ 2 * r - 1 := by omega
  have hm1 : 2 * r - 1 + 1 = 2 * r := by omega
  have hsign : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
  have hfac0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hx_nat (n : ℕ) : x + (n : ℝ) ≠ 0 := fun h ↦ hx (-(n : ℤ)) (by push_cast; linarith)
  have h1x_nat (n : ℕ) : 1 - x + (n : ℝ) ≠ 0 := fun h ↦ hx ((n : ℤ) + 1) (by push_cast; linarith)
  have hf1 : HasSum (fun n : ℕ ↦ 1 / (x + ((n : ℤ) : ℝ)) ^ (2 * r))
      (Real.polygamma (2 * r - 1) x / ((2 * r - 1).factorial : ℝ)) := by
    refine ((Real.hasSum_polygamma hm hx_nat).div_const _).congr_fun fun n ↦ ?_
    rw [hm1, hsign, one_mul, Int.cast_natCast]; field_simp [hfac0]
  have hf2 : HasSum (fun n : ℕ ↦ 1 / (x + ((-(n + 1) : ℤ) : ℝ)) ^ (2 * r))
      (Real.polygamma (2 * r - 1) (1 - x) / ((2 * r - 1).factorial : ℝ)) := by
    refine ((Real.hasSum_polygamma hm h1x_nat).div_const _).congr_fun fun n ↦ ?_
    rw [hm1, hsign, one_mul, show (x + ((-(n + 1) : ℤ) : ℝ)) ^ (2 * r) =
      (1 - x + (n : ℝ)) ^ (2 * r) by
        rw [show x + ((-(n + 1) : ℤ) : ℝ) = -(1 - x + (n : ℝ)) by push_cast; ring,
          pow_mul, neg_sq, ← pow_mul]]
    field_simp [hfac0]
  rw [add_div]
  exact hf1.of_nat_of_neg_add_one hf2

/-- Specialization of `Real.hasSum_one_div_add_intCast_pow` to `x ∈ (0, 1)` (note that this proves
`HasSum` for `1 / (x + k) ^ (2 * r)` directly; kept under this name for compatibility). -/
theorem summable_inv_add_two_pi_mul_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun k : ℤ ↦ 1 / (x + (k : ℝ)) ^ (2 * r))
      ((Real.polygamma (2 * r - 1) x + Real.polygamma (2 * r - 1) (1 - x)) /
        ((2 * r - 1).factorial : ℝ)) :=
  hasSum_one_div_add_intCast_pow (not_eq_intCast_of_mem_Ioo hx0 hx1) hr

/-- Scaled lattice `HasSum` over `ℤ` for `θ ∈ (0, 2 * π)` and `j : ℕ`. -/
theorem hasSum_two_div_add_two_pi_mul_pow {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (j : ℕ) :
    HasSum (fun k : ℤ ↦ 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1)))
      (2 / (2 * Real.pi) ^ (2 * (j + 1)) *
        (Real.polygamma (2 * j + 1) (θ / (2 * Real.pi)) +
          Real.polygamma (2 * j + 1) (1 - θ / (2 * Real.pi))) /
        ((2 * j + 1).factorial : ℝ)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hx : ∀ k : ℤ, θ / (2 * Real.pi) ≠ k :=
    not_eq_intCast_of_mem_Ioo (div_pos hθ.1 h2pi) ((div_lt_one h2pi).mpr hθ.2)
  have hs := (hasSum_one_div_add_intCast_pow hx (r := j + 1)
    (Nat.succ_le_succ (Nat.zero_le j))).mul_left (2 / (2 * Real.pi) ^ (2 * (j + 1)))
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, mul_div_assoc'] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hfac : θ + 2 * Real.pi * (k : ℝ) = (2 * Real.pi) * (θ / (2 * Real.pi) + (k : ℝ)) := by
    field_simp [h2pi.ne']
  rw [div_mul_div_comm, mul_one, hfac, mul_pow]

/-- Scaled lattice `tsum` formula over `ℤ` for `θ ∈ (0, 2 * π)` and `j : ℕ`. -/
theorem tsum_two_div_add_two_pi_mul_pow {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (j : ℕ) :
    (∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1))) =
      2 / (2 * Real.pi) ^ (2 * (j + 1)) *
        (Real.polygamma (2 * j + 1) (θ / (2 * Real.pi)) +
          Real.polygamma (2 * j + 1) (1 - θ / (2 * Real.pi))) /
        ((2 * j + 1).factorial : ℝ) :=
  (hasSum_two_div_add_two_pi_mul_pow hθ j).tsum_eq

private lemma angle_add_two_pi_mul_ne_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (k : ℤ) :
    θ + 2 * Real.pi * (k : ℝ) ≠ 0 := by
  intro h0
  rcases le_or_gt k (-1) with hk | hk
  · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    nlinarith [Real.pi_pos, hθ.2]
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
    nlinarith [Real.pi_pos, hθ.1]

private lemma geometric_lorentzian_rem (M : ℕ) {t a : ℝ} (ha : a ≠ 0) :
    2 * t / (t ^ 2 + a ^ 2) -
        ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j + 1) * (2 / a ^ (2 * (j + 1))) =
      (-1 : ℝ) ^ M * (2 * t ^ (2 * M + 1) / (a ^ (2 * M) * (t ^ 2 + a ^ 2))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hta : t ^ 2 + a ^ 2 ≠ 0 := by positivity
    have haM : a ^ (2 * M) ≠ 0 := pow_ne_zero _ ha
    rw [pow_succ (-1 : ℝ), show a ^ (2 * (M + 1)) = a ^ (2 * M) * a ^ 2 by ring,
      show t ^ (2 * (M + 1) + 1) = t ^ (2 * M + 1) * t ^ 2 by ring]
    field_simp [hta, haM, ha]; ring

/-- **Exact positive Mittag–Leffler remainder series for `sinh t / (cosh t - cos θ)`**: for every
`M : ℕ`, `t > 0`, and `θ ∈ (0, 2 * π)`, the `M`-term odd Taylor remainder `R_M(t, θ)` satisfies
`(-1) ^ M * R_M(t, θ) = ∑'_{k ∈ ℤ} 2 * t ^ (2 * M + 1) / ((θ + 2 * π * k) ^ (2 * M) *
  (t ^ 2 + (θ + 2 * π * k) ^ 2))`. -/
theorem sinh_div_cosh_sub_cos_rem_hasSum (M : ℕ) {t : ℝ} (ht : 0 < t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasSum
      (fun k : ℤ ↦
        2 * t ^ (2 * M + 1) /
          ((θ + 2 * Real.pi * (k : ℝ)) ^ (2 * M) *
            (t ^ 2 + (θ + 2 * Real.pi * (k : ℝ)) ^ 2)))
      ((-1 : ℝ) ^ M *
        (Real.sinh t / (Real.cosh t - Real.cos θ) -
          ∑ j ∈ Finset.range M,
            (-1 : ℝ) ^ j * t ^ (2 * j + 1) *
              ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1)))) := by
  have hfin := hasSum_sum (s := Finset.range M) fun j _ ↦
    (hasSum_two_div_add_two_pi_mul_pow hθ j).summable.hasSum.mul_left
      ((-1 : ℝ) ^ j * t ^ (2 * j + 1))
  refine (((hasSum_sinh_div_cosh_sub_cos ht θ).sub hfin).mul_left ((-1 : ℝ) ^ M)).congr_fun
    fun k ↦ ?_
  rw [geometric_lorentzian_rem M (angle_add_two_pi_mul_ne_zero hθ k), ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Strict sign alternation of the `sinh t / (cosh t - cos θ)` Taylor remainder**: for `M : ℕ`,
`t > 0`, and `θ ∈ (0, 2 * π)`, `0 < (-1) ^ M * R_M(t, θ)`. -/
theorem sinh_div_cosh_sub_cos_rem_pos (M : ℕ) {t : ℝ} (ht : 0 < t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < (-1 : ℝ) ^ M *
      (Real.sinh t / (Real.cosh t - Real.cos θ) -
        ∑ j ∈ Finset.range M,
          (-1 : ℝ) ^ j * t ^ (2 * j + 1) *
            ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1))) := by
  have hsum := sinh_div_cosh_sub_cos_rem_hasSum M ht hθ
  have hterm_pos (k : ℤ) :
      0 < 2 * t ^ (2 * M + 1) /
        ((θ + 2 * Real.pi * (k : ℝ)) ^ (2 * M) *
          (t ^ 2 + (θ + 2 * Real.pi * (k : ℝ)) ^ 2)) := by
    have ha_even : 0 < (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * M) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (angle_add_two_pi_mul_ne_zero hθ k)) M
    positivity
  have hle := hsum.summable.le_tsum (0 : ℤ) fun k _ ↦ (hterm_pos k).le
  rw [hsum.tsum_eq] at hle
  exact lt_of_lt_of_le (hterm_pos 0) hle

/-- **Strict enveloping upper bound on the `sinh t / (cosh t - cos θ)` Taylor remainder**: for
`M : ℕ`, `t > 0`, and `θ ∈ (0, 2 * π)`, the error `(-1) ^ M * R_M(t, θ)` is strictly smaller than
the magnitude of the first neglected term. -/
theorem sinh_div_cosh_sub_cos_rem_lt (M : ℕ) {t : ℝ} (ht : 0 < t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    (-1 : ℝ) ^ M *
        (Real.sinh t / (Real.cosh t - Real.cos θ) -
          ∑ j ∈ Finset.range M,
            (-1 : ℝ) ^ j * t ^ (2 * j + 1) *
              ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1))) <
      t ^ (2 * M + 1) * ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (M + 1)) := by
  have hrem := sinh_div_cosh_sub_cos_rem_hasSum M ht hθ
  have hmaj := (hasSum_two_div_add_two_pi_mul_pow hθ M).summable.hasSum.mul_left (t ^ (2 * M + 1))
  have hdiff := hmaj.sub hrem
  have hterm_pos (k : ℤ) :
      0 < t ^ (2 * M + 1) * (2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (M + 1))) -
        2 * t ^ (2 * M + 1) /
          ((θ + 2 * Real.pi * (k : ℝ)) ^ (2 * M) *
            (t ^ 2 + (θ + 2 * Real.pi * (k : ℝ)) ^ 2)) := by
    set a : ℝ := θ + 2 * Real.pi * (k : ℝ)
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero (angle_add_two_pi_mul_ne_zero hθ k)
    have ha2M : 0 < a ^ (2 * M) := by rw [pow_mul]; exact pow_pos ha2 M
    rw [sub_pos, mul_div_assoc', mul_comm (t ^ (2 * M + 1)) 2,
      show a ^ (2 * (M + 1)) = a ^ (2 * M) * a ^ 2 by ring]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left (by nlinarith) ha2M)
  have hle := hdiff.summable.le_tsum (0 : ℤ) fun k _ ↦ (hterm_pos k).le
  rw [hdiff.tsum_eq] at hle
  linarith [hterm_pos 0]

/-! ### Cotangent iterated derivatives, polygamma reflection, and Bernoulli cosine sums -/

/-- `Real.cot` is `C^n` at every `φ : ℝ` with `Real.sin φ ≠ 0`. -/
theorem contDiffAt_cot {n : WithTop ℕ∞} {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    ContDiffAt ℝ n Real.cot φ :=
  (Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hφ).congr_of_eventuallyEq
    (Eventually.of_forall fun ψ ↦ by simp [cot_eq_cos_div_sin])

private lemma isOpen_sin_ne_zero : IsOpen {φ : ℝ | Real.sin φ ≠ 0} :=
  isOpen_compl_singleton.preimage continuous_sin

private lemma differentiableAt_iteratedDeriv_cot (m : ℕ) {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    DifferentiableAt ℝ (iteratedDeriv m Real.cot) φ := by
  let U : Set ℝ := {ψ : ℝ | Real.sin ψ ≠ 0}
  have hcd : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Real.cot U :=
    fun _ hψ ↦ (contDiffAt_cot hψ).contDiffWithinAt
  have hdiffAt : DifferentiableAt ℝ (iteratedDerivWithin m Real.cot U) φ :=
    (hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr m.lt_succ_self)
      isOpen_sin_ne_zero.uniqueDiffOn φ hφ).differentiableAt (isOpen_sin_ne_zero.mem_nhds hφ)
  refine hdiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_sin_ne_zero.mem_nhds hφ] with ψ hψ
  exact (iteratedDerivWithin_of_isOpen isOpen_sin_ne_zero hψ).symm

/-- First iterated derivative of `Real.cot` away from `π ℤ`. -/
theorem iteratedDeriv_cot_one {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    iteratedDeriv 1 Real.cot φ = -(Real.sin φ) ^ (-2 : ℤ) := by
  rw [iteratedDeriv_one, (hasDerivAt_cot hφ).deriv, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
    zpow_neg, zpow_natCast]

/-- Second iterated derivative of `Real.cot` away from `π ℤ`:
`iteratedDeriv 2 Real.cot φ = 2 * Real.cos φ / Real.sin φ ^ 3`. -/
theorem iteratedDeriv_cot_two {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    iteratedDeriv 2 Real.cot φ = 2 * Real.cos φ / Real.sin φ ^ 3 := by
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv 1 Real.cot =ᶠ[𝓝 φ] fun ψ : ℝ ↦ -1 / Real.sin ψ ^ 2 :=
    Eventually.of_forall fun ψ ↦ by dsimp only; rw [iteratedDeriv_one, deriv_cot, neg_div, one_div]
  rw [hev.deriv_eq]
  refine ((hasDerivAt_const φ (-1 : ℝ)).div ((hasDerivAt_sin φ).fun_pow 2)
    (pow_ne_zero 2 hφ)).deriv.trans ?_
  field_simp [hφ]; ring

/-- Third iterated derivative of `Real.cot` away from `π ℤ`:
`iteratedDeriv 3 Real.cot φ = -2 * (1 + 2 * Real.cos φ ^ 2) / Real.sin φ ^ 4`. -/
theorem iteratedDeriv_cot_three {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    iteratedDeriv 3 Real.cot φ = -2 * (1 + 2 * Real.cos φ ^ 2) / Real.sin φ ^ 4 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have hev : iteratedDeriv 2 Real.cot =ᶠ[𝓝 φ] fun ψ : ℝ ↦ 2 * Real.cos ψ / Real.sin ψ ^ 3 := by
    filter_upwards [isOpen_sin_ne_zero.mem_nhds hφ] with ψ hψ using iteratedDeriv_cot_two hψ
  rw [hev.deriv_eq]
  refine (((hasDerivAt_cos φ).const_mul 2).div ((hasDerivAt_sin φ).fun_pow 3)
    (pow_ne_zero 3 hφ)).deriv.trans ?_
  field_simp [hφ]
  norm_num
  have hsc : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linear_combination cos_sq_add_sin_sq φ
  rw [show Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 by ring, hsc]
  ring

private lemma sin_pi_mul_ne_zero_iff {x : ℝ} :
    Real.sin (Real.pi * x) ≠ 0 ↔ ∀ k : ℤ, x ≠ k := by
  rw [ne_eq, sin_eq_zero_iff, not_exists]
  exact ⟨fun h k hk ↦ h k (by rw [hk]; ring),
    fun h k hk ↦ h k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))⟩

/-- **Higher-order Euler reflection formula for `Real.polygamma`**: for every `m ≥ 1` and
`x ∉ ℤ`,
`ψ^{(m)}(x) + (-1) ^ (m + 1) * ψ^{(m)}(1 - x) = -π ^ (m + 1) * cot^{(m)}(π * x)`. -/
theorem polygamma_reflection {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    Real.polygamma m x + (-1 : ℝ) ^ (m + 1) * Real.polygamma m (1 - x) =
      -Real.pi ^ (m + 1) * iteratedDeriv m Real.cot (Real.pi * x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_one, deriv_cot]
    simp only [zero_add, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul]
    rw [add_comm, Real.polygamma_one_one_sub_add hx, div_pow]; ring
  | succ n ih =>
    let m : ℕ := n + 1
    have hsin : Real.sin (Real.pi * x) ≠ 0 := sin_pi_mul_ne_zero_iff.mpr hx
    have hopen : IsOpen {y : ℝ | Real.sin (Real.pi * y) ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_sin.comp (continuous_const.mul continuous_id))
    have hev : (fun y : ℝ ↦
        Real.polygamma m y + (-1 : ℝ) ^ (m + 1) * Real.polygamma m (1 - y)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ -Real.pi ^ (m + 1) * iteratedDeriv m Real.cot (Real.pi * y) := by
      filter_upwards [hopen.mem_nhds hsin] with y hy using ih (sin_pi_mul_ne_zero_iff.mp hy)
    have hx_nat (k : ℕ) : x + (k : ℝ) ≠ 0 := fun h ↦ hx (-(k : ℤ)) (by push_cast; linarith)
    have h1x_nat (k : ℕ) : 1 - x + (k : ℝ) ≠ 0 :=
      fun h ↦ hx ((k : ℤ) + 1) (by push_cast; linarith)
    have hd_x : HasDerivAt (Real.polygamma m) (Real.polygamma (m + 1) x) x := by
      rw [Real.polygamma_succ]; exact (Real.differentiableAt_polygamma m hx_nat).hasDerivAt
    have hd_1x : HasDerivAt (fun y : ℝ ↦ Real.polygamma m (1 - y))
        (-Real.polygamma (m + 1) (1 - x)) x := by
      have hd_inner : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hd_outer : HasDerivAt (Real.polygamma m) (Real.polygamma (m + 1) (1 - x)) (1 - x) := by
        rw [Real.polygamma_succ]; exact (Real.differentiableAt_polygamma m h1x_nat).hasDerivAt
      exact (hd_outer.comp x hd_inner).congr_deriv (by ring)
    have hd_lhs : HasDerivAt
        (fun y : ℝ ↦ Real.polygamma m y + (-1 : ℝ) ^ (m + 1) * Real.polygamma m (1 - y))
        (Real.polygamma (m + 1) x + (-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (1 - x)) x :=
      (hd_x.add (hd_1x.const_mul ((-1 : ℝ) ^ (m + 1)))).congr_deriv
        (by rw [pow_succ (-1 : ℝ) (m + 1)]; ring)
    have hd_cot : HasDerivAt (iteratedDeriv m Real.cot)
        (iteratedDeriv (m + 1) Real.cot (Real.pi * x)) (Real.pi * x) := by
      have hd := (differentiableAt_iteratedDeriv_cot m hsin).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    have hd_rhs : HasDerivAt
        (fun y : ℝ ↦ -Real.pi ^ (m + 1) * iteratedDeriv m Real.cot (Real.pi * y))
        (-Real.pi ^ (m + 2) * iteratedDeriv (m + 1) Real.cot (Real.pi * x)) x := by
      have hd_mul : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact ((hd_cot.comp x hd_mul).const_mul (-Real.pi ^ (m + 1))).congr_deriv
        (by rw [pow_succ Real.pi (m + 1)]; ring)
    exact (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs

/-- **Odd cotangent derivatives via polygamma reflection**: for `r ≥ 1` and `x ∉ ℤ`,
`cot^{(2 * r - 1)}(π * x) = -π ^ (-2 * r) * (ψ^{(2 * r - 1)}(x) + ψ^{(2 * r - 1)}(1 - x))`. -/
theorem polygamma_odd_reflection {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) =
      -Real.pi ^ (-2 * (r : ℤ)) *
        (Real.polygamma (2 * r - 1) x + Real.polygamma (2 * r - 1) (1 - x)) := by
  have href := polygamma_reflection (by omega : 1 ≤ 2 * r - 1) hx
  rw [show 2 * r - 1 + 1 = 2 * r by omega,
    show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num, one_mul] at href
  have hpi_zpow : Real.pi ^ (-2 * (r : ℤ)) * Real.pi ^ (2 * r) = 1 := by
    rw [show -2 * (r : ℤ) = -((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero)]
  rw [href]
  linear_combination -iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) * hpi_zpow

/-- Strict negativity of all odd derivatives of `Real.cot` on `(0, π)`: for `r ≥ 1` and
`0 < x < 1`, `iteratedDeriv (2 * r - 1) Real.cot (π * x) < 0`. -/
theorem iteratedDeriv_cot_odd_neg {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) < 0 := by
  have hm : 1 ≤ 2 * r - 1 := by omega
  have hsign : (-1 : ℝ) ^ (2 * r - 1 + 1) = 1 := by
    rw [show 2 * r - 1 + 1 = 2 * r by omega, pow_mul]; norm_num
  have hp1 : 0 < Real.polygamma (2 * r - 1) x := by
    simpa [hsign] using Real.neg_one_pow_mul_polygamma_pos hm hx0
  have hp2 : 0 < Real.polygamma (2 * r - 1) (1 - x) := by
    simpa [hsign] using Real.neg_one_pow_mul_polygamma_pos hm (sub_pos.mpr hx1)
  rw [polygamma_odd_reflection hr (not_eq_intCast_of_mem_Ioo hx0 hx1), neg_mul]
  exact neg_lt_zero.mpr (mul_pos (zpow_pos Real.pi_pos _) (add_pos hp1 hp2))

/-- Closed-form Bernoulli value of `ψ^{(2 * r - 1)}(1 / 2)` for `r ≥ 1`. -/
theorem polygamma_odd_one_half {r : ℕ} (hr : 1 ≤ r) :
    Real.polygamma (2 * r - 1) (1 / 2) =
      (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 2) * ((2 : ℝ) ^ (2 * r) - 1) *
        Real.pi ^ (2 * r) * (bernoulli (2 * r) : ℝ) / (r : ℝ) := by
  have hm : 1 ≤ 2 * r - 1 := by omega
  have hm1 : 2 * r - 1 + 1 = 2 * r := by omega
  have hs := Real.hasSum_polygamma_of_pos hm (by norm_num : (0 : ℝ) < 1 / 2)
  have hodd := (Real.hasSum_inv_odd_pow r hr).mul_left
    (((2 * r - 1).factorial : ℝ) * (2 : ℝ) ^ (2 * r))
  have hmatch : Real.polygamma (2 * r - 1) (1 / 2) =
      ((2 * r - 1).factorial : ℝ) * (2 : ℝ) ^ (2 * r) *
        (((4 : ℝ) ^ r - 1) * |(bernoulli (2 * r) : ℝ)| * Real.pi ^ (2 * r) /
          (2 * ((2 * r).factorial : ℝ))) := by
    refine hs.unique (hodd.congr_fun fun k ↦ ?_)
    rw [hm1, show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num, one_mul]
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [show (1 / 2 : ℝ) + (k : ℝ) = (2 * (k : ℝ) + 1) / 2 by ring, div_pow]
    field_simp [hk_pos.ne']
  have hpow2 : (2 : ℝ) ^ (2 * r) = 4 * (2 : ℝ) ^ (2 * r - 2) := by
    rw [show 2 * r = 2 + (2 * r - 2) by omega, pow_add]; norm_num
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hmatch, Real.abs_bernoulli_two_mul r hr, factorial_two_mul_eq hr,
    show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by rw [pow_mul]; norm_num]
  field_simp [hr0, hf0]
  rw [hpow2]; ring

/-- Odd derivatives of `Real.cot` at `π / 2`: for every `r ≥ 1`,
`iteratedDeriv (2 * r - 1) Real.cot (π / 2) =
  (-1) ^ r * 2 ^ (2 * r - 1) * (2 ^ (2 * r) - 1) * B_{2 r} / r`. -/
theorem iteratedDeriv_cot_odd_pi_div_two {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv (2 * r - 1) Real.cot (Real.pi / 2) =
      (-1 : ℝ) ^ r * (2 : ℝ) ^ (2 * r - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
        (bernoulli (2 * r) : ℝ) / (r : ℝ) := by
  have hx_int := not_eq_intCast_of_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [show Real.pi / 2 = Real.pi * (1 / 2) by ring, polygamma_odd_reflection hr hx_int,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, polygamma_odd_one_half hr,
    show -2 * (r : ℤ) = -((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ (2 * r - 1) = 2 * (2 : ℝ) ^ (2 * r - 2) by
      rw [show 2 * r - 1 = 1 + (2 * r - 2) by omega, pow_add, pow_one],
    pow_succ (-1 : ℝ) r]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hr0, pow_ne_zero (2 * r) Real.pi_ne_zero]; ring

private lemma sum_Icc_cos_two_pi_int_div {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    (∑ s ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (a : ℝ) * (s : ℝ) / n)) =
      if (n : ℤ) ∣ a then (n : ℝ) else 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm (s : ℕ) :
        Real.cos (2 * Real.pi * ((n : ℝ) * (q : ℝ)) * (s : ℝ) / n) = 1 := by
      rw [show 2 * Real.pi * ((n : ℝ) * (q : ℝ)) * (s : ℝ) / n =
          ((q * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hn0]]
      exact Real.cos_int_mul_two_pi (q * s)
    push_cast
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega, nsmul_one]
  · have hsin_ne : Real.sin (Real.pi * (a : ℝ) / n) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := sin_eq_zero_iff.mp h0
      have h1 : Real.pi * ((a : ℝ) / n - (q : ℝ)) = 0 := by linear_combination -hq
      have h2 : (a : ℝ) / n - (q : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_left Real.pi_ne_zero
      field_simp [hn0] at h2
      exact hdvd ⟨q, by exact_mod_cast (by linarith : (a : ℝ) = (n : ℝ) * (q : ℝ))⟩
    let θ : ℝ := Real.pi * (a : ℝ) / n
    have hreindex : (∑ s ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (a : ℝ) * (s : ℝ) / n)) =
        ∑ k ∈ Finset.range n, Real.cos (2 * θ * ((k : ℝ) + 1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [show n + 1 - 1 = n by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [θ]; push_cast; congr 1; ring
    rw [hreindex]
    have htel (k : ℕ) : 2 * Real.sin θ * Real.cos (2 * θ * ((k : ℝ) + 1)) =
        Real.sin (θ * (2 * ((k + 1 : ℕ) : ℝ) + 1)) - Real.sin (θ * (2 * (k : ℝ) + 1)) := by
      have hsub := Real.sin_sub_sin (θ * (2 * ((k + 1 : ℕ) : ℝ) + 1)) (θ * (2 * (k : ℝ) + 1))
      rw [show (θ * (2 * ((k + 1 : ℕ) : ℝ) + 1) - θ * (2 * (k : ℝ) + 1)) / 2 = θ by
          push_cast; ring,
        show (θ * (2 * ((k + 1 : ℕ) : ℝ) + 1) + θ * (2 * (k : ℝ) + 1)) / 2 =
          2 * θ * ((k : ℝ) + 1) by push_cast; ring] at hsub
      linarith
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range n, Real.cos (2 * θ * ((k : ℝ) + 1))) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ htel k,
        Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (θ * (2 * (k : ℝ) + 1)))]
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
      rw [show θ * (2 * (n : ℝ) + 1) = θ + (a : ℝ) * (2 * Real.pi) by
        dsimp only [θ]; field_simp [hn0]; ring, Real.sin_add_int_mul_two_pi, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- **Bernoulli-polynomial discrete cosine evaluation of odd cotangent derivatives**: for
`r ≥ 1`, `n ≥ 2`, and `1 ≤ ν < n`,
`iteratedDeriv (2 * r - 1) Real.cot (π * ν / n) =
  (-1) ^ r * (2 * n) ^ (2 * r - 1) / r * ∑ s ∈ Icc 1 n, B_{2 r}(s / n) * cos (2 * π * s * ν / n)`.
-/
theorem iteratedDeriv_cot_odd_eq_sum_bernoulli {r n ν : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hν1 : 1 ≤ ν) (hνn : ν < n) :
    iteratedDeriv (2 * r - 1) Real.cot (Real.pi * (ν : ℝ) / n) =
      (-1 : ℝ) ^ r * (2 * (n : ℝ)) ^ (2 * r - 1) / (r : ℝ) *
        ∑ s ∈ Finset.Icc 1 n,
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval ((s : ℝ) / n) *
            Real.cos (2 * Real.pi * s * ν / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
  have hν_pos : (0 : ℝ) < (ν : ℝ) / n := div_pos (Nat.cast_pos.mpr (by omega : 0 < ν)) hn_pos
  have hν_lt1 : (ν : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hνn)
  have hfourier_s {s : ℕ} (hs : s ∈ Finset.Icc 1 n) :
      HasSum
        (fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * r) *
          (Real.cos (2 * Real.pi * m * ((s : ℝ) / n)) * Real.cos (2 * Real.pi * s * ν / n)))
        (((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r).factorial : ℝ)) *
          ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval ((s : ℝ) / n) *
            Real.cos (2 * Real.pi * s * ν / n))) := by
    have hs_mem : (s : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hs).2)⟩
    have hc := (hasSum_one_div_nat_pow_mul_cos (by omega : r ≠ 0) hs_mem).mul_right
      (Real.cos (2 * Real.pi * s * ν / n))
    rw [show ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r).factorial : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval ((s : ℝ) / n)) *
        Real.cos (2 * Real.pi * s * ν / n) =
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r).factorial : ℝ)) *
          ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval ((s : ℝ) / n) *
            Real.cos (2 * Real.pi * s * ν / n)) by ring] at hc
    exact hc.congr_fun fun m ↦ by ring
  have hsum_lhs := hasSum_sum (s := Finset.Icc 1 n) fun s hs ↦ hfourier_s hs
  rw [← Finset.mul_sum] at hsum_lhs
  have horth (m : ℕ) :
      (∑ s ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * m * ((s : ℝ) / n)) * Real.cos (2 * Real.pi * s * ν / n)) =
        (if (n : ℤ) ∣ ((m : ℤ) - (ν : ℤ)) then (n : ℝ) / 2 else 0) +
          (if (n : ℤ) ∣ ((m : ℤ) + (ν : ℤ)) then (n : ℝ) / 2 else 0) := by
    have hprod (s : ℕ) :
        Real.cos (2 * Real.pi * m * ((s : ℝ) / n)) * Real.cos (2 * Real.pi * s * ν / n) =
          (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) - (ν : ℤ) : ℤ) : ℝ) * s / n) +
            (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) + (ν : ℤ) : ℤ) : ℝ) * s / n) := by
      have hc := Real.cos_add_cos
        (2 * Real.pi * (((m : ℤ) - (ν : ℤ) : ℤ) : ℝ) * s / n)
        (2 * Real.pi * (((m : ℤ) + (ν : ℤ) : ℤ) : ℝ) * s / n)
      rw [show (2 * Real.pi * (((m : ℤ) - (ν : ℤ) : ℤ) : ℝ) * s / n +
            2 * Real.pi * (((m : ℤ) + (ν : ℤ) : ℤ) : ℝ) * s / n) / 2 =
          2 * Real.pi * m * ((s : ℝ) / n) by push_cast; ring,
        show (2 * Real.pi * (((m : ℤ) - (ν : ℤ) : ℤ) : ℝ) * s / n -
            2 * Real.pi * (((m : ℤ) + (ν : ℤ) : ℤ) : ℝ) * s / n) / 2 =
          -(2 * Real.pi * s * ν / n) by push_cast; ring,
        Real.cos_neg] at hc
      linarith
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_cos_two_pi_int_div (by omega : 1 ≤ n)]
    split_ifs <;> ring
  let f₁ : ℕ → ℝ := fun m ↦
    1 / (m : ℝ) ^ (2 * r) * (if (n : ℤ) ∣ ((m : ℤ) - (ν : ℤ)) then (n : ℝ) / 2 else 0)
  let f₂ : ℕ → ℝ := fun m ↦
    1 / (m : ℝ) ^ (2 * r) * (if (n : ℤ) ∣ ((m : ℤ) + (ν : ℤ)) then (n : ℝ) / 2 else 0)
  have hm_poly : 1 ≤ 2 * r - 1 := by omega
  have hm1_poly : 2 * r - 1 + 1 = 2 * r := by omega
  have hsign : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
  have hfac0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₁_sum : HasSum f₁
      ((n : ℝ) / (2 * (n : ℝ) ^ (2 * r) * ((2 * r - 1).factorial : ℝ)) *
        Real.polygamma (2 * r - 1) ((ν : ℝ) / n)) := by
    let g₁ : ℕ → ℕ := fun k ↦ k * n + ν
    have hg₁_inj : Function.Injective g₁ := fun _ _ hab ↦
      Nat.mul_right_cancel (by omega : 0 < n) (Nat.add_right_cancel hab)
    rw [← hg₁_inj.hasSum_iff]
    · refine ((Real.hasSum_polygamma_of_pos hm_poly hν_pos).mul_left
        ((n : ℝ) / (2 * (n : ℝ) ^ (2 * r) * ((2 * r - 1).factorial : ℝ)))).congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply, f₁, g₁]
      have hdvd : (n : ℤ) ∣ (((k * n + ν : ℕ) : ℤ) - (ν : ℤ)) := ⟨k, by push_cast; ring⟩
      simp only [hdvd, ↓reduceIte]
      rw [hm1_poly, hsign, one_mul,
        show ((k * n + ν : ℕ) : ℝ) = (n : ℝ) * ((ν : ℝ) / n + (k : ℝ)) by
          push_cast; field_simp [hn_pos.ne']; ring, mul_pow]
      field_simp [hn_pos.ne', hfac0]
    · intro m hm_not
      dsimp only [f₁]
      split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hq0 : 0 ≤ q := by
          by_contra hq_neg; push Not at hq_neg
          have hqn : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
          omega
        refine absurd ⟨q.toNat, Int.ofNat_inj.mp ?_⟩ hm_not
        dsimp only [g₁]; push_cast; rw [Int.toNat_of_nonneg hq0]; linarith
      · ring
  have hf₂_sum : HasSum f₂
      ((n : ℝ) / (2 * (n : ℝ) ^ (2 * r) * ((2 * r - 1).factorial : ℝ)) *
        Real.polygamma (2 * r - 1) (1 - (ν : ℝ) / n)) := by
    let g₂ : ℕ → ℕ := fun k ↦ k * n + (n - ν)
    have hg₂_inj : Function.Injective g₂ := fun _ _ hab ↦
      Nat.mul_right_cancel (by omega : 0 < n) (Nat.add_right_cancel hab)
    rw [← hg₂_inj.hasSum_iff]
    · refine ((Real.hasSum_polygamma_of_pos hm_poly (sub_pos.mpr hν_lt1)).mul_left
        ((n : ℝ) / (2 * (n : ℝ) ^ (2 * r) * ((2 * r - 1).factorial : ℝ)))).congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply, f₂, g₂]
      have hdvd : (n : ℤ) ∣ (((k * n + (n - ν) : ℕ) : ℤ) + (ν : ℤ)) :=
        ⟨(k : ℤ) + 1, by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hνn.le]; ring⟩
      simp only [hdvd, ↓reduceIte]
      rw [hm1_poly, hsign, one_mul,
        show ((k * n + (n - ν) : ℕ) : ℝ) = (n : ℝ) * ((1 - (ν : ℝ) / n) + (k : ℝ)) by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hνn.le]; field_simp [hn_pos.ne']; ring,
        mul_pow]
      field_simp [hn_pos.ne', hfac0]
    · intro m hm_not
      dsimp only [f₂]
      split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hq1 : 1 ≤ q := by
          by_contra hq0; push Not at hq0
          have hqn : (n : ℤ) * q ≤ 0 := by nlinarith
          omega
        refine absurd ⟨(q - 1).toNat, Int.ofNat_inj.mp ?_⟩ hm_not
        dsimp only [g₂]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hνn.le, Int.toNat_of_nonneg (by omega)]
        linarith
      · ring
  have hsum_rhs : HasSum
      (fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * r) *
        ∑ s ∈ Finset.Icc 1 n,
          Real.cos (2 * Real.pi * m * ((s : ℝ) / n)) * Real.cos (2 * Real.pi * s * ν / n))
      ((n : ℝ) / (2 * (n : ℝ) ^ (2 * r) * ((2 * r - 1).factorial : ℝ)) *
        (Real.polygamma (2 * r - 1) ((ν : ℝ) / n) +
          Real.polygamma (2 * r - 1) (1 - (ν : ℝ) / n))) := by
    rw [mul_add]
    exact (hf₁_sum.add hf₂_sum).congr_fun fun m ↦ by dsimp only [f₁, f₂]; rw [← mul_add, ← horth m]
  have heq := (hsum_lhs.congr_fun fun m ↦ Finset.mul_sum _ _ _).unique hsum_rhs
  have href := polygamma_reflection hm_poly (not_eq_intCast_of_mem_Ioo hν_pos hν_lt1)
  rw [hm1_poly, hsign, one_mul, show Real.pi * ((ν : ℝ) / n) = Real.pi * (ν : ℝ) / n by ring]
    at href
  rw [href] at heq
  set S : ℝ := ∑ s ∈ Finset.Icc 1 n,
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval ((s : ℝ) / n) *
      Real.cos (2 * Real.pi * s * ν / n)
  have hpow_n : (n : ℝ) ^ (2 * r) = (n : ℝ) * (n : ℝ) ^ (2 * r - 1) := by
    conv_lhs => rw [← hm1_poly, pow_succ']
  have hpow_2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
    conv_lhs => rw [← hm1_poly, pow_succ']
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi2r : Real.pi ^ (2 * r) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hn2r1 : (n : ℝ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
  rw [factorial_two_mul_eq hr, mul_pow 2 Real.pi, hpow_2, hpow_n, pow_succ (-1 : ℝ) r] at heq
  rw [mul_pow 2 (n : ℝ)]
  field_simp [hn_pos.ne', hn2r1, hfac0, hr0, hpi2r] at heq ⊢
  linarith

/-! ### Bridge identities and enveloping Fermi–Dirac hyperbolic-Poisson expansion -/

/-- Polygamma reflection sum expressed directly via the `ℤ`-lattice `tsum` (`r ≥ 1`, `x ∉ ℤ`). -/
theorem polygamma_odd_add_reflection_eq_tsum {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ k) :
    Real.polygamma (2 * r - 1) x + Real.polygamma (2 * r - 1) (1 - x) =
      ((2 * r - 1).factorial : ℝ) * ∑' k : ℤ, 1 / (x + (k : ℝ)) ^ (2 * r) := by
  rw [(hasSum_one_div_add_intCast_pow hx hr).tsum_eq]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r - 1))]

/-- Direct bridge from the `2 * π`-scaled `ℤ`-lattice series to the odd cotangent derivative
`iteratedDeriv (2 * r - 1) Real.cot (π * x)` (`r ≥ 1`, `x ∉ ℤ`). -/
theorem tsum_two_div_two_pi_add_pow_eq_cotDeriv {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ k) :
    (∑' k : ℤ, 2 / (2 * Real.pi * x + 2 * Real.pi * (k : ℝ)) ^ (2 * r)) =
      -2 / ((2 * r - 1).factorial : ℝ) * (2 : ℝ) ^ (-2 * (r : ℤ)) *
        iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) := by
  have hs := (hasSum_one_div_add_intCast_pow hx hr).mul_left (2 / (2 * Real.pi) ^ (2 * r))
  have htsum : (∑' k : ℤ, 2 / (2 * Real.pi * x + 2 * Real.pi * (k : ℝ)) ^ (2 * r)) =
      2 / (2 * Real.pi) ^ (2 * r) *
        ((Real.polygamma (2 * r - 1) x + Real.polygamma (2 * r - 1) (1 - x)) /
          ((2 * r - 1).factorial : ℝ)) := by
    refine (hs.congr_fun fun k ↦ ?_).tsum_eq
    rw [div_mul_div_comm, mul_one,
      show 2 * Real.pi * x + 2 * Real.pi * (k : ℝ) = (2 * Real.pi) * (x + (k : ℝ)) by ring,
      mul_pow]
  have href := polygamma_reflection (by omega : 1 ≤ 2 * r - 1) hx
  rw [show 2 * r - 1 + 1 = 2 * r by omega,
    show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num, one_mul] at href
  rw [htsum, href, mul_pow 2 Real.pi,
    show -2 * (r : ℤ) = -((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (2 * r) Real.pi_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r - 1))]

/-- Evaluation of the `r`-th term in the Fermi–Dirac hyperbolic-Poisson integral (`r ≥ 1`, `c > 0`,
`x ∉ ℤ`). -/
theorem integral_div_exp_add_one_mul_sinh_term {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c)
    {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    -(2 * c / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) *
            ∑' k : ℤ, 2 / (2 * Real.pi * x + 2 * Real.pi * (k : ℝ)) ^ (2 * r)) /
            (Real.exp (c * t) + 1) =
      2 * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
        (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * c ^ (2 * r - 1)) *
        iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) := by
  have hpull : ∫ t in Ioi (0 : ℝ),
        ((-1 : ℝ) ^ (r - 1) * t ^ (2 * r - 1) *
          ∑' k : ℤ, 2 / (2 * Real.pi * x + 2 * Real.pi * (k : ℝ)) ^ (2 * r)) /
          (Real.exp (c * t) + 1) =
      ((-1 : ℝ) ^ (r - 1) *
        ∑' k : ℤ, 2 / (2 * Real.pi * x + 2 * Real.pi * (k : ℝ)) ^ (2 * r)) *
        ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp (c * t) + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hpull, integral_pow_div_exp_add_one hr hc, tsum_two_div_two_pi_add_pow_eq_cotDeriv hr hx]
  have hsign : (-1 : ℝ) ^ (r - 1) = (-1 : ℝ) ^ (r + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp [pow_add]
  have hs2 : ((-1 : ℝ) ^ (r + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpow_pi : Real.pi ^ (2 * r) = Real.pi * Real.pi ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = 2 * r - 1 + 1 by omega, pow_succ']
  have hpow_c : c ^ (2 * r) = c * c ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = 2 * r - 1 + 1 by omega, pow_succ']
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc2r1 : c ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hc.ne'
  rw [hsign, mul_pow 2 Real.pi, show -2 * (r : ℤ) = -((2 * r : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, factorial_two_mul_eq hr, hpow_pi, hpow_c]
  field_simp [Real.pi_ne_zero, hc.ne', hc2r1, hr0, hf0]
  rw [hs2]; ring

/-- Integrability of `(sinh t / (cosh t - cos θ)) / (exp (c * t) + 1)` on `(0, ∞)` for `c > 0` and
`θ ∈ (0, 2 * π)`. -/
theorem integrableOn_sinh_div_cosh_sub_cos_div_exp_add_one_Ioi {c : ℝ} (hc : 0 < c)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.sinh t / (Real.cosh t - Real.cos θ)) / (Real.exp (c * t) + 1))
      (Set.Ioi 0) := by
  let C₀ : ℝ := ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ 2
  have hmaj := (integrableOn_pow_div_exp_add_one_Ioi hc (le_refl 1)).const_mul C₀
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.sinh t / (Real.cosh t - Real.cos θ)) / (Real.exp (c * t) + 1))
      (volume.restrict (Ioi 0)) :=
    ((continuous_sinh.continuousOn.div
      ((continuous_cosh.sub continuous_const).continuousOn)
      fun _ ht ↦ (cosh_sub_cos_pos ht θ).ne').div
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn)
      fun t _ ↦ (add_pos (Real.exp_pos (c * t)) one_pos).ne').aestronglyMeasurable measurableSet_Ioi
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpos := sinh_div_cosh_sub_cos_rem_pos 0 ht hθ
  have hlt := sinh_div_cosh_sub_cos_rem_lt 0 ht hθ
  simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero, zero_add,
    mul_one] at hpos hlt
  rw [Real.norm_of_nonneg (div_nonneg hpos.le (by positivity)), pow_one, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith [show t ^ 1 * C₀ = C₀ * t by ring]) (by positivity)

/-- **Enveloping asymptotic expansion of the Fermi–Dirac hyperbolic-Poisson integral**: for every
`N ≥ 1`, `c > 0`, and `x ∈ (0, 1)`, there exists `λ ∈ (0, 1)` expressing
`-(2 * c / π) * ∫_{t > 0} (sinh t / (cosh t - cos (2 * π * x))) / (exp (c * t) + 1) dt` as the
`(N - 1)`-term odd-cotangent Bernoulli sum plus `λ` times the `N`-th term. -/
theorem exists_fermiDirac_sinh_div_cosh_sub_cos_expansion {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      -(2 * c / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            (Real.sinh t / (Real.cosh t - Real.cos (2 * Real.pi * x))) /
              (Real.exp (c * t) + 1) =
        2 * ∑ r ∈ Finset.Ico 1 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
              (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * c ^ (2 * r - 1)) *
              iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) +
          2 * lam *
            ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * Real.pi ^ (2 * N - 1) *
              (bernoulli (2 * N) : ℝ) / (((2 * N).factorial : ℝ) * c ^ (2 * N - 1)) *
              iteratedDeriv (2 * N - 1) Real.cot (Real.pi * x)) := by
  let M : ℕ := N - 1
  have hMN : M + 1 = N := by omega
  let θ : ℝ := 2 * Real.pi * x
  have hθ : θ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨mul_pos (mul_pos two_pos Real.pi_pos) hx.1, by nlinarith [Real.pi_pos, hx.2]⟩
  have hx_int := not_eq_intCast_of_mem_Ioo hx.1 hx.2
  let coeff : ℕ → ℝ := fun j ↦ ∑' k : ℤ, 2 / (θ + 2 * Real.pi * (k : ℝ)) ^ (2 * (j + 1))
  let rem : ℝ → ℝ := fun t ↦
    Real.sinh t / (Real.cosh t - Real.cos θ) -
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j
  have hint_sinh := integrableOn_sinh_div_cosh_sub_cos_div_exp_add_one_Ioi hc hθ
  have hint_j (j : ℕ) : IntegrableOn
      (fun t : ℝ ↦ ((-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) / (Real.exp (c * t) + 1))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_div_exp_add_one_Ioi hc
      (by omega : 1 ≤ 2 * j + 1)).const_mul ((-1 : ℝ) ^ j * coeff j))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) /
        (Real.exp (c * t) + 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum _ fun j _ ↦ hint_j j)
      (fun _ _ ↦ (Finset.sum_div _ _ _).symm) measurableSet_Ioi
  have hint_rem : IntegrableOn (fun t : ℝ ↦ rem t / (Real.exp (c * t) + 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_sinh.sub hint_sum)
      (fun t _ ↦ (sub_div _ _ _).symm) measurableSet_Ioi
  have hint_top : IntegrableOn
      (fun t : ℝ ↦ (t ^ (2 * M + 1) * coeff M) / (Real.exp (c * t) + 1)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_div_exp_add_one_Ioi hc
      (by omega : 1 ≤ 2 * M + 1)).const_mul (coeff M))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hrem_int_pos : 0 < (-1 : ℝ) ^ M * ∫ t in Ioi (0 : ℝ), rem t / (Real.exp (c * t) + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_Ioi_pos (hint_rem.const_mul _) fun t (ht : 0 < t) ↦ ?_
    rw [← mul_div_assoc]
    exact div_pos (sinh_div_cosh_sub_cos_rem_pos M ht hθ) (by positivity)
  have hrem_int_lt :
      (-1 : ℝ) ^ M * ∫ t in Ioi (0 : ℝ), rem t / (Real.exp (c * t) + 1) <
        ∫ t in Ioi (0 : ℝ), (t ^ (2 * M + 1) * coeff M) / (Real.exp (c * t) + 1) := by
    rw [← sub_pos, ← integral_const_mul, ← integral_sub hint_top (hint_rem.const_mul _)]
    refine setIntegral_Ioi_pos (hint_top.sub (hint_rem.const_mul _)) fun t (ht : 0 < t) ↦ ?_
    rw [← mul_div_assoc, ← sub_div]
    exact div_pos (sub_pos.mpr (sinh_div_cosh_sub_cos_rem_lt M ht hθ)) (by positivity)
  let I_rem : ℝ := (-1 : ℝ) ^ M * ∫ t in Ioi (0 : ℝ), rem t / (Real.exp (c * t) + 1)
  let I_top : ℝ := ∫ t in Ioi (0 : ℝ), (t ^ (2 * M + 1) * coeff M) / (Real.exp (c * t) + 1)
  have hI_top_pos : 0 < I_top := lt_trans hrem_int_pos hrem_int_lt
  refine ⟨I_rem / I_top, ⟨div_pos hrem_int_pos hI_top_pos, (div_lt_one hI_top_pos).mpr hrem_int_lt⟩,
    ?_⟩
  have hsplit : ∫ t in Ioi (0 : ℝ),
        (Real.sinh t / (Real.cosh t - Real.cos θ)) / (Real.exp (c * t) + 1) =
      (∑ j ∈ Finset.range M,
          ∫ t in Ioi (0 : ℝ),
            ((-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) / (Real.exp (c * t) + 1)) +
        (-1 : ℝ) ^ M * I_rem := by
    have h1 : ∫ t in Ioi (0 : ℝ), rem t / (Real.exp (c * t) + 1) =
        (∫ t in Ioi (0 : ℝ),
          (Real.sinh t / (Real.cosh t - Real.cos θ)) / (Real.exp (c * t) + 1)) -
          ∫ t in Ioi (0 : ℝ),
            (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) /
              (Real.exp (c * t) + 1) := by
      rw [← integral_sub hint_sinh hint_sum]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ sub_div _ _ _
    have h2 : ∫ t in Ioi (0 : ℝ),
          (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) /
            (Real.exp (c * t) + 1) =
        ∑ j ∈ Finset.range M,
          ∫ t in Ioi (0 : ℝ),
            ((-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) / (Real.exp (c * t) + 1) := by
      simp_rw [Finset.sum_div]; exact integral_finsetSum _ fun j _ ↦ hint_j j
    have h3 : (-1 : ℝ) ^ M * I_rem = ∫ t in Ioi (0 : ℝ), rem t / (Real.exp (c * t) + 1) := by
      dsimp only [I_rem]; rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    linarith
  have hterm_eval (j : ℕ) :
      -(2 * c / Real.pi) *
          ∫ t in Ioi (0 : ℝ),
            ((-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) / (Real.exp (c * t) + 1) =
        2 * ((1 - (2 : ℝ) ^ (1 - 2 * (((j + 1 : ℕ) : ℤ)))) * Real.pi ^ (2 * (j + 1) - 1) *
          (bernoulli (2 * (j + 1)) : ℝ) /
          (((2 * (j + 1)).factorial : ℝ) * c ^ (2 * (j + 1) - 1)) *
          iteratedDeriv (2 * (j + 1) - 1) Real.cot (Real.pi * x)) := by
    have hev := integral_div_exp_add_one_mul_sinh_term
      (r := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hc hx_int
    simp only [Nat.add_sub_cancel, show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hev ⊢
    rw [show 2 * ((1 - (2 : ℝ) ^ (1 - 2 * (((j + 1 : ℕ) : ℤ)))) * Real.pi ^ (2 * j + 1) *
          (bernoulli (2 * (j + 1)) : ℝ) / (((2 * (j + 1)).factorial : ℝ) * c ^ (2 * j + 1)) *
          iteratedDeriv (2 * j + 1) Real.cot (Real.pi * x)) =
        2 * (1 - (2 : ℝ) ^ (1 - 2 * (((j + 1 : ℕ) : ℤ)))) * Real.pi ^ (2 * j + 1) *
          (bernoulli (2 * (j + 1)) : ℝ) / (((2 * (j + 1)).factorial : ℝ) * c ^ (2 * j + 1)) *
          iteratedDeriv (2 * j + 1) Real.cot (Real.pi * x) by ring]
    exact hev
  rw [hsplit, mul_add, Finset.mul_sum]
  have hsum_eq :
      (∑ j ∈ Finset.range M,
          -(2 * c / Real.pi) *
            ∫ t in Ioi (0 : ℝ),
              ((-1 : ℝ) ^ j * t ^ (2 * j + 1) * coeff j) / (Real.exp (c * t) + 1)) =
        2 * ∑ r ∈ Finset.Ico 1 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
              (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * c ^ (2 * r - 1)) *
              iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) := by
    rw [Finset.mul_sum, show N = 1 + M by omega, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm_eval j, show 1 + j = j + 1 by omega]
  have hrem_eq :
      -(2 * c / Real.pi) * ((-1 : ℝ) ^ M * I_rem) =
        2 * (I_rem / I_top) *
          ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * Real.pi ^ (2 * N - 1) *
            (bernoulli (2 * N) : ℝ) / (((2 * N).factorial : ℝ) * c ^ (2 * N - 1)) *
            iteratedDeriv (2 * N - 1) Real.cot (Real.pi * x)) := by
    have htopM := hterm_eval M
    have hpullM : ∫ t in Ioi (0 : ℝ),
          ((-1 : ℝ) ^ M * t ^ (2 * M + 1) * coeff M) / (Real.exp (c * t) + 1) =
        (-1 : ℝ) ^ M * I_top := by
      dsimp only [I_top]
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hpullM, hMN] at htopM
    calc
      -(2 * c / Real.pi) * ((-1 : ℝ) ^ M * I_rem)
        = (I_rem / I_top) * (-(2 * c / Real.pi) * ((-1 : ℝ) ^ M * I_top)) := by
            field_simp [hI_top_pos.ne']
      _ = 2 * (I_rem / I_top) *
          ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * Real.pi ^ (2 * N - 1) *
            (bernoulli (2 * N) : ℝ) / (((2 * N).factorial : ℝ) * c ^ (2 * N - 1)) *
            iteratedDeriv (2 * N - 1) Real.cot (Real.pi * x)) := by
            rw [htopM]; ring
  rw [hsum_eq, hrem_eq]

end Real
