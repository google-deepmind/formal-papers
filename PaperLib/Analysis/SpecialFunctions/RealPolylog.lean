module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import PaperLib.Analysis.Asymptotics.ExpansiveSeries
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Real Polylogarithms, Radial Calculus, Bose–Einstein Integrals, and Asymptotics

This module develops the real-weight, real-argument polylogarithm
`Real.polylog s z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ s)`, establishing its convergence
regimes, bridges to `Complex.polylog` and `riemannZeta`, positivity, monotonicity, continuity,
Borel measurability, Euler derivative recurrence, radial integral identities, closed forms at
weights `s ∈ {1, 0, -1, -2, -3}` and special values at `z = 1 / 2`, boundary limits at `z = 1⁻`
and range on `Ioo 0 1`, the Bose–Einstein integral representation on `Ioi 0`, and unit-argument
and large-weight asymptotics.

## Main declarations

- `Real.polylog`, `Real.polylog_def`, `Real.polylog_zero`, `Real.summable_abs_polylog_term`,
  `Real.summable_polylog_term`, `Real.hasSum_polylog`, `Real.summable_polylog_term_one_iff`,
  `Real.summable_polylog_term_iff_of_mem_Icc`: series definition and convergence criteria.
- `Real.ofReal_polylog`, `Real.polylog_eq_re_complexPolylog`,
  `Real.polylog_one_right_eq_re_riemannZeta`: bridges to `Complex.polylog` and `riemannZeta`.
- `Real.polylog_nonneg_of_nonneg`, `Real.polylog_pos`, `Real.strictMonoOn_polylog`,
  `Real.strictMonoOn_polylog_Icc`, `Real.strictAnti_polylog_left`,
  `Real.continuousOn_polylog_Ioo`, `Real.continuousOn_polylog_Ico`,
  `Real.continuousOn_polylog_Icc`, `Real.measurable_polylog`: positivity, monotonicity,
  continuity, and Borel measurability.
- `Real.hasDerivAt_polylog_zero`, `Real.hasDerivAt_polylog`, `Real.mul_deriv_polylog`,
  `Real.tendsto_polylog_div_self_nhdsNE_zero`, `Real.intervalIntegrable_polylog_div_self`,
  `Real.intervalIntegral_polylog_div_self`, `Real.intervalIntegral_polylog`: Euler derivative
  recurrence and radial integrals.
- `Real.polylog_one_eq`, `Real.polylog_zero_weight_eq`, `Real.polylog_neg_one_eq`,
  `Real.polylog_neg_two_eq`, `Real.polylog_neg_three_eq`, `Real.polylog_one_half`,
  `Real.polylog_two_half`, `Real.polylog_neg_three_half`: closed forms and midpoint values.
- `Real.tendsto_polylog_nhdsLT_one_of_one_lt`, `Real.tendsto_polylog_nhdsLT_one_of_le_one`,
  `Real.tendsto_ereal_polylog_nhdsLT_one`, `Real.image_polylog_Ioo_of_one_lt`,
  `Real.image_polylog_Ioo_of_le_one`: left-hand boundary limits at `1` and range on `(0, 1)`.
- `Real.integrableOn_boseEinsteinPolylogKernel`,
  `Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi`,
  `Real.integrableOn_boseEinsteinZetaKernel_iff`: Bose–Einstein integral representation and
  unit-fugacity integrability criterion.
- `Real.isEquivalent_polylog_nhdsLT_one`, `Real.isEquivalent_polylog_one_sub_nhdsGT_zero`,
  `Real.tendsto_polylog_atTop`, `Real.isEquivalent_polylog_atBot`: singular asymptotics near
  `z = 1⁻` and large-weight asymptotics as `s → ±∞`.

## References

* Matthew Roughan, *A new non-negative distribution with both finite and infinite support*,
  arXiv:2012.06019 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Real

/-! ### 1. Definition and Series Convergence Regimes -/

/-- The real-weight polylogarithm `Li_s(z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1 : ℝ) ^ s`,
convergent on `|z| < 1` (and at `|z| = 1` when `1 < s`) and totalized to `0` where divergent. -/
@[pp_nodot]
noncomputable def polylog (s z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ s)

/-- Definitional unfolding of `Real.polylog`. -/
theorem polylog_def (s z : ℝ) :
    polylog s z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ s) := rfl

/-- Every real-weight polylogarithm vanishes at zero. -/
@[simp, grind =]
theorem polylog_zero (s : ℝ) : polylog s 0 = 0 := by simp [polylog_def]

private lemma ofReal_polylog_term (s z : ℝ) (n : ℕ) :
    ((z ^ (n + 1) / ((n + 1 : ℝ) ^ s) : ℝ) : ℂ) =
      (z : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (s : ℂ)) := by
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_cpow hn]; push_cast; rfl

/-- Absolute summability of the defining series of `Real.polylog` on `|z| < 1`. -/
theorem summable_abs_polylog_term (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ |z ^ (n + 1) / ((n + 1 : ℝ) ^ s)|) := by
  refine (Complex.summable_norm_polylog_term (s : ℂ) (w := (z : ℂ))
    (by simpa [Complex.norm_real] using hz)).congr fun n ↦ ?_
  rw [← ofReal_polylog_term, Complex.norm_real, Real.norm_eq_abs]

/-- Summability of the defining series of `Real.polylog` on `|z| < 1`. -/
theorem summable_polylog_term (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) :=
  (summable_abs_polylog_term s hz).of_abs

/-- On `|z| < 1`, the defining series of `Real.polylog` sums to `polylog s z`. -/
theorem hasSum_polylog (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) (polylog s z) :=
  polylog_def s z ▸ (summable_polylog_term s hz).hasSum

/-- At `z = 1`, the defining series of `Real.polylog s 1` is summable if and only if `1 < s`. -/
theorem summable_polylog_term_one_iff (s : ℝ) :
    Summable (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)) ↔ 1 < s := by
  have hcongr : (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)) =
      fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
    ext n; simp [one_div]
  rw [hcongr, summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) 1,
    Real.summable_nat_rpow_inv]

/-- For `z ∈ [0, 1]`, the defining series of `Real.polylog s z` is summable if and only if
`z < 1` or `1 < s`. -/
theorem summable_polylog_term_iff_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc 0 1) (s : ℝ) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) ↔ z < 1 ∨ 1 < s := by
  rcases lt_or_eq_of_le hz.2 with hlt | rfl
  · exact iff_of_true (summable_polylog_term s (by rwa [abs_of_nonneg hz.1])) (Or.inl hlt)
  · exact ⟨fun h ↦ Or.inr ((summable_polylog_term_one_iff s).mp h),
      fun h ↦ (summable_polylog_term_one_iff s).mpr (h.resolve_left (lt_irrefl 1))⟩

/-! ### 2. Complex and Riemann Zeta Bridges -/

/-- On `|z| < 1`, embedding `Real.polylog s z` into `ℂ` yields `Complex.polylog s z`. -/
theorem ofReal_polylog (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    ((polylog s z : ℝ) : ℂ) = Complex.polylog (s : ℂ) (z : ℂ) := by
  have h1 : HasSum (fun n : ℕ ↦ (z : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (s : ℂ)))
      ((polylog s z : ℝ) : ℂ) := by
    refine (Complex.ofRealCLM.hasSum (hasSum_polylog s hz)).congr_fun fun n ↦ ?_
    simpa using (ofReal_polylog_term s z n).symm
  exact h1.unique (Complex.hasSum_polylog (s : ℂ) (by simpa [Complex.norm_real] using hz))

/-- On `|z| < 1`, `Real.polylog s z` equals the real part of `Complex.polylog s z`. -/
theorem polylog_eq_re_complexPolylog (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    polylog s z = (Complex.polylog (s : ℂ) (z : ℂ)).re := by
  rw [← ofReal_polylog s hz, Complex.ofReal_re]

/-- For `1 < s`, evaluating `Real.polylog s` at `1` yields `(riemannZeta s).re`. -/
theorem polylog_one_right_eq_re_riemannZeta {s : ℝ} (hs : 1 < s) :
    polylog s 1 = (riemannZeta (s : ℂ)).re := by
  rw [← Asymptotics.tsum_pnat_rpow_inv_eq_riemannZeta_re hs,
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ ((k : ℝ) ^ s)⁻¹), polylog_def]
  refine tsum_congr fun n ↦ ?_
  simp [one_div]

/-! ### 3. Positivity, Monotonicity, Continuity, and Measurability -/

/-- For nonnegative arguments `0 ≤ z`, `Real.polylog s z` is nonnegative. -/
theorem polylog_nonneg_of_nonneg (s : ℝ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ polylog s z := by
  rw [polylog_def]
  exact tsum_nonneg fun n ↦ by positivity

/-- On `(0, 1)`, `Real.polylog s z` is strictly positive for every real weight `s`. -/
theorem polylog_pos (s : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) : 0 < polylog s z := by
  have hz0 : 0 < z := hz.1
  rw [polylog_def]
  have hs := summable_polylog_term s (by rw [abs_of_pos hz0]; exact hz.2)
  exact hs.tsum_pos (fun n ↦ by positivity) 0 (by simpa using hz0)

/-- For every real weight `s`, `Real.polylog s` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_polylog (s : ℝ) : StrictMonoOn (polylog s) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [polylog_def, polylog_def]
  have hsx := summable_polylog_term s (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hsy := summable_polylog_term s (by rw [abs_of_nonneg hy.1]; exact hy.2)
  refine hsx.tsum_lt_tsum (i := 0) (fun n ↦ ?_) (by simpa using hxy) hsy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (n + 1)) (by positivity)

/-- For `1 < s`, `Real.polylog s` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_polylog_Icc {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (polylog s) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [polylog_def, polylog_def]
  have hsx := (summable_polylog_term_iff_of_mem_Icc hx s).mpr (Or.inr hs)
  have hsy := (summable_polylog_term_iff_of_mem_Icc hy s).mpr (Or.inr hs)
  refine hsx.tsum_lt_tsum (i := 0) (fun n ↦ ?_) (by simpa using hxy) hsy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (n + 1)) (by positivity)

/-- For fixed `z ∈ (0, 1)`, `s ↦ Real.polylog s z` is strictly decreasing on `ℝ`. -/
theorem strictAnti_polylog_left {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    StrictAnti (fun s : ℝ ↦ polylog s z) := by
  intro s₁ s₂ hs
  dsimp only
  rw [polylog_def, polylog_def]
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hs₂ := summable_polylog_term s₂ hz_abs
  have hs₁ := summable_polylog_term s₁ hz_abs
  refine hs₂.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hs₁
  · have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    exact div_le_div_of_nonneg_left (pow_nonneg hz.1.le _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 hs.le)
  · have h2 : (2 : ℝ) ^ s₁ < (2 : ℝ) ^ s₂ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa [one_add_one_eq_two] using
      div_lt_div_of_pos_left (pow_pos hz.1 2) (by positivity) h2

private noncomputable def polylogSlope (s z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / ((n + 1 : ℝ) ^ s)

private lemma polylogSlope_zero (s : ℝ) : polylogSlope s 0 = 1 := by
  rw [polylogSlope, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma mul_polylogSlope_eq (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    z * polylogSlope s z = polylog s z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hs : Summable (fun n : ℕ ↦ z ^ n / ((n + 1 : ℝ) ^ s)) := by
      refine ((summable_polylog_term s hz).mul_left z⁻¹).congr fun n ↦ ?_
      rw [pow_succ', mul_div_assoc', inv_mul_cancel_left₀ hz0]
    rw [polylogSlope, ← hs.tsum_mul_left, polylog_def]
    refine tsum_congr fun n ↦ ?_
    rw [mul_div_assoc', ← pow_succ']

private lemma continuousOn_polylogSlope_Ioo (s : ℝ) :
    ContinuousOn (polylogSlope s) (Set.Ioo (-1) 1) := by
  refine continuousOn_of_forall_continuousAt fun z₀ hz₀ ↦ ?_
  have hz₀_abs : |z₀| < 1 := abs_lt.mpr hz₀
  let r : ℝ := (|z₀| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hz₀_lt_r : |z₀| < r := by dsimp only [r]; linarith
  have hmaj : Summable (fun n : ℕ ↦ r⁻¹ * |r ^ (n + 1) / ((n + 1 : ℝ) ^ s)|) :=
    (summable_abs_polylog_term s (z := r) (by rwa [abs_of_pos hr0])).mul_left r⁻¹
  have hcont : ContinuousOn (polylogSlope s) (Metric.closedBall 0 r) := by
    refine continuousOn_tsum (fun n ↦ ((continuous_pow n).div_const _).continuousOn)
      hmaj fun n z hz ↦ ?_
    have hz_le : |z| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hz
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hr0, pow_succ',
      ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz_le n) (by positivity)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simpa [Metric.mem_ball, Real.dist_eq] using hz₀_lt_r))

/-- For every real weight `s`, `Real.polylog s` is continuous on `(-1, 1)`. -/
theorem continuousOn_polylog_Ioo (s : ℝ) : ContinuousOn (polylog s) (Set.Ioo (-1) 1) :=
  (continuousOn_id.mul (continuousOn_polylogSlope_Ioo s)).congr fun _ hz ↦
    (mul_polylogSlope_eq s (abs_lt.mpr hz)).symm

/-- For every real weight `s`, `Real.polylog s` is continuous on `[0, 1)`. -/
theorem continuousOn_polylog_Ico (s : ℝ) : ContinuousOn (polylog s) (Set.Ico 0 1) :=
  (continuousOn_polylog_Ioo s).mono (Ico_subset_Ioo_left (by norm_num))

/-- For `1 < s`, `Real.polylog s` is continuous on `[0, 1]`. -/
theorem continuousOn_polylog_Icc {s : ℝ} (hs : 1 < s) :
    ContinuousOn (polylog s) (Set.Icc 0 1) := by
  rw [funext (polylog_def s)]
  refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
    ((summable_polylog_term_one_iff s).mpr hs) fun n z hz ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hz.1,
    abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ s)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 (n + 1)) (by positivity)

/-- For every real weight `s`, `Real.polylog s` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_polylog (s : ℝ) : Measurable (polylog s) := by
  rw [funext (polylog_def s)]
  exact Measurable.tsum fun n ↦ by fun_prop

/-! ### 4. Calculus and Radial Integration -/

/-- At `z = 0`, `Real.polylog s` has derivative `1` for every real weight `s`. -/
theorem hasDerivAt_polylog_zero (s : ℝ) : HasDerivAt (polylog s) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (polylogSlope s) 0 :=
    (continuousOn_polylogSlope_Ioo s).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hlim : Tendsto (polylogSlope s) (𝓝[≠] 0) (𝓝 1) := by
    simpa [polylogSlope_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with x hx hx0
  simp only [zero_add, polylog_zero, sub_zero, smul_eq_mul]
  rw [← mul_polylogSlope_eq s (abs_lt.mpr hx), inv_mul_cancel_left₀ hx0]

/-- Differentiation of `Real.polylog s` away from `0` on `(-1, 1)`:
`d/dz Li_s(z) = Li_{s - 1}(z) / z`. -/
theorem hasDerivAt_polylog (s : ℝ) {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasDerivAt (polylog s) (polylog (s - 1) z / z) z := by
  have hcd := Complex.hasDerivAt_polylog (s : ℂ) (w := (z : ℂ))
    (by simpa [Complex.norm_real] using hz) (Complex.ofReal_ne_zero.mpr hz0)
  have hcomp := hcd.real_of_complex
  have hval : ((Complex.polylog ((s : ℂ) - 1) (z : ℂ) / (z : ℂ)).re) = polylog (s - 1) z / z := by
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_polylog (s - 1) hz,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with x hx
  exact polylog_eq_re_complexPolylog s (abs_lt.mpr hx)

/-- Euler derivative recurrence on `(-1, 1)`: `z * deriv (polylog s) z = polylog (s - 1) z`. -/
theorem mul_deriv_polylog (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    z * deriv (polylog s) z = polylog (s - 1) z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [(hasDerivAt_polylog s hz hz0).deriv, mul_div_cancel₀ _ hz0]

/-- Punctured-origin radial quotient limit: `polylog s x / x → 1` as `x → 0`, `x ≠ 0`. -/
theorem tendsto_polylog_div_self_nhdsNE_zero (s : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ polylog s x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_polylog_zero s)
  refine h.congr fun x ↦ ?_
  simp [div_eq_inv_mul]

/-- For `z ∈ [0, 1)`, the radial quotient `t ↦ polylog s t / t` is integrable on `0..z`. -/
theorem intervalIntegrable_polylog_div_self (s : ℝ) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ polylog s t / t) MeasureTheory.volume 0 z := by
  have hcont : ContinuousOn (polylogSlope s) (Set.uIcc 0 z) := by
    rw [Set.uIcc_of_le hz.1]
    exact (continuousOn_polylogSlope_Ioo s).mono fun t ht ↦
      ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hz.2⟩
  refine hcont.intervalIntegrable.congr ?_
  intro t ht
  rw [Set.uIoc_of_le hz.1] at ht
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact lt_of_le_of_lt ht.2 hz.2
  dsimp only
  rw [← mul_polylogSlope_eq s ht_abs, mul_div_cancel_left₀ _ ht.1.ne']

/-- Radial integration increases the weight of `Real.polylog` by one on `[0, 1)`:
`∫ t in 0..z, polylog s t / t = polylog (s + 1) z`. -/
theorem intervalIntegral_polylog_div_self (s : ℝ) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    (∫ t in (0 : ℝ)..z, polylog s t / t) = polylog (s + 1) z := by
  have hcont : ContinuousOn (polylog (s + 1)) (Set.Icc 0 z) :=
    (continuousOn_polylog_Ico (s + 1)).mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hz.2⟩
  have hderiv : ∀ t ∈ Set.Ioo 0 z, HasDerivAt (polylog (s + 1)) (polylog s t / t) t := by
    intro t ht
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact lt_trans ht.2 hz.2
    simpa [add_sub_cancel_right] using hasDerivAt_polylog (s + 1) ht_abs ht.1.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hcont hderiv
    (intervalIntegrable_polylog_div_self s hz), polylog_zero, sub_zero]

/-- Termwise definite integral of `Real.polylog s` on `[0, T]` for `T ∈ [0, 1)`. -/
theorem intervalIntegral_polylog (s : ℝ) {T : ℝ} (hT : T ∈ Set.Ico 0 1) :
    (∫ x in (0 : ℝ)..T, polylog s x) =
      ∑' n : ℕ, T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  let F : ℕ → ℝ → ℝ := fun n x ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ s)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    ((continuous_pow (n + 1)).div_const _).integrableOn_Ioc
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ = T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
    intro n
    dsimp only [μ, F]
    rw [← intervalIntegral.integral_of_le hT.1, intervalIntegral.integral_div, integral_pow]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [zero_pow (by positivity), sub_zero, div_div]
    ring
  have hnorm : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ = T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
    intro n
    rw [← hterm n]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hx.1.le _) (by positivity))]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) := by
    simp_rw [hnorm]
    have hmaj : Summable (fun n : ℕ ↦ T * (T ^ (n + 1) / ((n + 1 : ℝ) ^ s))) :=
      (summable_polylog_term s (by rw [abs_of_nonneg hT.1]; exact hT.2)).mul_left T
    refine hmaj.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hT.1 _) (by positivity)) fun n ↦ ?_
    have hn2 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    rw [show T ^ (n + 2) = T * T ^ (n + 1) by rw [pow_succ'], mul_div_assoc']
    exact div_le_div_of_nonneg_left (mul_nonneg hT.1 (pow_nonneg hT.1 _)) (by positivity)
      (le_mul_of_one_le_right (by positivity) hn2)
  have hmain := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hterm] at hmain
  rw [hmain.tsum_eq, intervalIntegral.integral_of_le hT.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ polylog_def s x

/-! ### 5. Closed Forms and Special Midpoint Values -/

/-- On `(-1, 1)`, weight-one `Real.polylog` equals `-Real.log (1 - z)`. -/
theorem polylog_one_eq {z : ℝ} (hz : |z| < 1) : polylog 1 z = -Real.log (1 - z) := by
  have hz1 : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  rw [polylog_eq_re_complexPolylog 1 hz, Complex.ofReal_one,
    Complex.polylog_one_eq (by simpa [Complex.norm_real] using hz),
    show (1 : ℂ) - (z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hz1.le, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- On `(-1, 1)`, weight-zero `Real.polylog` equals `z / (1 - z)`. -/
theorem polylog_zero_weight_eq {z : ℝ} (hz : |z| < 1) : polylog 0 z = z / (1 - z) := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_polylog 0 hz, Complex.ofReal_zero,
    Complex.polylog_zero_weight_eq (by simpa [Complex.norm_real] using hz)]; push_cast; rfl

/-- On `(-1, 1)`, weight `-1` `Real.polylog` equals `z / (1 - z) ^ 2`. -/
theorem polylog_neg_one_eq {z : ℝ} (hz : |z| < 1) : polylog (-1) z = z / (1 - z) ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_polylog (-1) hz, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.polylog_neg_one_eq (by simpa [Complex.norm_real] using hz)]; push_cast; rfl

/-- On `(-1, 1)`, weight `-2` `Real.polylog` equals `z * (1 + z) / (1 - z) ^ 3`. -/
theorem polylog_neg_two_eq {z : ℝ} (hz : |z| < 1) :
    polylog (-2) z = z * (1 + z) / (1 - z) ^ 3 := by
  rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num, ← mul_deriv_polylog (-1) hz]
  have hz1 : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
  have hcongr : polylog (-1) =ᶠ[𝓝 z] fun x : ℝ ↦ x / (1 - x) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with x hx
    exact polylog_neg_one_eq (abs_lt.mpr hx)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - z) ^ (2 - 1) * (0 - 1)) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).fun_pow 2
  have hd : HasDerivAt (fun x : ℝ ↦ x / (1 - x) ^ 2) ((1 + z) / (1 - z) ^ 3) z := by
    refine ((hasDerivAt_id z).fun_div hden (pow_ne_zero 2 hz1)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hz1]; ring
  rw [hcongr.deriv_eq, hd.deriv, mul_div_assoc']

/-- On `(-1, 1)`, weight `-3` `Real.polylog` equals `z * (1 + 4 * z + z ^ 2) / (1 - z) ^ 4`. -/
theorem polylog_neg_three_eq {z : ℝ} (hz : |z| < 1) :
    polylog (-3) z = z * (1 + 4 * z + z ^ 2) / (1 - z) ^ 4 := by
  rw [show (-3 : ℝ) = (-2 : ℝ) - 1 by norm_num, ← mul_deriv_polylog (-2) hz]
  have hz1 : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
  have hcongr : polylog (-2) =ᶠ[𝓝 z] fun x : ℝ ↦ x * (1 + x) / (1 - x) ^ 3 := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with x hx
    exact polylog_neg_two_eq (abs_lt.mpr hx)
  have hnum : HasDerivAt (fun x : ℝ ↦ x * (1 + x)) (1 * (1 + z) + z * (0 + 1)) z :=
    (hasDerivAt_id z).fun_mul ((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z))
  have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (3 * (1 - z) ^ (3 - 1) * (0 - 1)) z :=
    ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).fun_pow 3
  have hd : HasDerivAt (fun x : ℝ ↦ x * (1 + x) / (1 - x) ^ 3)
      ((1 + 4 * z + z ^ 2) / (1 - z) ^ 4) z := by
    refine (hnum.fun_div hden (pow_ne_zero 3 hz1)).congr_deriv ?_
    field_simp [hz1]; ring
  rw [hcongr.deriv_eq, hd.deriv, mul_div_assoc']

/-- Special value of weight-one `Real.polylog` at `1 / 2`: `polylog 1 (1 / 2) = log 2`. -/
theorem polylog_one_half : polylog 1 (1 / 2) = Real.log 2 := by
  rw [polylog_one_eq (by norm_num), show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]

/-- Euler's midpoint evaluation of the real dilogarithm:
`polylog 2 (1 / 2) = π ^ 2 / 12 - (log 2) ^ 2 / 2`. -/
theorem polylog_two_half : polylog 2 (1 / 2) = Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 := by
  have hc1 := Complex.hasSum_polylog 2 (w := (1 / 2 : ℂ)) (by norm_num)
  have hc2 := TauCeti.Polylog.hasSum_polylog_two (z := (1 / 2 : ℂ)) (by norm_num)
  have hbridge : Complex.polylog 2 (1 / 2 : ℂ) = TauCeti.Polylog.polylog 2 (1 / 2 : ℂ) := by
    refine hc1.unique (hc2.congr_fun fun n ↦ ?_)
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hslit : (1 / 2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have h12 : (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hrefl := TauCeti.Polylog.polylog_two_add_polylog_two_one_sub hslit (h12.symm ▸ hslit)
  rw [h12] at hrefl
  have hlog : Complex.log (1 / 2 : ℂ) = -(Real.log 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by positivity),
      Real.log_inv, Complex.ofReal_neg]
  rw [hlog, show ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
    show -(Real.log 2 : ℂ) * -(Real.log 2 : ℂ) = (((Real.log 2) ^ 2 : ℝ) : ℂ) by
      push_cast; ring] at hrefl
  have hre := congrArg Complex.re hrefl
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
  have hval := polylog_eq_re_complexPolylog 2 (z := 1 / 2) (by norm_num)
  push_cast at hval
  rw [hval, hbridge]
  linarith

/-- Special value of weight `-3` `Real.polylog` at `1 / 2`: `polylog (-3) (1 / 2) = 26`. -/
theorem polylog_neg_three_half : polylog (-3) (1 / 2) = 26 := by
  rw [polylog_neg_three_eq (by norm_num)]
  norm_num

/-! ### 6. Boundary Behavior at `z = 1⁻` and Image of `(0, 1)` -/

/-- For `1 < s`, `polylog s z → (riemannZeta s).re` as `z → 1⁻`. -/
theorem tendsto_polylog_nhdsLT_one_of_one_lt {s : ℝ} (hs : 1 < s) :
    Filter.Tendsto (polylog s) (nhdsWithin 1 (Set.Iio 1)) (nhds ((riemannZeta (s : ℂ)).re)) := by
  rw [← polylog_one_right_eq_re_riemannZeta hs]
  have hcont := continuousOn_polylog_Icc hs 1 ⟨zero_le_one, le_rfl⟩
  refine hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  exact ⟨hz.1.le, hz.2.le⟩

/-- For `s ≤ 1`, `polylog s z → +∞` as `z → 1⁻`. -/
theorem tendsto_polylog_nhdsLT_one_of_le_one {s : ℝ} (hs : s ≤ 1) :
    Filter.Tendsto (polylog s) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun z : ℝ ↦ 1 - z) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z < 1)
      exact sub_pos.mpr hz
  have hlog : Tendsto (fun z : ℝ ↦ -Real.log (1 - z)) (𝓝[<] 1) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  rw [← polylog_one_eq hz_abs]
  exact (strictAnti_polylog_left hz).antitone hs

/-- Unified extended-real boundary limit of `Real.polylog s` at `z = 1⁻`: `(riemannZeta s).re` for
`1 < s`, and `⊤` for `s ≤ 1`. -/
theorem tendsto_ereal_polylog_nhdsLT_one (s : ℝ) :
    Filter.Tendsto (fun z : ℝ ↦ (polylog s z : EReal)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if 1 < s then ((riemannZeta (s : ℂ)).re : EReal) else ⊤)) := by
  split_ifs with hs
  · exact EReal.tendsto_coe.mpr (tendsto_polylog_nhdsLT_one_of_one_lt hs)
  · exact EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_polylog_nhdsLT_one_of_le_one (not_lt.mp hs))

/-- For `1 < s`, `Real.polylog s` maps `(0, 1)` onto `(0, (riemannZeta s).re)`. -/
theorem image_polylog_Ioo_of_one_lt {s : ℝ} (hs : 1 < s) :
    polylog s '' Set.Ioo 0 1 = Set.Ioo 0 ((riemannZeta (s : ℂ)).re) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨polylog_pos s hz, ?_⟩
    rw [← polylog_one_right_eq_re_riemannZeta hs]
    exact strictMonoOn_polylog_Icc hs ⟨hz.1.le, hz.2.le⟩ ⟨zero_le_one, le_rfl⟩ hz.2
  · have hivt := intermediate_value_Ioo zero_le_one (continuousOn_polylog_Icc hs)
    rwa [polylog_zero, polylog_one_right_eq_re_riemannZeta hs] at hivt

/-- For `s ≤ 1`, `Real.polylog s` maps `(0, 1)` onto `(0, ∞)`. -/
theorem image_polylog_Ioo_of_le_one {s : ℝ} (hs : s ≤ 1) :
    polylog s '' Set.Ioo 0 1 = Set.Ioi 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact polylog_pos s hz
  · intro y (hy : 0 < y)
    have hmem : Set.Ioo (0 : ℝ) 1 ∩ {z : ℝ | y < polylog s z} ∈ 𝓝[<] (1 : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
        ((tendsto_polylog_nhdsLT_one_of_le_one hs).eventually_gt_atTop y)
    obtain ⟨b, hb, hyb⟩ := Filter.nonempty_of_mem hmem
    have hcont : ContinuousOn (polylog s) (Set.Icc 0 b) :=
      (continuousOn_polylog_Ico s).mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hivt := intermediate_value_Ioo hb.1.le hcont
    rw [polylog_zero] at hivt
    exact Set.image_mono (Set.Ioo_subset_Ioo_right hb.2.le) (hivt ⟨hy, hyb⟩)

/-! ### 7. Bose–Einstein Integral Representation -/

/-- For `0 < s` and `z ∈ (0, 1)`, the Bose–Einstein polylogarithm kernel
`t ↦ t ^ (s - 1) / (exp t / z - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinsteinPolylogKernel {s z : ℝ} (hs : 0 < s) (hz : z ∈ Set.Ioo 0 1) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t / z - 1))
      (Set.Ioi 0) MeasureTheory.volume := by
  have hz0 : 0 < z := hz.1
  have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
  have hden_pos : ∀ t : ℝ, 0 < t → 0 < Real.exp t / z - 1 := fun t ht ↦ by
    have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hgt : 1 < Real.exp t / z := (one_lt_div hz0).mpr (hz.2.trans hexp)
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t / z - 1)) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne').div
      ((Real.continuous_exp.continuousOn.div_const z).sub continuousOn_const)
      fun t ht ↦ (hden_pos t ht).ne'
  have hmaj : IntegrableOn (fun t : ℝ ↦ (z / (1 - z)) * (t ^ (s - 1) * Real.exp (-(1 * t))))
      (Set.Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one).const_mul (z / (1 - z))
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hd := hden_pos t ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) hd), one_mul]
  have hlow : ((1 - z) / z) * Real.exp t ≤ Real.exp t / z - 1 := by
    have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have h1 : (1 - z) * Real.exp t ≤ Real.exp t - z := by nlinarith
    calc ((1 - z) / z) * Real.exp t
        = ((1 - z) * Real.exp t) / z := by ring
      _ ≤ (Real.exp t - z) / z := div_le_div_of_nonneg_right h1 hz0.le
      _ = Real.exp t / z - 1 := by rw [sub_div, div_self hz0.ne']
  have hinv : (Real.exp t / z - 1)⁻¹ ≤ (z / (1 - z)) * Real.exp (-t) := by
    have hpos : 0 < ((1 - z) / z) * Real.exp t := by positivity
    have h := inv_anti₀ hpos hlow
    rwa [mul_inv, inv_div, ← Real.exp_neg] at h
  calc t ^ (s - 1) / (Real.exp t / z - 1)
      = t ^ (s - 1) * (Real.exp t / z - 1)⁻¹ := div_eq_mul_inv _ _
    _ ≤ t ^ (s - 1) * ((z / (1 - z)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ht.le _)
    _ = (z / (1 - z)) * (t ^ (s - 1) * Real.exp (-t)) := by ring

/-- Bose–Einstein integral representation of `Real.polylog` for `0 < s` and `z ∈ (0, 1)`:
`polylog s z = (Gamma s)⁻¹ * ∫ t in Ioi 0, t ^ (s - 1) / (exp t / z - 1)`. -/
theorem polylog_eq_inv_Gamma_mul_setIntegral_Ioi {s z : ℝ} (hs : 0 < s) (hz : z ∈ Set.Ioo 0 1) :
    polylog s z =
      (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n t ↦ z ^ (n + 1) * (t ^ (s - 1) * Real.exp (-((n + 1 : ℝ) * t)))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs (by positivity)).const_mul (z ^ (n + 1))
  have hterm : ∀ n : ℕ, ∫ t, F n t ∂μ = Real.Gamma s * (z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) := by
    intro n
    dsimp only [μ, F]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity),
      one_div, Real.inv_rpow (by positivity)]
    ring
  have hnorm : ∀ n : ℕ, ∫ t, ‖F n t‖ ∂μ = Real.Gamma s * (z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) := by
    intro n
    rw [← hterm n]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hz.1 _)
      (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)))]
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    simp_rw [hnorm]
    exact (summable_polylog_term s hz_abs).mul_left (Real.Gamma s)
  have hmain := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hterm] at hmain
  have htsum_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' n : ℕ, F n t) = t ^ (s - 1) / (Real.exp t / z - 1) := by
    intro t (ht : 0 < t)
    let r : ℝ := z * Real.exp (-t)
    have hr0 : 0 < r := mul_pos hz.1 (Real.exp_pos _)
    have hr1 : r < 1 := by
      dsimp only [r]
      calc z * Real.exp (-t) < z * 1 :=
          mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) hz.1
        _ = z := mul_one z
        _ < 1 := hz.2
    have hgeom : HasSum (fun n : ℕ ↦ t ^ (s - 1) * r ^ (n + 1))
        (t ^ (s - 1) * (r / (1 - r))) := by
      have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (t ^ (s - 1) * r)
      rw [mul_assoc, ← div_eq_mul_inv] at hg
      exact hg.congr_fun fun n ↦ by rw [mul_assoc, ← pow_succ']
    have hcongr : (fun n : ℕ ↦ F n t) = fun n : ℕ ↦ t ^ (s - 1) * r ^ (n + 1) := by
      ext n
      dsimp only [F, r]
      rw [mul_pow, ← exp_natCast_mul, show ((n + 1 : ℕ) : ℝ) * -t = -((n + 1 : ℝ) * t) by
        push_cast; ring]
      ring
    rw [hcongr, hgeom.tsum_eq]
    have hden_ne : Real.exp t / z - 1 ≠ 0 := by
      have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have hgt : 1 < Real.exp t / z := (one_lt_div hz.1).mpr (hz.2.trans hexp)
      linarith
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hrr : r / (1 - r) = (Real.exp t / z - 1)⁻¹ := by
      have het : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
      have hmul : r * (Real.exp t / z - 1) = 1 - r := by
        dsimp only [r]
        calc z * Real.exp (-t) * (Real.exp t / z - 1)
            = (z / z) * (Real.exp (-t) * Real.exp t) - z * Real.exp (-t) := by ring
          _ = 1 - z * Real.exp (-t) := by rw [div_self hz.1.ne', het, one_mul]
      rw [div_eq_iff h1r, inv_mul_eq_div, eq_div_iff hden_ne]
      exact hmul
    rw [hrr, ← div_eq_mul_inv]
  have hint_eq : (∫ t, (∑' n : ℕ, F n t) ∂μ) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1) :=
    setIntegral_congr_fun measurableSet_Ioi htsum_pt
  rw [hint_eq] at hmain
  have hval := ((hasSum_polylog s hz_abs).mul_left (Real.Gamma s)).unique hmain
  have hΓ_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [← hval, inv_mul_cancel_left₀ hΓ_ne]

/-- For `0 < s`, the Bose–Einstein zeta kernel `t ↦ t ^ (s - 1) / (exp t - 1)` is integrable on
`(0, ∞)` if and only if `1 < s`. -/
theorem integrableOn_boseEinsteinZetaKernel_iff {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - 1))
      (Set.Ioi 0) MeasureTheory.volume ↔ 1 < s := by
  refine ⟨fun hint ↦ ?_, fun hs1 ↦ ?_⟩
  · have hIoo : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - 1)) (Set.Ioo 0 1) volume :=
      hint.mono_set Ioo_subset_Ioi_self
    have hrpow : IntegrableOn (fun t : ℝ ↦ (Real.exp 1)⁻¹ * t ^ (s - 2)) (Set.Ioo 0 1) volume := by
      refine hIoo.mono' (((continuousOn_id.rpow_const fun _ (ht : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
        Or.inl ht.1.ne').const_smul (Real.exp 1)⁻¹).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1)
      have hden_le : Real.exp t - 1 ≤ Real.exp 1 * t := by
        have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
        have h2 : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [← h2]
        exact mul_le_mul (Real.exp_le_exp.mpr ht.2.le) h1
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))) (Real.exp_pos 1).le
      rw [Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (Real.exp_pos 1)) (Real.rpow_pos_of_pos ht.1 _))]
      have hrew : (Real.exp 1)⁻¹ * t ^ (s - 2) = t ^ (s - 1) / (Real.exp 1 * t) := by
        rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add_one ht.1.ne']
        field_simp [ht.1.ne', (Real.exp_pos 1).ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.1.le _) hden_pos hden_le
    have hrpow' : IntegrableOn (fun t : ℝ ↦ t ^ (s - 2)) (Set.Ioo 0 1) volume := by
      change Integrable _ _
      simpa [inv_mul_cancel_left₀ (Real.exp_pos 1).ne'] using hrpow.const_mul (Real.exp 1)
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow']
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - 1)) (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne').div
        (Real.continuous_exp.continuousOn.sub continuousOn_const)
        fun _ (ht : 0 < _) ↦ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < s - 2)).1.mono'
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1)
      have ht_le : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos ht.1 _) hden_pos),
        show t ^ (s - 2) = t ^ (s - 1) / t by
          rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add_one ht.1.ne', mul_div_cancel_right₀ _
            ht.1.ne']]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.1.le _) ht.1 ht_le
    · refine (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul (1 - Real.exp (-1))⁻¹).mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
      have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hden_ge : (1 - Real.exp (-1)) * Real.exp t ≤ Real.exp t - 1 := by
        have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) :=
          sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ht.le)) 1
        have h2 : (1 - Real.exp (-t)) * Real.exp t = Real.exp t - 1 := by
          rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le).trans_eq h2
      have hinv : (Real.exp t - 1)⁻¹ ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-t) := by
        have h := inv_anti₀ (mul_pos h1e_pos (Real.exp_pos t)) hden_ge
        rwa [mul_inv, ← Real.exp_neg] at h
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos ht0 _) hden_pos), one_mul,
        div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)

/-! ### 8. Unit-Argument and Large-Weight Asymptotics -/

/-- Singular asymptotic of `Real.polylog s z` at `z = 1⁻` for `s < 1`:
`polylog s z ~ Gamma (1 - s) * (-log z) ^ (s - 1)`. -/
theorem isEquivalent_polylog_nhdsLT_one {s : ℝ} (hs : s < 1) :
    polylog s ~[nhdsWithin 1 (Set.Iio 1)]
      (fun z : ℝ ↦ Real.Gamma (1 - s) * (-Real.log z) ^ (s - 1)) := by
  have hkar := (Asymptotics.isSlowlyVarying_const zero_lt_one).isEquivalent_tsum_rpow_mul_exp
    measurable_const (α := 1 - s) (by linarith)
  have hlog : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun z : ℝ ↦ -Real.log z) 1 :=
        (Real.continuousAt_log one_ne_zero).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
      exact neg_pos.mpr (Real.log_neg hz.1 hz.2)
  have hcomp := hkar.comp_tendsto hlog
  refine (EventuallyEq.isEquivalent ?_).trans (hcomp.trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    dsimp only [Function.comp_apply]
    rw [tsum_pnat_eq_tsum_succ
      (f := fun k : ℕ ↦ 1 * (k : ℝ) ^ (1 - s - 1) * Real.exp (- -Real.log z * (k : ℝ))),
      polylog_def]
    refine tsum_congr fun n ↦ ?_
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [one_mul, show (1 - s) - 1 = -s by ring, Real.rpow_neg hn.le,
      show -(-Real.log z) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.log z by ring,
      exp_natCast_mul, Real.exp_log hz.1]
    push_cast
    ring
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z _
    dsimp only [Function.comp_apply]
    rw [mul_one, show -(1 - s) = s - 1 by ring]

/-- Singular asymptotic of `p ↦ polylog s (1 - p)` as `p → 0⁺` for `s < 1`:
`polylog s (1 - p) ~ Gamma (1 - s) * p ^ (s - 1)`. -/
theorem isEquivalent_polylog_one_sub_nhdsGT_zero {s : ℝ} (hs : s < 1) :
    (fun p : ℝ ↦ polylog s (1 - p)) ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun p : ℝ ↦ Real.Gamma (1 - s) * p ^ (s - 1)) := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun p : ℝ ↦ 1 - p) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      change 1 - p < 1; linarith
  have h1 := (isEquivalent_polylog_nhdsLT_one hs).comp_tendsto hsub
  have hslope : Tendsto (fun p : ℝ ↦ (-Real.log (1 - p)) / p) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun p : ℝ ↦ -Real.log (1 - p)) 1 0 := by
      have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).log
        (by norm_num)).neg
      exact h.congr_deriv (by norm_num)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ hp ↦ (Set.mem_Ioi.mp hp).ne')).congr fun p ↦ ?_
    simp [div_eq_inv_mul]
  have hrpow : Tendsto (fun p : ℝ ↦ ((-Real.log (1 - p)) / p) ^ (s - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (s - 1) (Or.inl one_ne_zero)).tendsto.comp hslope
  have h2 : (fun p : ℝ ↦ Real.Gamma (1 - s) * (-Real.log (1 - p)) ^ (s - 1)) ~[𝓝[>] 0]
      (fun p : ℝ ↦ Real.Gamma (1 - s) * p ^ (s - 1)) := by
    refine Asymptotics.IsEquivalent.refl.mul (Asymptotics.isEquivalent_of_tendsto_one
      (hrpow.congr' ?_))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    have hlog_pos : 0 < -Real.log (1 - p) :=
      neg_pos.mpr (Real.log_neg (by linarith [hp.2]) (by linarith [hp.1]))
    dsimp only [Pi.div_apply]
    rw [Real.div_rpow hlog_pos.le hp.1.le]
  exact h1.trans h2

/-- Large-positive-weight limit: for `z ∈ [0, 1]`, `polylog s z → z` as `s → +∞`. -/
theorem tendsto_polylog_atTop {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    Filter.Tendsto (fun s : ℝ ↦ polylog s z) Filter.atTop (nhds z) := by
  have hmaj : Summable (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ (2 : ℝ))) :=
    (summable_polylog_term_one_iff 2).mpr one_lt_two
  have hlim : Tendsto (fun s : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) atTop
      (𝓝 (∑' n : ℕ, if n = 0 then z else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        have hbase : 1 < (n + 1 : ℝ) := by
          have : 1 ≤ n := Nat.pos_of_ne_zero hn
          exact_mod_cast (by omega : 1 < n + 1)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_of_base_gt_one _ hbase))
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs n
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hz.1,
        abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ s), one_pow]
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      exact div_le_div₀ zero_le_one (pow_le_one₀ hz.1 hz.2) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h1 hs)
  simpa only [polylog_def, tsum_ite_eq] using hlim

private lemma norm_poisson_polylog_term_div_le {η α : ℝ} (hη : 0 < η) (hα : 2 < α)
    {q : ℝ} (hq : 1 ≤ |q|) :
    ‖Complex.Gamma (α : ℂ) *
        ((η : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) ^ (-(α : ℂ))‖ /
      (Real.Gamma α * η ^ (-α)) ≤
      (η / √(η ^ 2 + 4 * Real.pi ^ 2)) ^ (α - 2) *
        (η ^ 2 / (4 * Real.pi ^ 2)) * (1 / q ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 : 0 < α := by linarith
  let w : ℂ := (η : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)
  have hw_re : w.re = η := by simp [w]
  have hw_im : w.im = 2 * Real.pi * q := by simp [w]
  have hw_norm_sq : w.re ^ 2 + w.im ^ 2 = η ^ 2 + 4 * Real.pi ^ 2 * q ^ 2 := by
    rw [hw_re, hw_im]; ring
  have hw_norm : ‖w‖ = √(η ^ 2 + 4 * Real.pi ^ 2 * q ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hw_norm_sq]
  have hq_sq : 1 ≤ q ^ 2 := by
    have h1 := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |q| by simpa using hq)
    simpa using h1
  have hrad1_pos : 0 < η ^ 2 + 4 * Real.pi ^ 2 := by positivity
  have hradq_pos : 0 < η ^ 2 + 4 * Real.pi ^ 2 * q ^ 2 := by positivity
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact Real.sqrt_pos.mpr hradq_pos
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hΓ_norm : ‖Complex.Gamma (α : ℂ)‖ = Real.Gamma α := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hΓ_pos.le]
  have hratio_eq :
      ‖Complex.Gamma (α : ℂ) * w ^ (-(α : ℂ))‖ / (Real.Gamma α * η ^ (-α)) =
        (η / ‖w‖) ^ α := by
    rw [norm_mul, hΓ_norm, ← Complex.ofReal_neg, Complex.norm_cpow_real,
      mul_div_mul_left _ _ hΓ_pos.ne', Real.rpow_neg hw_pos.le, Real.rpow_neg hη.le,
      inv_div_inv, Real.div_rpow hη.le hw_pos.le]
  rw [hratio_eq]
  have hsplit : (η / ‖w‖) ^ α = (η / ‖w‖) ^ (α - 2) * (η / ‖w‖) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add (div_pos hη hw_pos), sub_add_cancel]
  rw [hsplit]
  have hw_ge1 : √(η ^ 2 + 4 * Real.pi ^ 2) ≤ ‖w‖ := by
    rw [hw_norm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw_sq_ge : 4 * Real.pi ^ 2 * q ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hw_norm, Real.sq_sqrt hradq_pos.le]
    linarith [sq_nonneg η]
  have h1 : (η / ‖w‖) ^ (α - 2) ≤ (η / √(η ^ 2 + 4 * Real.pi ^ 2)) ^ (α - 2) :=
    Real.rpow_le_rpow (div_nonneg hη.le hw_pos.le)
      (div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr hrad1_pos) hw_ge1) (by linarith)
  have h2 : (η / ‖w‖) ^ 2 ≤ (η ^ 2 / (4 * Real.pi ^ 2)) * (1 / q ^ 2) := by
    rw [div_pow, mul_one_div, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) hw_sq_ge
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

/-- Large-negative-weight asymptotic: for fixed `z ∈ (0, 1)`,
`polylog s z ~ Gamma (1 - s) * (-log z) ^ (s - 1)` as `s → -∞`. -/
theorem isEquivalent_polylog_atBot {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (fun s : ℝ ↦ polylog s z) ~[Filter.atBot]
      (fun s : ℝ ↦ Real.Gamma (1 - s) * (-Real.log z) ^ (s - 1)) := by
  let η : ℝ := -Real.log z
  have hη : 0 < η := neg_pos.mpr (Real.log_neg hz.1 hz.2)
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  let r₀ : ℝ := η / √(η ^ 2 + 4 * Real.pi ^ 2)
  have hrad_pos : 0 < η ^ 2 + 4 * Real.pi ^ 2 := by positivity
  have hr₀_pos : 0 < r₀ := div_pos hη (Real.sqrt_pos.mpr hrad_pos)
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]
    rw [div_lt_one (Real.sqrt_pos.mpr hrad_pos)]
    calc η = √(η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ < √(η ^ 2 + 4 * Real.pi ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg η) (lt_add_of_pos_right _ (by positivity))
  have hzeta2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ 2)) := by
    simpa [one_pow, Real.rpow_two] using (summable_polylog_term_one_iff 2).mpr one_lt_two
  let K : ℝ := 2 * (η ^ 2 / (4 * Real.pi ^ 2)) * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ 2))
  let M : ℝ → ℝ := fun s ↦ Real.Gamma (1 - s) * η ^ (s - 1)
  have herr_lim : Tendsto (fun s : ℝ ↦ K * r₀ ^ (-1 - s)) atBot (𝓝 0) := by
    have hatTop : Tendsto (fun s : ℝ ↦ -1 - s) atBot atTop :=
      Filter.tendsto_atTop.mpr fun B ↦ (eventually_le_atBot (-1 - B)).mono fun _ hs ↦ by linarith
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul ((tendsto_rpow_atTop_of_base_lt_one r₀ (by linarith) hr₀_lt).comp
        hatTop)
  have hzero : Tendsto (fun s : ℝ ↦ (polylog s z - M s) / M s) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with s hs
    let α : ℝ := 1 - s
    have hα2 : 2 < α := by dsimp only [α]; linarith
    have hα1 : 1 < α := by linarith
    have hM_pos : 0 < M s :=
      mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hη _)
    let μ : ℂ := (-η : ℂ)
    have hμ_re : μ.re < 0 := by simp [μ, hη]
    have hexp_μ : Complex.exp μ = (z : ℂ) := by
      dsimp only [μ]
      rw [← Complex.ofReal_neg, show -η = Real.log z by dsimp only [η]; ring,
        ← Complex.ofReal_exp, Real.exp_log hz.1]
    let T : ℤ → ℂ := fun m ↦
      Complex.Gamma (α : ℂ) * ((η : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(α : ℂ))
    have hpoly_eq : ((polylog s z : ℝ) : ℂ) = ∑' m : ℤ, T m := by
      rw [ofReal_polylog s hz_abs, show (s : ℂ) = 1 - (α : ℂ) by dsimp only [α]; push_cast; ring,
        ← hexp_μ, Complex.polylog_one_sub_exp_eq_tsum_int hα1 hμ_re]
      refine tsum_congr fun m ↦ ?_
      dsimp only [T, μ]; rw [neg_neg]
    have hT0 : T 0 = ((M s : ℝ) : ℂ) := by
      dsimp only [T, M, α]; simp only [Int.cast_zero, mul_zero, add_zero]
      rw [Complex.Gamma_ofReal, show -((1 - s : ℝ) : ℂ) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hη.le, Complex.ofReal_mul]
    have hM_eq : Real.Gamma α * η ^ (-α) = M s := by
      dsimp only [M, α]; rw [show -(1 - s) = s - 1 by ring]
    have hpos_le : ∀ m : ℕ,
        ‖T ((m + 1 : ℕ) : ℤ)‖ ≤
          M s * (r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2)) * (1 / (m + 1 : ℝ) ^ 2)) := by
      intro m
      have h1 := norm_poisson_polylog_term_div_le hη hα2 (q := (m + 1 : ℝ))
        (by rw [abs_of_pos (by positivity)]; linarith [m.cast_nonneg (α := ℝ)])
      rw [hM_eq, div_le_iff₀ hM_pos] at h1
      dsimp only [T, r₀]
      rwa [show (((m + 1 : ℕ) : ℤ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, mul_comm (M s)]
    have hneg_le : ∀ m : ℕ,
        ‖T (-((m + 1 : ℕ) : ℤ))‖ ≤
          M s * (r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2)) * (1 / (m + 1 : ℝ) ^ 2)) := by
      intro m
      have h1 := norm_poisson_polylog_term_div_le hη hα2 (q := -(m + 1 : ℝ))
        (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [m.cast_nonneg (α := ℝ)])
      have hsq : (-(m + 1 : ℝ)) ^ 2 = (m + 1 : ℝ) ^ 2 := neg_sq (m + 1 : ℝ)
      rw [hM_eq, hsq, div_le_iff₀ hM_pos] at h1
      dsimp only [T, r₀]
      rwa [show ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) = ((-(m + 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        mul_comm (M s)]
    have hmaj_m : Summable (fun m : ℕ ↦
        M s * (r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2)) * (1 / (m + 1 : ℝ) ^ 2))) :=
      (hzeta2.mul_left (M s * (r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2))))).congr fun _ ↦ by ring
    have hT_pos_sum : Summable (fun m : ℕ ↦ T ((m + 1 : ℕ) : ℤ)) :=
      Summable.of_norm_bounded hmaj_m hpos_le
    have hT_neg_sum : Summable (fun m : ℕ ↦ T (-((m + 1 : ℕ) : ℤ))) :=
      Summable.of_norm_bounded hmaj_m hneg_le
    have hT_nat_sum : Summable (fun m : ℕ ↦ T (m : ℤ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hT_pos_sum)
    have hsplit : (∑' m : ℤ, T m) - T 0 =
        ∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) := by
      have hneg_eq : (fun n : ℕ ↦ T (-(n + 1 : ℤ))) = fun m : ℕ ↦ T (-((m + 1 : ℕ) : ℤ)) :=
        funext fun m ↦ by simp [Nat.cast_add, Nat.cast_one]
      have hneg' : Summable (fun m : ℕ ↦ T (-(m + 1 : ℤ))) := hneg_eq.symm ▸ hT_neg_sum
      rw [tsum_of_nat_of_neg_add_one hT_nat_sum hneg', hT_nat_sum.tsum_eq_zero_add,
        Nat.cast_zero, add_assoc, add_sub_cancel_left, hneg_eq, ← hT_pos_sum.tsum_add hT_neg_sum]
    have hdiff_norm : |polylog s z - M s| =
        ‖∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hpoly_eq, ← hT0, hsplit]
    have hpair_norm : Summable (fun m : ℕ ↦
        ‖T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))‖) :=
      (hmaj_m.add hmaj_m).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        (norm_add_le _ _).trans (add_le_add (hpos_le m) (hneg_le m))
    have htsum_bound :
        ‖∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)))‖ ≤
          M s * (K * r₀ ^ (-1 - s)) := by
      calc ‖∑' m : ℕ, (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)))‖
          ≤ ∑' m : ℕ, ‖T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))‖ :=
            norm_tsum_le_tsum_norm hpair_norm
        _ ≤ ∑' m : ℕ, (2 * M s * r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2))) *
              (1 / (m + 1 : ℝ) ^ 2) :=
            hpair_norm.tsum_le_tsum
              (fun m ↦ ((norm_add_le _ _).trans (add_le_add (hpos_le m) (hneg_le m))).trans_eq
                (by ring))
              (hzeta2.mul_left (2 * M s * r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2))))
        _ = (2 * M s * r₀ ^ (α - 2) * (η ^ 2 / (4 * Real.pi ^ 2))) *
              ∑' m : ℕ, (1 / (m + 1 : ℝ) ^ 2) := tsum_mul_left
        _ = M s * (K * r₀ ^ (-1 - s)) := by
            dsimp only [K, α]; rw [show (1 - s) - 2 = -1 - s by ring]; ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hM_pos, hdiff_norm, div_le_iff₀ hM_pos,
      mul_comm _ (M s)]
    exact htsum_bound
  have hlim1 : Tendsto (fun s : ℝ ↦ polylog s z / M s) atBot (𝓝 1) := by
    have h : Tendsto (fun s : ℝ ↦ polylog s z / M s) atBot (𝓝 (1 + 0)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).congr' <| by
        filter_upwards [eventually_lt_atBot (-1 : ℝ)] with s hs
        have hM_ne : M s ≠ 0 :=
          (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hη _)).ne'
        field_simp [hM_ne]; ring
    simpa only [add_zero] using h
  exact Asymptotics.isEquivalent_of_tendsto_one hlim1

end Real
