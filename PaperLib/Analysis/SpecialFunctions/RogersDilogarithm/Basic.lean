module

public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Rogers Dilogarithm: Integral Representation, Reflection, and Monotonicity

This module defines the real Rogers dilogarithm
`Real.rogersDilogarithm x = MultipleZeta.polylog 2 x + (1 / 2) * Real.log x * Real.log (1 - x)`
on top of `MultipleZeta.polylog` (`PaperLib.NumberTheory.MultipleZeta.Dilogarithm`),
establishing its integral representation alongside Euler's integral for $\mathrm{Li}_2$, the
two-term reflection identity, continuity on $[0, 1]$, differentiation on $(0, 1)$, strict
monotonicity on $[0, 1]$, and positivity bounds.

## Main declarations

- `Real.rogersDilogarithm`, `Real.rogersDilogarithm_def`, `Real.rogersDilogarithm_zero`,
  `Real.rogersDilogarithm_one`: definition, definitional unfolding, and endpoint values.
- `MultipleZeta.intervalIntegrable_log_one_sub_div`, `MultipleZeta.polylog_two_eq_integral`,
  `Real.intervalIntegrable_log_div_one_sub`, `Real.rogersDilogarithm_eq_integral`:
  integral representations of $\mathrm{Li}_2$ and $\mathcal{L}$ on $[0, 1]$.
- `Real.rogersDilogarithm_add_one_sub`, `Real.hasDerivAt_rogersDilogarithm`,
  `Real.continuousOn_rogersDilogarithm`, `Real.strictMonoOn_rogersDilogarithm`,
  `Real.rogersDilogarithm_nonneg`, `Real.rogersDilogarithm_pos`,
  `Real.rogersDilogarithm_lt_pi_sq_div_six`: reflection, calculus, positivity, and strict
  monotonicity on $[0, 1]$.

## References

* Chance Sanford, *A Dilogarithm Series and a Generalization of a Theorem of Bridgeman*,
  arXiv:2410.21619 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MultipleZeta

/-! ### Integral Representation of the Real Dilogarithm -/

section Integral

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n ↦ ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a ↦ ∑' n, F n a) μ := by
  have hmeas : AEStronglyMeasurable (fun a ↦ ∑' n, F n a) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr <|
      AEMeasurable.tsum fun n ↦ (hF_int n).1.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ := by
    calc
      (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' n, ‖F n a‖ₑ ∂μ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ (hF_int n).1.eNorm
  refine lt_of_le_of_lt hle ?_
  have heq : ∀ n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F n a‖ ∂μ) :=
    fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
  simp_rw [heq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

private lemma ae_Ioc_mem_Ioo (x : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc 0 x)), t ∈ Set.Ioo 0 x := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma polylog_two_integrand_series_data {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ n / (n + 1 : ℝ)
    (∀ n, Integrable (F n) (volume.restrict (Set.Ioc 0 x))) ∧
    (Summable fun n ↦ ∫ t in Set.Ioc 0 x, ‖F n t‖) ∧
    (∀ n, ∫ t in Set.Ioc 0 x, F n t = x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) ∧
    (∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc 0 x)),
      ∑' n, F n t = -Real.log (1 - t) / t) := by
  intro F
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Set.Ioc 0 x)) := fun n ↦
    ((continuous_pow n).div_const _).integrableOn_Ioc
  have hF_eval : ∀ n, ∫ t in Set.Ioc 0 x, F n t = x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro n
    dsimp only [F]
    have hpos : (↑n + 1 : ℝ) ≠ 0 := by positivity
    rw [← intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
    field_simp [hpos]
  have hF_norm : ∀ n, ∫ t in Set.Ioc 0 x, ‖F n t‖ = x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hnonneg : EqOn (fun t ↦ ‖F n t‖) (F n) (Set.Ioc 0 x) := by
      intro t ht
      dsimp only [F]
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg ht.1.le n) (by positivity))]
    rw [setIntegral_congr_fun measurableSet_Ioc hnonneg, hF_eval n]
  have hF_sum : Summable fun n ↦ ∫ t in Set.Ioc 0 x, ‖F n t‖ := by
    simp_rw [hF_norm]
    exact summable_polylog_of_abs_le_one le_rfl (abs_le.mpr ⟨by linarith, hx1⟩)
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc 0 x)),
      ∑' n, F n t = -Real.log (1 - t) / t := by
    filter_upwards [ae_Ioc_mem_Ioo x] with t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hx1⟩
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one ht_abs).div_const t
    have hcongr : (fun n : ℕ ↦ t ^ (n + 1) / (n + 1 : ℝ) / t) = fun n ↦ F n t := by
      funext n
      dsimp only [F]
      rw [pow_succ']
      field_simp [ht.1.ne']
    rw [hcongr] at hlog
    exact hlog.tsum_eq
  exact ⟨hF_int, hF_sum, hF_eval, hae⟩

public section

/-- For every $x \in [0, 1]$, the function $t \mapsto \frac{\log(1 - t)}{t}$ is interval
integrable on $[0, x]$. -/
theorem intervalIntegrable_log_one_sub_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t) / t) volume 0 x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact IntervalIntegrable.refl
  obtain ⟨hF_int, hF_sum, _, hae⟩ := polylog_two_integrand_series_data hx_pos hx1
  have htsum_int : Integrable (fun t ↦ ∑' n : ℕ, t ^ n / (n + 1 : ℝ))
      (volume.restrict (Set.Ioc 0 x)) :=
    integrable_tsum_of_summable_integral_norm hF_int hF_sum
  have hneg_int : IntegrableOn (fun t ↦ -Real.log (1 - t) / t) (Set.Ioc 0 x) :=
    Integrable.congr htsum_int hae
  have hint : IntegrableOn (fun t ↦ Real.log (1 - t) / t) (Set.Ioc 0 x) :=
    hneg_int.neg.congr (Filter.Eventually.of_forall fun t ↦ by simp [neg_div])
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0).mpr hint

/-- Integral representation of the real dilogarithm on $[0, 1]$:
$\mathrm{Li}_2(x) = -\int_0^x \frac{\log(1 - t)}{t}\,\mathrm{d}t$. -/
theorem polylog_two_eq_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    polylog 2 x = -∫ t in (0 : ℝ)..x, Real.log (1 - t) / t := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  obtain ⟨hF_int, hF_sum, hF_eval, hae⟩ := polylog_two_integrand_series_data hx_pos hx1
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  simp_rw [hF_eval] at hsum
  have htsum_eq : ∫ t in Set.Ioc 0 x, ∑' n : ℕ, t ^ n / (n + 1 : ℝ) =
      ∫ t in Set.Ioc 0 x, -Real.log (1 - t) / t :=
    integral_congr_ae hae
  have hpoly : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (polylog 2 x) :=
    hasSum_polylog_of_abs_le_one le_rfl (abs_le.mpr ⟨by linarith, hx1⟩)
  have hval := hpoly.unique hsum
  rw [htsum_eq, ← intervalIntegral.integral_of_le hx0] at hval
  simpa only [neg_div, intervalIntegral.integral_neg] using hval

end

end Integral

end MultipleZeta

namespace Real

/-! ### Definition, Endpoint Values, and Integral Representation of $\mathcal{L}$ -/

section DefinitionAndIntegral

public section

/-- The real Rogers dilogarithm
$\mathcal{L}(x) = \mathrm{Li}_2(x) + \frac{1}{2}\log(x)\log(1 - x)$, agreeing with
$\mathcal{L}(0) = 0$ and $\mathcal{L}(1) = \pi^2 / 6$ at the endpoints of $[0, 1]$ under the
Mathlib convention $\log 0 = 0$. -/
@[expose]
noncomputable def rogersDilogarithm (x : ℝ) : ℝ :=
  MultipleZeta.polylog 2 x + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x)

/-- Explicit unfolding of `Real.rogersDilogarithm`. -/
theorem rogersDilogarithm_def (x : ℝ) :
    rogersDilogarithm x =
      MultipleZeta.polylog 2 x + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x) :=
  rfl

/-- Endpoint value of the Rogers dilogarithm at $0$: $\mathcal{L}(0) = 0$. -/
@[simp, grind =]
theorem rogersDilogarithm_zero : rogersDilogarithm 0 = 0 := by
  simp [rogersDilogarithm_def]

/-- Endpoint value of the Rogers dilogarithm at $1$: $\mathcal{L}(1) = \pi^2 / 6$. -/
@[simp, grind =]
theorem rogersDilogarithm_one : rogersDilogarithm 1 = Real.pi ^ 2 / 6 := by
  simp [rogersDilogarithm_def, MultipleZeta.polylog_two_one]

/-- For every $x \in [0, 1]$, the function $t \mapsto \frac{\log t}{1 - t}$ is interval
integrable on $[0, x]$. -/
theorem intervalIntegrable_log_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 - t)) volume 0 x := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u) / u) volume (1 - x) 1 :=
    (MultipleZeta.intervalIntegrable_log_one_sub_div zero_le_one le_rfl).mono_set
      (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc (by linarith) le_rfl)
  simpa only [sub_sub_cancel, sub_self] using (hint.comp_sub_left 1).symm

/-- Integral representation of the Rogers dilogarithm on $[0, 1]$:
$\mathcal{L}(x) = -\frac{1}{2}\int_0^x \left(\frac{\log(1 - t)}{t} + \frac{\log t}{1 - t}\right)
\,\mathrm{d}t$. -/
theorem rogersDilogarithm_eq_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilogarithm x =
      -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, (Real.log (1 - t) / t + Real.log t / (1 - t)) := by
  have h1 := MultipleZeta.intervalIntegrable_log_one_sub_div hx0 hx1
  have h2 := intervalIntegrable_log_div_one_sub hx0 hx1
  rw [intervalIntegral.integral_add h1 h2]
  have hsub : ∫ t in (0 : ℝ)..x, Real.log t / (1 - t) =
      ∫ u in (1 - x)..1, Real.log (1 - u) / u := by
    simpa only [sub_sub_cancel, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ Real.log (1 - u) / u) (a := 0)
        (b := x) 1
  have h01 := MultipleZeta.intervalIntegrable_log_one_sub_div zero_le_one le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 - x) (c := 1)
    (h01.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl (by linarith)))
    (h01.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by linarith) le_rfl))
  have hi_x : ∫ t in (0 : ℝ)..x, Real.log (1 - t) / t = -MultipleZeta.polylog 2 x := by
    linarith [MultipleZeta.polylog_two_eq_integral hx0 hx1]
  have hi_1 : ∫ t in (0 : ℝ)..1, Real.log (1 - t) / t = -(Real.pi ^ 2 / 6) := by
    linarith [MultipleZeta.polylog_two_eq_integral zero_le_one le_rfl,
      MultipleZeta.polylog_two_one]
  have hi_1x : ∫ t in (0 : ℝ)..(1 - x), Real.log (1 - t) / t =
      -MultipleZeta.polylog 2 (1 - x) := by
    linarith [MultipleZeta.polylog_two_eq_integral (by linarith : 0 ≤ 1 - x) (by linarith)]
  have hi_sub : ∫ t in (0 : ℝ)..x, Real.log t / (1 - t) =
      MultipleZeta.polylog 2 (1 - x) - Real.pi ^ 2 / 6 := by
    linarith [hsub, hsplit, hi_1, hi_1x]
  rw [hi_x, hi_sub]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [MultipleZeta.polylog_two_one]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp [MultipleZeta.polylog_two_one]
    ring
  have href := MultipleZeta.polylog_two_add_polylog_two_one_sub hx_pos hx_lt
  rw [rogersDilogarithm_def]
  linarith

end

end DefinitionAndIntegral

/-! ### Reflection, Calculus, Positivity, and Strict Monotonicity -/

section ReflectionAndMonotonicity

private lemma tendsto_log_mul_log_one_sub_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log
        (by norm_num)).congr_deriv (by norm_num)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log (1 - t) / t))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hmul.mul hslope
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [ne_of_gt ht]

public section

/-- Two-term reflection identity for the Rogers dilogarithm on $[0, 1]$:
$\mathcal{L}(x) + \mathcal{L}(1 - x) = \pi^2 / 6$. -/
theorem rogersDilogarithm_add_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilogarithm x + rogersDilogarithm (1 - x) = Real.pi ^ 2 / 6 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp
  rw [rogersDilogarithm_def, rogersDilogarithm_def, sub_sub_cancel]
  linarith [MultipleZeta.polylog_two_add_polylog_two_one_sub hx_pos hx_lt]

/-- Derivative of the Rogers dilogarithm on $(0, 1)$:
$\mathcal{L}'(x) = -\frac{1}{2}\left(\frac{\log(1 - x)}{x} + \frac{\log x}{1 - x}\right)$. -/
theorem hasDerivAt_rogersDilogarithm {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt rogersDilogarithm
      (-(1 / 2 : ℝ) * (Real.log (1 - x) / x + Real.log x / (1 - x))) x := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1x_ne : 1 - x ≠ 0 := by linarith
  have hli := MultipleZeta.hasDerivAt_polylog_two hx0.ne' hx_abs
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hlog2 := hsub.log h1x_ne
  have hl : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t) ((1 / 2 : ℝ) * x⁻¹) x :=
    (Real.hasDerivAt_log hx0.ne').const_mul (1 / 2 : ℝ)
  have hsum : HasDerivAt rogersDilogarithm
      (-Real.log (1 - x) / x + (((1 / 2 : ℝ) * x⁻¹) * Real.log (1 - x) +
        ((1 / 2 : ℝ) * Real.log x) * (-1 / (1 - x)))) x := by
    refine ((hli.add (hl.mul hlog2)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · field_simp [hx0.ne', h1x_ne]
    · simp only [rogersDilogarithm_def, Pi.add_apply, Pi.mul_apply, mul_assoc]
  refine hsum.congr_deriv ?_
  field_simp [hx0.ne', h1x_ne]
  ring

/-- Continuity of the Rogers dilogarithm on the closed unit interval $[0, 1]$. -/
theorem continuousOn_rogersDilogarithm :
    ContinuousOn rogersDilogarithm (Set.Icc 0 1) := by
  have hcont_li : ContinuousOn (MultipleZeta.polylog 2) (Set.Icc (-1) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le le_rfl
  have hlim_zero : ContinuousWithinAt rogersDilogarithm (Set.Icc 0 1) 0 := by
    rw [ContinuousWithinAt, rogersDilogarithm_zero]
    have h1 : Tendsto (MultipleZeta.polylog 2) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 0) := by
      have h0 := (hcont_li 0 ⟨by norm_num, by norm_num⟩).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
          ⟨by linarith [ht.1], ht.2⟩)
      simpa only [MultipleZeta.polylog_two_zero] using h0
    have h2 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log t * Real.log (1 - t)))
        (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 0) := by
      rw [Filter.tendsto_def]
      intro s hs
      have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
      have hev := tendsto_log_mul_log_one_sub_zero.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hev
      have hev' := hev.eventually hs
      change ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] 0,
        (1 / 2 : ℝ) * (Real.log t * Real.log (1 - t)) ∈ s
      rw [eventually_nhdsWithin_iff] at hev' ⊢
      filter_upwards [hev'] with t ht_imp ht_mem
      rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
      · simpa using h0
      · exact ht_imp ht_pos
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr fun t ↦ by simp only [rogersDilogarithm_def, mul_assoc]
  have hcont_Ico : ContinuousOn rogersDilogarithm (Set.Ico 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact hlim_zero.mono Set.Ico_subset_Icc_self
    · exact (hasDerivAt_rogersDilogarithm hx_pos hx.2).continuousAt.continuousWithinAt
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [ContinuousWithinAt, rogersDilogarithm_one]
    have hsub_tend : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[Set.Icc (0 : ℝ) 1] 1)
        (𝓝[Set.Ico (0 : ℝ) 1] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub
            ((continuousAt_id (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        simpa only [sub_self] using h1
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hgt
        have hgt0 : (0 : ℝ) < t := hgt
        exact ⟨by linarith [ht.2], by linarith⟩
    have h0 := (hcont_Ico 0 ⟨le_rfl, zero_lt_one⟩).tendsto.comp hsub_tend
    rw [rogersDilogarithm_zero] at h0
    have hlim := (tendsto_const_nhds (x := Real.pi ^ 2 / 6)).sub h0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_apply]
    linarith [rogersDilogarithm_add_one_sub ht.1 ht.2]
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact hlim_zero
    · exact (hasDerivAt_rogersDilogarithm hx_pos hx_lt).continuousAt.continuousWithinAt

/-- Strict monotonicity of the Rogers dilogarithm on $[0, 1]$. -/
theorem strictMonoOn_rogersDilogarithm : StrictMonoOn rogersDilogarithm (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_rogersDilogarithm fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rogersDilogarithm hx.1 hx.2).deriv]
  have hlog1 : Real.log (1 - x) < 0 := Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])
  have hlog2 : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have hq1 : Real.log (1 - x) / x < 0 := div_neg_of_neg_of_pos hlog1 hx.1
  have hq2 : Real.log x / (1 - x) < 0 := div_neg_of_neg_of_pos hlog2 (by linarith [hx.2])
  linarith

/-- Nonnegativity of the Rogers dilogarithm on $[0, 1]$. -/
theorem rogersDilogarithm_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ rogersDilogarithm x := by
  simpa only [rogersDilogarithm_zero] using
    strictMonoOn_rogersDilogarithm.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0

/-- Strict positivity of the Rogers dilogarithm on $(0, 1]$. -/
theorem rogersDilogarithm_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < rogersDilogarithm x := by
  simpa only [rogersDilogarithm_zero] using
    strictMonoOn_rogersDilogarithm ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1⟩ hx0

/-- Strict upper bound $\mathcal{L}(x) < \pi^2 / 6$ on $[0, 1)$. -/
theorem rogersDilogarithm_lt_pi_sq_div_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    rogersDilogarithm x < Real.pi ^ 2 / 6 := by
  simpa only [rogersDilogarithm_one] using
    strictMonoOn_rogersDilogarithm ⟨hx0, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

end

end ReflectionAndMonotonicity

end Real
