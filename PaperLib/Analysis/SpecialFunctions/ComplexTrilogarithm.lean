module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Complex Trilogarithm

This module develops the analytic theory of the principal complex trilogarithm
`TauCeti.Polylog.polylog 3`:
* integral representation and closed-disk power series
  $\mathrm{Li}_3(z) = \sum_{n=0}^{\infty} z^{n+1}/(n+1)^3$ for $\|z\| \le 1$, agreement with
  `Complex.polylog 3` on $\|z\| < 1$, parity evaluation
  $\mathrm{Li}_3(-1) = -\frac{3}{4}\mathrm{Li}_3(1)$, continuity on the closed unit disk,
  and the quadratic tail bound $\|z\|^{N+1}/N^2$;
* holomorphy, analyticity, and derivative $\mathrm{Li}_3'(z) = \mathrm{Li}_2(z)/z$ on
  $\{z \in \mathbb{C} : 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$, $\mathrm{Li}_3'(0) = 1$,
  $z\,\mathrm{Li}_3'(z) = \mathrm{Li}_2(z)$, continuity, Schwarz reflection, exponential-argument
  derivatives, and the trilogarithm inversion identity
  $\mathrm{Li}_3(z) - \mathrm{Li}_3(z^{-1}) = -\frac{1}{6}(\log(-z))^3 - \frac{\pi^2}{6}\log(-z)$
  on $-z \in \mathbb{C} \setminus (-\infty, 0]$;
* the nonvanishing witness `TauCeti.Polylog.polylog_three_one_ne_zero`.

## Main declarations

* `TauCeti.Polylog.polylog_three_eq_integral`, `TauCeti.Polylog.hasSum_polylog_three`,
  `TauCeti.Polylog.polylog_three_eq_complex_polylog`, `TauCeti.Polylog.polylog_three_neg_one`,
  `TauCeti.Polylog.continuousOn_polylog_three_closedBall`,
  `TauCeti.Polylog.norm_polylog_three_sub_sum_le`
* `TauCeti.Polylog.hasDerivAt_polylog_three_zero`, `TauCeti.Polylog.hasDerivAt_polylog_three`,
  `TauCeti.Polylog.mul_deriv_polylog_three`, `TauCeti.Polylog.analyticAt_polylog_three`,
  `TauCeti.Polylog.continuousOn_polylog_three_slit`, `TauCeti.Polylog.polylog_three_conj`,
  `TauCeti.Polylog.hasDerivAt_polylog_three_exp`,
  `TauCeti.Polylog.hasDerivAt_polylog_two_exp`,
  `TauCeti.Polylog.polylog_three_sub_polylog_three_inv`
* `TauCeti.Polylog.polylog_three_one_ne_zero`

## References

* Misha Feigin, Leo Kaminski, Ian A.B. Strachan, *Legendre transforms for type $A_{n}$ and
  $B_{n}$ $\vee$-systems*, arXiv:2407.20349 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.Polylog

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Integral Representation, Closed-Disk Power Series, and Special Values -/

section IntegralAndSeries

/-- Integral representation of the principal complex trilogarithm:
$\mathrm{Li}_3(z) = \int_0^1 \frac{(-\log t)(-\log(1 - t z))}{t}\,dt$. -/
theorem polylog_three_eq_integral (z : ℂ) :
    polylog 3 z =
      ∫ t : ℝ in (0 : ℝ)..1, ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) /
        (t : ℂ) := by
  simpa using polylog_nat_add_two 1 z

private lemma summable_one_div_add_one_cube :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private lemma intervalIntegrable_neg_log_mul_pow (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) * t ^ n) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.neg.mul_continuousOn (continuous_pow n).continuousOn

private lemma integral_Ioc_neg_log_mul_pow_unit (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (-Real.log t) * t ^ n = (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
  let F : ℝ → ℝ := fun t ↦
    t ^ (n + 1) / ((n + 1 : ℝ) ^ 2) - t ^ (n + 1) * Real.log t / (n + 1 : ℝ)
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((-Real.log t) * t ^ n) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℝ) ^ 2)
    have h2 := ((hasDerivAt_pow (n + 1) t).mul (Real.hasDerivAt_log ht0)).div_const (n + 1 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hn0, ht0]; ring
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hc := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at hc
    have htlog := hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have htn : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ n)) :=
      (continuous_pow n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t : ℝ ↦ t ^ (n + 1) * Real.log t / (n + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [pow_succ, mul_assoc] using (htn.mul htlog).div_const (n + 1 : ℝ)
    simpa only [sub_zero] using hpow.sub hmul
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (1 / ((n + 1 : ℝ) ^ 2))) := by
    have hc : ContinuousAt F 1 := ((continuous_pow (n + 1)).div_const _).continuousAt.sub
      (((continuous_pow (n + 1)).continuousAt.mul (Real.continuousAt_log one_ne_zero)).div_const _)
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      (intervalIntegrable_neg_log_mul_pow n) ha hb, sub_zero]

private lemma integral_Ioc_ofReal_neg_log_mul_pow_unit (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n =
      (1 : ℂ) / ((n + 1 : ℂ) ^ 2) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_neg_log_mul_pow n)
  have h := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at h
  rw [show (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n) =
      fun t : ℝ ↦ ((-Real.log t * t ^ n : ℝ) : ℂ) by funext t; push_cast; rfl,
    h, integral_Ioc_neg_log_mul_pow_unit]
  push_cast; rfl

private lemma integrable_polylog_three_term (z : ℂ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_neg_log_mul_pow n)
  exact ((Complex.ofRealCLM.integrable_comp hint).mul_const
    (z ^ (n + 1) / (n + 1 : ℂ))).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp [Complex.ofRealCLM_apply])

private lemma integral_norm_polylog_three_term (z : ℂ) (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
        ‖((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))‖ =
      ‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ 3) := by
  have hnorm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))‖ =
        ((-Real.log t) * t ^ n) * (‖z‖ ^ (n + 1) / (n + 1 : ℝ)) := fun t ht ↦ by
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hlog_nn, norm_pow,
      Complex.norm_of_nonneg ht.1.le, norm_div, norm_pow]
    congr 2; rw [← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm, integral_mul_const,
    integral_Ioc_neg_log_mul_pow_unit, one_div_mul_eq_div, div_div]
  ring

private lemma summable_norm_polylog_three_term {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ 3)) :=
  summable_one_div_add_one_cube.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
    div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)

private lemma ae_polylog_three_integrand_eq_tsum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) =
        ∑' n : ℕ, ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) := by
  have hIoo : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 1 by rw [ae_iff]; simp] with
      t ht hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  filter_upwards [hIoo] with t ht
  have htz : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
    calc t * ‖z‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1.le
      _ < 1 := by linarith [ht.2]
  have hsum : HasSum (fun n : ℕ ↦ ((-Real.log t : ℝ) : ℂ) *
        (((t : ℂ) * z) ^ (n + 1) / (n + 1 : ℂ) / (t : ℂ)))
      (((-Real.log t : ℝ) : ℂ) * ((-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))) := by
    simpa [polylog_one] using
      ((hasSum_polylog_one htz).div_const (t : ℂ)).mul_left ((-Real.log t : ℝ) : ℂ)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hcongr : (fun n : ℕ ↦ ((-Real.log t : ℝ) : ℂ) *
        (((t : ℂ) * z) ^ (n + 1) / (n + 1 : ℂ) / (t : ℂ))) =
      fun n : ℕ ↦ ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) := by
    funext n; rw [mul_pow, pow_succ]; field_simp [ht0]
  rw [hcongr] at hsum; rw [mul_div_assoc]; exact hsum.tsum_eq.symm

/-- On the closed unit disk $\|z\| \le 1$, the principal complex trilogarithm equals its power
series $\sum_{n=0}^{\infty} \frac{z^{n+1}}{(n+1)^3}$. -/
theorem hasSum_polylog_three {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 3)) (polylog 3 z) := by
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) ↦
      ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)))
    (integrable_polylog_three_term z)
    (by simpa only [integral_norm_polylog_three_term] using summable_norm_polylog_three_term hz)
  have hterm : (fun n : ℕ ↦ ∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
        ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ))) =
      fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 3) := funext fun n ↦ by
    rw [integral_mul_const, integral_Ioc_ofReal_neg_log_mul_pow_unit, one_div_mul_eq_div, div_div]
    ring
  have hint : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
      ∑' n : ℕ, ((-Real.log t : ℝ) : ℂ) * (t : ℂ) ^ n * (z ^ (n + 1) / (n + 1 : ℂ)) =
      polylog 3 z := by
    rw [polylog_three_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_polylog_three_integrand_eq_tsum hz).mono fun _ h ↦ h.symm)
  rwa [hterm, hint] at hsum_int

/-- On the open unit disk $\|z\| < 1$, `TauCeti.Polylog.polylog 3 z` agrees with
`Complex.polylog 3 z`. -/
theorem polylog_three_eq_complex_polylog {z : ℂ} (hz : ‖z‖ < 1) :
    polylog 3 z = Complex.polylog 3 z :=
  (hasSum_polylog_three hz.le).unique (by
    simpa [Complex.cpow_natCast] using Complex.hasSum_polylog 3 hz)

/-- Parity relation at $-1$: $\mathrm{Li}_3(-1) = -\frac{3}{4}\,\mathrm{Li}_3(1)$. -/
theorem polylog_three_neg_one : polylog 3 (-1) = -(3 / 4 : ℂ) * polylog 3 1 := by
  let a : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 3) + (1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 3)
  have hadd : HasSum a (polylog 3 (-1) + polylog 3 1) :=
    (hasSum_polylog_three (z := -1) (by simp)).add (hasSum_polylog_three (z := 1) (by simp))
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) 0 := by
    have h0 : (fun k : ℕ ↦ a (2 * k)) = fun _ ↦ 0 := funext fun k ↦ by
      dsimp only [a]; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_pow]; ring
    rw [h0]; exact hasSum_zero
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) ((1 / 4 : ℂ) * polylog 3 1) := by
    refine ((hasSum_polylog_three (z := 1) (by simp)).mul_left (1 / 4 : ℂ)).congr_fun fun k ↦ ?_
    dsimp only [a]
    have hpow : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hden : ((2 * k + 1 : ℕ) + 1 : ℂ) = 2 * (k + 1 : ℂ) := by push_cast; ring
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hpow, one_pow, one_pow, hden]; field_simp [hk]; ring
  have heq : polylog 3 (-1) + polylog 3 1 = 0 + (1 / 4 : ℂ) * polylog 3 1 :=
    hadd.unique (heven.even_add_odd hodd)
  rw [zero_add] at heq; linear_combination heq

/-- The principal complex trilogarithm is continuous on the closed unit disk $\|z\| \le 1$. -/
theorem continuousOn_polylog_three_closedBall :
    ContinuousOn (polylog 3) (Metric.closedBall 0 1) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 3))
      (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
      summable_one_div_add_one_cube fun n z hz ↦ ?_
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast,
      Nat.cast_add_one]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz') (by positivity)
  exact hcont.congr fun z hz ↦
    (hasSum_polylog_three (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).tsum_eq.symm

private lemma hasSum_inv_sq_sub_inv_succ_sq {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) ^ 2)
      (1 / (N : ℝ) ^ 2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k + N ≤ k + 1 + N)) 2))
  · have hsum : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          ((1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) ^ 2) =
          1 / (N : ℝ) ^ 2 - 1 / ((M + N : ℕ) : ℝ) ^ 2 := by
      intro M; induction M with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hsum]
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
    have hzero : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + N : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [sq, one_div_mul_one_div] using h1.mul h1
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ) / (N : ℝ) ^ 2)).sub hzero

/-- Partial-sum tail bound for the complex trilogarithm on the closed unit disk:
for $\|z\| \le 1$ and $N \ge 1$,
$\left\|\mathrm{Li}_3(z) - \sum_{k=0}^{N-1} \frac{z^{k+1}}{(k+1)^3}\right\| \le
\frac{\|z\|^{N+1}}{N^2}$. -/
theorem norm_polylog_three_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖polylog 3 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 3)‖ ≤
      ‖z‖ ^ (N + 1) / (N : ℝ) ^ 2 := by
  have hs := (hasSum_polylog_three hz).summable
  have hsplit : ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 3) +
      ∑' k : ℕ, z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 3) = polylog 3 z := by
    rw [← (hasSum_polylog_three hz).tsum_eq]
    simpa only [Nat.cast_add, add_assoc] using hs.sum_add_tsum_nat_add N
  rw [show polylog 3 z - ∑ k ∈ Finset.range N, z ^ (k + 1) / ((k + 1 : ℂ) ^ 3) =
      ∑' k : ℕ, z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 3) by linear_combination -hsplit]
  have hs_norm : Summable (fun k : ℕ ↦ ‖z ^ (k + N + 1) / (((k + N : ℕ) + 1 : ℂ) ^ 3)‖) :=
    ((summable_nat_add_iff N).mpr (summable_norm_polylog_three_term hz)).congr fun k ↦ by
      rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast]
      push_cast; ring_nf
  have hmaj : HasSum (fun k : ℕ ↦ ‖z‖ ^ (N + 1) *
      ((1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) ^ 2))
      (‖z‖ ^ (N + 1) / (N : ℝ) ^ 2) := by
    simpa only [mul_one_div] using (hasSum_inv_sq_sub_inv_succ_sq hN).mul_left (‖z‖ ^ (N + 1))
  refine (norm_tsum_le_tsum_norm hs_norm).trans (le_of_le_of_eq ?_ hmaj.tsum_eq)
  refine hs_norm.tsum_le_tsum (fun k ↦ ?_) hmaj.summable
  rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast,
    Nat.cast_add_one, ← mul_one_div]
  have hpow : ‖z‖ ^ (k + N + 1) ≤ ‖z‖ ^ (N + 1) := by
    calc ‖z‖ ^ (k + N + 1) = ‖z‖ ^ (N + 1) * ‖z‖ ^ k := by rw [← pow_add]; congr 1; omega
      _ ≤ ‖z‖ ^ (N + 1) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (N + 1) := mul_one _
  have hinv_le : (1 : ℝ) / (((k + N : ℕ) + 1 : ℝ) ^ 3) ≤
      (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) ^ 2 := by
    have hdiff : (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 1 + N : ℕ) : ℝ) ^ 2 =
        (2 * ((k + N : ℕ) : ℝ) + 1) /
          (((k + N : ℕ) : ℝ) ^ 2 * ((k + N : ℕ) + 1 : ℝ) ^ 2) := by
      rw [show ((k + 1 + N : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [(by positivity : (0 : ℝ) < ((k + N : ℕ) : ℝ)).ne',
        (by positivity : (0 : ℝ) < ((k + N : ℕ) + 1 : ℝ)).ne']; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((k + N : ℕ) : ℝ) ^ 2 ≤ (2 * ((k + N : ℕ) : ℝ) + 1) * ((k + N : ℕ) + 1 : ℝ) := by
      nlinarith
    nlinarith [sq_nonneg ((k + N : ℕ) + 1 : ℝ)]
  exact mul_le_mul hpow hinv_le (by positivity) (pow_nonneg (norm_nonneg z) _)

end IntegralAndSeries

/-! ### Slit-Domain Holomorphy, Differentiation, Conjugation, and Inversion -/

section DerivativeConjugationInversion

private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem starConvex_one_slitPlane
    (show 1 + (-z) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hz) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h

private lemma exists_ball_slitPlane_bound {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 - (t : ℂ) * z ∈ Complex.slitPlane ∧ ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ C := by
  have hopen : IsOpen {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  have hsub : {z₀} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨z, t⟩ ⟨rfl, ht⟩; exact one_sub_mul_mem_slitPlane hz₀ ht.1 ht.2
  obtain ⟨u, _, hu_open, _, hzu, hIccv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hu_open z₀ (hzu rfl)
  have hcb_sub : Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := fun ⟨z, t⟩ ⟨hz, ht⟩ ↦
    huv ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hr_pos))), hIccv ht⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖(1 - (p.2 : ℂ) * p.1)⁻¹‖)
      (Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.norm (ContinuousOn.inv₀ (continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn
      fun _ hp ↦ Complex.slitPlane_ne_zero (hcb_sub hp))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall z₀ (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨r / 2, half_pos hr_pos, max C 0, le_max_right _ _, fun z hz t ht ↦ ?_⟩
  have hmem : (z, t) ∈ Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨Metric.ball_subset_closedBall hz, ht⟩
  have hb := hC (z, t) hmem; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact ⟨hcb_sub hmem, hb.trans (le_max_left _ _)⟩

private lemma norm_neg_log_one_sub_mul_le {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {C : ℝ} (hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖(1 - (u : ℂ) * z)⁻¹‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖-Complex.log (1 - (t : ℂ) * z)‖ ≤ t * ‖z‖ * C := by
  have hmem := one_sub_mul_mem_slitPlane hz ht0 ht1
  have hlog : -Complex.log (1 - (t : ℂ) * z) =
      ((t : ℂ) * z) * ∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹ := by
    have h := Complex.log_inv_eq_integral hmem
    rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)] at h
    simpa [Complex.real_smul] using h
  rw [hlog, norm_mul, norm_mul, Complex.norm_of_nonneg ht0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
      C * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hst : s * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1.le ht0, by nlinarith [hs.1, hs.2]⟩
    simpa [Complex.ofReal_mul, mul_assoc] using hbound (s * t) hst
  simpa using hnorm_le

private lemma intervalIntegrable_neg_log_mul_of_norm_le {f : ℝ → ℂ} {M : ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 1)) (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * f t) volume 0 1 := by
  have hcont_full : ContinuousOn (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * f t) (Set.Ioc 0 1) :=
    ContinuousOn.mul (fun t ht ↦ (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log ht.1.ne').neg).continuousWithinAt) hcont
  have hdom : IntegrableOn (fun t : ℝ ↦ (-Real.log t) * M) (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'.neg).mul_const M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine hdom.mono' (hcont_full.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
  rw [norm_mul, Complex.norm_of_nonneg hlog_nn]
  exact mul_le_mul_of_nonneg_left (hbound t ht) hlog_nn

private lemma continuousOn_neg_log_div_Ioc {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    ContinuousOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) (Set.Ioc 0 1) := by
  refine (ContinuousOn.neg fun t ht ↦ ?_).div Complex.continuous_ofReal.continuousOn
    fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2
  exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
    (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)).continuousWithinAt

private lemma intervalIntegrable_neg_log_div_of_slit {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((continuousOn_neg_log_div_Ioc hz).aestronglyMeasurable measurableSet_Ioc) (‖z‖ * C) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have hle := norm_neg_log_one_sub_mul_le hz
    (fun u hu ↦ (hbound z (Metric.mem_ball_self hr) u hu).2) ht.1.le ht.2
  rw [norm_div, Complex.norm_of_nonneg ht.1.le, div_le_iff₀ ht.1]; linarith

private lemma intervalIntegrable_polylog_three_integrand {z : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  have hint := intervalIntegrable_neg_log_mul_of_norm_le (continuousOn_neg_log_div_Ioc hz)
      (M := ‖z‖ * C) fun t ht ↦ by
    have hle := norm_neg_log_one_sub_mul_le hz
      (fun u hu ↦ (hbound z (Metric.mem_ball_self hr) u hu).2) ht.1.le ht.2
    rw [norm_div, Complex.norm_of_nonneg ht.1.le, div_le_iff₀ ht.1]; linarith
  simpa only [mul_div_assoc] using hint

private lemma hasDerivAt_polylog_three_integral {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    HasDerivAt (polylog 3)
      (∫ t : ℝ in (0 : ℝ)..1, ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z₀)⁻¹) z₀ := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz₀
  rw [show polylog 3 = fun z ↦ ∫ t : ℝ in (0 : ℝ)..1,
      ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
      from funext polylog_three_eq_integral]
  have hmeas_F : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable
        (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
        (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    rw [Set.uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_polylog_three_integrand
        (by simpa using (hbound z hz 1 ⟨zero_le_one, le_rfl⟩).1))).1
  have hF'_int : IntervalIntegrable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z₀)⁻¹) volume 0 1 :=
    intervalIntegrable_neg_log_mul_of_norm_le
      (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz₀ ht.1.le ht.2))
      fun t ht ↦ (hbound z₀ (Metric.mem_ball_self hr) t ⟨ht.1.le, ht.2⟩).2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
    (F' := fun z t ↦ ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z)⁻¹)
    (bound := fun t ↦ (-Real.log t) * C)
    (Metric.ball_mem_nhds z₀ hr) hmeas_F (intervalIntegrable_polylog_three_integrand hz₀)
    (by rw [Set.uIoc_of_le zero_le_one]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hF'_int).1)
    ?_ (intervalIntegral.intervalIntegrable_log'.neg.mul_const C) ?_).2
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    rw [norm_mul, Complex.norm_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_left (hbound z hz t ⟨ht.1.le, ht.2⟩).2 hlog_nn
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem := (hbound z hz t ⟨ht.1.le, ht.2⟩).1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    refine (((hlin.clog hmem).neg.const_mul ((-Real.log t : ℝ) : ℂ)).div_const
      (t : ℂ)).congr_deriv ?_
    field_simp [ht0]

/-- Complex derivative of the trilogarithm at the origin: $\mathrm{Li}_3'(0) = 1$. -/
theorem hasDerivAt_polylog_three_zero : HasDerivAt (polylog 3) 1 0 := by
  refine (hasDerivAt_polylog_three_integral (z₀ := 0)
    (by simp [Complex.mem_slitPlane_iff])).congr_deriv ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa using integral_Ioc_ofReal_neg_log_mul_pow_unit 0

/-- Complex derivative of the trilogarithm away from the branch cut $[1, \infty)$ and the origin:
$\mathrm{Li}_3'(z) = \frac{\mathrm{Li}_2(z)}{z}$. -/
theorem hasDerivAt_polylog_three {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    HasDerivAt (polylog 3) (polylog 2 z / z) z := by
  refine (hasDerivAt_polylog_three_integral hz).congr_deriv ?_
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  let G : ℝ → ℂ := fun t ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z))
  let G' : ℝ → ℂ := fun t ↦
    -((-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) +
      z * (((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z)⁻¹)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht ↦ by
    have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2.le
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ ((-Real.log s : ℝ) : ℂ)) (-((t : ℂ))⁻¹) t :=
      (((Real.hasDerivAt_log ht.1.ne').neg).ofReal_comp).congr_deriv (by push_cast; ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) (-z) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const
        z).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun s : ℝ ↦ -Complex.log (1 - (s : ℂ) * z))
        (z * (1 - (t : ℂ) * z)⁻¹) t := (hlin.clog_real hmem).neg.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_; dsimp only [G']; field_simp [ht0]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ -((-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))) volume 0 1 :=
    (intervalIntegrable_neg_log_div_of_slit hz).neg
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ z * (((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z)⁻¹)) volume 0 1 :=
    (intervalIntegrable_neg_log_mul_of_norm_le (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz ht.1.le ht.2))
      fun t ht ↦ (hbound z (Metric.mem_ball_self hr) t ⟨ht.1.le, ht.2⟩).2).const_mul z
  have ha : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at hc
    refine squeeze_zero_norm' ?_
      (by simpa [neg_mul] using (hc.neg.mul_const (‖z‖ * C)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have hle := norm_neg_log_one_sub_mul_le hz
      (fun u hu ↦ (hbound z (Metric.mem_ball_self hr) u hu).2) ht.1.le ht.2.le
    rw [norm_mul, Complex.norm_of_nonneg hlog_nn]
    calc (-Real.log t) * ‖-Complex.log (1 - (t : ℂ) * z)‖
        ≤ (-Real.log t) * (t * ‖z‖ * C) := mul_le_mul_of_nonneg_left hle hlog_nn
      _ = -(t * Real.log t * (‖z‖ * C)) := by ring
  have hb : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ)) 1 :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log one_ne_zero).neg
    have hc2 : ContinuousAt (fun t : ℝ ↦ -Complex.log (1 - (t : ℂ) * z)) 1 :=
      ContinuousAt.neg (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
        (Complex.differentiableAt_log (by simpa using hz)).continuousAt (by fun_prop))
    convert (hc1.mul hc2).tendsto.mono_left nhdsWithin_le_nhds; simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (hint1.add hint2) ha hb
  rw [sub_zero, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, ← polylog_two_eq_integral] at hftc
  exact eq_div_of_mul_eq hz0 (by rw [mul_comm]; linear_combination hftc)

/-- Euler differential equation for the complex trilogarithm on the slit domain
$1 - z \in \mathbb{C} \setminus (-\infty, 0]$: $z\,\mathrm{Li}_3'(z) = \mathrm{Li}_2(z)$. -/
theorem mul_deriv_polylog_three {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * deriv (polylog 3) z = polylog 2 z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [(hasDerivAt_polylog_three hz hz0).deriv, mul_div_cancel₀ _ hz0]

/-- The principal complex trilogarithm is continuous on the slit domain
$\{z \in \mathbb{C} : 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
theorem continuousOn_polylog_three_slit :
    ContinuousOn (polylog 3) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  fun _ hz ↦ (hasDerivAt_polylog_three_integral hz).continuousAt.continuousWithinAt

/-- Schwarz reflection for the complex trilogarithm:
$\mathrm{Li}_3(\overline{z}) = \overline{\mathrm{Li}_3(z)}$ whenever
$1 - z \in \mathbb{C} \setminus (-\infty, 0]$ or $z = 1$. -/
theorem polylog_three_conj {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane ∨ z = 1) :
    polylog 3 (starRingEnd ℂ z) = starRingEnd ℂ (polylog 3 z) := by
  rcases hz with hz | rfl
  · rw [polylog_three_eq_integral, polylog_three_eq_integral]
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (intervalIntegrable_polylog_three_integrand hz)
    change _ = Complex.conjCLE.toContinuousLinearMap _
    rw [← hcomm]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2
    have hconj : 1 - (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (1 - (t : ℂ) * z) := by simp
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, map_mul, map_neg,
      Complex.conj_ofReal, hconj]
    rw [Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hmem)]
  · rw [map_one]
    have h1 := hasSum_polylog_three (z := 1) (by simp)
    exact h1.unique ((Complex.conjCLE.toContinuousLinearMap.hasSum h1).congr_fun fun _ ↦ by simp)

/-- Exponential-argument derivative of the trilogarithm on the slit domain:
$\frac{\mathrm{d}}{\mathrm{d}w}\mathrm{Li}_3(e^w) = \mathrm{Li}_2(e^w)$ whenever
$1 - e^w \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_polylog_three_exp {z : ℂ} (hz : 1 - Complex.exp z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ polylog 3 (Complex.exp w)) (polylog 2 (Complex.exp z)) z :=
  ((hasDerivAt_polylog_three hz (Complex.exp_ne_zero z)).comp z
    (Complex.hasDerivAt_exp z)).congr_deriv (div_mul_cancel₀ _ (Complex.exp_ne_zero z))

/-- Exponential-argument derivative of the dilogarithm on the slit domain:
$\frac{\mathrm{d}}{\mathrm{d}w}\mathrm{Li}_2(e^w) = -\log(1 - e^w)$ whenever
$1 - e^w \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_polylog_two_exp {z : ℂ} (hz : 1 - Complex.exp z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ polylog 2 (Complex.exp w)) (-Complex.log (1 - Complex.exp z)) z :=
  ((hasDerivAt_polylog_two hz (Complex.exp_ne_zero z)).comp z
    (Complex.hasDerivAt_exp z)).congr_deriv (div_mul_cancel₀ _ (Complex.exp_ne_zero z))

private lemma inv_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢; rw [Complex.inv_re, Complex.inv_im]
  rcases hz with hre | him
  · exact Or.inl (div_pos hre (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inl hre))))
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him)
      (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inr him))).ne')

private lemma one_sub_mem_slitPlane_of_neg_mem_slitPlane {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) : 1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simp only [Complex.neg_re] at hre; simp only [Complex.sub_re, Complex.one_re]; linarith
  · right; simp only [Complex.neg_im, neg_ne_zero] at him
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; exact him

private lemma isPreconnected_of_starConvex {x : ℂ} {s : Set ℂ} (hx : x ∈ s)
    (hs : StarConvex ℝ x s) : IsPreconnected s :=
  (IsPathConnected.isConnected ⟨x, hx, fun y hy ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y,
    by fun_prop⟩, by simp, by simp⟩, fun t ↦ hs hy (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel 1 _)⟩⟩).isPreconnected

/-- Trilogarithm inversion formula on $-z \in \mathbb{C} \setminus (-\infty, 0]$:
$\mathrm{Li}_3(z) - \mathrm{Li}_3(z^{-1}) = -\frac{1}{6}(\log(-z))^3 - \frac{\pi^2}{6}\log(-z)$. -/
theorem polylog_three_sub_polylog_three_inv {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    polylog 3 z - polylog 3 z⁻¹ =
      -(1 / 6 : ℂ) * (Complex.log (-z)) ^ 3 - (Real.pi ^ 2 / 6 : ℂ) * Complex.log (-z) := by
  let S : Set ℂ := {w : ℂ | -w ∈ Complex.slitPlane}
  let g : ℂ → ℂ := fun w ↦
    polylog 3 w - polylog 3 w⁻¹ + (1 / 6 : ℂ) * (Complex.log (-w)) ^ 3 +
      (Real.pi ^ 2 / 6 : ℂ) * Complex.log (-w)
  have hS_open : IsOpen S := Complex.isOpen_slitPlane.preimage continuous_neg
  have hS_conn : IsPreconnected S := by
    rw [show S = (fun w : ℂ ↦ -w) '' Complex.slitPlane by ext w; simp [S]]
    exact (isPreconnected_of_starConvex (by simp [Complex.mem_slitPlane_iff])
      starConvex_one_slitPlane).image _ continuous_neg.continuousOn
  have hg_deriv : ∀ w ∈ S, HasDerivAt g 0 w := fun w hw ↦ by
    have hw0 : w ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hw)
    have h1 := hasDerivAt_polylog_three (one_sub_mem_slitPlane_of_neg_mem_slitPlane hw) hw0
    have h2 := (hasDerivAt_polylog_three
      (one_sub_mem_slitPlane_of_neg_mem_slitPlane (by simpa [inv_neg] using inv_mem_slitPlane hw))
      (inv_ne_zero hw0)).comp w (hasDerivAt_inv hw0)
    have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (-u)) (-1 / (-w)) w :=
      (hasDerivAt_id w).neg.clog hw
    have h3 := (hlog.pow 3).const_mul (1 / 6 : ℂ)
    have h4 := hlog.const_mul (Real.pi ^ 2 / 6 : ℂ)
    refine (((h1.sub h2).add h3).add h4).congr_deriv ?_
    have h2inv : polylog 2 w⁻¹ =
        -(Real.pi ^ 2 / 6 : ℂ) - (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2 - polylog 2 w := by
      linear_combination polylog_two_add_polylog_two_inv hw
    rw [h2inv]; field_simp [hw0]; ring
  have hconst : g z = g (-1) := hS_open.is_const_of_deriv_eq_zero hS_conn
    (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hg_deriv w hw).deriv) hz (by simp [S, Complex.mem_slitPlane_iff])
  have hval : g (-1) = 0 := by simp [g]
  rw [hval] at hconst; dsimp only [g] at hconst; linear_combination hconst

/-- Analyticity of the principal complex trilogarithm on the slit domain
$\{z \in \mathbb{C} : 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
theorem analyticAt_polylog_three {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (polylog 3) z := by
  have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hdiff : DifferentiableOn ℂ (polylog 3) {w : ℂ | 1 - w ∈ Complex.slitPlane} := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; exact hasDerivAt_polylog_three_zero.differentiableAt.differentiableWithinAt
    · exact (hasDerivAt_polylog_three hw hw0).differentiableAt.differentiableWithinAt
  exact (hdiff.analyticOnNhd hopen) z hz

end DerivativeConjugationInversion

/-! ### Nontriviality Witness -/

section Witnesses

/-- Nontriviality witness: $1 \le \mathrm{Re}\,\mathrm{Li}_3(1)$ and hence
$\mathrm{Li}_3(1) \ne 0$. -/
theorem polylog_three_one_ne_zero : polylog 3 1 ≠ 0 := by
  have hs := hasSum_polylog_three (z := 1) (by simp)
  have hre : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) (polylog 3 1).re :=
    (Complex.reCLM.hasSum hs).congr_fun fun n ↦ by
      rw [Complex.reCLM_apply, show ((1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 3)) =
        (((1 : ℝ) / ((n + 1 : ℝ) ^ 3) : ℝ) : ℂ) by push_cast; simp, Complex.ofReal_re]
  have hge : (1 : ℝ) ≤ (polylog 3 1).re := by
    simpa using le_hasSum hre (0 : ℕ) (fun _ _ ↦ by positivity)
  intro h0; rw [h0, Complex.zero_re] at hge; linarith

end Witnesses

end TauCeti.Polylog
