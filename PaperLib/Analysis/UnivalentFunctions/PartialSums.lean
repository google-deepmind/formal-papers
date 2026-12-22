module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Alexander Integral Transform, Maclaurin Partial Sums, and Silverman Real-Part Bounds

Develops three classical tools in geometric function theory on `Metric.ball (0 : ℂ) 1`:

1. **The Alexander integral transform** `Complex.alexanderTransform f z`, defined by the radial
   integral `∫ t in (0 : ℝ)..1, z * dslope f 0 ((t : ℂ) * z)` representing
   $\int_0^z \frac{f(w)}{w}\,dw$: power-series expansion `∑_{n ≥ 1} (a_n / n) z^n`, holomorphy on
   `Metric.ball (0 : ℂ) 1`, derivative `deriv (alexanderTransform f) z = dslope f 0 z`, closure of
   `Complex.IsNormalizedAnalytic`, and Taylor-coefficient formula.
2. **Maclaurin partial sums** `Complex.maclaurinPartialSum f N z`: truncated Maclaurin polynomials
   up to degree `< N`, recurrence, differentiation `deriv (maclaurinPartialSum f (N + 1))`, and
   difference quotients at `0`.
3. **Silverman–Silvia partial-sum real-part inequalities**: sharp lower bounds on
   `(F z / P m z).re` and `(P m z / F z).re` for power series `F z = 1 + ∑_{n ≥ 1} c_n z^n` and
   their `m`-th partial sums `P m z = 1 + ∑_{n=1}^m c_n z^n` under the weighted $\ell^1$ tail
   bound `∑_{n=1}^m ‖c_n‖ + K * ∑_{n=m+1}^∞ ‖c_n‖ ≤ 1` (`1 ≤ K`), together with direct
   applications to `Complex.IsNormalizedAnalytic` functions, their derivatives, and their Alexander
   transforms.

## Main declarations

- `Complex.alexanderTransform`, `Complex.alexanderTransform_def`,
  `Complex.alexanderTransform_apply`, `Complex.alexanderTransform_zero`,
  `Complex.alexanderTransform_congr`, `Complex.hasSum_alexanderTransform`,
  `Complex.differentiableOn_alexanderTransform`, `Complex.hasDerivAt_alexanderTransform`,
  `Complex.deriv_alexanderTransform`, `Complex.mul_deriv_alexanderTransform_eq`,
  `Complex.deriv_alexanderTransform_zero`, `Complex.IsNormalizedAnalytic.alexanderTransform`,
  `Complex.iteratedDeriv_alexanderTransform_zero_div_factorial`, `Complex.alexanderTransform_id`,
  `Complex.alexanderTransform_add_sq`.
- `Complex.maclaurinPartialSum`, `Complex.maclaurinPartialSum_def`,
  `Complex.maclaurinPartialSum_apply`, `Complex.maclaurinPartialSum_zero`,
  `Complex.maclaurinPartialSum_succ`, `Complex.maclaurinPartialSum_at_zero`,
  `Complex.differentiable_maclaurinPartialSum`, `Complex.hasDerivAt_maclaurinPartialSum`,
  `Complex.deriv_maclaurinPartialSum`, `Complex.maclaurinPartialSum_eq_sum_of_hasSum_on_ball`,
  `Complex.dslope_maclaurinPartialSum_zero`.
- `Complex.re_div_pos_iff_norm_sub_lt_norm_add`,
  `Complex.re_div_nonneg_iff_norm_sub_le_norm_add`,
  `Complex.re_one_add_tsum_div_partialSum_gt`,
  `Complex.re_one_add_tsum_div_partialSum_ge`,
  `Complex.re_partialSum_div_one_add_tsum_gt`,
  `Complex.re_partialSum_div_one_add_tsum_ge`,
  `Complex.re_one_add_tsum_div_partialSum_gt_of_le`,
  `Complex.re_partialSum_div_one_add_tsum_gt_of_le`,
  `Complex.IsNormalizedAnalytic.re_dslope_div_dslope_maclaurinPartialSum_gt`,
  `Complex.IsNormalizedAnalytic.re_div_maclaurinPartialSum_gt`,
  `Complex.IsNormalizedAnalytic.re_dslope_maclaurinPartialSum_div_dslope_gt`,
  `Complex.IsNormalizedAnalytic.re_maclaurinPartialSum_div_gt`,
  `Complex.IsNormalizedAnalytic.re_deriv_div_deriv_maclaurinPartialSum_gt`,
  `Complex.IsNormalizedAnalytic.re_deriv_maclaurinPartialSum_div_deriv_gt`,
  `Complex.IsNormalizedAnalytic.re_alexanderTransform_div_maclaurinPartialSum_gt`,
  `Complex.IsNormalizedAnalytic.re_maclaurinPartialSum_div_alexanderTransform_gt`,
  `Complex.not_re_one_add_two_mul_nonneg`.

## References

* Basem Aref Frasin, *Partial sums of generalized Rabotnov function*, arXiv:2210.14294 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval Nat

namespace Complex

/-! ### Private power-series and Taylor helpers on the open unit disc -/

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖(iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by positivity [norm_nonneg z]
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr1
  have hsum_r := (hasSum_taylorSeries_on_ball hf hr_mem).summable
  have hlim : Tendsto (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ • ((r : ℂ) - 0) ^ n •
      iteratedDeriv n f 0‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum_r.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  have hbound (n : ℕ) :
      ‖(iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n‖ ≤ C * (‖z‖ / r) ^ n := by
    have hCn : ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n ≤ C := by
      have hm := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
      simpa [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hm
    have hpow : ‖(iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n‖ =
        (‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n) * (‖z‖ / r) ^ n := by
      have hdiv : (‖z‖ / r) ^ n = ‖z‖ ^ n / r ^ n := div_pow _ _ _
      rw [norm_mul, norm_pow, hdiv, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hCn (by positivity)
  have hgeom : Summable fun n : ℕ ↦ C * (‖z‖ / r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hzr)).mul_left C
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom

private lemma summable_norm_taylorCoeff_succ_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖(iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)) * z ^ n‖ := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr_pos : 0 < r := by positivity [norm_nonneg z]
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hsum := (summable_norm_taylorCoeff_mul_pow hf hr_mem).comp_injective Nat.succ_injective
  have hdiv : Summable fun n : ℕ ↦
      ‖(iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)) * (r : ℂ) ^ (n + 1)‖ / r :=
    hsum.div_const r
  refine hdiv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hle : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) hzr.le n
  rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr_pos.ne']
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

private lemma hasSum_dslope_taylorSeries_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)) * w ^ n)
      (dslope f 0 w) := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [dslope_same]
    refine (hasSum_ite_eq (0 : ℕ) (deriv f 0)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [iteratedDeriv_one]
    · simp [hn, zero_pow hn]
  · have hsum_f : HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * w ^ n) (f w) := by
      refine (hasSum_taylorSeries_on_ball hf hw).congr_fun fun n ↦ ?_
      simp [div_eq_inv_mul, mul_comm, mul_left_comm]
    rw [← hasSum_nat_add_iff' 1] at hsum_f
    simp only [Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, hf0, pow_zero, mul_one, sub_zero] at hsum_f
    have hsum_div := hsum_f.div_const w
    rw [dslope_of_ne _ hw0, slope_def_field, hf0, sub_zero, sub_zero]
    refine hsum_div.congr_fun fun n ↦ ?_
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hw0]

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact hρ1
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  exact
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [eball_zero_one_eq_ball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }

private lemma iteratedDeriv_zero_div_factorial_eq_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = a n := by
  have hp := hasFPowerSeriesOnBall_ofScalars_of_hasSum hsum
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := zero_lt_one.trans_le hp.r_le
  have hev : f =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum z hz).tsum_eq.symm
  rw [hev.iteratedDeriv_eq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-! ### Alexander integral transform -/

section AlexanderTransform

/-- The Alexander integral transform $\mathbb{I}[f](z) = \int_0^z \frac{f(t)}{t}\,dt$,
represented radially as $\int_0^1 z\,\mathrm{dslope}\,f\,0\,(t z)\,dt$. -/
noncomputable def alexanderTransform (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * dslope f 0 ((t : ℂ) * z)

/-- Definitional formula for `Complex.alexanderTransform` as a function `ℂ → ℂ`. -/
theorem alexanderTransform_def (f : ℂ → ℂ) :
    alexanderTransform f = fun z ↦ ∫ t in (0 : ℝ)..1, z * dslope f 0 ((t : ℂ) * z) := by
  ext z; rw [alexanderTransform]

/-- Pointwise evaluation formula for `Complex.alexanderTransform`. -/
@[simp, grind =]
theorem alexanderTransform_apply (f : ℂ → ℂ) (z : ℂ) :
    alexanderTransform f z = ∫ t in (0 : ℝ)..1, z * dslope f 0 ((t : ℂ) * z) := by
  rw [alexanderTransform]

/-- The Alexander transform vanishes at the origin. -/
theorem alexanderTransform_zero (f : ℂ → ℂ) : alexanderTransform f 0 = 0 := by
  simp [alexanderTransform_apply]

/-- Agreement on `Metric.ball (0 : ℂ) 1` is preserved by `Complex.alexanderTransform` on
`Metric.ball (0 : ℂ) 1`. -/
theorem alexanderTransform_congr {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (alexanderTransform f₁) (alexanderTransform f₂) (Metric.ball 0 1) := by
  intro z hz
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv f₁ 0 = deriv f₂ 0 :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq
  have hdslope : ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope f₁ 0 w = dslope f₂ 0 w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [dslope_same, hd]
    · simp only [dslope_of_ne _ hw0, slope_def_field, heq hw, heq h0]
  rw [alexanderTransform_apply, alexanderTransform_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  rw [hdslope _ htz]

/-- Power-series expansion of `Complex.alexanderTransform f` on `Metric.ball (0 : ℂ) 1`:
`alexanderTransform f z = ∑_{n ≥ 1} (a_n / n) z^n` when `f` is holomorphic on `Metric.ball 0 1`
with `f 0 = 0`. -/
theorem hasSum_alexanderTransform {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then (0 : ℂ)
        else iteratedDeriv n f 0 / (n.factorial : ℂ) / (n : ℂ)) * z ^ n)
      (alexanderTransform f z) := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  let F : ℕ → ℝ → ℂ := fun n t ↦ z * (a (n + 1) * ((t : ℂ) * z) ^ n)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ι 0 1)) :=
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hsum_bound : Summable fun n : ℕ ↦ ‖z‖ * ‖a (n + 1) * z ^ n‖ :=
    (summable_norm_taylorCoeff_succ_mul_pow hf hz).mul_left ‖z‖
  have hF_bound (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ‖F n t‖ ≤ ‖z‖ * ‖a (n + 1) * z ^ n‖ := by
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht01 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, mul_pow]
    calc ‖z‖ * (‖a (n + 1)‖ * (|t| ^ n * ‖z‖ ^ n))
        ≤ ‖z‖ * (‖a (n + 1)‖ * (1 ^ n * ‖z‖ ^ n)) := by
          gcongr
      _ = ‖z‖ * ‖a (n + 1) * z ^ n‖ := by rw [one_pow, one_mul, norm_mul, norm_pow]
  have hF_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n : ℕ ↦ F n t) (z * dslope f 0 ((t : ℂ) * z)) := by
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
    exact (hasSum_dslope_taylorSeries_on_ball hf hf0 htz).mul_left z
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ ‖z‖ * ‖a (n + 1) * z ^ n‖) hF_meas hF_bound
    (Filter.Eventually.of_forall fun _ _ ↦ hsum_bound) intervalIntegrable_const hF_lim
  have hterm (n : ℕ) :
      ∫ t in (0 : ℝ)..1, F n t = (a (n + 1) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    have hF_eq : (fun t : ℝ ↦ F n t) = fun t : ℝ ↦ (a (n + 1) * z ^ (n + 1)) * (t : ℂ) ^ n := by
      ext t; dsimp only [F]; rw [mul_pow, pow_succ']; ring
    rw [hF_eq, intervalIntegral.integral_const_mul]
    have hpow : ∫ t in (0 : ℝ)..1, ((t : ℂ) ^ n) = ((n + 1 : ℕ) : ℂ)⁻¹ := by
      have hcast : (fun t : ℝ ↦ ((t : ℂ) ^ n)) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by
        ext t; push_cast; rfl
      rw [hcast, intervalIntegral.integral_ofReal, _root_.integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      push_cast; ring
    rw [hpow]; ring
  have hint' : HasSum (fun n : ℕ ↦ (a (n + 1) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1))
      (alexanderTransform f z) := by
    rw [alexanderTransform_apply]
    exact hint.congr_fun fun n ↦ (hterm n).symm
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
  refine hint'.congr_fun fun n ↦ ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, a]

/-- `Complex.alexanderTransform f` is complex differentiable on `Metric.ball (0 : ℂ) 1`
whenever `f` is complex differentiable on `Metric.ball (0 : ℂ) 1` and `f 0 = 0`. -/
theorem differentiableOn_alexanderTransform {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    DifferentiableOn ℂ (alexanderTransform f) (Metric.ball 0 1) := by
  have hp := hasFPowerSeriesOnBall_ofScalars_of_hasSum
    (fun _ hz ↦ hasSum_alexanderTransform hf hf0 hz)
  rw [← eball_zero_one_eq_ball]
  exact hp.differentiableOn

/-- `HasDerivAt` formula for `Complex.alexanderTransform`: for `z ∈ Metric.ball (0 : ℂ) 1`,
`HasDerivAt (alexanderTransform f) (dslope f 0 z) z`. -/
theorem hasDerivAt_alexanderTransform {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (alexanderTransform f) (dslope f 0 z) z := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n / (n : ℂ)
  have hsum_deriv : HasSum (fun n : ℕ ↦ c (n + 1) * ((n + 1 : ℕ) : ℂ) * z ^ n) (dslope f 0 z) := by
    refine (hasSum_dslope_taylorSeries_on_ball hf hf0 hz).congr_fun fun n ↦ ?_
    simp only [c, Nat.succ_ne_zero, ↓reduceIte, a]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [div_mul_cancel₀ _ hn1]
  have hr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R := by positivity [norm_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR_mem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR1
  let g : ℕ → ℂ → ℂ := fun n w ↦ c n * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ c n * ((n : ℂ) * w ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ‖a n‖ * R ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (summable_norm_taylorCoeff_succ_mul_pow hf hR_mem).congr fun n ↦ ?_
    simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, a]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hg : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n w) w :=
    fun n w _ ↦ ((hasDerivAt_pow n w).const_mul (c n))
  have hg' : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖g' n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rcases n with _ | n
    · simp [g', u]
    · simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c, a]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hterm_eq : c (n + 1) * (((n + 1 : ℕ) : ℂ) * w ^ n) = a (n + 1) * w ^ n := by
        simp only [c, Nat.succ_ne_zero, ↓reduceIte]
        field_simp [hn1]
      change ‖c (n + 1) * (((n + 1 : ℕ) : ℂ) * w ^ n)‖ ≤ ‖a (n + 1)‖ * R ^ n
      rw [hterm_eq, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := mem_ball_self hR_pos
  have hg0 : Summable (fun n : ℕ ↦ g n 0) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases n with _ | _ | n
    · exact absurd rfl hn.1
    · exact absurd rfl hn.2
    · simp [g, zero_pow (Nat.succ_ne_zero (n + 1))]
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' h0_mem hg0 hzR
  have hfun_eq : (fun w ↦ ∑' n : ℕ, g n w) =ᶠ[𝓝 z] alexanderTransform f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
    exact (hasSum_alexanderTransform hf hf0 (Metric.ball_subset_ball hR1.le hw)).tsum_eq
  have hsum_g' : ∑' n : ℕ, g' n z = dslope f 0 z := by
    have hs : HasSum (fun n : ℕ ↦ g' n z) (dslope f 0 z) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, g', Nat.cast_zero, zero_mul, mul_zero, sub_zero]
      exact hsum_deriv.congr_fun fun n ↦ by simp [mul_assoc]
    exact hs.tsum_eq
  rw [hsum_g'] at hd_tsum
  exact hd_tsum.congr_of_eventuallyEq hfun_eq.symm

/-- Pointwise derivative of `Complex.alexanderTransform f` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_alexanderTransform {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (alexanderTransform f) z = dslope f 0 z :=
  (hasDerivAt_alexanderTransform hf hf0 hz).deriv

/-- Differential identity `z * deriv (alexanderTransform f) z = f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem mul_deriv_alexanderTransform_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (alexanderTransform f) z = f z := by
  rw [deriv_alexanderTransform hf hf0 hz]
  have h := sub_smul_dslope f 0 z
  rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
  exact h

/-- Derivative of `Complex.alexanderTransform f` at `0` equals `deriv f 0`. -/
theorem deriv_alexanderTransform_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    deriv (alexanderTransform f) 0 = deriv f 0 := by
  rw [deriv_alexanderTransform hf hf0 (mem_ball_self one_pos), dslope_same]

/-- The normalized analytic class $\mathcal{A}$ is closed under `Complex.alexanderTransform`. -/
theorem IsNormalizedAnalytic.alexanderTransform {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (Complex.alexanderTransform f) := by
  rw [isNormalizedAnalytic_iff]
  exact ⟨differentiableOn_alexanderTransform hf.differentiableOn hf.map_zero,
    alexanderTransform_zero f,
    (deriv_alexanderTransform_zero hf.differentiableOn hf.map_zero).trans hf.deriv_zero⟩

/-- Taylor coefficients of `Complex.alexanderTransform f` at `0`: for `n : ℕ`,
`iteratedDeriv (n + 1) (alexanderTransform f) 0 / (n + 1)! = a_{n+1} / (n + 1)`. -/
theorem iteratedDeriv_alexanderTransform_zero_div_factorial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (n : ℕ) :
    iteratedDeriv (n + 1) (alexanderTransform f) 0 / ((n + 1).factorial : ℂ) =
      iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ) / ((n + 1 : ℕ) : ℂ) := by
  have h := iteratedDeriv_zero_div_factorial_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_alexanderTransform hf hf0 hz) (n + 1)
  simpa [Nat.succ_ne_zero] using h

/-- Positive witness: `Complex.alexanderTransform id z = z` for all `z : ℂ`. -/
theorem alexanderTransform_id (z : ℂ) : alexanderTransform id z = z := by
  have hd : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp [dslope_same]
    · simp [dslope_of_ne _ hw, slope_def_field, hw]
  simp [alexanderTransform_apply, hd]

/-- Concrete witness: `Complex.alexanderTransform (fun w ↦ w + w ^ 2) z = z + z ^ 2 / 2` for all
`z : ℂ`. -/
theorem alexanderTransform_add_sq (z : ℂ) :
    alexanderTransform (fun w ↦ w + w ^ 2) z = z + z ^ 2 / 2 := by
  have hd : ∀ w : ℂ, dslope (fun u : ℂ ↦ u + u ^ 2) 0 w = 1 + w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw
      have hderiv : deriv (fun u : ℂ ↦ u + u ^ 2) 0 = 1 := by simp
      rw [dslope_same, hderiv, add_zero]
    · rw [dslope_of_ne _ hw, slope_def_field, sub_zero, zero_pow two_ne_zero, add_zero, sub_zero]
      have hne : w - 0 ≠ 0 := by simpa using hw
      field_simp [hne]
  rw [alexanderTransform_apply]
  have hint : (fun t : ℝ ↦ z * dslope (fun u : ℂ ↦ u + u ^ 2) 0 ((t : ℂ) * z)) =
      fun t : ℝ ↦ z + z ^ 2 * (t : ℂ) := funext fun t ↦ by rw [hd]; ring
  have hgi : IntervalIntegrable (fun t : ℝ ↦ z ^ 2 * (t : ℂ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hint, intervalIntegral.integral_add intervalIntegrable_const hgi]
  rw [intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul]
  have ht : ∫ t in (0 : ℝ)..1, (t : ℂ) = 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, _root_.integral_id]
    norm_num
  rw [ht]; ring

end AlexanderTransform

/-! ### Maclaurin partial sums -/

section MaclaurinPartialSums

/-- The `N`-th Maclaurin partial sum of `f : ℂ → ℂ` centered at `0` (summing degrees `< N`):
`∑_{n < N} (f^{(n)}(0) / n!) z^n`. -/
noncomputable def maclaurinPartialSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n

/-- Definitional formula for `Complex.maclaurinPartialSum f N` as a function `ℂ → ℂ`. -/
theorem maclaurinPartialSum_def (f : ℂ → ℂ) (N : ℕ) :
    maclaurinPartialSum f N =
      fun z ↦ ∑ n ∈ Finset.range N, (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n := by
  ext z; rw [maclaurinPartialSum]

/-- Pointwise evaluation formula for `Complex.maclaurinPartialSum`. -/
@[simp, grind =]
theorem maclaurinPartialSum_apply (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    maclaurinPartialSum f N z =
      ∑ n ∈ Finset.range N, (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n := by
  rw [maclaurinPartialSum]

/-- The zeroth Maclaurin partial sum vanishes identically. -/
theorem maclaurinPartialSum_zero (f : ℂ → ℂ) (z : ℂ) : maclaurinPartialSum f 0 z = 0 := by
  simp [maclaurinPartialSum_apply]

/-- Successor recurrence for `Complex.maclaurinPartialSum`. -/
theorem maclaurinPartialSum_succ (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    maclaurinPartialSum f (N + 1) z =
      maclaurinPartialSum f N z + (iteratedDeriv N f 0 / (N.factorial : ℂ)) * z ^ N := by
  simp [maclaurinPartialSum_apply, Finset.sum_range_succ]

/-- Evaluation at `0`: for `1 ≤ N`, `maclaurinPartialSum f N 0 = f 0`. -/
theorem maclaurinPartialSum_at_zero (f : ℂ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    maclaurinPartialSum f N 0 = f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [maclaurinPartialSum_apply, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [zero_pow hb]
  · simp

/-- Every `Complex.maclaurinPartialSum f N` is entire complex differentiable on `ℂ`. -/
theorem differentiable_maclaurinPartialSum (f : ℂ → ℂ) (N : ℕ) :
    Differentiable ℂ (maclaurinPartialSum f N) := by
  rw [maclaurinPartialSum_def]
  exact Differentiable.fun_sum fun n _ ↦ (differentiable_pow n).const_mul _

/-- `HasDerivAt` formula for `Complex.maclaurinPartialSum f (N + 1)`. -/
theorem hasDerivAt_maclaurinPartialSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    HasDerivAt (maclaurinPartialSum f (N + 1))
      (∑ n ∈ Finset.range N, (iteratedDeriv (n + 1) f 0 / (n.factorial : ℂ)) * z ^ n) z := by
  rw [maclaurinPartialSum_def]
  have hsum : HasDerivAt (fun w ↦ ∑ n ∈ Finset.range (N + 1),
      (iteratedDeriv n f 0 / (n.factorial : ℂ)) * w ^ n)
      (∑ n ∈ Finset.range (N + 1),
        (iteratedDeriv n f 0 / (n.factorial : ℂ)) * ((n : ℂ) * z ^ (n - 1))) z := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    simpa using ((hasDerivAt_pow n z).const_mul (iteratedDeriv n f 0 / (n.factorial : ℂ)))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hn1]

/-- Derivative of `Complex.maclaurinPartialSum f (N + 1)`:
`deriv (maclaurinPartialSum f (N + 1)) z = maclaurinPartialSum (deriv f) N z`. -/
theorem deriv_maclaurinPartialSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    deriv (maclaurinPartialSum f (N + 1)) z = maclaurinPartialSum (deriv f) N z := by
  rw [(hasDerivAt_maclaurinPartialSum f N z).deriv, maclaurinPartialSum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_succ']

/-- On `Metric.ball (0 : ℂ) 1`, if `f` has power series `∑' n, a n * z ^ n`, then
`maclaurinPartialSum f N z = ∑ n ∈ Finset.range N, a n * z ^ n`. -/
theorem maclaurinPartialSum_eq_sum_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    (N : ℕ) (z : ℂ) :
    maclaurinPartialSum f N z = ∑ n ∈ Finset.range N, a n * z ^ n := by
  rw [maclaurinPartialSum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_zero_div_factorial_eq_of_hasSum_on_ball hsum n]

/-- For `f 0 = 0`, the difference quotient `dslope (maclaurinPartialSum f (N + 1)) 0 z` equals
`∑ n ∈ Finset.range N, (iteratedDeriv (n + 1) f 0 / (n + 1)!) * z ^ n`. -/
theorem dslope_maclaurinPartialSum_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) (N : ℕ) (z : ℂ) :
    dslope (maclaurinPartialSum f (N + 1)) 0 z =
      ∑ n ∈ Finset.range N, (iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)) * z ^ n := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, deriv_maclaurinPartialSum]
    cases N with
    | zero => simp
    | succ m =>
      rw [maclaurinPartialSum_at_zero _ (Nat.succ_pos m), Finset.sum_eq_single 0]
      · simp [iteratedDeriv_one]
      · intro b _ hb; simp [zero_pow hb]
      · simp
  · rw [dslope_of_ne _ hz, slope_def_field, maclaurinPartialSum_at_zero _ (Nat.succ_pos N), hf0,
      sub_zero, sub_zero, maclaurinPartialSum_apply, Finset.sum_range_succ',
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hf0, pow_zero, mul_one,
      add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz]

end MaclaurinPartialSums

/-! ### Silverman–Silvia partial-sum real-part inequalities -/

section SilvermanPartialSums

/-- Half-plane characterization: for `B ≠ 0`, `0 < (A / B).re ↔ ‖A - B‖ < ‖A + B‖`. -/
theorem re_div_pos_iff_norm_sub_lt_norm_add {A B : ℂ} (hB : B ≠ 0) :
    0 < (A / B).re ↔ ‖A - B‖ < ‖A + B‖ := by
  have hsq : ‖A + B‖ ^ 2 - ‖A - B‖ ^ 2 = 4 * (A * starRingEnd ℂ B).re := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, add_im, sub_im, mul_re,
      conj_re, conj_im]
    ring
  have hdiv : (A / B).re = (A * starRingEnd ℂ B).re / normSq B := by
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_comm (A * starRingEnd ℂ B) _,
      Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
  have hBsq : 0 < normSq B := normSq_pos.mpr hB
  rw [hdiv, div_pos_iff_of_pos_right hBsq]
  constructor
  · intro h
    have hlt : ‖A - B‖ ^ 2 < ‖A + B‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  · intro h
    have hlt : ‖A - B‖ ^ 2 < ‖A + B‖ ^ 2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
    linarith

/-- Nonnegative half-plane characterization: for `B ≠ 0`, `0 ≤ (A / B).re ↔ ‖A - B‖ ≤ ‖A + B‖`. -/
theorem re_div_nonneg_iff_norm_sub_le_norm_add {A B : ℂ} (hB : B ≠ 0) :
    0 ≤ (A / B).re ↔ ‖A - B‖ ≤ ‖A + B‖ := by
  have hsq : ‖A + B‖ ^ 2 - ‖A - B‖ ^ 2 = 4 * (A * starRingEnd ℂ B).re := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, add_im, sub_im, mul_re,
      conj_re, conj_im]
    ring
  have hdiv : (A / B).re = (A * starRingEnd ℂ B).re / normSq B := by
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_comm (A * starRingEnd ℂ B) _,
      Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
  have hBsq : 0 < normSq B := normSq_pos.mpr hB
  rw [hdiv]
  constructor
  · intro h
    have hre : 0 ≤ (A * starRingEnd ℂ B).re := by
      have h' := mul_nonneg h hBsq.le
      rwa [div_mul_cancel₀ _ hBsq.ne'] at h'
    have hle : ‖A - B‖ ^ 2 ≤ ‖A + B‖ ^ 2 := by linarith
    exact le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hle
  · intro h
    have hle : ‖A - B‖ ^ 2 ≤ ‖A + B‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    exact div_nonneg (by linarith) hBsq.le

private lemma tsum_split_head_tail {c : ℕ → ℂ} (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖)
    (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' n : ℕ, c (n + 1) * z ^ (n + 1) =
      (∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) +
        ∑' n : ℕ, c (m + 1 + n) * z ^ (m + 1 + n) := by
  have hcz : Summable fun n : ℕ ↦ c (n + 1) * z ^ (n + 1) := by
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  rw [← hcz.sum_add_tsum_nat_add m]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show n + m + 1 = m + 1 + n by omega]

private lemma norm_partial_and_tail_lt_one {c : ℕ → ℂ} (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖)
    (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hbound : (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let a : ℂ := ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)
    let t : ℂ := ∑' n : ℕ, c (m + 1 + n) * z ^ (m + 1 + n)
    ‖a‖ + K * ‖t‖ < 1 ∧ ‖a + t‖ < 1 := by
  intro a t
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htail_sum : Summable fun n : ℕ ↦ ‖c (m + 1 + n)‖ := by
    refine (hsum.comp_injective (add_left_injective m)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show m + 1 + n = n + m + 1 by omega]
  have ha_le : ‖a‖ ≤ ‖z‖ * ∑ n ∈ Finset.range m, ‖c (n + 1)‖ := by
    calc ‖a‖ ≤ ∑ n ∈ Finset.range m, ‖c (n + 1) * z ^ (n + 1)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range m, ‖z‖ * (‖c (n + 1)‖ * ‖z‖ ^ n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_pow, pow_succ']; ring
      _ ≤ ∑ n ∈ Finset.range m, ‖z‖ * ‖c (n + 1)‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le))
            (norm_nonneg _)
      _ = ‖z‖ * ∑ n ∈ Finset.range m, ‖c (n + 1)‖ := (Finset.mul_sum _ _ _).symm
  have htz_sum : Summable fun n : ℕ ↦ c (m + 1 + n) * z ^ (m + 1 + n) := by
    refine Summable.of_norm_bounded htail_sum fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have ht_le : ‖t‖ ≤ ‖z‖ * ∑' n : ℕ, ‖c (m + 1 + n)‖ := by
    have hnorm_le : ‖t‖ ≤ ∑' n : ℕ, ‖c (m + 1 + n) * z ^ (m + 1 + n)‖ :=
      norm_tsum_le_tsum_norm htz_sum.norm
    have hterm_le : ∀ n : ℕ, ‖c (m + 1 + n) * z ^ (m + 1 + n)‖ ≤ ‖z‖ * ‖c (m + 1 + n)‖ := fun n ↦ by
      rw [norm_mul, norm_pow, show m + 1 + n = 1 + (m + n) by omega, pow_add, pow_one]
      calc ‖c (1 + (m + n))‖ * (‖z‖ * ‖z‖ ^ (m + n))
          = ‖z‖ * (‖c (1 + (m + n))‖ * ‖z‖ ^ (m + n)) := by ring
        _ ≤ ‖z‖ * (‖c (1 + (m + n))‖ * 1) := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hz1.le
        _ = ‖z‖ * ‖c (1 + (m + n))‖ := by rw [mul_one]
    have hsum_le := htz_sum.norm.tsum_le_tsum hterm_le (htail_sum.mul_left ‖z‖)
    exact hnorm_le.trans (hsum_le.trans_eq tsum_mul_left)
  have hcomb : ‖a‖ + K * ‖t‖ < 1 := by
    calc ‖a‖ + K * ‖t‖
        ≤ ‖z‖ * ∑ n ∈ Finset.range m, ‖c (n + 1)‖ + K * (‖z‖ * ∑' n : ℕ, ‖c (m + 1 + n)‖) := by
          gcongr
      _ = ‖z‖ * ((∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖)) := by
          ring
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ < 1 := by linarith
  have hat : ‖a + t‖ < 1 := by
    have ht_le_K : ‖t‖ ≤ K * ‖t‖ := le_mul_of_one_le_left (norm_nonneg _) hK
    exact (norm_add_le a t).trans_lt (by linarith)
  exact ⟨hcomb, hat⟩

/-- **Silverman's partial-sum lower bound (direct ratio).** Let `c : ℕ → ℂ`, `m : ℕ`, and `K ≥ 1`
satisfy `Summable (fun n ↦ ‖c (n + 1)‖)` and
`∑ n ∈ Finset.range m, ‖c (n + 1)‖ + K * ∑' n, ‖c (m + 1 + n)‖ ≤ 1`. Then on
`Metric.ball (0 : ℂ) 1`, the partial sum `1 + ∑_{n=0}^{m-1} c_{n+1} z^{n+1}` is nonvanishing and
`(K - 1) / K < ((1 + ∑' n, c (n + 1) * z ^ (n + 1)) /`
`  (1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1))).re`.
-/
theorem re_one_add_tsum_div_partialSum_gt {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hbound : (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) ≠ 0 ∧
      (K - 1) / K <
        ((1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1)) /
          (1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1))).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set a : ℂ := ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)
  set t : ℂ := ∑' n : ℕ, c (m + 1 + n) * z ^ (m + 1 + n)
  obtain ⟨hcomb, _⟩ := norm_partial_and_tail_lt_one hsum m hK hbound hz
  have ha1 : ‖a‖ < 1 := by
    have : 0 ≤ K * ‖t‖ := mul_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hP_ne : 1 + a ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) = ‖a‖ := by
      simpa using congrArg norm (eq_neg_of_add_eq_zero_left h0)
    linarith
  refine ⟨hP_ne, ?_⟩
  rw [tsum_split_head_tail hsum m hz1.le]
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by linarith : K ≠ 0)
  have hsplit : ((1 + (a + t)) / (1 + a)) - (((K - 1) / K : ℝ) : ℂ) =
      (K : ℂ)⁻¹ * (((1 + a) + (K : ℂ) * t) / (1 + a)) := by
    push_cast; field_simp [hP_ne, hK0]; ring
  have hre_pos : 0 < (((1 + a) + (K : ℂ) * t) / (1 + a)).re := by
    rw [re_div_pos_iff_norm_sub_lt_norm_add hP_ne]
    have hL : ‖((1 + a) + (K : ℂ) * t) - (1 + a)‖ = K * ‖t‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hR : 2 - 2 * ‖a‖ - K * ‖t‖ ≤ ‖((1 + a) + (K : ℂ) * t) + (1 + a)‖ := by
      have heq : ((1 + a) + (K : ℂ) * t) + (1 + a) = 2 - (-(2 * a + (K : ℂ) * t)) := by ring
      rw [heq]
      have h1 := norm_sub_norm_le (2 : ℂ) (-(2 * a + (K : ℂ) * t))
      have h2 : ‖-(2 * a + (K : ℂ) * t)‖ ≤ 2 * ‖a‖ + K * ‖t‖ := by
        rw [norm_neg]
        exact (norm_add_le _ _).trans (by
          rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)])
      rw [Complex.norm_ofNat] at h1
      linarith
    rw [hL]
    linarith
  have hsub_pos : 0 < (((1 + (a + t)) / (1 + a)) - (((K - 1) / K : ℝ) : ℂ)).re := by
    rw [hsplit]
    have heq : ((K : ℂ)⁻¹ * (((1 + a) + (K : ℂ) * t) / (1 + a))).re =
        K⁻¹ * (((1 + a) + (K : ℂ) * t) / (1 + a)).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [heq]
    exact mul_pos (inv_pos.mpr (by linarith)) hre_pos
  rw [Complex.sub_re, Complex.ofReal_re] at hsub_pos
  change (K - 1) / K < ((1 + (a + t)) / (1 + a)).re
  linarith

/-- Non-strict version of `Complex.re_one_add_tsum_div_partialSum_gt`. -/
theorem re_one_add_tsum_div_partialSum_ge {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hbound : (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (K - 1) / K ≤
      ((1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1)) /
        (1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1))).re :=
  (re_one_add_tsum_div_partialSum_gt hsum m hK hbound hz).2.le

/-- **Silverman's partial-sum lower bound (reciprocal ratio).** Under the hypotheses of
`Complex.re_one_add_tsum_div_partialSum_gt`, on `Metric.ball (0 : ℂ) 1` the full sum
`1 + ∑' n, c (n + 1) * z ^ (n + 1)` is nonvanishing and
`K / (K + 1) < ((1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) /`
`  (1 + ∑' n, c (n + 1) * z ^ (n + 1))).re`.
-/
theorem re_partialSum_div_one_add_tsum_gt {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hbound : (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (∑' n : ℕ, c (n + 1) * z ^ (n + 1)) ≠ 0 ∧
      K / (K + 1) <
        ((1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) /
          (1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1))).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set a : ℂ := ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)
  set t : ℂ := ∑' n : ℕ, c (m + 1 + n) * z ^ (m + 1 + n)
  obtain ⟨hcomb, hat⟩ := norm_partial_and_tail_lt_one hsum m hK hbound hz
  have hF_ne : 1 + (a + t) ≠ 0 := fun h0 ↦ by
    have hneg : -(a + t) = 1 := by linear_combination -h0
    have h1 : ‖a + t‖ = 1 := by rw [← norm_neg, hneg, norm_one]
    linarith
  rw [tsum_split_head_tail hsum m hz1.le]
  refine ⟨hF_ne, ?_⟩
  have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : K + 1 ≠ 0)
  have hsplit : ((1 + a) / (1 + (a + t))) - ((K / (K + 1) : ℝ) : ℂ) =
      ((K + 1 : ℝ) : ℂ)⁻¹ * (((1 + a) - (K : ℂ) * t) / (1 + (a + t))) := by
    push_cast; field_simp [hF_ne, hK1]; ring
  have hre_pos : 0 < (((1 + a) - (K : ℂ) * t) / (1 + (a + t))).re := by
    rw [re_div_pos_iff_norm_sub_lt_norm_add hF_ne]
    have hL : ‖((1 + a) - (K : ℂ) * t) - (1 + (a + t))‖ = (K + 1) * ‖t‖ := by
      have heq : ((1 + a) - (K : ℂ) * t) - (1 + (a + t)) = -(((K + 1 : ℝ) : ℂ) * t) := by
        push_cast; ring
      rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hR : 2 - 2 * ‖a‖ - (K - 1) * ‖t‖ ≤ ‖((1 + a) - (K : ℂ) * t) + (1 + (a + t))‖ := by
      have heq : ((1 + a) - (K : ℂ) * t) + (1 + (a + t)) =
          2 - (-(2 * a - ((K - 1 : ℝ) : ℂ) * t)) := by
        push_cast; ring
      rw [heq]
      have h1 := norm_sub_norm_le (2 : ℂ) (-(2 * a - ((K - 1 : ℝ) : ℂ) * t))
      have h2 : ‖-(2 * a - ((K - 1 : ℝ) : ℂ) * t)‖ ≤ 2 * ‖a‖ + (K - 1) * ‖t‖ := by
        rw [norm_neg]
        exact (norm_sub_le _ _).trans (by
          rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)])
      rw [Complex.norm_ofNat] at h1
      linarith
    rw [hL]
    linarith
  have hsub_pos : 0 < (((1 + a) / (1 + (a + t))) - ((K / (K + 1) : ℝ) : ℂ)).re := by
    rw [hsplit]
    have heq : (((K + 1 : ℝ) : ℂ)⁻¹ * (((1 + a) - (K : ℂ) * t) / (1 + (a + t)))).re =
        (K + 1)⁻¹ * (((1 + a) - (K : ℂ) * t) / (1 + (a + t))).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [heq]
    exact mul_pos (inv_pos.mpr (by linarith)) hre_pos
  rw [Complex.sub_re, Complex.ofReal_re] at hsub_pos
  change K / (K + 1) < ((1 + a) / (1 + (a + t))).re
  linarith

/-- Non-strict version of `Complex.re_partialSum_div_one_add_tsum_gt`. -/
theorem re_partialSum_div_one_add_tsum_ge {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hbound : (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    K / (K + 1) ≤
      ((1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) /
        (1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1))).re :=
  (re_partialSum_div_one_add_tsum_gt hsum m hK hbound hz).2.le

private lemma weighted_tail_le_of_total_le {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (htot : K * (∑' n : ℕ, ‖c (n + 1)‖) ≤ 1) :
    (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + K * (∑' n : ℕ, ‖c (m + 1 + n)‖) ≤ 1 := by
  have hsplit : ∑' n : ℕ, ‖c (n + 1)‖ =
      (∑ n ∈ Finset.range m, ‖c (n + 1)‖) + ∑' n : ℕ, ‖c (m + 1 + n)‖ := by
    rw [← hsum.sum_add_tsum_nat_add m]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [show n + m + 1 = m + 1 + n by omega]
  have hs1 : ∑ n ∈ Finset.range m, ‖c (n + 1)‖ ≤ K * ∑ n ∈ Finset.range m, ‖c (n + 1)‖ :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK
  rw [hsplit, mul_add] at htot
  linarith

/-- Uniform `ℓ¹`-sum corollary of `Complex.re_one_add_tsum_div_partialSum_gt`: if
`K * ∑' n, ‖c (n + 1)‖ ≤ 1` with `1 ≤ K`, then the lower bound holds for every `m : ℕ`. -/
theorem re_one_add_tsum_div_partialSum_gt_of_le {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (htot : K * (∑' n : ℕ, ‖c (n + 1)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) ≠ 0 ∧
      (K - 1) / K <
        ((1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1)) /
          (1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1))).re :=
  re_one_add_tsum_div_partialSum_gt hsum m hK (weighted_tail_le_of_total_le hsum m hK htot) hz

/-- Uniform `ℓ¹`-sum corollary of `Complex.re_partialSum_div_one_add_tsum_gt`: if
`K * ∑' n, ‖c (n + 1)‖ ≤ 1` with `1 ≤ K`, then the reciprocal lower bound holds for every `m : ℕ`.
-/
theorem re_partialSum_div_one_add_tsum_gt_of_le {c : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖c (n + 1)‖) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (htot : K * (∑' n : ℕ, ‖c (n + 1)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (∑' n : ℕ, c (n + 1) * z ^ (n + 1)) ≠ 0 ∧
      K / (K + 1) <
        ((1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1)) /
          (1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1))).re :=
  re_partialSum_div_one_add_tsum_gt hsum m hK (weighted_tail_le_of_total_le hsum m hK htot) hz

private lemma isNormalizedAnalytic_dslope_eq_tsum {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z =
      1 + ∑' n : ℕ, (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
  have hsum := hasSum_dslope_taylorSeries_on_ball hf.differentiableOn hf.map_zero hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hsum
  have h1 : iteratedDeriv (0 + 1) f 0 / ((0 + 1).factorial : ℂ) = 1 := by
    simp [iteratedDeriv_one, hf.deriv_zero]
  rw [h1] at hsum
  calc dslope f 0 z = 1 + (dslope f 0 z - 1) := by ring
    _ = 1 + ∑' n : ℕ, (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
        rw [← hsum.tsum_eq]

private lemma isNormalizedAnalytic_dslope_partialSum_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (m : ℕ) (z : ℂ) :
    dslope (maclaurinPartialSum f (m + 2)) 0 z =
      1 + ∑ n ∈ Finset.range m,
        (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
  rw [dslope_maclaurinPartialSum_zero hf.map_zero (m + 1) z, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have h1 : iteratedDeriv (0 + 1) f 0 / ((0 + 1).factorial : ℂ) = 1 := by
    simp [iteratedDeriv_one, hf.deriv_zero]
  rw [h1, add_comm]

private lemma isNormalizedAnalytic_deriv_eq_tsum {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z =
      1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
        (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
  have hsum := hasSum_taylorSeries_on_ball (hf.differentiableOn.deriv isOpen_ball) hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, iteratedDeriv_zero, hf.deriv_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at hsum
  have hcongr : (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * ((z - 0) ^ (n + 1) *
      iteratedDeriv (n + 1) (deriv f) 0))) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
        (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    rw [sub_zero, ← iteratedDeriv_succ', Nat.factorial_succ (n + 1), Nat.cast_mul]
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp [hn2, hfac]
  calc deriv f z = 1 + (deriv f z - 1) := by ring
    _ = 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
        rw [← hsum.tsum_eq, hcongr]

private lemma isNormalizedAnalytic_deriv_partialSum_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (m : ℕ) (z : ℂ) :
    deriv (maclaurinPartialSum f (m + 2)) z =
      1 + ∑ n ∈ Finset.range m, ((n + 2 : ℕ) : ℂ) *
        (iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)) * z ^ (n + 1) := by
  rw [deriv_maclaurinPartialSum, maclaurinPartialSum_apply, Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, hf.deriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← iteratedDeriv_succ', Nat.factorial_succ (n + 1), Nat.cast_mul]
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
  have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  field_simp [hn2, hfac]

private lemma dslope_silverman_setup {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ}
    (hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let c : ℕ → ℂ := fun k ↦ iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)
    Summable (fun n : ℕ ↦ ‖c (n + 1)‖) ∧ K * (∑' n : ℕ, ‖c (n + 1)‖) ≤ 1 ∧
      dslope f 0 z = 1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1) ∧
      dslope (maclaurinPartialSum f (m + 2)) 0 z =
        1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1) :=
  ⟨hsum, htot, isNormalizedAnalytic_dslope_eq_tsum hf hz,
    isNormalizedAnalytic_dslope_partialSum_eq hf m z⟩

private lemma deriv_silverman_setup {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ}
    (hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ,
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let c : ℕ → ℂ := fun k ↦
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ))
    Summable (fun n : ℕ ↦ ‖c (n + 1)‖) ∧ K * (∑' n : ℕ, ‖c (n + 1)‖) ≤ 1 ∧
      deriv f z = 1 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1) ∧
      deriv (maclaurinPartialSum f (m + 2)) z =
        1 + ∑ n ∈ Finset.range m, c (n + 1) * z ^ (n + 1) := by
  intro c
  have hc_norm : ∀ n : ℕ, ‖c (n + 1)‖ =
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ := fun n ↦ by
    dsimp only [c]
    rw [norm_mul, Complex.norm_natCast, show n + 1 + 1 = n + 2 by omega]
    push_cast; ring
  refine ⟨hsum.congr fun n ↦ (hc_norm n).symm, ?_,
    isNormalizedAnalytic_deriv_eq_tsum hf hz,
    isNormalizedAnalytic_deriv_partialSum_eq hf m z⟩
  have hts : (∑' n : ℕ, ‖c (n + 1)‖) =
      ∑' n : ℕ, ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ :=
    tsum_congr hc_norm
  rwa [hts]

private lemma alexanderTransform_silverman_setup {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {K : ℝ}
    (hsum : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)))
    (htot : K * (∑' n : ℕ,
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ))) ≤ 1) :
    Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) (Complex.alexanderTransform f) 0 / ((n + 2).factorial : ℂ)‖) ∧
      K * (∑' n : ℕ,
        ‖iteratedDeriv (n + 2) (Complex.alexanderTransform f) 0 /
          ((n + 2).factorial : ℂ)‖) ≤ 1 := by
  have hcoeff : ∀ n : ℕ,
      ‖iteratedDeriv (n + 2) (Complex.alexanderTransform f) 0 / ((n + 2).factorial : ℂ)‖ =
        ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)) := fun n ↦ by
    have heq : n + 2 = (n + 1) + 1 := by omega
    rw [heq,
      iteratedDeriv_alexanderTransform_zero_div_factorial hf.differentiableOn hf.map_zero (n + 1),
      norm_div, Complex.norm_natCast]
    congr 1; push_cast; ring
  refine ⟨hsum.congr fun n ↦ (hcoeff n).symm, ?_⟩
  have hts : (∑' n : ℕ,
      ‖iteratedDeriv (n + 2) (Complex.alexanderTransform f) 0 / ((n + 2).factorial : ℂ)‖) =
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)) :=
    tsum_congr hcoeff
  rwa [hts]

/-- **Silverman's theorem for `Complex.IsNormalizedAnalytic` (ratio `f / f_m`, `dslope` form).**
Let `f ∈ Complex.IsNormalizedAnalytic`, `m : ℕ`, and `K ≥ 1` satisfy `∑_{n ≥ 2} ‖a_n‖` summable
with `K * ∑_{n ≥ 2} ‖a_n‖ ≤ 1` (where `a_n = f^{(n)}(0) / n!`). Then for all
`z ∈ Metric.ball (0 : ℂ) 1`,
`(K - 1) / K < (dslope f 0 z / dslope (maclaurinPartialSum f (m + 2)) 0 z).re`. -/
theorem IsNormalizedAnalytic.re_dslope_div_dslope_maclaurinPartialSum_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (maclaurinPartialSum f (m + 2)) 0 z ≠ 0 ∧
      (K - 1) / K < (dslope f 0 z / dslope (maclaurinPartialSum f (m + 2)) 0 z).re := by
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)
  obtain ⟨hsum_c, htot_c, hds_f, hds_p⟩ := dslope_silverman_setup hf m hsum htot hz
  rw [hds_f, hds_p]
  exact re_one_add_tsum_div_partialSum_gt_of_le (c := c) hsum_c m hK htot_c hz

/-- **Silverman's theorem for `Complex.IsNormalizedAnalytic` (ratio `f / f_m` on punctured disc).**
-/
theorem IsNormalizedAnalytic.re_div_maclaurinPartialSum_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    maclaurinPartialSum f (m + 2) z ≠ 0 ∧
      (K - 1) / K < (f z / maclaurinPartialSum f (m + 2) z).re := by
  obtain ⟨hdp_ne, hgt⟩ := hf.re_dslope_div_dslope_maclaurinPartialSum_gt m hK hsum htot hz
  have hpf0 : maclaurinPartialSum f (m + 2) 0 = 0 := by
    rw [maclaurinPartialSum_at_zero _ (by omega), hf.map_zero]
  have heq_f : f z = z * dslope f 0 z := hf.eq_mul_dslope z
  have heq_p :
      maclaurinPartialSum f (m + 2) z = z * dslope (maclaurinPartialSum f (m + 2)) 0 z := by
    have h := sub_smul_dslope (maclaurinPartialSum f (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, hpf0, sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdp_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-- **Silverman's theorem for `Complex.IsNormalizedAnalytic` (ratio `f_m / f`, `dslope` form).** -/
theorem IsNormalizedAnalytic.re_dslope_maclaurinPartialSum_div_dslope_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 ∧
      K / (K + 1) < (dslope (maclaurinPartialSum f (m + 2)) 0 z / dslope f 0 z).re := by
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)
  obtain ⟨hsum_c, htot_c, hds_f, hds_p⟩ := dslope_silverman_setup hf m hsum htot hz
  rw [hds_f, hds_p]
  exact re_partialSum_div_one_add_tsum_gt_of_le (c := c) hsum_c m hK htot_c hz

/-- **Silverman's theorem for `Complex.IsNormalizedAnalytic` (ratio `f_m / f` on punctured disc).**
-/
theorem IsNormalizedAnalytic.re_maclaurinPartialSum_div_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦ ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    f z ≠ 0 ∧ K / (K + 1) < (maclaurinPartialSum f (m + 2) z / f z).re := by
  obtain ⟨hdf_ne, hgt⟩ := hf.re_dslope_maclaurinPartialSum_div_dslope_gt m hK hsum htot hz
  have hpf0 : maclaurinPartialSum f (m + 2) 0 = 0 := by
    rw [maclaurinPartialSum_at_zero _ (by omega), hf.map_zero]
  have heq_f : f z = z * dslope f 0 z := hf.eq_mul_dslope z
  have heq_p :
      maclaurinPartialSum f (m + 2) z = z * dslope (maclaurinPartialSum f (m + 2)) 0 z := by
    have h := sub_smul_dslope (maclaurinPartialSum f (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, hpf0, sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdf_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-- **Silverman's derivative partial-sum bound (`f' / f_m'`).** -/
theorem IsNormalizedAnalytic.re_deriv_div_deriv_maclaurinPartialSum_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ,
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (maclaurinPartialSum f (m + 2)) z ≠ 0 ∧
      (K - 1) / K < (deriv f z / deriv (maclaurinPartialSum f (m + 2)) z).re := by
  let c : ℕ → ℂ := fun k ↦
    ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ))
  obtain ⟨hsum_c, htot_c, hd_f, hd_p⟩ := deriv_silverman_setup hf m hsum htot hz
  rw [hd_f, hd_p]
  exact re_one_add_tsum_div_partialSum_gt_of_le (c := c) hsum_c m hK htot_c hz

/-- **Silverman's derivative partial-sum bound (`f_m' / f'`).** -/
theorem IsNormalizedAnalytic.re_deriv_maclaurinPartialSum_div_deriv_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖)
    (htot : K * (∑' n : ℕ,
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z ≠ 0 ∧
      K / (K + 1) < (deriv (maclaurinPartialSum f (m + 2)) z / deriv f z).re := by
  let c : ℕ → ℂ := fun k ↦
    ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ))
  obtain ⟨hsum_c, htot_c, hd_f, hd_p⟩ := deriv_silverman_setup hf m hsum htot hz
  rw [hd_f, hd_p]
  exact re_partialSum_div_one_add_tsum_gt_of_le (c := c) hsum_c m hK htot_c hz

/-- **Silverman's Alexander-transform partial-sum bound (`I[f] / (I[f])_m` on punctured disc).** -/
theorem IsNormalizedAnalytic.re_alexanderTransform_div_maclaurinPartialSum_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)))
    (htot : K * (∑' n : ℕ,
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ))) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    maclaurinPartialSum (Complex.alexanderTransform f) (m + 2) z ≠ 0 ∧
      (K - 1) / K <
        (Complex.alexanderTransform f z /
          maclaurinPartialSum (Complex.alexanderTransform f) (m + 2) z).re := by
  obtain ⟨hsum_I, htot_I⟩ := alexanderTransform_silverman_setup hf hsum htot
  exact hf.alexanderTransform.re_div_maclaurinPartialSum_gt m hK hsum_I htot_I hz hz0

/-- **Silverman's Alexander-transform partial-sum bound (`(I[f])_m / I[f]` on punctured disc).** -/
theorem IsNormalizedAnalytic.re_maclaurinPartialSum_div_alexanderTransform_gt {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsum : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)))
    (htot : K * (∑' n : ℕ,
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ))) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    Complex.alexanderTransform f z ≠ 0 ∧
      K / (K + 1) <
        (maclaurinPartialSum (Complex.alexanderTransform f) (m + 2) z /
          Complex.alexanderTransform f z).re := by
  obtain ⟨hsum_I, htot_I⟩ := alexanderTransform_silverman_setup hf hsum htot
  exact hf.alexanderTransform.re_maclaurinPartialSum_div_gt m hK hsum_I htot_I hz hz0

/-- Sharpness witness: if the `ℓ¹` coefficient sum exceeds `1` (here `c_1 = 2`, giving
`F z = 1 + 2 z` and `P 0 z = 1`), the real part fails to stay nonnegative on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_re_one_add_two_mul_nonneg :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ ((1 + (2 : ℂ) * z) / 1).re := by
  intro h
  have hmem : (-3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hle := h (-3 / 4) hmem
  norm_num at hle

end SilvermanPartialSums

end Complex
