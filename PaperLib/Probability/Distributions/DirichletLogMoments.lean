module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Beta and Dirichlet Log-Moments and Zero-Padded Nonnegative Dirichlet Measures

This file develops the logarithmic moment theory of Mathlib's `betaMeasure` and TauCeti's
`dirichletMeasure`, together with the zero-padded nonnegative Dirichlet law
`dirichletNonnegMeasure` allowing zero concentration parameters provided at least one coordinate
parameter is strictly positive.

## Main declarations

- **Beta log-moments**: `ProbabilityTheory.integrable_log_betaMeasure`,
  `ProbabilityTheory.integral_log_betaMeasure`,
  `ProbabilityTheory.integrable_log_one_sub_betaMeasure`,
  `ProbabilityTheory.integral_log_one_sub_betaMeasure`.
- **Positive-parameter Dirichlet log-moments**:
  `ProbabilityTheory.integrable_log_eval_dirichletMeasure`,
  `ProbabilityTheory.integral_log_eval_dirichletMeasure`,
  `ProbabilityTheory.integrable_log_sum_dirichletMeasure`,
  `ProbabilityTheory.integral_log_sum_dirichletMeasure`,
  `ProbabilityTheory.integrable_log_linear_dirichletMeasure`,
  `ProbabilityTheory.tendsto_integral_log_eval_dirichletMeasure_atTop`.
- **Zero-padded nonnegative Dirichlet measure**: `ProbabilityTheory.dirichletZeroPad`,
  `ProbabilityTheory.dirichletNonnegMeasure`, `ProbabilityTheory.dirichletNonnegMeasure_def`,
  `ProbabilityTheory.dirichletNonnegMeasure_of_nonneg`,
  `ProbabilityTheory.dirichletNonnegMeasure_of_pos`,
  `ProbabilityTheory.dirichletNonnegMeasure_eq_zero_of_invalid`,
  `ProbabilityTheory.isProbabilityMeasure_dirichletNonnegMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_dirichletNonnegMeasure_iff`,
  `ProbabilityTheory.ae_nonneg_dirichletNonnegMeasure`,
  `ProbabilityTheory.ae_pos_of_pos_dirichletNonnegMeasure`,
  `ProbabilityTheory.ae_eq_zero_of_eq_zero_dirichletNonnegMeasure`,
  `ProbabilityTheory.ae_sum_eq_one_dirichletNonnegMeasure`,
  `ProbabilityTheory.ae_mem_stdSimplex_dirichletNonnegMeasure`,
  `ProbabilityTheory.integrable_eval_dirichletNonnegMeasure`,
  `ProbabilityTheory.integral_eval_dirichletNonnegMeasure`,
  `ProbabilityTheory.variance_eval_dirichletNonnegMeasure`,
  `ProbabilityTheory.integrable_log_eval_dirichletNonnegMeasure`,
  `ProbabilityTheory.integral_log_eval_dirichletNonnegMeasure`,
  `ProbabilityTheory.integrable_log_sum_dirichletNonnegMeasure`,
  `ProbabilityTheory.integral_log_sum_dirichletNonnegMeasure`,
  `ProbabilityTheory.integrable_log_linear_dirichletNonnegMeasure`,
  `ProbabilityTheory.tendsto_integral_log_eval_dirichletNonnegMeasure_atTop`.
- **Concrete witnesses**: `ProbabilityTheory.integral_log_betaMeasure_one_one`,
  `ProbabilityTheory.integral_log_eval_dirichletMeasure_fin_three_one`,
  `ProbabilityTheory.dirichletNonnegMeasure_fin_two_degenerate`.

## References

* Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu, *Privacy-Utility Trade-Offs Against Limited
  Adversaries*, arXiv:2106.14643 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Beta Log-Moments -/

section BetaLogMoments

private theorem abs_log_le_rpow_neg_of_mem_Ioo {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |Real.log x| ≤ (1 / ε) * x ^ (-ε) := by
  have hx0 : 0 < x := hx.1
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx.2
  rw [abs_of_neg hlog_neg, ← Real.log_inv]
  have hle := Real.log_le_rpow_div (inv_nonneg.mpr hx0.le) hε
  refine hle.trans_eq ?_
  rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
  ring

private theorem integrable_rpow_neg_betaMeasure {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s < α) :
    Integrable (fun x : ℝ ↦ x ^ (-s)) (betaMeasure α β) := by
  have h := (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ (q := -s) (s := 0)).mpr
    ⟨by linarith, by simpa using hβ⟩
  simpa only [Real.rpow_zero, mul_one] using h

/-- The logarithm is integrable against a Beta law with positive shape parameters. -/
theorem integrable_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable Real.log (betaMeasure α β) := by
  have hp : 0 < α / 2 := half_pos hα
  have hbound : Integrable (fun x : ℝ ↦ (2 / α) * x ^ (-(α / 2))) (betaMeasure α β) :=
    (integrable_rpow_neg_betaMeasure hα hβ (by linarith)).const_mul (2 / α)
  refine hbound.mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  rw [Real.norm_eq_abs]
  simpa only [one_div_div] using abs_log_le_rpow_neg_of_mem_Ioo hp hx

/-- The expected logarithm of a Beta random variable with positive shape parameters equals
`Real.digamma α - Real.digamma (α + β)`. -/
private theorem integral_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log x ∂betaMeasure α β = Real.digamma α - Real.digamma (α + β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let ε : ℝ := α / 4
  have hε : 0 < ε := by positivity
  let F : ℝ → ℝ → ℝ := fun q x ↦ x ^ q
  let F' : ℝ → ℝ → ℝ := fun q x ↦ x ^ q * Real.log x
  let bound : ℝ → ℝ := fun x ↦ (4 / α) * x ^ (-(α / 2))
  have hF_meas : ∀ᶠ q in 𝓝 (0 : ℝ), AEStronglyMeasurable (F q) (betaMeasure α β) :=
    Filter.Eventually.of_forall fun q ↦ (measurable_id.pow_const q).aestronglyMeasurable
  have hF_int : Integrable (F 0) (betaMeasure α β) := by
    simp [F]
  have hF'_meas : AEStronglyMeasurable (F' 0) (betaMeasure α β) := by
    simpa [F'] using Real.measurable_log.aestronglyMeasurable
  have hbound_int : Integrable bound (betaMeasure α β) :=
    (integrable_rpow_neg_betaMeasure hα hβ (by linarith)).const_mul (4 / α)
  have h_bound : ∀ᵐ x ∂betaMeasure α β, ∀ q ∈ Metric.ball (0 : ℝ) ε, ‖F' q x‖ ≤ bound x := by
    filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hq
    have hx_rpow : x ^ q ≤ x ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hq.1.le
    have hlog : |Real.log x| ≤ (4 / α) * x ^ (-ε) := by
      simpa only [ε, one_div_div] using abs_log_le_rpow_neg_of_mem_Ioo hε hx
    have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx.1 q
    calc
      ‖F' q x‖ = x ^ q * |Real.log x| := by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_of_pos hxq_pos]
      _ ≤ x ^ (-ε) * ((4 / α) * x ^ (-ε)) :=
        mul_le_mul hx_rpow hlog (abs_nonneg _) (Real.rpow_pos_of_pos hx.1 (-ε)).le
      _ = bound x := by
        have hadd : x ^ (-ε) * x ^ (-ε) = x ^ (-(α / 2)) := by
          rw [← Real.rpow_add hx.1]
          congr 1
          dsimp only [ε]
          ring
        rw [mul_left_comm, hadd]
  have h_diff : ∀ᵐ x ∂betaMeasure α β, ∀ q ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun q ↦ F q x) (F' q x) q := by
    filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx q _
    exact (Real.hasStrictDerivAt_const_rpow hx.1 q).hasDerivAt
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hε)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hderiv_lhs : HasDerivAt (fun q : ℝ ↦ ∫ x, x ^ q ∂betaMeasure α β)
      (∫ x, Real.log x ∂betaMeasure α β) 0 := by
    simpa [F, F'] using hderiv_int
  let g : ℝ → ℝ := fun q ↦ (Real.Gamma β / beta α β) *
    Real.exp ((Real.log ∘ Real.Gamma) (α + q) - (Real.log ∘ Real.Gamma) (α + q + β))
  have hreg1 : ∀ m : ℕ, α + (0 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hreg2 : ∀ m : ℕ, α + (0 : ℝ) + β ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun q : ℝ ↦ (Real.log ∘ Real.Gamma) (α + q)) (Real.digamma α) 0 := by
    convert (Real.hasDerivAt_log_Gamma hreg1).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add α) using 1 <;>
      simp [Function.comp_def]
  have hd2 : HasDerivAt (fun q : ℝ ↦ (Real.log ∘ Real.Gamma) (α + q + β))
      (Real.digamma (α + β)) 0 := by
    have hlin : HasDerivAt (fun q : ℝ ↦ α + q + β) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add α).add_const β).congr_deriv (by ring)
    convert (Real.hasDerivAt_log_Gamma hreg2).comp (0 : ℝ) hlin using 1 <;>
      simp [Function.comp_def]
  have hexp_val : Real.exp ((Real.log ∘ Real.Gamma) α - (Real.log ∘ Real.Gamma) (α + β)) =
      Real.Gamma α / Real.Gamma (α + β) := by
    rw [Real.exp_sub, Function.comp_apply, Function.comp_apply,
      Real.exp_log (Real.Gamma_pos_of_pos hα),
      Real.exp_log (Real.Gamma_pos_of_pos (add_pos hα hβ))]
  have hconst : (Real.Gamma β / beta α β) * (Real.Gamma α / Real.Gamma (α + β)) = 1 := by
    rw [beta]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hβ).ne',
      (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne']
  have hd_g : HasDerivAt g (Real.digamma α - Real.digamma (α + β)) 0 := by
    have hd_exp := (hd1.sub hd2).exp.const_mul (Real.Gamma β / beta α β)
    refine hd_exp.congr_deriv ?_
    simp only [Pi.sub_apply, add_zero]
    rw [hexp_val, ← mul_assoc, hconst, one_mul]
  have hev : (fun q : ℝ ↦ ∫ x, x ^ q ∂betaMeasure α β) =ᶠ[𝓝 (0 : ℝ)] g := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun q hq ↦ ?_
    dsimp only [g]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hq
    have hαq : 0 < α + q := by dsimp only [ε] at hq; linarith
    have hαqβ : 0 < α + q + β := add_pos hαq hβ
    have hint := integral_rpow_mul_one_sub_rpow_betaMeasure (q := q) (s := 0) hα hβ hαq
      (by simpa using hβ)
    simp only [Real.rpow_zero, mul_one, add_zero] at hint
    rw [hint, beta, Real.exp_sub, Function.comp_apply, Function.comp_apply,
      Real.exp_log (Real.Gamma_pos_of_pos hαq), Real.exp_log (Real.Gamma_pos_of_pos hαqβ)]
    ring
  exact ((hd_g.congr_of_eventuallyEq hev).unique hderiv_lhs).symm

/-- `x ↦ Real.log (1 - x)` is integrable against a Beta law with positive shape parameters. -/
theorem integrable_log_one_sub_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x ↦ Real.log (1 - x)) (betaMeasure α β) := by
  have hint : Integrable Real.log ((betaMeasure α β).map fun x ↦ 1 - x) := by
    rw [betaMeasure_map_one_sub]
    exact integrable_log_betaMeasure hβ hα
  exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
    (by fun_prop)).mp hint

/-- The expected logarithm of `1 - x` under a Beta law with positive shape parameters equals
`Real.digamma β - Real.digamma (α + β)`. -/
theorem integral_log_one_sub_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log (1 - x) ∂betaMeasure α β = Real.digamma β - Real.digamma (α + β) := by
  have hmap := integral_map (μ := betaMeasure α β) (φ := fun x : ℝ ↦ 1 - x)
    (by fun_prop) Real.measurable_log.aestronglyMeasurable
  rw [betaMeasure_map_one_sub, integral_log_betaMeasure hβ hα, add_comm β α] at hmap
  exact hmap.symm

end BetaLogMoments

/-! ### Positive-Parameter Dirichlet Log-Moments -/

section DirichletLogMoments

variable {ι : Type*} [Fintype ι]

private theorem tendsto_digamma_mul_sub_digamma_mul_atTop {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun t : ℝ ↦ Real.digamma (t * u) - Real.digamma (t * v))
      atTop (𝓝 (Real.log (u / v))) := by
  have hinv : ∀ {c : ℝ}, 0 < c → Tendsto (fun t : ℝ ↦ 1 / (t * c)) atTop (𝓝 0) := by
    intro c hc
    simpa only [Function.comp_def, id_eq, one_div, mul_comm] using
      (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc))
  have h1 : Tendsto (fun t : ℝ ↦ Real.digamma (t * u) - Real.log (t * u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hinv hu)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact Real.abs_digamma_sub_log_le (mul_pos ht hu)
  have h2 : Tendsto (fun t : ℝ ↦ Real.digamma (t * v) - Real.log (t * v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hinv hv)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact Real.abs_digamma_sub_log_le (mul_pos ht hv)
  have hsub : Tendsto (fun t : ℝ ↦
      (Real.digamma (t * u) - Real.log (t * u)) - (Real.digamma (t * v) - Real.log (t * v)) +
        Real.log (u / v)) atTop (𝓝 (0 - 0 + Real.log (u / v))) :=
    (h1.sub h2).add tendsto_const_nhds
  rw [sub_self, zero_add] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.log_mul ht.ne' hu.ne', Real.log_mul ht.ne' hv.ne', Real.log_div hu.ne' hv.ne']
  ring

/-- Every coordinate logarithm `x ↦ Real.log (x i)` is integrable under a positive-parameter
Dirichlet law, regardless of whether `ι` has cardinality `1` or at least `2`. -/
private theorem integrable_log_eval_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (x i)) (dirichletMeasure a) := by
  classical
  rcases subsingleton_or_nontrivial ι with _ | _
  · let : Unique ι := uniqueOfSubsingleton i
    rw [dirichletMeasure_eq_dirac_of_card_eq_one ha Fintype.card_unique]
    have hae : (0 : EuclideanSpace ℝ ι → ℝ) =ᵐ[Measure.dirac
        ((EuclideanSpace.equiv ι ℝ).symm fun _ ↦ 1)] fun x ↦ Real.log (x i) := by
      rw [Filter.EventuallyEq, ae_dirac_iff]
      · simp
      · exact measurableSet_eq_fun measurable_const
          (Real.measurable_log.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
    exact (integrable_zero _ _ _).congr hae
  · have hβ : 0 < ∑ j with j ≠ i, a j := Finset.sum_filter_ne_pos ha i
    have hint : Integrable Real.log
        ((dirichletMeasure a).map fun x : EuclideanSpace ℝ ι ↦ x i) := by
      rw [map_eval_dirichletMeasure ha i]
      exact integrable_log_betaMeasure (ha i) hβ
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (by fun_prop)).mp hint

/-- The expected coordinate logarithm under a positive-parameter Dirichlet law equals
`Real.digamma (a i) - Real.digamma (∑ j, a j)`. -/
private theorem integral_log_eval_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (x i) ∂dirichletMeasure a =
      Real.digamma (a i) - Real.digamma (∑ j, a j) := by
  classical
  rcases subsingleton_or_nontrivial ι with _ | _
  · let : Unique ι := uniqueOfSubsingleton i
    rw [dirichletMeasure_eq_dirac_of_card_eq_one ha Fintype.card_unique,
      integral_dirac, Fintype.sum_subsingleton a i, sub_self]
    simp
  · have hmap := integral_map (μ := dirichletMeasure a)
      (φ := fun x : EuclideanSpace ℝ ι ↦ x i) (by fun_prop)
      Real.measurable_log.aestronglyMeasurable
    rw [map_eval_dirichletMeasure ha i,
      integral_log_betaMeasure (ha i) (Finset.sum_filter_ne_pos ha i),
      Finset.filter_ne', Finset.add_sum_erase _ a (Finset.mem_univ i)] at hmap
    exact hmap.symm

/-- For any nonempty subset `s` of coordinates, `x ↦ Real.log (∑ i ∈ s, x i)` is integrable under
a positive-parameter Dirichlet law. -/
theorem integrable_log_sum_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {s : Finset ι} (hs : s.Nonempty) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i ∈ s, x i)) (dirichletMeasure a) := by
  classical
  rcases sᶜ.eq_empty_or_nonempty with hsc | hsc
  · have hsuniv : s = Finset.univ := by simpa using hsc
    subst hsuniv
    have hae : (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, x i)) =ᵐ[dirichletMeasure a] 0 := by
      filter_upwards [ae_sum_eq_one_dirichletMeasure (a := a)] with x hx
      simp [hx]
    exact (integrable_zero _ _ _).congr hae.symm
  · have hα : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun j _ ↦ ha j) hs
    have hβ : 0 < ∑ i ∈ sᶜ, a i := Finset.sum_pos (fun j _ ↦ ha j) hsc
    have hint : Integrable Real.log
        ((dirichletMeasure a).map fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, x i) := by
      rw [map_sum_dirichletMeasure ha hs hsc]
      exact integrable_log_betaMeasure hα hβ
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (by fun_prop)).mp hint

/-- For any nonempty subset `s` of coordinates, the expected logarithm of the block sum
`∑ i ∈ s, x i` under a positive-parameter Dirichlet law equals
`Real.digamma (∑ i ∈ s, a i) - Real.digamma (∑ i, a i)`. -/
theorem integral_log_sum_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {s : Finset ι} (hs : s.Nonempty) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (∑ i ∈ s, x i) ∂dirichletMeasure a =
      Real.digamma (∑ i ∈ s, a i) - Real.digamma (∑ i, a i) := by
  classical
  rcases sᶜ.eq_empty_or_nonempty with hsc | hsc
  · have hsuniv : s = Finset.univ := by simpa using hsc
    subst hsuniv
    rw [sub_self]
    have hae : (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, x i)) =ᵐ[dirichletMeasure a] 0 := by
      filter_upwards [ae_sum_eq_one_dirichletMeasure (a := a)] with x hx
      simp [hx]
    rw [integral_congr_ae hae]
    simp
  · have hα : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun j _ ↦ ha j) hs
    have hβ : 0 < ∑ i ∈ sᶜ, a i := Finset.sum_pos (fun j _ ↦ ha j) hsc
    have hmap := integral_map (μ := dirichletMeasure a)
      (φ := fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, x i) (by fun_prop)
      Real.measurable_log.aestronglyMeasurable
    rw [map_sum_dirichletMeasure ha hs hsc, integral_log_betaMeasure hα hβ,
      Finset.sum_add_sum_compl s a] at hmap
    exact hmap.symm

/-- For nonnegative weights `c` with at least one positive weight, `x ↦ Real.log (∑ i, c i * x i)`
is integrable under a positive-parameter Dirichlet law. -/
theorem integrable_log_linear_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hc_pos : ∃ i, 0 < c i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, c i * x i)) (dirichletMeasure a) := by
  obtain ⟨i₀, hi₀⟩ := hc_pos
  have _ : Nonempty ι := ⟨i₀⟩
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  let C : ℝ := ∑ i, c i
  have hC_pos : 0 < C := Finset.sum_pos' (fun i _ ↦ hc i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hbound_int : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ |Real.log (c i₀) + Real.log (x i₀)| + |Real.log C|)
      (dirichletMeasure a) :=
    (((integrable_const (Real.log (c i₀))).add
      (integrable_log_eval_dirichletMeasure ha i₀)).norm).add (integrable_const _)
  have hmeas_sum : Measurable fun x : EuclideanSpace ℝ ι ↦ ∑ i, c i * x i :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, c i * x i)) (dirichletMeasure a) :=
    (Real.measurable_log.comp hmeas_sum).aestronglyMeasurable
  refine hbound_int.mono' hmeas ?_
  filter_upwards [ae_pos_dirichletMeasure (a := a), ae_sum_eq_one_dirichletMeasure (a := a)]
    with x hx hsum
  have hterm_pos : 0 < c i₀ * x i₀ := mul_pos hi₀ (hx i₀)
  have hlower_sum : c i₀ * x i₀ ≤ ∑ i, c i * x i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc i) (hx i).le) (Finset.mem_univ i₀)
  have hsum_pos : 0 < ∑ i, c i * x i := hterm_pos.trans_le hlower_sum
  have hx_le_one (i : ι) : x i ≤ 1 := hsum ▸
    Finset.single_le_sum (fun j _ ↦ (hx j).le) (Finset.mem_univ i)
  have hupper_sum : ∑ i, c i * x i ≤ C := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx_le_one i) (hc i)
  have hlog_lower : Real.log (c i₀) + Real.log (x i₀) ≤ Real.log (∑ i, c i * x i) := by
    rw [← Real.log_mul hi₀.ne' (hx i₀).ne']
    exact Real.log_le_log hterm_pos hlower_sum
  have hlog_upper : Real.log (∑ i, c i * x i) ≤ Real.log C :=
    Real.log_le_log hsum_pos hupper_sum
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (c i₀) + Real.log (x i₀)), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log (c i₀) + Real.log (x i₀))]

/-- As total concentration scales to infinity along `t ↦ t * w`, the expected coordinate logarithm
under `dirichletMeasure (fun j ↦ t * w j)` converges to `Real.log (w i / ∑ j, w j)`. -/
theorem tendsto_integral_log_eval_dirichletMeasure_atTop {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (i : ι) :
    Tendsto
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι, Real.log (x i) ∂dirichletMeasure (fun j ↦ t * w j))
      atTop (𝓝 (Real.log (w i / ∑ j, w j))) := by
  let _ : Nonempty ι := ⟨i⟩
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  refine (tendsto_digamma_mul_sub_digamma_mul_atTop (hw i) hW).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [integral_log_eval_dirichletMeasure (fun j ↦ mul_pos ht (hw j)) i, ← Finset.mul_sum]

end DirichletLogMoments

/-! ### Zero-Padded Nonnegative Dirichlet Measure -/

section DirichletNonnegMeasure

private theorem sum_subtype_finset_pos_eq_sum {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : Finset ι) [DecidablePred (fun i ↦ 0 < a i)] :
    ∑ j ∈ s.subtype (fun i ↦ 0 < a i), a j.val = ∑ i ∈ s, a i := by
  have hsum : ∑ i ∈ s, a i = ∑ i ∈ s with 0 < a i, a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · exact le_antisymm (not_lt.mp hi) (ha i)
  rw [hsum]
  symm
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro j hj
    exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩
  · intro _ _
    rfl

variable {ι : Type*} [Fintype ι]

/-- Continuous linear zero-padding embedding from `EuclideanSpace ℝ {i // p i}` into
`EuclideanSpace ℝ ι`, extending by `0` on coordinates where `¬ p i`. -/
def dirichletZeroPad (p : ι → Prop) [DecidablePred p] :
    EuclideanSpace ℝ {i // p i} →L[ℝ] EuclideanSpace ℝ ι :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    (Function.Embedding.subtype p)).toContinuousLinearMap

/-- On a coordinate satisfying `p i`, `dirichletZeroPad p u` returns `u ⟨i, hi⟩`. -/
@[simp]
theorem dirichletZeroPad_apply_of_pos {p : ι → Prop} [DecidablePred p]
    (u : EuclideanSpace ℝ {i // p i}) {i : ι} (hi : p i) :
    dirichletZeroPad p u i = u ⟨i, hi⟩ := by
  change LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype p) u i = u ⟨i, hi⟩
  simpa using (Subtype.val_injective).extend_apply u.ofLp 0 ⟨i, hi⟩

/-- On a coordinate failing `p i`, `dirichletZeroPad p u` vanishes. -/
@[simp]
theorem dirichletZeroPad_apply_of_not {p : ι → Prop} [DecidablePred p]
    (u : EuclideanSpace ℝ {i // p i}) {i : ι} (hi : ¬ p i) :
    dirichletZeroPad p u i = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero (f := Function.Embedding.subtype p) ?_ u
  rintro ⟨j, hj⟩
  exact hi (hj ▸ j.property)

/-- Zero-padding is measurable. -/
@[fun_prop]
theorem measurable_dirichletZeroPad (p : ι → Prop) [DecidablePred p] :
    Measurable (dirichletZeroPad (ι := ι) p) :=
  (dirichletZeroPad p).continuous.measurable

private theorem sum_dirichletZeroPad_finset {p : ι → Prop} [DecidablePred p]
    (u : EuclideanSpace ℝ {i // p i}) (s : Finset ι) :
    ∑ i ∈ s, dirichletZeroPad p u i = ∑ j ∈ s.subtype p, u j := by
  calc
    ∑ i ∈ s, dirichletZeroPad p u i =
        ∑ i ∈ s, if p i then dirichletZeroPad p u i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · exact dirichletZeroPad_apply_of_not u hi
    _ = ∑ i ∈ s with p i, dirichletZeroPad p u i := (Finset.sum_filter _ _).symm
    _ = ∑ j ∈ s.subtype p, u j := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1
      · intro _ _ _ _ h
        exact congrArg Subtype.val h
      · intro j hj
        exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩
      · intro i hi
        exact dirichletZeroPad_apply_of_pos u (Finset.mem_filter.mp hi).2

private theorem sum_dirichletZeroPad {p : ι → Prop} [DecidablePred p]
    (u : EuclideanSpace ℝ {i // p i}) :
    ∑ i, dirichletZeroPad p u i = ∑ j : {i // p i}, u j := by
  simpa [Finset.subtype_univ] using sum_dirichletZeroPad_finset u Finset.univ

private theorem sum_subtype_pos_eq_sum {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ j : {i // 0 < a i}, a j.val = ∑ i, a i := by
  have hzero : ∑ j : {i // ¬ 0 < a i}, a j.val = 0 :=
    Finset.sum_eq_zero fun j _ ↦ le_antisymm (not_lt.mp j.property) (ha j.val)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < a i) a
  linarith

/-- The zero-padded nonnegative Dirichlet measure on `EuclideanSpace ℝ ι`.

When `∀ i, 0 ≤ a i` and `∃ i, 0 < a i`, this is the pushforward of the positive-parameter
`dirichletMeasure` on the positive-parameter subtype `{i // 0 < a i}` along the zero-padding
embedding `dirichletZeroPad (fun i ↦ 0 < a i)`. Outside this range, it is totalized to `0`. -/
def dirichletNonnegMeasure (a : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  if (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) then
    (dirichletMeasure fun j : {i // 0 < a i} ↦ a j.val).map
      (dirichletZeroPad fun i ↦ 0 < a i)
  else 0

/-- Definitional expansion of `dirichletNonnegMeasure`. -/
theorem dirichletNonnegMeasure_def (a : ι → ℝ) :
    dirichletNonnegMeasure a =
      if (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) then
        (dirichletMeasure fun j : {i // 0 < a i} ↦ a j.val).map
          (dirichletZeroPad fun i ↦ 0 < a i)
      else 0 :=
  (rfl)

/-- In the valid nonnegative parameter range, `dirichletNonnegMeasure a` is the pushforward of the
positive-parameter Dirichlet measure on `{i // 0 < a i}` under zero-padding. -/
theorem dirichletNonnegMeasure_of_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hpos : ∃ i, 0 < a i) :
    dirichletNonnegMeasure a =
      (dirichletMeasure fun j : {i // 0 < a i} ↦ a j.val).map
        (dirichletZeroPad fun i ↦ 0 < a i) := by
  rw [dirichletNonnegMeasure_def, ite_eq_left ⟨ha, hpos⟩]

/-- Outside the valid parameter range `(∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i)`,
`dirichletNonnegMeasure a` is totalized to `0`. -/
@[simp]
theorem dirichletNonnegMeasure_eq_zero_of_invalid {a : ι → ℝ}
    (ha : ¬((∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i))) :
    dirichletNonnegMeasure a = 0 := by
  rw [dirichletNonnegMeasure_def, ite_eq_right ha]

/-- When all concentration parameters are strictly positive, `dirichletNonnegMeasure a` coincides
with `dirichletMeasure a`. -/
theorem dirichletNonnegMeasure_of_pos {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletNonnegMeasure a = dirichletMeasure a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hinvalid_nonneg : ¬((∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i)) := by
      rintro ⟨_, i, _⟩
      exact isEmptyElim i
    have hinvalid_pos : ¬(Nonempty ι ∧ ∀ i, 0 < a i) := fun h ↦ (not_nonempty_iff.mpr hι) h.1
    rw [dirichletNonnegMeasure_eq_zero_of_invalid hinvalid_nonneg,
      dirichletMeasure_eq_zero_of_invalid hinvalid_pos]
  · obtain ⟨i₀⟩ := hι
    rw [dirichletNonnegMeasure_of_nonneg (fun i ↦ (ha i).le) ⟨i₀, ha i₀⟩]
    let e : {i // 0 < a i} ≃ ι := Equiv.subtypeUnivEquiv ha
    have hfun : ⇑(dirichletZeroPad fun i ↦ 0 < a i) =
        ⇑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) := by
      funext u
      ext i
      rw [dirichletZeroPad_apply_of_pos u (ha i), LinearIsometryEquiv.piLpCongrLeft_apply]
      rfl
    have hmap := map_reindex_dirichletMeasure (e := e) (a := fun j : {i // 0 < a i} ↦ a j.val)
    rw [← hfun] at hmap
    simpa [Function.comp_def, e] using hmap

/-- In the valid nonnegative parameter range, `dirichletNonnegMeasure a` is a probability
measure. -/
theorem isProbabilityMeasure_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hpos : ∃ i, 0 < a i) :
    IsProbabilityMeasure (dirichletNonnegMeasure a) := by
  rw [dirichletNonnegMeasure_of_nonneg ha hpos]
  obtain ⟨i₀, hi₀⟩ := hpos
  let _ : Nonempty {i // 0 < a i} := ⟨⟨i₀, hi₀⟩⟩
  have _ : IsProbabilityMeasure (dirichletMeasure fun j : {i // 0 < a i} ↦ a j.val) :=
    isProbabilityMeasure_dirichletMeasure fun j ↦ j.property
  infer_instance

/-- `dirichletNonnegMeasure a` is a probability measure if and only if `∀ i, 0 ≤ a i` and
`∃ i, 0 < a i`. -/
@[simp]
theorem isProbabilityMeasure_dirichletNonnegMeasure_iff {a : ι → ℝ} :
    IsProbabilityMeasure (dirichletNonnegMeasure a) ↔ (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) := by
  constructor
  · intro h
    by_contra ha
    rw [dirichletNonnegMeasure_eq_zero_of_invalid ha] at h
    exact not_isProbabilityMeasure_zero h
  · rintro ⟨ha, hpos⟩
    exact isProbabilityMeasure_dirichletNonnegMeasure ha hpos

private theorem ae_dirichletNonnegMeasure_of_map {a : ι → ℝ} {p : EuclideanSpace ℝ ι → Prop}
    (hp : MeasurableSet {x | p x})
    (hmap : (∀ i, 0 ≤ a i) → (∃ i, 0 < a i) →
      ∀ᵐ u ∂dirichletMeasure fun j : {i // 0 < a i} ↦ a j.val,
        p (dirichletZeroPad (fun i ↦ 0 < a i) u)) :
    ∀ᵐ x ∂dirichletNonnegMeasure a, p x := by
  by_cases hv : (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i)
  · obtain ⟨ha, hpos⟩ := hv
    rw [dirichletNonnegMeasure_of_nonneg ha hpos,
      ae_map_iff (measurable_dirichletZeroPad _).aemeasurable hp]
    exact hmap ha hpos
  · rw [dirichletNonnegMeasure_eq_zero_of_invalid hv, ae_zero]
    exact Filter.eventually_bot

/-- Every coordinate is almost surely nonnegative under `dirichletNonnegMeasure a`. -/
theorem ae_nonneg_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a, ∀ i, 0 ≤ x i := by
  refine ae_dirichletNonnegMeasure_of_map (p := fun x ↦ ∀ i, 0 ≤ x i) ?_ fun _ _ ↦ ?_
  · have hset : {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} =
        ⋂ i : ι, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ici 0 := by
      ext x
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  · filter_upwards [ae_pos_dirichletMeasure (a := fun j : {i // 0 < a i} ↦ a j.val)] with u hu i
    by_cases hi : 0 < a i
    · rw [dirichletZeroPad_apply_of_pos u hi]
      exact (hu ⟨i, hi⟩).le
    · rw [dirichletZeroPad_apply_of_not u hi]

/-- Every coordinate with `0 < a i` is almost surely strictly positive under
`dirichletNonnegMeasure a`. -/
theorem ae_pos_of_pos_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a, ∀ i, 0 < a i → 0 < x i := by
  refine ae_dirichletNonnegMeasure_of_map (p := fun x ↦ ∀ i, 0 < a i → 0 < x i) ?_
    fun _ _ ↦ ?_
  · have hset : {x : EuclideanSpace ℝ ι | ∀ i, 0 < a i → 0 < x i} =
        ⋂ i : {i // 0 < a i}, (EuclideanSpace.proj (𝕜 := ℝ) i.val) ⁻¹' Ioi 0 := by
      ext x
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i.val).continuous.measurable
  · filter_upwards [ae_pos_dirichletMeasure (a := fun j : {i // 0 < a i} ↦ a j.val)]
      with u hu i hi
    rw [dirichletZeroPad_apply_of_pos u hi]
    exact hu ⟨i, hi⟩

/-- Every coordinate with `a i = 0` is almost surely `0` under `dirichletNonnegMeasure a`. -/
theorem ae_eq_zero_of_eq_zero_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a, ∀ i, a i = 0 → x i = 0 := by
  refine ae_dirichletNonnegMeasure_of_map (p := fun x ↦ ∀ i, a i = 0 → x i = 0) ?_
    fun _ _ ↦ ?_
  · have hset : {x : EuclideanSpace ℝ ι | ∀ i, a i = 0 → x i = 0} =
        ⋂ i : {i // a i = 0}, (EuclideanSpace.proj (𝕜 := ℝ) i.val) ⁻¹' {0} := by
      ext x
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton 0).preimage (EuclideanSpace.proj (𝕜 :=
        ℝ) i.val).continuous.measurable
  · refine Filter.Eventually.of_forall fun u i hi ↦ ?_
    exact dirichletZeroPad_apply_of_not u (by simp [hi])

/-- Under `dirichletNonnegMeasure a`, the coordinates almost surely sum to `1`. -/
theorem ae_sum_eq_one_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a, ∑ i, x i = 1 := by
  refine ae_dirichletNonnegMeasure_of_map (p := fun x ↦ ∑ i, x i = 1) ?_ fun _ _ ↦ ?_
  · have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ i, x i) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (measurableSet_singleton 1).preimage hcont.measurable
  · filter_upwards [ae_sum_eq_one_dirichletMeasure (a := fun j : {i // 0 < a i} ↦ a j.val)]
      with u hu
    rwa [sum_dirichletZeroPad]

/-- `dirichletNonnegMeasure a` is almost surely carried by the standard simplex. -/
theorem ae_mem_stdSimplex_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a,
      (EuclideanSpace.equiv ι ℝ) x ∈
        Set.range (fun p : Convexity.StdSimplex ℝ ι ↦ (p.weights : ι → ℝ)) := by
  filter_upwards [ae_nonneg_dirichletNonnegMeasure (a := a),
    ae_sum_eq_one_dirichletNonnegMeasure (a := a)] with x hx hsum
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i
    exact hx i
  · simpa using hsum

private theorem ae_norm_le_one_dirichletNonnegMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂dirichletNonnegMeasure a, ‖x‖ ≤ 1 := by
  filter_upwards [ae_nonneg_dirichletNonnegMeasure (a := a),
    ae_sum_eq_one_dirichletNonnegMeasure (a := a)] with x hx hsum
  have hle (i : ι) : x i ≤ 1 := hsum ▸
    Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
  have hsq : ∑ i, ‖x i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i), sq]
    nlinarith [hx i, hle i]
  rw [EuclideanSpace.norm_eq]
  simpa using Real.sqrt_le_sqrt hsq

private theorem memLp_eval_dirichletNonnegMeasure {a : ι → ℝ} (i : ι) (p : ℝ≥0∞) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) p (dirichletNonnegMeasure a) := by
  by_cases hv : (∀ j, 0 ≤ a j) ∧ (∃ j, 0 < a j)
  · have _ : IsProbabilityMeasure (dirichletNonnegMeasure a) :=
      isProbabilityMeasure_dirichletNonnegMeasure hv.1 hv.2
    exact (MemLp.of_bound aestronglyMeasurable_id 1
      ae_norm_le_one_dirichletNonnegMeasure).eval_piLp i
  · rw [dirichletNonnegMeasure_eq_zero_of_invalid hv]
    simp

/-- Every coordinate projection is integrable under `dirichletNonnegMeasure a`. -/
theorem integrable_eval_dirichletNonnegMeasure {a : ι → ℝ} (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (dirichletNonnegMeasure a) :=
  memLp_one_iff_integrable.mp (memLp_eval_dirichletNonnegMeasure i 1)

/-- In the valid nonnegative parameter range, the mean of coordinate `i` under
`dirichletNonnegMeasure a` is `a i / ∑ j, a j`. -/
theorem integral_eval_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hpos : ∃ j, 0 < a j) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ∂dirichletNonnegMeasure a = a i / ∑ j, a j := by
  by_cases hai : 0 < a i
  · rw [dirichletNonnegMeasure_of_nonneg ha hpos,
      integral_map (measurable_dirichletZeroPad _).aemeasurable (by fun_prop)]
    have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
        dirichletZeroPad (fun k ↦ 0 < a k) u i) = fun u ↦ u ⟨i, hai⟩ := by
      funext u
      exact dirichletZeroPad_apply_of_pos u hai
    rw [heq, integral_eval_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) ⟨i, hai⟩,
      sum_subtype_pos_eq_sum ha]
  · have hai0 : a i = 0 := le_antisymm (not_lt.mp hai) (ha i)
    have hae : (fun x : EuclideanSpace ℝ ι ↦ x i) =ᵐ[dirichletNonnegMeasure a] 0 := by
      filter_upwards [ae_eq_zero_of_eq_zero_dirichletNonnegMeasure (a := a)] with x hx
      exact hx i hai0
    rw [integral_congr_ae hae, hai0, zero_div]
    simp

/-- In the valid nonnegative parameter range, the variance of coordinate `i` under
`dirichletNonnegMeasure a` is `a i * ((∑ j, a j) - a i) / ((∑ j, a j) ^ 2 * ((∑ j, a j) + 1))`. -/
theorem variance_eval_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hpos : ∃ j, 0 < a j) (i : ι) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x i; dirichletNonnegMeasure a] =
      a i * ((∑ j, a j) - a i) / ((∑ j, a j) ^ 2 * ((∑ j, a j) + 1)) := by
  have _ : IsProbabilityMeasure (dirichletNonnegMeasure a) :=
    isProbabilityMeasure_dirichletNonnegMeasure ha hpos
  by_cases hai : 0 < a i
  · have hvar := variance_map (μ := dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val)
      (X := fun x : EuclideanSpace ℝ ι ↦ x i) (Y := dirichletZeroPad fun k ↦ 0 < a k)
      (by fun_prop) (measurable_dirichletZeroPad _).aemeasurable
    rw [← dirichletNonnegMeasure_of_nonneg ha hpos] at hvar
    have heq : ((fun x : EuclideanSpace ℝ ι ↦ x i) ∘ dirichletZeroPad fun k ↦ 0 < a k) =
        fun u ↦ u ⟨i, hai⟩ := by
      funext u
      exact dirichletZeroPad_apply_of_pos u hai
    rw [hvar, heq]
    let _ : Nonempty {k // 0 < a k} := ⟨⟨i, hai⟩⟩
    rw [variance_eval_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) ⟨i, hai⟩,
      sum_subtype_pos_eq_sum ha]
  · have hai0 : a i = 0 := le_antisymm (not_lt.mp hai) (ha i)
    have hae : (fun x : EuclideanSpace ℝ ι ↦ x i) =ᵐ[dirichletNonnegMeasure a] 0 := by
      filter_upwards [ae_eq_zero_of_eq_zero_dirichletNonnegMeasure (a := a)] with x hx
      exact hx i hai0
    rw [variance_congr hae, hai0, zero_mul, zero_div]
    simp

/-- If `∀ j, 0 ≤ a j` and `0 < a i`, then `x ↦ Real.log (x i)` is integrable under
`dirichletNonnegMeasure a`. -/
theorem integrable_log_eval_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : ι} (hai : 0 < a i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (x i)) (dirichletNonnegMeasure a) := by
  rw [dirichletNonnegMeasure_of_nonneg ha ⟨i, hai⟩]
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (x i))
      ((dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val).map
        (dirichletZeroPad fun k ↦ 0 < a k)) :=
    (Real.measurable_log.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).aestronglyMeasurable
  refine (integrable_map_measure hmeas (measurable_dirichletZeroPad _).aemeasurable).mpr ?_
  have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
      Real.log (dirichletZeroPad (fun k ↦ 0 < a k) u i)) = fun u ↦ Real.log (u ⟨i, hai⟩) := by
    funext u
    rw [dirichletZeroPad_apply_of_pos u hai]
  simpa only [Function.comp_def, heq] using
    integrable_log_eval_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) ⟨i, hai⟩

/-- If `∀ j, 0 ≤ a j` and `0 < a i`, the expected coordinate logarithm under
`dirichletNonnegMeasure a` equals `Real.digamma (a i) - Real.digamma (∑ j, a j)`. -/
theorem integral_log_eval_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : ι} (hai : 0 < a i) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (x i) ∂dirichletNonnegMeasure a =
      Real.digamma (a i) - Real.digamma (∑ j, a j) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (x i))
      ((dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val).map
        (dirichletZeroPad fun k ↦ 0 < a k)) :=
    (Real.measurable_log.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).aestronglyMeasurable
  rw [dirichletNonnegMeasure_of_nonneg ha ⟨i, hai⟩,
    integral_map (measurable_dirichletZeroPad _).aemeasurable hmeas]
  have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
      Real.log (dirichletZeroPad (fun k ↦ 0 < a k) u i)) = fun u ↦ Real.log (u ⟨i, hai⟩) := by
    funext u
    rw [dirichletZeroPad_apply_of_pos u hai]
  rw [heq, integral_log_eval_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) ⟨i, hai⟩,
    sum_subtype_pos_eq_sum ha]

/-- If `∀ j, 0 ≤ a j` and `s` contains at least one coordinate with `0 < a i`, then
`x ↦ Real.log (∑ i ∈ s, x i)` is integrable under `dirichletNonnegMeasure a`. -/
theorem integrable_log_sum_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    {s : Finset ι} (hs : ∃ i ∈ s, 0 < a i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i ∈ s, x i))
      (dirichletNonnegMeasure a) := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := hs
  rw [dirichletNonnegMeasure_of_nonneg ha ⟨i₀, hi₀⟩]
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i ∈ s, x i))
      ((dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val).map
        (dirichletZeroPad fun k ↦ 0 < a k)) :=
    (Real.measurable_log.comp (Finset.measurable_sum s fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).aestronglyMeasurable
  refine (integrable_map_measure hmeas (measurable_dirichletZeroPad _).aemeasurable).mpr ?_
  have hs' : (s.subtype fun k ↦ 0 < a k).Nonempty := ⟨⟨i₀, hi₀⟩, Finset.mem_subtype.mpr hi₀s⟩
  have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
      Real.log (∑ i ∈ s, dirichletZeroPad (fun k ↦ 0 < a k) u i)) =
      fun u ↦ Real.log (∑ j ∈ s.subtype (fun k ↦ 0 < a k), u j) := by
    funext u
    rw [sum_dirichletZeroPad_finset]
  simpa only [Function.comp_def, heq] using
    integrable_log_sum_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) hs'

/-- If `∀ j, 0 ≤ a j` and `s` contains at least one coordinate with `0 < a i`, the expected
logarithm of `∑ i ∈ s, x i` under `dirichletNonnegMeasure a` equals
`Real.digamma (∑ i ∈ s, a i) - Real.digamma (∑ i, a i)`. -/
theorem integral_log_sum_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    {s : Finset ι} (hs : ∃ i ∈ s, 0 < a i) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (∑ i ∈ s, x i) ∂dirichletNonnegMeasure a =
      Real.digamma (∑ i ∈ s, a i) - Real.digamma (∑ i, a i) := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := hs
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i ∈ s, x i))
      ((dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val).map
        (dirichletZeroPad fun k ↦ 0 < a k)) :=
    (Real.measurable_log.comp (Finset.measurable_sum s fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).aestronglyMeasurable
  rw [dirichletNonnegMeasure_of_nonneg ha ⟨i₀, hi₀⟩,
    integral_map (measurable_dirichletZeroPad _).aemeasurable hmeas]
  have hs' : (s.subtype fun k ↦ 0 < a k).Nonempty := ⟨⟨i₀, hi₀⟩, Finset.mem_subtype.mpr hi₀s⟩
  have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
      Real.log (∑ i ∈ s, dirichletZeroPad (fun k ↦ 0 < a k) u i)) =
      fun u ↦ Real.log (∑ j ∈ s.subtype (fun k ↦ 0 < a k), u j) := by
    funext u
    rw [sum_dirichletZeroPad_finset]
  rw [heq, integral_log_sum_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property) hs',
    sum_subtype_finset_pos_eq_sum ha s, sum_subtype_pos_eq_sum ha]

/-- For `∀ i, 0 ≤ a i`, nonnegative weights `c`, and some coordinate `i` with `0 < c i ∧ 0 < a i`,
`x ↦ Real.log (∑ i, c i * x i)` is integrable under `dirichletNonnegMeasure a`. -/
theorem integrable_log_linear_dirichletNonnegMeasure {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hca : ∃ i, 0 < c i ∧ 0 < a i) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, c i * x i))
      (dirichletNonnegMeasure a) := by
  obtain ⟨i₀, hci₀, hai₀⟩ := hca
  rw [dirichletNonnegMeasure_of_nonneg ha ⟨i₀, hai₀⟩]
  have hmeas_sum : Measurable fun x : EuclideanSpace ℝ ι ↦ ∑ i, c i * x i :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, c i * x i))
      ((dirichletMeasure fun j : {k // 0 < a k} ↦ a j.val).map
        (dirichletZeroPad fun k ↦ 0 < a k)) :=
    (Real.measurable_log.comp hmeas_sum).aestronglyMeasurable
  refine (integrable_map_measure hmeas (measurable_dirichletZeroPad _).aemeasurable).mpr ?_
  have hsum_eq (u : EuclideanSpace ℝ {j // 0 < a j}) :
      ∑ i, c i * dirichletZeroPad (fun k ↦ 0 < a k) u i =
        ∑ j : {k // 0 < a k}, c j.val * u j := by
    calc
      ∑ i, c i * dirichletZeroPad (fun k ↦ 0 < a k) u i =
          ∑ i with 0 < a i, c i * dirichletZeroPad (fun k ↦ 0 < a k) u i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · rfl
        · simp [dirichletZeroPad_apply_of_not u hi]
      _ = ∑ j : {k // 0 < a k}, c j.val * u j := by
        symm
        refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
        · intro _ _ _ _ h
          exact Subtype.ext h
        · intro i hi
          exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          rw [dirichletZeroPad_apply_of_pos u j.property]
  have heq : (fun u : EuclideanSpace ℝ {j // 0 < a j} ↦
      Real.log (∑ i, c i * dirichletZeroPad (fun k ↦ 0 < a k) u i)) =
      fun u ↦ Real.log (∑ j : {k // 0 < a k}, c j.val * u j) := by
    funext u
    rw [hsum_eq]
  simpa only [Function.comp_def, heq] using
    integrable_log_linear_dirichletMeasure (fun j : {k // 0 < a k} ↦ j.property)
      (fun j ↦ hc j.val) ⟨⟨i₀, hai₀⟩, hci₀⟩

/-- As total concentration scales to infinity along `t ↦ t * w` for nonnegative `w` with `0 < w i`,
the expected logarithm of coordinate `i` under `dirichletNonnegMeasure (fun j ↦ t * w j)`
converges to `Real.log (w i / ∑ j, w j)`. -/
theorem tendsto_integral_log_eval_dirichletNonnegMeasure_atTop {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {i : ι} (hwi : 0 < w i) :
    Tendsto
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι, Real.log (x i)
        ∂dirichletNonnegMeasure (fun j ↦ t * w j))
      atTop (𝓝 (Real.log (w i / ∑ j, w j))) := by
  have hW : 0 < ∑ j, w j := Finset.sum_pos' (fun j _ ↦ hw j) ⟨i, Finset.mem_univ i, hwi⟩
  refine (tendsto_digamma_mul_sub_digamma_mul_atTop hwi hW).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [integral_log_eval_dirichletNonnegMeasure (fun j ↦ mul_nonneg ht.le (hw j))
    (mul_pos ht hwi), ← Finset.mul_sum]

end DirichletNonnegMeasure

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Under the uniform `betaMeasure 1 1` law, `∫ log x = -1 < log (∫ x) = log (1 / 2)`, giving an
explicit strict Jensen inequality witness. -/
private theorem integral_log_betaMeasure_one_one :
    ∫ x, Real.log x ∂betaMeasure 1 1 = -1 ∧
      -1 < Real.log (∫ x, x ∂betaMeasure 1 1) := by
  have hlog : ∫ x, Real.log x ∂betaMeasure 1 1 = -1 := by
    rw [integral_log_betaMeasure one_pos one_pos]
    have hreg : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.digamma_apply_add_one hreg]
    ring
  have hid : ∫ x, x ∂betaMeasure 1 1 = 1 / 2 := by
    rw [integral_id_betaMeasure one_pos one_pos]
    norm_num
  refine ⟨hlog, ?_⟩
  rw [hid, one_div, Real.log_inv]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  linarith

/-- On `EuclideanSpace ℝ (Fin 3)` with uniform concentration `a = fun _ ↦ 1`, the expected
coordinate logarithm is `-(3 / 2 : ℝ)`. -/
theorem integral_log_eval_dirichletMeasure_fin_three_one :
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.log (x 0)
        ∂dirichletMeasure (fun _ : Fin 3 ↦ (1 : ℝ)) = -(3 / 2 : ℝ) := by
  rw [integral_log_eval_dirichletMeasure (fun _ ↦ one_pos) 0]
  have hsum : (∑ _ : Fin 3, (1 : ℝ)) = 2 + 1 := by norm_num
  have h2eq : (2 : ℝ) = 1 + 1 := by norm_num
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hsum, Real.digamma_apply_add_one h2, h2eq, Real.digamma_apply_add_one h1]
  ring

/-- On `EuclideanSpace ℝ (Fin 2)` with degenerate parameter `a = ![2, 0]`,
`dirichletNonnegMeasure a` is a probability measure placing unit mass on `x 1 = 0`, and
`∫ log (x 0) = 0`. -/
theorem dirichletNonnegMeasure_fin_two_degenerate :
    let a : Fin 2 → ℝ := ![2, 0]
    IsProbabilityMeasure (dirichletNonnegMeasure a) ∧
      (∀ᵐ x ∂dirichletNonnegMeasure a, x 1 = 0) ∧
      ∫ x, Real.log (x 0) ∂dirichletNonnegMeasure a = 0 := by
  intro a
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hpos : ∃ i, 0 < a i := ⟨0, by norm_num [a]⟩
  have ha0 : 0 < a 0 := by norm_num [a]
  have ha1 : a 1 = 0 := by norm_num [a]
  refine ⟨isProbabilityMeasure_dirichletNonnegMeasure ha hpos, ?_, ?_⟩
  · filter_upwards [ae_eq_zero_of_eq_zero_dirichletNonnegMeasure (a := a)] with x hx
    exact hx 1 ha1
  · rw [integral_log_eval_dirichletNonnegMeasure ha ha0, Fin.sum_univ_two, ha1, add_zero, sub_self]

end Witnesses

end ProbabilityTheory
