module

public import PaperLib.Probability.Concentration.SubWeibullBernstein

import PaperLib.Statistics.Dependence.Correlation
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sub-Gaussian $L^p$ Moments, Variance Perturbation Bounds, and Inverse Binomial Moments

Reusable probabilistic moment estimates over general probability spaces:
1. **Sub-Gaussian $L^p$ moment bounds**: bridging `ProbabilityTheory.HasSubgaussianMGF` to
   `ProbabilityTheory.HasSubWeibullTail`, Gamma-function $L^p$ bounds for all `p > 0` and `c ≥ 0`,
   even-integer factorial bounds, Hoeffding-type $L^p$ bounds for weighted independent bounded
   centered sums, and $L^p$ monotonicity on probability spaces.
2. **Variance difference identities and good-event truncation bounds**: algebraic polarizations for
   `Var[X; μ] - Var[Y; μ]` and a quantitative truncation bound over a measurable good event `G`.
3. **Inverse moments of positive Binomial sums (Stephan 1945)**: `binomialInvSum`, `binomialGamma`,
   shifted binomial absorption identities, reciprocal bounds, and `O(n⁻³)`/`O(n⁻²)` asymptotics.
4. **Non-vacuity witnesses** on `(Bool, fairBoolMeasure)` and exact values at `n = 2`, `α = 1 / 2`.

## Main declarations

- `ProbabilityTheory.HasSubgaussianMGF.hasSubWeibullTail`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_abs_rpow_le_mul_gamma`,
  `ProbabilityTheory.HasSubgaussianMGF.rpow_integral_abs_rpow_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_pow_two_mul_le`,
  `ProbabilityTheory.iIndepFun.rpow_integral_abs_rpow_sum_le_of_mem_Icc`,
  `ProbabilityTheory.rpow_integral_abs_rpow_le_of_le`.
- `ProbabilityTheory.variance_sub_variance_eq_covariance_sub_add`,
  `ProbabilityTheory.variance_sub_variance_eq_two_mul_covariance_sub_variance`,
  `ProbabilityTheory.variance_add_sub_variance`,
  `ProbabilityTheory.abs_variance_sub_variance_le_of_good_event`.
- `ProbabilityTheory.binomialInvSum`, `ProbabilityTheory.binomialInvSum_def`,
  `ProbabilityTheory.binomialInvSum_zero`, `ProbabilityTheory.binomialInvSum_one`,
  `ProbabilityTheory.binomialGamma`, `ProbabilityTheory.binomialGamma_def`,
  `ProbabilityTheory.binomialGamma_zero`, `ProbabilityTheory.binomialGamma_eq_binomialInvSum`,
  `ProbabilityTheory.binomial_sum_div_add_one`,
  `ProbabilityTheory.binomial_sum_div_add_one_add_two`,
  `ProbabilityTheory.binomial_sum_div_add_one_add_two_add_three`,
  `ProbabilityTheory.inv_mul_add_one_add_two_le`,
  `ProbabilityTheory.inv_mul_add_one_add_two_add_three_le`,
  `ProbabilityTheory.binomialInvSum_sub_asymp_le`, `ProbabilityTheory.binomialInvSum_isBigO`,
  `ProbabilityTheory.binomialGamma_sub_rhoSq_le`,
  `ProbabilityTheory.binomialGamma_sub_second_order_le`.
- `ProbabilityTheory.binomialInvSum_two_half`, `ProbabilityTheory.binomialGamma_two_half`,
  `ProbabilityTheory.exists_nontrivial_subgaussian_lp_and_var_diff_witness`.

## References

* Ashwin K Seshadri, Abhishek Pal Majumder, *Weighted spatial averages with missing
  observations: Convergence and accuracy of delta-method variance approximations*,
  arXiv:2610.23504 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter MeasureTheory Real
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian $L^p$ Moment Bounds -/

section SubGaussianLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- A sub-Gaussian random variable with strictly positive variance proxy `c > 0` has a
sub-Weibull tail with prefactor `2`, scale `√(2 * c)`, and exponent `2`. -/
theorem HasSubgaussianMGF.hasSubWeibullTail (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    HasSubWeibullTail X μ 2 (Real.sqrt (2 * (c : ℝ))) 2 := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have hc' : (0 : ℝ) < c := mod_cast hc
  have h2c : 0 < 2 * (c : ℝ) := by positivity
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨zero_lt_two, Real.sqrt_pos.mpr h2c, zero_lt_two, fun t ht ↦ ?_⟩
  refine (h.measure_abs_ge_le hc ht).trans_eq ?_
  congr 2; rw [Real.rpow_two, div_pow, Real.sq_sqrt h2c.le, neg_div]

/-- Sharp Gamma-function $L^p$ moment bound for a `c`-sub-Gaussian random variable (including
`c = 0`) and any exponent `p > 0`:
`∫ ω, |X ω| ^ p ∂μ ≤ 2 * (2 * c) ^ (p / 2) * Γ(p / 2 + 1)`. -/
theorem HasSubgaussianMGF.integral_abs_rpow_le_mul_gamma
    (h : HasSubgaussianMGF X c μ) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |X ω| ^ p ∂μ ≤ 2 * (2 * (c : ℝ)) ^ (p / 2) * Real.Gamma (p / 2 + 1) := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hzero : (fun ω ↦ |X ω| ^ p) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω, Real.zero_rpow hp.ne']
    rw [integral_congr_ae hzero, integral_zero]
    simp [Real.zero_rpow (half_pos hp).ne']
  · have hc' : (0 : ℝ) < c := mod_cast hc
    have hpow : Real.sqrt (2 * (c : ℝ)) ^ p = (2 * (c : ℝ)) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    simpa only [hpow] using (h.hasSubWeibullTail hc).integral_abs_rpow_le h.aemeasurable hp

/-- $L^p$-norm form of the sub-Gaussian moment bound for any `c ≥ 0` and `p > 0`:
`(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ (2 * Γ(p / 2 + 1)) ^ (1 / p) * √(2 * c)`. -/
theorem HasSubgaussianMGF.rpow_integral_abs_rpow_le
    (h : HasSubgaussianMGF X c μ) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤
      (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) * Real.sqrt (2 * (c : ℝ)) := by
  have h2c : 0 ≤ 2 * (c : ℝ) := by positivity
  have hG : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  calc
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
      ≤ ((2 * Real.Gamma (p / 2 + 1)) * (2 * (c : ℝ)) ^ (p / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) p)
          ((h.integral_abs_rpow_le_mul_gamma hp).trans_eq (by ring)) (by positivity)
    _ = (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) * ((2 * (c : ℝ)) ^ (p / 2)) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg h2c _)
    _ = (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) * Real.sqrt (2 * (c : ℝ)) := by
        rw [← Real.rpow_mul h2c, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp.ne'],
          Real.sqrt_eq_rpow]

/-- Even-integer factorial moment bound for a `c`-sub-Gaussian random variable (`k ≥ 1`):
`∫ ω, X ω ^ (2 * k) ∂μ ≤ 2 * (2 * c) ^ k * k!`. -/
theorem HasSubgaussianMGF.integral_pow_two_mul_le
    (h : HasSubgaussianMGF X c μ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, X ω ^ (2 * k) ∂μ ≤ 2 * (2 * (c : ℝ)) ^ k * (k.factorial : ℝ) := by
  have hbound := h.integral_abs_rpow_le_mul_gamma (show (0 : ℝ) < (2 * k : ℕ) by positivity)
  have heq : (fun ω ↦ |X ω| ^ ((2 * k : ℕ) : ℝ)) = fun ω ↦ X ω ^ (2 * k) := by
    ext ω; rw [Real.rpow_natCast, (even_two_mul k).pow_abs]
  rw [heq, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hbound
  exact hbound

/-- Hoeffding-type $L^p$ moment bound for a weighted finite sum of independent bounded centered
random variables: if `X` is `iIndepFun` under `μ` and each `X i` (`i ∈ s`) is a.e. measurable,
a.e. in `[a, b]` (`a ≤ b`), with mean `0`, then for every `p > 0`,
`(∫ ω, |∑ i ∈ s, β i * X i ω| ^ p ∂μ) ^ (1 / p) ≤
  (2 * Γ(p / 2 + 1)) ^ (1 / p) * ((b - a) / √2) * √(∑ i ∈ s, β i ^ 2)`. -/
theorem iIndepFun.rpow_integral_abs_rpow_sum_le_of_mem_Icc {ι : Type*} {X : ι → Ω → ℝ}
    {s : Finset ι} {a b : ℝ} (hab : a ≤ b) (h_indep : iIndepFun X μ)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (β : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    (∫ ω, |∑ i ∈ s, β i * X i ω| ^ p ∂μ) ^ (1 / p) ≤
      (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) * ((b - a) / Real.sqrt 2) *
        Real.sqrt (∑ i ∈ s, β i ^ 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  let w : ι → ℝ≥0 := fun i ↦ ⟨β i ^ 2, sq_nonneg _⟩
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, β i * X i ω) (∑ i ∈ s, w i * c₀) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (h_indep.comp (fun i x ↦ β i * x) fun _ ↦ measurable_const.mul measurable_id)
      fun i hi ↦ (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (h_meas i hi) (h_bdd i hi) (h_mean i hi)).const_mul (β i)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h_proxy : 2 * ((∑ i ∈ s, w i * c₀ : ℝ≥0) : ℝ) =
      ((b - a) / Real.sqrt 2) ^ 2 * ∑ i ∈ s, β i ^ 2 := by
    have h_nn : (‖b - a‖₊ : ℝ) = b - a := by rw [coe_nnNorm, Real.norm_of_nonneg hba]
    have hterm : ∀ i, ((w i * c₀ : ℝ≥0) : ℝ) = β i ^ 2 * ((b - a) / 2) ^ 2 := fun i ↦ by
      rw [NNReal.coe_mul]; change β i ^ 2 * (c₀ : ℝ) = _; simp [c₀, h_nn]
    have hsq : ((b - a) / Real.sqrt 2) ^ 2 = (b - a) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    rw [NNReal.coe_sum]; simp_rw [hterm]; rw [← Finset.sum_mul, hsq]; ring
  have h_sqrt : Real.sqrt (2 * ((∑ i ∈ s, w i * c₀ : ℝ≥0) : ℝ)) =
      ((b - a) / Real.sqrt 2) * Real.sqrt (∑ i ∈ s, β i ^ 2) := by
    rw [h_proxy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hba (Real.sqrt_nonneg 2))]
  simpa only [h_sqrt, ← mul_assoc] using hsum.rpow_integral_abs_rpow_le hp

/-- Monotonicity of $L^p$ norms on a probability space: for `0 < p ≤ q` and `X ∈ L^q(μ)`,
`(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)`. -/
theorem rpow_integral_abs_rpow_le_of_le [IsProbabilityMeasure μ] {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hX : MemLp X (ENNReal.ofReal q) μ) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have htoReal : lpNorm X (ENNReal.ofReal p) μ ≤ lpNorm X (ENNReal.ofReal q) μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hX.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by simp [hq]) ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at htoReal
  simpa only [Real.norm_eq_abs, one_div] using htoReal

end SubGaussianLp

/-! ### 2. Variance Difference Identities and Good-Event Truncation Bound -/

section VarianceDifference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y R : Ω → ℝ}

/-- Polarization identity for the difference of variances: for square-integrable `X, Y` on a
probability space, `Var[X; μ] - Var[Y; μ] = cov[X - Y, X + Y; μ]`. -/
theorem variance_sub_variance_eq_covariance_sub_add [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X; μ] - Var[Y; μ] = cov[X - Y, X + Y; μ] := by
  rw [covariance_sub_left hX hY (hX.add hY), covariance_add_right hX hX hY,
    covariance_add_right hY hX hY, covariance_self hX.aemeasurable,
    covariance_self hY.aemeasurable, covariance_comm Y X]
  ring

/-- Asymmetric polarization identity for the difference of variances:
`Var[X; μ] - Var[Y; μ] = 2 * cov[X - Y, X; μ] - Var[X - Y; μ]`. -/
theorem variance_sub_variance_eq_two_mul_covariance_sub_variance [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X; μ] - Var[Y; μ] = 2 * cov[X - Y, X; μ] - Var[X - Y; μ] := by
  rw [covariance_sub_left hX hY hX, covariance_self hX.aemeasurable,
    variance_sub hX hY, covariance_comm Y X]
  ring

/-- Variance increment under an additive perturbation `R`:
`Var[Y + R; μ] - Var[Y; μ] = 2 * cov[Y, R; μ] + Var[R; μ]`. -/
theorem variance_add_sub_variance [IsProbabilityMeasure μ]
    (hY : MemLp Y 2 μ) (hR : MemLp R 2 μ) :
    Var[Y + R; μ] - Var[Y; μ] = 2 * cov[Y, R; μ] + Var[R; μ] := by
  rw [variance_add hY hR]
  ring

private lemma integral_indicator_mul_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ} {S : Set Ω}
    (hf : MemLp f 2 μ) (hS : MeasurableSet S) :
    ∫ ω, |S.indicator f ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  have h1 : MemLp (S.indicator (fun _ : Ω ↦ (1 : ℝ))) (ENNReal.ofReal 2) μ := by
    simpa using MemLp.of_bound ((aestronglyMeasurable_const).indicator hS) (p := 2) 1
      (.of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (by simpa using hf) h1
  have hlhs : ∫ ω, |S.indicator f ω| ∂μ =
      ∫ ω, ‖f ω‖ * ‖S.indicator (fun _ : Ω ↦ (1 : ℝ)) ω‖ ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
  have hrhs1 : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    exact congrArg (· ^ (1 / (2 : ℝ)))
      (integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
  have hrhs2 : (∫ ω, ‖S.indicator (fun _ : Ω ↦ (1 : ℝ)) ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (μ.real S) := by
    rw [Real.sqrt_eq_rpow]; congr 1
    rw [show (fun ω ↦ ‖S.indicator (fun _ : Ω ↦ (1 : ℝ)) ω‖ ^ (2 : ℝ)) = S.indicator (1 : Ω → ℝ) by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω], integral_indicator_one hS]
  rw [hlhs, ← hrhs1, ← hrhs2]; exact hcs

private lemma integral_sq_indicator_le [IsFiniteMeasure μ] {f : Ω → ℝ} {S : Set Ω}
    (hf : MemLp f 4 μ) (hS : MeasurableSet S) :
    ∫ ω in S, f ω ^ 2 ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 4 ∂μ) * Real.sqrt (μ.real S) := by
  have hfsq : MemLp (fun ω ↦ f ω ^ 2) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    simpa only [sq] using hf.fun_mul hf
  have hlhs : ∫ ω in S, f ω ^ 2 ∂μ = ∫ ω, |S.indicator (fun ω ↦ f ω ^ 2) ω| ∂μ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ S <;> simp [hω, abs_of_nonneg (sq_nonneg (f ω))]
  have hrhs : ∫ ω, (f ω ^ 2) ^ 2 ∂μ = ∫ ω, f ω ^ 4 ∂μ :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hlhs, ← hrhs]; exact integral_indicator_mul_abs_le hfsq hS

/-- Quantitative good-event truncation bound on `|Var[X; μ] - Var[Y; μ]|`: if `|X| ≤ Λ` a.e.
(`0 ≤ Λ`), `Y ∈ L⁴(μ)`, and `G` is measurable, then writing
`δ_G = √(∫ ω in G, (X ω - Y ω) ^ 2 ∂μ)`,
`|Var[X; μ] - Var[Y; μ]| ≤ 2 * √(Var[X; μ]) * δ_G + δ_G ^ 2 +
  (4 * Λ * √(∫ ω, (X ω - Y ω) ^ 2 ∂μ) + √(∫ ω, (X ω - Y ω) ^ 4 ∂μ)) * √(μ.real Gᶜ)`. -/
theorem abs_variance_sub_variance_le_of_good_event [IsProbabilityMeasure μ] {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hX : AEMeasurable X μ) (hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ Λ) (hY : MemLp Y 4 μ)
    {G : Set Ω} (hG : MeasurableSet G) :
    |Var[X; μ] - Var[Y; μ]| ≤
      2 * Real.sqrt (Var[X; μ]) * Real.sqrt (∫ ω in G, (X ω - Y ω) ^ 2 ∂μ) +
        Real.sqrt (∫ ω in G, (X ω - Y ω) ^ 2 ∂μ) ^ 2 +
        (4 * Λ * Real.sqrt (∫ ω, (X ω - Y ω) ^ 2 ∂μ) +
          Real.sqrt (∫ ω, (X ω - Y ω) ^ 4 ∂μ)) * Real.sqrt (μ.real Gᶜ) := by
  have hX4 : MemLp X 4 μ := MemLp.of_bound hX.aestronglyMeasurable Λ
    (hX_bdd.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hX2 : MemLp X 2 μ := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 μ := hY.mono_exponent (by norm_num)
  let D : Ω → ℝ := X - Y
  let D_G : Ω → ℝ := G.indicator D
  let D_Gc : Ω → ℝ := Gᶜ.indicator D
  have hD4 : MemLp D 4 μ := hX4.sub hY
  have hD2 : MemLp D 2 μ := hX2.sub hY2
  have hDG2 : MemLp D_G 2 μ := hD2.indicator hG.nullMeasurableSet
  have hDGc2 : MemLp D_Gc 2 μ := hD2.indicator hG.compl.nullMeasurableSet
  have hD_split : D = D_G + D_Gc := by ext ω; by_cases hω : ω ∈ G <;> simp [D_G, D_Gc, hω]
  have hpol : Var[X; μ] - Var[Y; μ] =
      2 * cov[D_G, X; μ] + 2 * cov[D_Gc, X; μ] - Var[D; μ] := by
    rw [variance_sub_variance_eq_two_mul_covariance_sub_variance hX2 hY2]
    change 2 * cov[D, X; μ] - Var[D; μ] = _
    rw [hD_split, covariance_add_left hDG2 hDGc2 hX2]; ring
  set δ_G := Real.sqrt (∫ ω in G, (X ω - Y ω) ^ 2 ∂μ)
  have hδ_sq : δ_G ^ 2 = ∫ ω in G, (X ω - Y ω) ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hDG_sq : ∫ ω, D_G ω ^ 2 ∂μ = ∫ ω in G, (X ω - Y ω) ^ 2 ∂μ := by
    rw [← integral_indicator hG]
    exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ G <;> simp [D_G, D, hω])
  have hvar_DG : Var[D_G; μ] ≤ δ_G ^ 2 := by
    rw [hδ_sq, ← hDG_sq]
    simpa only [Pi.pow_apply] using variance_le_expectation_sq hDG2.aestronglyMeasurable
  have hcov_G : |cov[D_G, X; μ]| ≤ Real.sqrt (Var[X; μ]) * δ_G := by
    calc
      |cov[D_G, X; μ]| ≤ Real.sqrt (Var[D_G; μ]) * Real.sqrt (Var[X; μ]) :=
          abs_covariance_le_sqrt_variance_mul hDG2 hX2
      _ = Real.sqrt (Var[X; μ]) * Real.sqrt (Var[D_G; μ]) := mul_comm _ _
      _ ≤ Real.sqrt (Var[X; μ]) * δ_G := by
          gcongr
          exact (Real.sqrt_le_sqrt hvar_DG).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
  have hmean_X : |∫ ω, X ω ∂μ| ≤ Λ := by
    calc
      |∫ ω, X ω ∂μ| ≤ ∫ ω, |X ω| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm X
      _ ≤ ∫ _ : Ω, Λ ∂μ :=
          integral_mono_ae (hX2.integrable one_le_two).abs (integrable_const Λ) hX_bdd
      _ = Λ := by simp
  have hX_cent_bdd : ∀ᵐ ω ∂μ, |X ω - ∫ x, X x ∂μ| ≤ 2 * Λ := by
    filter_upwards [hX_bdd] with ω hω
    linarith [abs_sub (X ω) (∫ x, X x ∂μ)]
  have hcov_Gc : |cov[D_Gc, X; μ]| ≤
      2 * Λ * Real.sqrt (∫ ω, (X ω - Y ω) ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
    have hX_int : Integrable X μ := hX2.integrable one_le_two
    have h_cent : cov[D_Gc, X; μ] = ∫ ω, D_Gc ω * (X ω - ∫ x, X x ∂μ) ∂μ := by
      have hint1 : Integrable (fun ω ↦ D_Gc ω * (X ω - ∫ x, X x ∂μ)) μ :=
        hDGc2.integrable_mul (hX2.sub (memLp_const _))
      have hint2 : Integrable (fun ω ↦ (∫ x, D_Gc x ∂μ) * (X ω - ∫ x, X x ∂μ)) μ :=
        (hX_int.sub (integrable_const _)).const_mul _
      rw [covariance, show (fun ω ↦ (D_Gc ω - ∫ x, D_Gc x ∂μ) * (X ω - ∫ x, X x ∂μ)) =
          fun ω ↦ D_Gc ω * (X ω - ∫ x, X x ∂μ) - (∫ x, D_Gc x ∂μ) * (X ω - ∫ x, X x ∂μ) by
        ext; ring, integral_sub hint1 hint2, integral_const_mul,
        integral_sub hX_int (integrable_const _), integral_const]
      simp
    rw [h_cent]
    calc
      |∫ ω, D_Gc ω * (X ω - ∫ x, X x ∂μ) ∂μ|
        ≤ ∫ ω, |D_Gc ω * (X ω - ∫ x, X x ∂μ)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ D_Gc ω * (X ω - ∫ x, X x ∂μ))
      _ ≤ ∫ ω, (2 * Λ) * |D_Gc ω| ∂μ := by
            refine integral_mono_ae (hDGc2.integrable_mul (hX2.sub (memLp_const _))).abs
              ((hDGc2.integrable one_le_two).abs.const_mul (2 * Λ)) ?_
            filter_upwards [hX_cent_bdd] with ω hω
            rw [abs_mul, mul_comm (2 * Λ)]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = (2 * Λ) * ∫ ω, |D_Gc ω| ∂μ := integral_const_mul _ _
      _ ≤ (2 * Λ) * (Real.sqrt (∫ ω, D ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ)) :=
            mul_le_mul_of_nonneg_left (integral_indicator_mul_abs_le hD2 hG.compl)
              (mul_nonneg zero_le_two hΛ)
      _ = 2 * Λ * Real.sqrt (∫ ω, (X ω - Y ω) ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
            simp only [D, Pi.sub_apply]; ring
  have hvar_D : Var[D; μ] ≤
      δ_G ^ 2 + Real.sqrt (∫ ω, (X ω - Y ω) ^ 4 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
    calc
      Var[D; μ] ≤ ∫ ω, D ω ^ 2 ∂μ := by
          simpa only [Pi.pow_apply] using variance_le_expectation_sq hD2.aestronglyMeasurable
      _ = (∫ ω in G, D ω ^ 2 ∂μ) + ∫ ω in Gᶜ, D ω ^ 2 ∂μ :=
          (integral_add_compl hG hD2.integrable_sq).symm
      _ ≤ δ_G ^ 2 + Real.sqrt (∫ ω, D ω ^ 4 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
          rw [hδ_sq]; exact add_le_add le_rfl (integral_sq_indicator_le hD4 hG.compl)
  have hvar_D_nn : 0 ≤ Var[D; μ] := variance_nonneg D μ
  have hδ_sq_nn : 0 ≤ δ_G ^ 2 := sq_nonneg δ_G
  have h4_nn : 0 ≤ Real.sqrt (∫ ω, (X ω - Y ω) ^ 4 ∂μ) * Real.sqrt (μ.real Gᶜ) := by positivity
  have hG_abs := abs_le.mp hcov_G
  have hGc_abs := abs_le.mp hcov_Gc
  rw [abs_le, hpol]; constructor <;> linarith

end VarianceDifference

/-! ### 3. Inverse Moments of Positive Binomial Sums (Stephan 1945) -/

section BinomialInverseMoments

/-- Inverse moment sum of a positive binomial variable `B ~ Bin(n, α)`:
`binomialInvSum n α = ∑_{k=1}^n C(n, k) α^k (1 - α)^{n - k} / k`. -/
noncomputable def binomialInvSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (k : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.binomialInvSum`. -/
theorem binomialInvSum_def (n : ℕ) (α : ℝ) :
    binomialInvSum n α =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (k : ℝ) :=
  rfl

/-- At `n = 0`, the positive binomial inverse sum is empty and equals `0`. -/
@[simp, grind =]
theorem binomialInvSum_zero (α : ℝ) : binomialInvSum 0 α = 0 := by simp [binomialInvSum_def]

/-- At `n = 1`, `binomialInvSum 1 α = α`. -/
@[simp, grind =]
theorem binomialInvSum_one (α : ℝ) : binomialInvSum 1 α = α := by simp [binomialInvSum_def]

/-- Normalized inverse-ratio binomial sum
`binomialGamma n α = ∑_{k=1}^n C(n, k) α^k (1 - α)^{n - k} * ((n - k) / ((n - 1) * k))`. -/
noncomputable def binomialGamma (n : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) * ((n - k : ℝ) / (((n : ℝ) - 1) * (k : ℝ)))

/-- Definitional unfolding of `ProbabilityTheory.binomialGamma`. -/
theorem binomialGamma_def (n : ℕ) (α : ℝ) :
    binomialGamma n α =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) *
          ((n - k : ℝ) / (((n : ℝ) - 1) * (k : ℝ))) :=
  rfl

/-- At `n = 0`, `binomialGamma 0 α = 0`. -/
@[simp, grind =]
theorem binomialGamma_zero (α : ℝ) : binomialGamma 0 α = 0 := by simp [binomialGamma_def]

private lemma sum_Icc_shift_binomial (m r : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.Icc 1 m, ((m + r).choose (k + r) : ℝ) * α ^ (k + r) * (1 - α) ^ (m - k) =
      1 - ∑ j ∈ Finset.range (r + 1), ((m + r).choose j : ℝ) * α ^ j * (1 - α) ^ (m + r - j) := by
  have hfull :
      ∑ j ∈ Finset.range (m + r + 1),
          ((m + r).choose j : ℝ) * α ^ j * (1 - α) ^ (m + r - j) = 1 := by
    calc
      _ = ∑ j ∈ Finset.range (m + r + 1), α ^ j * (1 - α) ^ (m + r - j) * ((m + r).choose j : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (α + (1 - α)) ^ (m + r) := (add_pow α (1 - α) (m + r)).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hsplit : Finset.range (m + r + 1) = Finset.range (r + 1) ∪ Finset.Icc (r + 1) (m + r) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) (m + r)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  have hshift :
      ∑ k ∈ Finset.Icc 1 m, ((m + r).choose (k + r) : ℝ) * α ^ (k + r) * (1 - α) ^ (m - k) =
        ∑ j ∈ Finset.Icc (r + 1) (m + r),
          ((m + r).choose j : ℝ) * α ^ j * (1 - α) ^ (m + r - j) :=
    Finset.sum_bij (fun k _ ↦ k + r)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - r, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun k _ ↦ by rw [show m + r - (k + r) = m - k by omega])
  linarith [hshift]

/-- Exact algebraic relation expressing `binomialGamma n α` in terms of `binomialInvSum n α`
for every `n ≥ 2`:
`binomialGamma n α = (n / (n - 1)) * binomialInvSum n α - (1 - (1 - α) ^ n) / (n - 1)`. -/
theorem binomialGamma_eq_binomialInvSum {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    binomialGamma n α =
      (n : ℝ) / ((n : ℝ) - 1) * binomialInvSum n α - (1 - (1 - α) ^ n) / ((n : ℝ) - 1) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) =
      1 - (1 - α) ^ n := by
    simpa [Nat.choose_zero_right] using sum_Icc_shift_binomial n 0 α
  rw [binomialGamma_def, binomialInvSum_def, Finset.mul_sum, ← hsum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
  field_simp [hn1, hk_ne]

private lemma choose_div_add_one (n k : ℕ) :
    (n.choose k : ℝ) / ((k : ℝ) + 1) = ((n + 1).choose (k + 1) : ℝ) / ((n : ℝ) + 1) := by
  have h : (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
      (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [div_eq_div_iff (by positivity) (by positivity)]; push_cast at h; linarith

private lemma choose_div_add_one_add_two (n k : ℕ) :
    (n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      ((n + 2).choose (k + 2) : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h1 := choose_div_add_one n k
  have h2 := choose_div_add_one (n + 1) (k + 1); push_cast at h2
  rw [← div_div, h1, div_right_comm, show ((k : ℝ) + 2) = (k : ℝ) + 1 + 1 by ring, h2, div_div]
  ring

private lemma choose_div_add_one_add_two_add_three (n k : ℕ) :
    (n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
      ((n + 3).choose (k + 3) : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have h1 := choose_div_add_one_add_two n k
  have h2 := choose_div_add_one (n + 2) (k + 2); push_cast at h2
  rw [← div_div, h1, div_right_comm, show ((k : ℝ) + 3) = (k : ℝ) + 2 + 1 by ring, h2, div_div]
  ring

/-- Exact shifted binomial absorption identity for `1 / (k + 1)` (`α ≠ 0`). -/
theorem binomial_sum_div_add_one (n : ℕ) {α : ℝ} (hα : α ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / ((k : ℝ) + 1) =
      (1 - (1 - α) ^ (n + 1) - ((n : ℝ) + 1) * α * (1 - α) ^ n) / (α * ((n : ℝ) + 1)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hterm :
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / ((k : ℝ) + 1) =
        (∑ k ∈ Finset.Icc 1 n, ((n + 1).choose (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (n - k)) /
          (α * ((n : ℝ) + 1)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_div_right_comm, choose_div_add_one, pow_succ]; field_simp [hα, hn1]
  rw [hterm, sum_Icc_shift_binomial n 1 α]; congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast; ring

/-- Exact shifted binomial absorption identity for `1 / ((k + 1) (k + 2))` (`α ≠ 0`). -/
theorem binomial_sum_div_add_one_add_two (n : ℕ) {α : ℝ} (hα : α ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 - (1 - α) ^ (n + 2) - ((n : ℝ) + 2) * α * (1 - α) ^ (n + 1) -
        (((n + 2).choose 2 : ℝ) * α ^ 2 * (1 - α) ^ n)) /
        (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hterm :
      ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        (∑ k ∈ Finset.Icc 1 n, ((n + 2).choose (k + 2) : ℝ) * α ^ (k + 2) * (1 - α) ^ (n - k)) /
          (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_div_right_comm, choose_div_add_one_add_two, pow_add]
    field_simp [hα, hn1, hn2]
  rw [hterm, sum_Icc_shift_binomial n 2 α]; congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, Nat.add_sub_cancel]
  rw [show n + 2 - 1 = n + 1 by omega]; push_cast; ring

/-- Exact shifted binomial absorption identity for `1 / ((k + 1) (k + 2) (k + 3))` (`α ≠ 0`). -/
theorem binomial_sum_div_add_one_add_two_add_three (n : ℕ) {α : ℝ} (hα : α ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
      (1 - ∑ j ∈ Finset.range 4,
          ((n + 3).choose j : ℝ) * α ^ j * (1 - α) ^ (n + 3 - j)) /
        (α ^ 3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hterm :
      ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
        (∑ k ∈ Finset.Icc 1 n, ((n + 3).choose (k + 3) : ℝ) * α ^ (k + 3) * (1 - α) ^ (n - k)) /
          (α ^ 3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_div_right_comm, choose_div_add_one_add_two_add_three, pow_add]
    field_simp [hα, hn1, hn2, hn3]
  rw [hterm, sum_Icc_shift_binomial n 3 α]

/-- Elementary reciprocal comparison for `k ≥ 1`:
`1 / (k (k + 1) (k + 2)) ≤ 4 / ((k + 1) (k + 2) (k + 3))`. -/
theorem inv_mul_add_one_add_two_le {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
      4 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h12 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  nlinarith

/-- Elementary reciprocal comparison for `k ≥ 1`:
`1 / (k (k + 1) (k + 2) (k + 3)) ≤ 5 / ((k + 1) (k + 2) (k + 3) (k + 4))`. -/
theorem inv_mul_add_one_add_two_add_three_le {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤
      5 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h123 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
  nlinarith

private lemma one_sub_pow_le_factorial_div {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (n : ℕ)
    (hn : 1 ≤ n) (m : ℕ) :
    (1 - α) ^ n ≤ (m.factorial : ℝ) / (α ^ m * (n : ℝ) ^ m) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    (1 - α) ^ n ≤ (Real.exp (-α)) ^ n :=
      pow_le_pow_left₀ h1α (by linarith [Real.add_one_le_exp (-α)]) n
    _ = (Real.exp (α * (n : ℝ)))⁻¹ := by
      rw [← exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
    _ ≤ ((α * (n : ℝ)) ^ m / (m.factorial : ℝ))⁻¹ :=
      inv_anti₀ (div_pos (pow_pos (mul_pos hα hn_pos) m) hfac_pos)
        (Real.pow_div_factorial_le_exp (α * (n : ℝ)) (mul_nonneg hα.le hn_pos.le) m)
    _ = (m.factorial : ℝ) / (α ^ m * (n : ℝ) ^ m) := by rw [inv_div, mul_pow]

private lemma choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
  rcases m with _ | m
  · simp
  · have h' : (2 * (m + 1).choose 2 : ℝ) = ((m + 1) * m : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢; linarith

private lemma binomialInvSum_rem_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    let R₃ := ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) *
        (2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)))
    0 ≤ R₃ ∧ R₃ ≤ (8 / α ^ 3) / (n : ℝ) ^ 3 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨Finset.sum_nonneg fun k hk ↦ ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    positivity
  · calc
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) *
            (8 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcmp := inv_mul_add_one_add_two_le (Finset.mem_Icc.mp hk).1
          calc
            2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))
              = 2 * (1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
            _ ≤ 2 * (4 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))) :=
                mul_le_mul_of_nonneg_left hcmp zero_le_two
            _ = _ := by ring
      _ = 8 * ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 8 * ((1 - ∑ j ∈ Finset.range 4,
            ((n + 3).choose j : ℝ) * α ^ j * (1 - α) ^ (n + 3 - j)) /
            (α ^ 3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
          rw [binomial_sum_div_add_one_add_two_add_three n hα.ne']
      _ ≤ 8 * (1 / (α ^ 3 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
          have : 0 ≤ ∑ j ∈ Finset.range 4,
              ((n + 3).choose j : ℝ) * α ^ j * (1 - α) ^ (n + 3 - j) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          gcongr; linarith
      _ ≤ (8 / α ^ 3) / (n : ℝ) ^ 3 := by
          rw [mul_one_div, div_div]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by nlinarith
          nlinarith [pow_pos hα 3]

private lemma binomialInvSum_tails_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((1 - α) ^ (n + 1) + ((n : ℝ) + 1) * α * (1 - α) ^ n) / (α * ((n : ℝ) + 1)) ≤
        (8 / α ^ 3) / (n : ℝ) ^ 3 ∧
      ((1 - α) ^ (n + 2) + ((n : ℝ) + 2) * α * (1 - α) ^ (n + 1) +
          ((n + 2).choose 2 : ℝ) * α ^ 2 * (1 - α) ^ n) /
          (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        (9 / α ^ 3) / (n : ℝ) ^ 3 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hp1 : (1 - α) ^ n ≤ 1 / (α * (n : ℝ)) := by
    simpa [Nat.factorial] using one_sub_pow_le_factorial_div hα hα1 n hn 1
  have hp2 : (1 - α) ^ n ≤ 2 / (α ^ 2 * (n : ℝ) ^ 2) := by
    simpa [Nat.factorial] using one_sub_pow_le_factorial_div hα hα1 n hn 2
  have hp3 : (1 - α) ^ n ≤ 6 / (α ^ 3 * (n : ℝ) ^ 3) := by
    simpa [Nat.factorial] using one_sub_pow_le_factorial_div hα hα1 n hn 3
  have h1α_pow : ∀ m : ℕ, (1 - α) ^ (n + m) ≤ (1 - α) ^ n := fun m ↦ by
    rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg h1α n) (pow_le_one₀ h1α (by linarith))
  have h1a : (1 - α) ^ (n + 1) / (α * ((n : ℝ) + 1)) ≤ (2 / α ^ 3) / (n : ℝ) ^ 3 := by
    calc
      (1 - α) ^ (n + 1) / (α * ((n : ℝ) + 1))
        ≤ (1 - α) ^ n / (α * (n : ℝ)) :=
          div_le_div₀ (pow_nonneg h1α n) (h1α_pow 1) (by positivity) (by nlinarith)
      _ ≤ (2 / (α ^ 2 * (n : ℝ) ^ 2)) / (α * (n : ℝ)) :=
          div_le_div_of_nonneg_right hp2 (by positivity)
      _ = (2 / α ^ 3) / (n : ℝ) ^ 3 := by field_simp [hα.ne', hn_pos.ne']
  have h1b : (((n : ℝ) + 1) * α * (1 - α) ^ n) / (α * ((n : ℝ) + 1)) ≤
      (6 / α ^ 3) / (n : ℝ) ^ 3 := by
    rw [show (((n : ℝ) + 1) * α * (1 - α) ^ n) / (α * ((n : ℝ) + 1)) = (1 - α) ^ n by
      field_simp [hα.ne', hn1_pos.ne']]
    exact hp3.trans_eq (by ring)
  have h2a : (1 - α) ^ (n + 2) / (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
      (1 / α ^ 3) / (n : ℝ) ^ 3 := by
    calc
      _ ≤ (1 - α) ^ n / (α ^ 2 * (n : ℝ) ^ 2) := by
          refine div_le_div₀ (pow_nonneg h1α n) (h1α_pow 2) (by positivity) ?_
          have : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
          nlinarith [sq_pos_of_pos hα]
      _ ≤ (1 / (α * (n : ℝ))) / (α ^ 2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hp1 (by positivity)
      _ = (1 / α ^ 3) / (n : ℝ) ^ 3 := by field_simp [hα.ne', hn_pos.ne']
  have h2b : (((n : ℝ) + 2) * α * (1 - α) ^ (n + 1)) /
      (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ (2 / α ^ 3) / (n : ℝ) ^ 3 := by
    rw [show (((n : ℝ) + 2) * α * (1 - α) ^ (n + 1)) /
        (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) = (1 - α) ^ (n + 1) / (α * ((n : ℝ) + 1)) by
      field_simp [hα.ne', hn1_pos.ne', hn2_pos.ne']]
    exact h1a
  have h2c : (((n + 2).choose 2 : ℝ) * α ^ 2 * (1 - α) ^ n) /
      (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ (6 / α ^ 3) / (n : ℝ) ^ 3 := by
    have hch := choose_two_cast (n + 2); push_cast at hch
    rw [show (((n + 2).choose 2 : ℝ) * α ^ 2 * (1 - α) ^ n) /
        (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) = (1 - α) ^ n / 2 by
      rw [hch]; field_simp [hα.ne', hn1_pos.ne', hn2_pos.ne']; ring]
    exact (half_le_self (pow_nonneg h1α n)).trans (hp3.trans_eq (by ring))
  refine ⟨?_, ?_⟩
  · rw [add_div]
    exact (add_le_add h1a h1b).trans_eq (by ring)
  · rw [add_div, add_div]
    exact (add_le_add (add_le_add h2a h2b) h2c).trans_eq (by ring)

/-- Stephan's (1945) second-order asymptotic expansion for the inverse moment of a positive
binomial variable: for `0 < α ≤ 1`, there exists `C > 0` (independent of `n`) such that for all
`n ≥ 1`,
`|binomialInvSum n α - (1 / (α * n) + (1 - α) / (α ^ 2 * n ^ 2))| ≤ C / n ^ 3`. -/
theorem binomialInvSum_sub_asymp_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |binomialInvSum n α - (1 / (α * (n : ℝ)) + (1 - α) / (α ^ 2 * (n : ℝ) ^ 2))| ≤
        C / (n : ℝ) ^ 3 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let C : ℝ := 1 / α + 5 / α ^ 2 + 25 / α ^ 3
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let S₁ : ℝ := ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / ((k : ℝ) + 1)
  let S₂ : ℝ := ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  let R₃ : ℝ := ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) *
      (2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)))
  have hdecomp : binomialInvSum n α = S₁ + S₂ + R₃ := by
    rw [binomialInvSum_def]
    simp only [S₁, S₂, R₃, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hfrac : (1 : ℝ) / (k : ℝ) = 1 / ((k : ℝ) + 1) +
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp [hk0, hk1, hk2]; ring
    calc
      (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) / (k : ℝ)
        = (n.choose k : ℝ) * α ^ k * (1 - α) ^ (n - k) * (1 / (k : ℝ)) := by ring
      _ = _ := by rw [hfrac]; ring
  obtain ⟨hR₃_nn, hR₃_le⟩ := binomialInvSum_rem_le hα hα1 hn
  obtain ⟨hT₁_le, hT₂_le⟩ := binomialInvSum_tails_le hα hα1 hn
  let T₁ : ℝ := ((1 - α) ^ (n + 1) + ((n : ℝ) + 1) * α * (1 - α) ^ n) / (α * ((n : ℝ) + 1))
  let T₂ : ℝ := ((1 - α) ^ (n + 2) + ((n : ℝ) + 2) * α * (1 - α) ^ (n + 1) +
      ((n + 2).choose 2 : ℝ) * α ^ 2 * (1 - α) ^ n) /
      (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hS₁ : S₁ = 1 / (α * ((n : ℝ) + 1)) - T₁ := by
    rw [show S₁ = _ from binomial_sum_div_add_one n hα.ne']; simp only [T₁]; ring
  have hS₂ : S₂ = 1 / (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) - T₂ := by
    rw [show S₂ = _ from binomial_sum_div_add_one_add_two n hα.ne']; simp only [T₂]; ring
  have hT₁_nn : 0 ≤ T₁ := by positivity
  have hT₂_nn : 0 ≤ T₂ := by positivity
  let A₁ : ℝ := 1 / (α * (n : ℝ) ^ 2 * ((n : ℝ) + 1))
  let A₂ : ℝ := (3 * (n : ℝ) + 2) / (α ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
  have halg :
      (1 / (α * ((n : ℝ) + 1)) + 1 / (α ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) -
        (1 / (α * (n : ℝ)) + (1 - α) / (α ^ 2 * (n : ℝ) ^ 2)) = A₁ - A₂ := by
    simp only [A₁, A₂]; field_simp [hα.ne', hn_pos.ne', hn1_pos.ne', hn2_pos.ne']; ring
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have hA₁_le : A₁ ≤ (1 / α) / (n : ℝ) ^ 3 := by
    simp only [A₁]; rw [div_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have hA₂_le : A₂ ≤ (5 / α ^ 2) / (n : ℝ) ^ 3 := by
    simp only [A₂]
    calc
      (3 * (n : ℝ) + 2) / (α ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
        ≤ (5 * (n : ℝ)) / (α ^ 2 * (n : ℝ) ^ 4) := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
          have hden : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
          have hden' : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
            have := mul_le_mul_of_nonneg_left hden (sq_nonneg (n : ℝ)); linarith
          nlinarith [sq_pos_of_pos hα]
      _ = (5 / α ^ 2) / (n : ℝ) ^ 3 := by field_simp [hα.ne', hn_pos.ne']
  have hdiff :
      binomialInvSum n α - (1 / (α * (n : ℝ)) + (1 - α) / (α ^ 2 * (n : ℝ) ^ 2)) =
        A₁ - A₂ - T₁ - T₂ + R₃ := by rw [hdecomp, hS₁, hS₂]; linarith [halg]
  have habs5 : |A₁ - A₂ - T₁ - T₂ + R₃| ≤ A₁ + A₂ + T₁ + T₂ + R₃ := by
    have h1 := abs_add_le (A₁ - A₂ - T₁ - T₂) R₃
    have h2 := abs_sub (A₁ - A₂ - T₁) T₂
    have h3 := abs_sub (A₁ - A₂) T₁
    have h4 := abs_sub A₁ A₂
    rw [abs_of_nonneg hR₃_nn] at h1; rw [abs_of_nonneg hT₂_nn] at h2
    rw [abs_of_nonneg hT₁_nn] at h3; rw [abs_of_nonneg hA₁_nn, abs_of_nonneg hA₂_nn] at h4
    linarith
  rw [hdiff]
  calc
    |A₁ - A₂ - T₁ - T₂ + R₃| ≤ A₁ + A₂ + T₁ + T₂ + R₃ := habs5
    _ ≤ (1 / α) / (n : ℝ) ^ 3 + (5 / α ^ 2) / (n : ℝ) ^ 3 + (8 / α ^ 3) / (n : ℝ) ^ 3 +
          (9 / α ^ 3) / (n : ℝ) ^ 3 + (8 / α ^ 3) / (n : ℝ) ^ 3 := by linarith
    _ = C / (n : ℝ) ^ 3 := by simp only [C]; ring

/-- Asymptotic `IsBigO` form of Stephan's (1945) inverse binomial moment expansion as `n → ∞`. -/
theorem binomialInvSum_isBigO {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (fun n : ℕ ↦ binomialInvSum n α - (1 / (α * (n : ℝ)) + (1 - α) / (α ^ 2 * (n : ℝ) ^ 2)))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) := by
  obtain ⟨C, _, hbound⟩ := binomialInvSum_sub_asymp_le hα hα1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa only [mul_one_div] using hbound n hn

/-- Second-order asymptotic expansion of `binomialGamma n α` for `0 < α ≤ 1`: there exists
`C > 0` (independent of `n`) such that for all `n ≥ 2`,
`|binomialGamma n α - ((1 - α) / (α * n) + (1 - α) * (1 + α) / (α ^ 2 * n ^ 2))| ≤ C / n ^ 3`. -/
theorem binomialGamma_sub_second_order_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |binomialGamma n α -
          ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2))| ≤
        C / (n : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀, hinv⟩ := binomialInvSum_sub_asymp_le hα hα1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let C : ℝ := 2 * C₀ + 6 / α ^ 2
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnm1_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  have hn_div_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := (div_le_iff₀ hnm1_pos).mpr (by linarith)
  let M : ℝ := 1 / (α * (n : ℝ)) + (1 - α) / (α ^ 2 * (n : ℝ) ^ 2)
  let E : ℝ := binomialInvSum n α - M
  have hrew :
      binomialGamma n α -
          ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2)) =
        (n : ℝ) / ((n : ℝ) - 1) * E +
        ((n : ℝ) / ((n : ℝ) - 1) * M - 1 / ((n : ℝ) - 1) -
          ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2))) +
        (1 - α) ^ n / ((n : ℝ) - 1) := by
    rw [binomialGamma_eq_binomialInvSum hn α]; simp only [E, M]; ring
  have hmid :
      (n : ℝ) / ((n : ℝ) - 1) * M - 1 / ((n : ℝ) - 1) -
          ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2)) =
        (1 - α ^ 2) / (α ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    simp only [M]; field_simp [hα.ne', hn_pos.ne', hnm1_pos.ne']; ring
  let P₁ : ℝ := (n : ℝ) / ((n : ℝ) - 1) * E
  let P₂ : ℝ := (1 - α ^ 2) / (α ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))
  let P₃ : ℝ := (1 - α) ^ n / ((n : ℝ) - 1)
  have hP₂_nn : 0 ≤ P₂ := by
    have : 0 ≤ 1 - α ^ 2 := by nlinarith
    positivity
  have hP₂_le : P₂ ≤ (2 / α ^ 2) / (n : ℝ) ^ 3 := by
    calc
      P₂ ≤ 1 / (α ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) / 2)) := by
          refine div_le_div₀ zero_le_one (by nlinarith) (by positivity) ?_
          have := mul_le_mul_of_nonneg_left hnm1_ge (mul_nonneg (sq_nonneg α) (sq_nonneg (n : ℝ)))
          linarith
      _ = (2 / α ^ 2) / (n : ℝ) ^ 3 := by field_simp [hα.ne', hn_pos.ne']
  have hP₃_nn : 0 ≤ P₃ := by positivity
  have hP₃_le : P₃ ≤ (4 / α ^ 2) / (n : ℝ) ^ 3 := by
    have hp2 : (1 - α) ^ n ≤ 2 / (α ^ 2 * (n : ℝ) ^ 2) := by
      simpa [Nat.factorial] using one_sub_pow_le_factorial_div hα hα1 n hn1 2
    calc
      P₃ ≤ (2 / (α ^ 2 * (n : ℝ) ^ 2)) / ((n : ℝ) / 2) :=
          div_le_div₀ (by positivity) hp2 (by positivity) hnm1_ge
      _ = (4 / α ^ 2) / (n : ℝ) ^ 3 := by field_simp [hα.ne', hn_pos.ne']; ring
  have hP₁_le : |P₁| ≤ (2 * C₀) / (n : ℝ) ^ 3 := by
    simp only [P₁]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hn_div_le (hinv n hn1) (abs_nonneg E) zero_le_two).trans_eq (by ring)
  have habs3 : |P₁ + P₂ + P₃| ≤ |P₁| + P₂ + P₃ := by
    have h1 := abs_add_le (P₁ + P₂) P₃
    have h2 := abs_add_le P₁ P₂
    rw [abs_of_nonneg hP₃_nn] at h1; rw [abs_of_nonneg hP₂_nn] at h2; linarith
  rw [hrew, hmid]
  calc
    |P₁ + P₂ + P₃| ≤ |P₁| + P₂ + P₃ := habs3
    _ ≤ (2 * C₀) / (n : ℝ) ^ 3 + (2 / α ^ 2) / (n : ℝ) ^ 3 + (4 / α ^ 2) / (n : ℝ) ^ 3 := by
        linarith
    _ = C / (n : ℝ) ^ 3 := by simp only [C]; ring

/-- First-order asymptotic bound on `binomialGamma n α` for `0 < α ≤ 1`: there exists `C > 0`
(independent of `n`) such that for all `n ≥ 2`,
`|binomialGamma n α - (1 - α) / (α * n)| ≤ C / n ^ 2`. -/
theorem binomialGamma_sub_rhoSq_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |binomialGamma n α - (1 - α) / (α * (n : ℝ))| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂, hbound⟩ := binomialGamma_sub_second_order_le hα hα1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let C : ℝ := C₂ + 2 / α ^ 2
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsplit :
      binomialGamma n α - (1 - α) / (α * (n : ℝ)) =
        (binomialGamma n α -
          ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2))) +
        (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2) := by ring
  have h2nd_nn : 0 ≤ (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2) := by positivity
  have h2nd_le : (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2) ≤ (2 / α ^ 2) / (n : ℝ) ^ 2 := by
    have hnum : (1 - α) * (1 + α) ≤ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  have hrem_le : C₂ / (n : ℝ) ^ 3 ≤ C₂ / (n : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_left hC₂.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hn1 (sq_nonneg (n : ℝ)); linarith
  rw [hsplit]
  have habs := abs_add_le
    (binomialGamma n α - ((1 - α) / (α * (n : ℝ)) + (1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2)))
    ((1 - α) * (1 + α) / (α ^ 2 * (n : ℝ) ^ 2))
  rw [abs_of_nonneg h2nd_nn] at habs
  have hC : C₂ / (n : ℝ) ^ 2 + (2 / α ^ 2) / (n : ℝ) ^ 2 = C / (n : ℝ) ^ 2 := by
    simp only [C]; ring
  linarith [hbound n hn]

end BinomialInverseMoments

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Exact closed-form evaluation `binomialInvSum 2 (1 / 2) = 5 / 8`. -/
theorem binomialInvSum_two_half : binomialInvSum 2 (1 / 2 : ℝ) = 5 / 8 := by
  rw [binomialInvSum_def]
  have hset : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hset]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [Nat.choose]

/-- Exact closed-form evaluation `binomialGamma 2 (1 / 2) = 1 / 2`. -/
theorem binomialGamma_two_half : binomialGamma 2 (1 / 2 : ℝ) = 1 / 2 := by
  rw [binomialGamma_eq_binomialInvSum le_rfl (1 / 2 : ℝ), binomialInvSum_two_half]
  norm_num

/-- Non-vacuity witness on the nontrivial probability space `(Bool, fairBoolMeasure)`:
`rademacherBool` is `1`-sub-Gaussian with unit variance, `L²` moment equal to `1`, and the
variance difference identity with `2 • X` evaluates to `Var[2 • X] - Var[X] = 3`. -/
theorem exists_nontrivial_subgaussian_lp_and_var_diff_witness :
    ∃ (μ : Measure Bool) (X Y : Bool → ℝ),
      IsProbabilityMeasure μ ∧
        HasSubgaussianMGF X 1 μ ∧
        (∫ b, |X b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 ∧
        Var[Y; μ] - Var[X; μ] = 3 ∧
        cov[Y - X, Y + X; μ] = 3 := by
  let μ : Measure Bool := fairBoolMeasure
  let X : Bool → ℝ := rademacherBool
  let Y : Bool → ℝ := fun b ↦ 2 * rademacherBool b
  have hX_subG : HasSubgaussianMGF X 1 μ := by
    refine hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero
      Measurable.of_discrete.aemeasurable (.of_forall fun b ↦ ?_) integral_rademacherBool
    cases b <;> simp [X]
  have hX_L2 : (∫ b, |X b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by
    rw [show ∫ b, |X b| ^ (2 : ℝ) ∂μ = 1 by simp [μ, X]]; norm_num
  have hvarY : Var[Y; μ] = 4 := by
    rw [show Y = fun b ↦ 2 * X b from rfl, variance_const_mul, variance_rademacherBool]; norm_num
  have hdiff : Var[Y; μ] - Var[X; μ] = 3 := by rw [hvarY, variance_rademacherBool]; norm_num
  have hcov : cov[Y - X, Y + X; μ] = 3 := by
    rw [← variance_sub_variance_eq_covariance_sub_add (memLp_rademacherBool.const_mul 2)
      memLp_rademacherBool, hdiff]
  exact ⟨μ, X, Y, inferInstance, hX_subG, hX_L2, hdiff, hcov⟩

end Witnesses

end ProbabilityTheory
