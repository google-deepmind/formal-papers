module

public import PaperLib.Probability.Distributions.CountConvergence
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.LogarithmicSeries.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.BetaBinomial.Moments

/-!
# Beta--Binomial Scaling Limits, Intra-Class Correlation, and Infinitesimal NBD Asymptotics

This module develops correlation, double-scaling, Poisson-limit, and infinitesimal-time asymptotics
connecting the Beta--Binomial, Negative-Binomial, Logarithmic-Series, and Poisson distributions:

1. **Beta--Binomial intra-class Pearson correlation (`polyaUrnPairMeasure`)**:
   modeling two conditionally independent `Binomial(1, p)` trials given a common `Beta(a, b)`
   success probability, each marginal equals `betaBinomialMeasure 1 a b`, the joint expectation is
   `a * (a + 1) / ((a + b) * (a + b + 1))`, the covariance is
   `a * b / ((a + b) ^ 2 * (a + b + 1))`, and the Pearson correlation equals `1 / (a + b + 1)`
   (or `1 / (1 + n₀ / ω)` when `a + b = n₀ / ω`).
2. **Beta--Binomial double-scaling limit to Negative Binomial**:
   for `0 < a`, `0 < ω`, `N i → ∞`, and `b i / N i → 1 / ω` along any filter `l`,
   `betaBinomialMeasure (N i) a (b i)` converges in singleton masses, total variation (`tvDist`),
   `ProbabilityMeasure ℕ`, and real-cast `TendstoInDistribution` to
   `negativeBinomialMeasure a (1 / (ω + 1))`, with specialization to `a = λ / ω` and
   `b i = (n₀ i - λ) / ω` when `n₀ i / N i → 1`.
3. **Poisson limit, Logarithmic-Series jump limit, and infinitesimal NBD derivatives**:
   as `ω → 0⁺`, `negativeBinomialMeasure (λ / ω) (1 / (ω + 1))` converges in singleton masses,
   total variation, and `ProbabilityMeasure ℕ` to `poissonMeasure λ.toNNReal` (`0 ≤ λ`), and
   `logarithmicSeriesMeasure (ω / (ω + 1))` converges to `Measure.dirac 1`. For `0 < λ, ω`,
   right-hand derivatives at `dt = 0` of `negativeBinomialWeightReal (λ * dt / ω) (1 / (ω + 1))`
   equal `-λ * Real.log (ω + 1) / ω` at `0` and `λ / ((k + 1) * ω) * (ω / (ω + 1)) ^ (k + 1)`
   at `k + 1`.
4. **Non-vacuity and sharpness witnesses**:
   exact evaluation at `a = 1, ω = 1, k = 0` (`1 / 2`) and counterexamples showing failure when
   `b i / N i → 0` (`b i = 1`) or when `N` remains bounded (`N i = 1`).

## Main declarations

- `ProbabilityTheory.polyaUrnPairMeasure`, `ProbabilityTheory.polyaUrnPairMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_polyaUrnPairMeasure`,
  `ProbabilityTheory.polyaUrnPairMeasure_map_fst`,
  `ProbabilityTheory.polyaUrnPairMeasure_map_snd`,
  `ProbabilityTheory.integral_fst_polyaUrnPairMeasure`,
  `ProbabilityTheory.integral_snd_polyaUrnPairMeasure`,
  `ProbabilityTheory.variance_fst_polyaUrnPairMeasure`,
  `ProbabilityTheory.variance_snd_polyaUrnPairMeasure`,
  `ProbabilityTheory.integral_fst_mul_snd_polyaUrnPairMeasure`,
  `ProbabilityTheory.covariance_polyaUrnPairMeasure`,
  `ProbabilityTheory.correlation_polyaUrnPairMeasure`,
  `ProbabilityTheory.correlation_polyaUrnPairMeasure_of_add_eq`.
- `ProbabilityTheory.betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure`,
  `ProbabilityTheory.tendsto_tvDist_betaBinomialMeasure_negativeBinomialMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_betaBinomialMeasure_negativeBinomialMeasure`,
  `ProbabilityTheory.tendstoInDistribution_betaBinomialMeasure_negativeBinomialMeasure`,
  `ProbabilityTheory.betaBinomialMeasure_real_singleton_tendsto_of_n0`,
  `ProbabilityTheory.tendsto_tvDist_betaBinomialMeasure_of_n0`.
- `ProbabilityTheory.negativeBinomialMeasure_real_singleton_tendsto_poissonMeasure`,
  `ProbabilityTheory.tendsto_tvDist_negativeBinomialMeasure_poissonMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_negativeBinomialMeasure_poissonMeasure`,
  `ProbabilityTheory.logarithmicSeriesMeasure_real_singleton_tendsto_dirac_one`,
  `ProbabilityTheory.tendsto_tvDist_logarithmicSeriesMeasure_dirac_one`,
  `ProbabilityTheory.hasDerivWithinAt_negativeBinomialWeightReal_zero`,
  `ProbabilityTheory.hasDerivWithinAt_negativeBinomialWeightReal_succ`.
- `ProbabilityTheory.betaBinomialMeasure_limit_k_zero_witness`,
  `ProbabilityTheory.polyaUrnPairMeasure_correlation_one_one`,
  `ProbabilityTheory.not_tendsto_betaBinomialMeasure_real_singleton_of_const_one`,
  `ProbabilityTheory.not_tendsto_betaBinomialMeasure_real_singleton_of_const_trials`.

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Beta--Binomial intra-class Pearson correlation -/

private lemma measurable_polyaUrnKernel :
    Measurable fun p : ℝ ↦
      (binomial 1 (Set.projIcc 0 1 zero_le_one p)).prod
        (binomial 1 (Set.projIcc 0 1 zero_le_one p)) := by
  let f : ℝ → ProbabilityMeasure ℕ :=
    fun p ↦ ⟨binomial 1 (Set.projIcc 0 1 zero_le_one p), inferInstance⟩
  have hf : Measurable f :=
    (measurable_binomial.comp (measurable_const.prodMk (by fun_prop))).subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp (hf.prodMk hf)

/-- Joint law of two conditionally independent `Binomial(1, p)` draws with common mixing
probability `p ∼ Beta(a, b)` (equivalently two draws from a Pólya urn). -/
def polyaUrnPairMeasure (a b : ℝ) : Measure (ℕ × ℕ) :=
  (betaMeasure a b).bind fun p ↦
    (binomial 1 (Set.projIcc 0 1 zero_le_one p)).prod
      (binomial 1 (Set.projIcc 0 1 zero_le_one p))

/-- Definitional unfolding of `ProbabilityTheory.polyaUrnPairMeasure`. -/
theorem polyaUrnPairMeasure_def (a b : ℝ) :
    polyaUrnPairMeasure a b = (betaMeasure a b).bind fun p ↦
      (binomial 1 (Set.projIcc 0 1 zero_le_one p)).prod
        (binomial 1 (Set.projIcc 0 1 zero_le_one p)) := rfl

/-- For positive shape parameters `a, b > 0`, `polyaUrnPairMeasure a b` is a probability
measure. -/
theorem isProbabilityMeasure_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (polyaUrnPairMeasure a b) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  constructor
  rw [polyaUrnPairMeasure_def,
    Measure.bind_apply MeasurableSet.univ measurable_polyaUrnKernel.aemeasurable]
  simp

/-- The first marginal of `polyaUrnPairMeasure a b` equals `betaBinomialMeasure 1 a b`. -/
@[simp, grind =]
theorem polyaUrnPairMeasure_map_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (polyaUrnPairMeasure a b).map Prod.fst = betaBinomialMeasure 1 a b := by
  rw [polyaUrnPairMeasure_def,
    Measure.map_bind measurable_polyaUrnKernel.aemeasurable measurable_fst.aemeasurable,
    betaBinomialMeasure_eq_bind ha hb 1]
  congr 1
  funext p
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The second marginal of `polyaUrnPairMeasure a b` equals `betaBinomialMeasure 1 a b`. -/
@[simp, grind =]
theorem polyaUrnPairMeasure_map_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (polyaUrnPairMeasure a b).map Prod.snd = betaBinomialMeasure 1 a b := by
  rw [polyaUrnPairMeasure_def,
    Measure.map_bind measurable_polyaUrnKernel.aemeasurable measurable_snd.aemeasurable,
    betaBinomialMeasure_eq_bind ha hb 1]
  congr 1
  funext p
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma ae_le_one_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ q ∂polyaUrnPairMeasure a b, q.1 ≤ 1 ∧ q.2 ≤ 1 := by
  have h1 : ∀ᵐ q ∂polyaUrnPairMeasure a b, q.1 ≤ 1 := by
    rw [← ae_map_iff measurable_fst.aemeasurable
      (MeasurableSet.of_discrete (s := {x : ℕ | x ≤ 1})),
      polyaUrnPairMeasure_map_fst ha hb]
    exact ae_le_betaBinomialMeasure 1 a b
  have h2 : ∀ᵐ q ∂polyaUrnPairMeasure a b, q.2 ≤ 1 := by
    rw [← ae_map_iff measurable_snd.aemeasurable
      (MeasurableSet.of_discrete (s := {x : ℕ | x ≤ 1})),
      polyaUrnPairMeasure_map_snd ha hb]
    exact ae_le_betaBinomialMeasure 1 a b
  exact h1.and h2

private lemma memLp_fst_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) 2 (polyaUrnPairMeasure a b) := by
  let _ := isProbabilityMeasure_polyaUrnPairMeasure ha hb
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
  filter_upwards [ae_le_one_polyaUrnPairMeasure ha hb] with q hq
  rw [Real.norm_of_nonneg (Nat.cast_nonneg q.1)]
  exact_mod_cast hq.1

private lemma memLp_snd_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) 2 (polyaUrnPairMeasure a b) := by
  let _ := isProbabilityMeasure_polyaUrnPairMeasure ha hb
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
  filter_upwards [ae_le_one_polyaUrnPairMeasure ha hb] with q hq
  rw [Real.norm_of_nonneg (Nat.cast_nonneg q.2)]
  exact_mod_cast hq.2

/-- Mean of the first coordinate under `polyaUrnPairMeasure a b`. -/
theorem integral_fst_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ q : ℕ × ℕ, (q.1 : ℝ) ∂polyaUrnPairMeasure a b = a / (a + b) := by
  have hlaw : HasLaw Prod.fst (betaBinomialMeasure 1 a b) (polyaUrnPairMeasure a b) :=
    ⟨measurable_fst.aemeasurable, polyaUrnPairMeasure_map_fst ha hb⟩
  simpa using integral_of_hasLaw_betaBinomialMeasure ha hb hlaw

/-- Mean of the second coordinate under `polyaUrnPairMeasure a b`. -/
theorem integral_snd_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ q : ℕ × ℕ, (q.2 : ℝ) ∂polyaUrnPairMeasure a b = a / (a + b) := by
  have hlaw : HasLaw Prod.snd (betaBinomialMeasure 1 a b) (polyaUrnPairMeasure a b) :=
    ⟨measurable_snd.aemeasurable, polyaUrnPairMeasure_map_snd ha hb⟩
  simpa using integral_of_hasLaw_betaBinomialMeasure ha hb hlaw

/-- Marginal variance of the first coordinate under `polyaUrnPairMeasure a b`. -/
theorem variance_fst_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ); polyaUrnPairMeasure a b] = a * b / (a + b) ^ 2 := by
  have hlaw : HasLaw Prod.fst (betaBinomialMeasure 1 a b) (polyaUrnPairMeasure a b) :=
    ⟨measurable_fst.aemeasurable, polyaUrnPairMeasure_map_fst ha hb⟩
  have hv := variance_of_hasLaw_betaBinomialMeasure ha hb hlaw
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  rw [hv]; field_simp; ring

/-- Marginal variance of the second coordinate under `polyaUrnPairMeasure a b`. -/
theorem variance_snd_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] = a * b / (a + b) ^ 2 := by
  have hlaw : HasLaw Prod.snd (betaBinomialMeasure 1 a b) (polyaUrnPairMeasure a b) :=
    ⟨measurable_snd.aemeasurable, polyaUrnPairMeasure_map_snd ha hb⟩
  have hv := variance_of_hasLaw_betaBinomialMeasure ha hb hlaw
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  rw [hv]; field_simp; ring

/-- Joint second moment `E[X₁ X₂]` under `polyaUrnPairMeasure a b`. -/
theorem integral_fst_mul_snd_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ q : ℕ × ℕ, (q.1 : ℝ) * (q.2 : ℝ) ∂polyaUrnPairMeasure a b =
      a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have hint : Integrable (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ)) (polyaUrnPairMeasure a b) :=
    (memLp_fst_polyaUrnPairMeasure ha hb).integrable_mul (memLp_snd_polyaUrnPairMeasure ha hb)
  rw [polyaUrnPairMeasure_def, Measure.integral_bind measurable_polyaUrnKernel.aemeasurable hint]
  have hbin (p : unitInterval) :
      ∫ q : ℕ × ℕ, (q.1 : ℝ) * (q.2 : ℝ) ∂(binomial 1 p).prod (binomial 1 p) =
        (p : ℝ) * (p : ℝ) := by
    have hm : ∫ x : ℕ, (x : ℝ) ∂binomial 1 p = (p : ℝ) := by
      have hlaw : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 1, p) (binomial 1 p) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      simpa using integral_of_hasLaw_binomial hlaw
    rw [integral_prod_mul (f := fun x : ℕ ↦ (x : ℝ)) (g := fun y : ℕ ↦ (y : ℝ)), hm]
  simp_rw [hbin]
  have hae : (fun p : ℝ ↦ (Set.projIcc 0 1 zero_le_one p : ℝ) *
        (Set.projIcc 0 1 zero_le_one p : ℝ)) =ᵐ[betaMeasure a b]
      fun p : ℝ ↦ p ^ 2 := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with p hp
    rw [Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩, sq]
  rw [integral_congr_ae hae, integral_pow_betaMeasure ha hb 2]
  simp only [Nat.cast_ofNat]
  have hGa : Real.Gamma (a + 2) = (a + 1) * a * Real.Gamma a := by
    rw [show a + 2 = a + 1 + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one ha.ne']
    ring
  have hGab : Real.Gamma (a + b + 2) = (a + b + 1) * (a + b) * Real.Gamma (a + b) := by
    rw [show a + b + 2 = (a + b + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (add_pos ha hb).ne']
    ring
  rw [hGa, hGab]
  have h1 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h2 : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have h3 : a + b ≠ 0 := (add_pos ha hb).ne'
  have h4 : a + b + 1 ≠ 0 := by positivity
  field_simp

/-- Covariance `Cov(X₁, X₂)` under `polyaUrnPairMeasure a b`. -/
theorem covariance_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] =
      a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  let _ := isProbabilityMeasure_polyaUrnPairMeasure ha hb
  rw [covariance_eq_sub (memLp_fst_polyaUrnPairMeasure ha hb)
    (memLp_snd_polyaUrnPairMeasure ha hb)]
  change ∫ q : ℕ × ℕ, (q.1 : ℝ) * (q.2 : ℝ) ∂polyaUrnPairMeasure a b -
      (∫ q : ℕ × ℕ, (q.1 : ℝ) ∂polyaUrnPairMeasure a b) *
        (∫ q : ℕ × ℕ, (q.2 : ℝ) ∂polyaUrnPairMeasure a b) = _
  rw [integral_fst_mul_snd_polyaUrnPairMeasure ha hb,
    integral_fst_polyaUrnPairMeasure ha hb, integral_snd_polyaUrnPairMeasure ha hb]
  have h1 : a + b ≠ 0 := (add_pos ha hb).ne'
  have h2 : a + b + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Intra-class Pearson correlation `Cov(X₁, X₂) / (√Var(X₁) √Var(X₂)) = 1 / (a + b + 1)`
under `polyaUrnPairMeasure a b`. -/
theorem correlation_polyaUrnPairMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] /
        (Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ); polyaUrnPairMeasure a b]) *
          Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b])) =
      1 / (a + b + 1) := by
  rw [covariance_polyaUrnPairMeasure ha hb, variance_fst_polyaUrnPairMeasure ha hb,
    variance_snd_polyaUrnPairMeasure ha hb, Real.mul_self_sqrt (by positivity)]
  have h1 : a ≠ 0 := ha.ne'
  have h2 : b ≠ 0 := hb.ne'
  have h3 : a + b ≠ 0 := (add_pos ha hb).ne'
  have h4 : a + b + 1 ≠ 0 := by positivity
  field_simp

/-- Reparameterized intra-class Pearson correlation `1 / (1 + n₀ / ω)` when `a + b = n₀ / ω`. -/
theorem correlation_polyaUrnPairMeasure_of_add_eq {a b n₀ ω : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = n₀ / ω) :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] /
        (Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ); polyaUrnPairMeasure a b]) *
          Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b])) =
      1 / (1 + n₀ / ω) := by
  rw [correlation_polyaUrnPairMeasure ha hb, hsum, add_comm (n₀ / ω) 1]

/-! ### 2. Beta--Binomial double-scaling limit to Negative Binomial -/

private lemma abs_real_gamma_ratio_div_rpow_sub_one_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ)) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |Real.Gamma (n + x) / Real.Gamma (n + y) / (n : ℝ) ^ (x - y) - 1| ≤
      (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hx_c : ‖(x : ℂ)‖ ≤ R := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx
  have hy_c : ‖(y : ℂ)‖ ≤ R := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hy
  have hC := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hn hx_c hy_c
  have hcast :
      ((Real.Gamma ((n : ℝ) + x) / Real.Gamma ((n : ℝ) + y) / (n : ℝ) ^ (x - y) - 1 : ℝ) : ℂ) =
        Complex.Gamma ((n : ℂ) + (x : ℂ)) / Complex.Gamma ((n : ℂ) + (y : ℂ)) /
          ((n : ℂ) ^ ((x : ℂ) - (y : ℂ))) - 1 := by
    have hpow : (((n : ℝ) ^ (x - y) : ℝ) : ℂ) = (n : ℂ) ^ ((x : ℂ) - (y : ℂ)) := by
      rw [← Complex.ofReal_sub, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
    rw [← hpow, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_div,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_natCast]
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, hcast]

private lemma tendsto_gamma_ratio_div_rpow_one {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {x y : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : Tendsto n l atTop)
    (hx : ∀ᶠ i in l, |x i| ≤ R) (hy : ∀ᶠ i in l, |y i| ≤ R) :
    Tendsto (fun i ↦
      Real.Gamma ((n i : ℝ) + x i) / Real.Gamma ((n i : ℝ) + y i) / (n i : ℝ) ^ (x i - y i))
      l (𝓝 1) := by
  let C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  have hdiv0 : Tendsto (fun i ↦ C / (n i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hev_n : ∀ᶠ i in l, 8 + 6 * R ^ 2 + 2 * R ≤ (n i : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop (8 + 6 * R ^ 2 + 2 * R)
  have hsub0 : Tendsto (fun i ↦
      Real.Gamma ((n i : ℝ) + x i) / Real.Gamma ((n i : ℝ) + y i) /
        (n i : ℝ) ^ (x i - y i) - 1) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hev_n, hx, hy] with i hni hxi hyi
    rw [Real.norm_eq_abs]
    exact abs_real_gamma_ratio_div_rpow_sub_one_le hR hni hxi hyi
  simpa only [sub_add_cancel, zero_add] using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_prod_one_sub_div_natCast {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (k : ℕ) :
    Tendsto (fun i ↦ ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N i : ℝ))) l (𝓝 1) := by
  have hterm (j : ℕ) : Tendsto (fun i ↦ 1 - (j : ℝ) / (N i : ℝ)) l (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (j : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hN))
  simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range k) fun j _ ↦ hterm j

private lemma choose_div_pow_eq_prod {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    (N.choose k : ℝ) / (N : ℝ) ^ k =
      (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ))) / (k ! : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hch : (N.choose k : ℝ) = (N.descFactorial k : ℝ) / (k ! : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have hdesc : (N.descFactorial k : ℝ) / (N : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (N : ℝ) ^ k = ∏ _j ∈ Finset.range k, (N : ℝ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le.trans hk
    rw [Nat.cast_sub hjN]
    field_simp [hNpos.ne']
  rw [hch, div_div, mul_comm (k ! : ℝ), ← div_div, hdesc]

/-- **Beta--Binomial double-scaling singleton mass limit**: for fixed `0 < a` and `0 < ω`, if
`N i → ∞` and `b i / N i → 1 / ω` along any filter `l`, then for every `k : ℕ`,
`(betaBinomialMeasure (N i) a (b i)).real {k}` converges to
`(negativeBinomialMeasure a (1 / (ω + 1))).real {k}`. -/
theorem betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure
    {ι : Type*} {l : Filter ι} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {N : ι → ℕ} {b : ι → ℝ} (hN : Tendsto N l atTop)
    (hb : Tendsto (fun i ↦ b i / (N i : ℝ)) l (𝓝 (1 / ω))) (k : ℕ) :
    Tendsto (fun i ↦ (betaBinomialMeasure (N i) a (b i)).real {k}) l
      (𝓝 ((negativeBinomialMeasure a (1 / (ω + 1))).real {k})) := by
  let p : ℝ := 1 / (ω + 1)
  have hp0 : 0 < p := one_div_pos.mpr (by linarith)
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hp_sub : 1 - p = ω / (ω + 1) := by dsimp only [p]; field_simp; ring
  rw [negativeBinomialMeasure_real_singleton ha.le hp0 hp1 k,
    negativeBinomialWeightReal_eq_gamma ha.ne' k]
  let m : ι → ℕ := fun i ↦ Nat.floor (b i)
  let f : ι → ℝ := fun i ↦ b i - (m i : ℝ)
  have hb_atTop : Tendsto b l atTop := by
    have hdiv_ge : ∀ᶠ i in l, 1 / (2 * ω) ≤ b i / (N i : ℝ) :=
      hb.eventually (Ici_mem_nhds (one_div_lt_one_div_of_lt hω (by linarith)))
    have hN_pos : ∀ᶠ i in l, (0 : ℝ) < (N i : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop 0
    have hmul : Tendsto (fun i ↦ (1 / (2 * ω)) * (N i : ℝ)) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' l ?_ hmul
    filter_upwards [hdiv_ge, hN_pos] with i hbi hNi
    exact (le_div_iff₀ hNi).mp hbi
  have hm_atTop : Tendsto m l atTop := by
    rw [tendsto_atTop]
    intro K
    filter_upwards [hb_atTop.eventually_ge_atTop (K : ℝ)] with i hi
    exact Nat.le_floor hi
  have hM_atTop : Tendsto (fun i ↦ m i + N i) l atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_add_right (m i) (N i)) hm_atTop
  have hf_bounds : ∀ᶠ i in l, 0 ≤ f i ∧ f i < 1 := by
    filter_upwards [hb_atTop.eventually_ge_atTop 0] with i hbi
    exact ⟨sub_nonneg.mpr (Nat.floor_le hbi), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  let R : ℝ := 1 + a + (k : ℝ)
  have hR : 0 ≤ R := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hf_le : ∀ᶠ i in l, |f i| ≤ R := hf_bounds.mono fun i hi ↦ by
    have h2 : f i < 1 := hi.2
    dsimp only [R]; rw [abs_of_nonneg hi.1]; linarith
  have hfa_le : ∀ᶠ i in l, |f i + a| ≤ R := hf_bounds.mono fun i hi ↦ by
    have h2 : f i < 1 := hi.2
    dsimp only [R]; rw [abs_of_nonneg (add_nonneg hi.1 ha.le)]; linarith
  have hfk_le : ∀ᶠ i in l, |f i - (k : ℝ)| ≤ R := hf_bounds.mono fun i hi ↦ by
    have h2 : f i < 1 := hi.2
    have htri : |f i - (k : ℝ)| ≤ |f i| + |(k : ℝ)| := abs_sub (f i) (k : ℝ)
    have hkc : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg hk0
    dsimp only [R]; rw [abs_of_nonneg hi.1, hkc] at htri; linarith
  have hG1 : Tendsto (fun i ↦
      Real.Gamma ((m i : ℝ) + (f i + a)) / Real.Gamma ((m i : ℝ) + f i) / (m i : ℝ) ^ a)
      l (𝓝 1) := by
    simpa only [add_sub_cancel_left] using
      tendsto_gamma_ratio_div_rpow_one hR hm_atTop hfa_le hf_le
  have hG2 : Tendsto (fun i ↦
      Real.Gamma (((m i + N i : ℕ) : ℝ) + (f i - (k : ℝ))) /
        Real.Gamma (((m i + N i : ℕ) : ℝ) + (f i + a)) /
        ((m i + N i : ℕ) : ℝ) ^ (-(k : ℝ) - a))
      l (𝓝 1) := by
    have hsub (i : ι) : f i - (k : ℝ) - (f i + a) = -(k : ℝ) - a := by ring
    simpa only [hsub] using tendsto_gamma_ratio_div_rpow_one hR hM_atTop hfk_le hfa_le
  have hmN_lim : Tendsto (fun i ↦ (m i : ℝ) / (N i : ℝ)) l (𝓝 (1 / ω)) := by
    have hf0 : Tendsto (fun i ↦ f i / (N i : ℝ)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_natCast_atTop_atTop.comp hN))
      filter_upwards [hf_bounds, hN.eventually_ge_atTop 1] with i hfi hNi
      have hNpos : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hNi
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hfi.1, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right hfi.2.le hNpos.le
    simpa only [sub_zero] using (hb.sub hf0).congr fun i ↦ by dsimp only [f]; ring
  have hden_ne : 1 / ω + 1 ≠ 0 := by positivity
  have hp_eq : (1 / ω) / (1 / ω + 1) = p := by dsimp only [p]; field_simp; ring
  have h1p_eq : 1 / (1 / ω + 1) = 1 - p := by dsimp only [p]; field_simp; ring
  have hq1_lim : Tendsto (fun i ↦ (m i : ℝ) / ((m i : ℝ) + (N i : ℝ))) l (𝓝 p) := by
    rw [← hp_eq]
    refine (hmN_lim.div (hmN_lim.add tendsto_const_nhds) hden_ne).congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with i hNi
    have hNpos : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hNi
    have hpos : (0 : ℝ) < (m i : ℝ) / (N i : ℝ) + 1 := by positivity
    simp only [Pi.div_apply]; field_simp [hNpos.ne', hpos.ne']
  have hq2_lim : Tendsto (fun i ↦ (N i : ℝ) / ((m i : ℝ) + (N i : ℝ))) l (𝓝 (1 - p)) := by
    rw [← h1p_eq]
    refine (tendsto_const_nhds.div (hmN_lim.add tendsto_const_nhds) hden_ne).congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with i hNi
    have hNpos : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hNi
    have hpos : (0 : ℝ) < (m i : ℝ) / (N i : ℝ) + 1 := by positivity
    simp only [Pi.div_apply]; field_simp [hNpos.ne', hpos.ne']
  have hq1_pow : Tendsto (fun i ↦ ((m i : ℝ) / ((m i : ℝ) + (N i : ℝ))) ^ a) l (𝓝 (p ^ a)) :=
    ((continuousAt_rpow_const _ _ (Or.inl hp0.ne')).tendsto).comp hq1_lim
  have hq2_pow : Tendsto (fun i ↦ ((N i : ℝ) / ((m i : ℝ) + (N i : ℝ))) ^ k) l
      (𝓝 ((1 - p) ^ k)) := hq2_lim.pow k
  let C : ℝ := Real.Gamma ((k : ℝ) + a) / ((k ! : ℝ) * Real.Gamma a)
  have hprod_lim : Tendsto (fun i ↦
      C * (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N i : ℝ))) *
        (Real.Gamma ((m i : ℝ) + (f i + a)) / Real.Gamma ((m i : ℝ) + f i) / (m i : ℝ) ^ a) *
        (Real.Gamma (((m i + N i : ℕ) : ℝ) + (f i - (k : ℝ))) /
          Real.Gamma (((m i + N i : ℕ) : ℝ) + (f i + a)) /
          ((m i + N i : ℕ) : ℝ) ^ (-(k : ℝ) - a)) *
        (((m i : ℝ) / ((m i : ℝ) + (N i : ℝ))) ^ a *
          ((N i : ℝ) / ((m i : ℝ) + (N i : ℝ))) ^ k))
      l (𝓝 (C * 1 * 1 * 1 * (p ^ a * (1 - p) ^ k))) :=
    ((((tendsto_const_nhds (x := C)).mul (tendsto_prod_one_sub_div_natCast hN k)).mul hG1).mul
      hG2).mul (hq1_pow.mul hq2_pow)
  have hlim_eq : C * 1 * 1 * 1 * (p ^ a * (1 - p) ^ k) =
      Real.Gamma (↑k + a) / (↑k ! * Real.Gamma a) * p ^ a * (1 - p) ^ k := by
    dsimp only [C]; ring
  rw [hlim_eq] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [hb_atTop.eventually_gt_atTop 0, hm_atTop.eventually_ge_atTop 1,
    hN.eventually_ge_atTop (max k 1), hf_bounds] with i hbi hmi hNi hfi
  have hkN : k ≤ N i := (le_max_left k 1).trans hNi
  have hN1 : 1 ≤ N i := (le_max_right k 1).trans hNi
  have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hmi
  have hN_pos : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hN1
  have hM_pos : (0 : ℝ) < (m i : ℝ) + (N i : ℝ) := by positivity
  have hMk_pos : (0 : ℝ) < ((m i + N i : ℕ) : ℝ) + (f i - (k : ℝ)) := by
    have : (k : ℝ) ≤ (N i : ℝ) := by exact_mod_cast hkN
    push_cast; linarith [hfi.1]
  have hch : (N i).choose k * (1 : ℝ) =
      ((∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N i : ℝ))) / (k ! : ℝ)) * (N i : ℝ) ^ k := by
    rw [mul_one, ← choose_div_pow_eq_prod hkN hN1, div_mul_cancel₀ _ (pow_ne_zero _ hN_pos.ne')]
  have hrpow1 : ((m i + N i : ℕ) : ℝ) ^ (-(k : ℝ) - a) =
      (((m i : ℝ) + (N i : ℝ)) ^ k)⁻¹ * (((m i : ℝ) + (N i : ℝ)) ^ a)⁻¹ := by
    rw [Nat.cast_add, sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_neg hM_pos.le,
      Real.rpow_neg hM_pos.le, Real.rpow_natCast]
  have hrpow2 : ((m i : ℝ) / ((m i : ℝ) + (N i : ℝ))) ^ a =
      (m i : ℝ) ^ a / ((m i : ℝ) + (N i : ℝ)) ^ a :=
    Real.div_rpow hm_pos.le hM_pos.le a
  have hbi_eq : b i = (m i : ℝ) + f i := by dsimp only [f]; ring
  have harg1 : a + (k : ℝ) + (b i + ((N i : ℝ) - (k : ℝ))) =
      ((m i + N i : ℕ) : ℝ) + (f i + a) := by
    rw [Nat.cast_add, hbi_eq]; ring
  have harg2 : b i + ((N i : ℝ) - (k : ℝ)) = ((m i + N i : ℕ) : ℝ) + (f i - (k : ℝ)) := by
    rw [Nat.cast_add, hbi_eq]; ring
  have harg3 : a + b i = (m i : ℝ) + (f i + a) := by rw [hbi_eq]; ring
  have harg4 : b i = (m i : ℝ) + f i := hbi_eq
  rw [betaBinomialMeasure_real_singleton ha hbi (N i) k, beta, beta,
    harg1, harg2, harg3, harg4, show a + (k : ℝ) = (k : ℝ) + a by ring]
  dsimp only [C]
  rw [show ((N i).choose k : ℝ) =
      ((∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N i : ℝ))) / (k ! : ℝ)) * (N i : ℝ) ^ k by
      simpa only [mul_one] using hch,
    hrpow1, hrpow2, div_pow]
  have hg1 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hg2 : Real.Gamma ((m i : ℝ) + f i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hm_pos hfi.1)).ne'
  have hg3 : Real.Gamma ((m i : ℝ) + (f i + a)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hfi.1])).ne'
  have hg4 : Real.Gamma (((m i + N i : ℕ) : ℝ) + (f i + a)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by push_cast; linarith [hfi.1])).ne'
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hma : (m i : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hm_pos a).ne'
  have hMa : ((m i : ℝ) + (N i : ℝ)) ^ a ≠ 0 := (Real.rpow_pos_of_pos hM_pos a).ne'
  have hMk : ((m i : ℝ) + (N i : ℝ)) ^ k ≠ 0 := pow_ne_zero _ hM_pos.ne'
  field_simp

private lemma tendsto_tvDist_zero_of_eventually_prob {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hsing : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k}))) :
    Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0) := by
  classical
  let μ' : ι → Measure ℕ := fun i ↦ if IsProbabilityMeasure (μ i) then μ i else ν
  have _ (i : ι) : IsProbabilityMeasure (μ' i) := by
    dsimp only [μ']; split_ifs with hi <;> [exact hi; infer_instance]
  have heq : ∀ᶠ i in l, μ' i = μ i := hprob.mono fun i hi ↦ ite_eq_left hi
  have hsing' (k : ℕ) : Tendsto (fun i ↦ (μ' i).real {k}) l (𝓝 (ν.real {k})) :=
    (hsing k).congr' (heq.mono fun i hi ↦ congrArg (fun m : Measure ℕ ↦ m.real {k}) hi.symm)
  exact (tendsto_tvDist_zero_of_forall_tendsto_singleton hsing').congr'
    (heq.mono fun i hi ↦ congrArg (tvDist · ν) hi)

/-- Total-variation convergence in the Beta--Binomial double-scaling limit to
`negativeBinomialMeasure a (1 / (ω + 1))`. -/
theorem tendsto_tvDist_betaBinomialMeasure_negativeBinomialMeasure
    {ι : Type*} {l : Filter ι} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {N : ι → ℕ} {b : ι → ℝ} (hN : Tendsto N l atTop)
    (hb : Tendsto (fun i ↦ b i / (N i : ℝ)) l (𝓝 (1 / ω))) :
    Tendsto (fun i ↦ tvDist (betaBinomialMeasure (N i) a (b i))
      (negativeBinomialMeasure a (1 / (ω + 1)))) l (𝓝 0) := by
  have _ : IsProbabilityMeasure (negativeBinomialMeasure a (1 / (ω + 1))) :=
    isProbabilityMeasure_negativeBinomialMeasure ha.le
      (one_div_pos.mpr (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith))
  have hev_prob : ∀ᶠ i in l, IsProbabilityMeasure (betaBinomialMeasure (N i) a (b i)) := by
    have hdiv_pos : ∀ᶠ i in l, 0 < b i / (N i : ℝ) :=
      hb.eventually (Ioi_mem_nhds (one_div_pos.mpr hω))
    have hN_pos : ∀ᶠ i in l, (0 : ℝ) < (N i : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop 0
    filter_upwards [hdiv_pos, hN_pos] with i hbi hNi
    exact isProbabilityMeasure_betaBinomialMeasure ha ((div_pos_iff_of_pos_right hNi).mp hbi) (N i)
  exact tendsto_tvDist_zero_of_eventually_prob hev_prob
    (betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure ha hω hN hb)

/-- Weak convergence in `ProbabilityMeasure ℕ` in the Beta--Binomial double-scaling limit. -/
theorem tendsto_probabilityMeasure_betaBinomialMeasure_negativeBinomialMeasure
    {ι : Type*} {l : Filter ι} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {N : ι → ℕ} {b : ι → ℝ} (hb_pos : ∀ i, 0 < b i)
    (hN : Tendsto N l atTop)
    (hb : Tendsto (fun i ↦ b i / (N i : ℝ)) l (𝓝 (1 / ω))) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨betaBinomialMeasure (N i) a (b i),
        isProbabilityMeasure_betaBinomialMeasure ha (hb_pos i) (N i)⟩)
      l (𝓝 ⟨negativeBinomialMeasure a (1 / (ω + 1)),
        isProbabilityMeasure_negativeBinomialMeasure ha.le
          (one_div_pos.mpr (by linarith))
          (div_le_one_of_le₀ (by linarith) (by linarith))⟩) :=
  tendsto_iff_forall_tendsto_singleton_anyFilter.mpr
    (betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure ha hω hN hb)

/-- Real-cast convergence in distribution (`TendstoInDistribution`) in the Beta--Binomial
double-scaling limit. -/
theorem tendstoInDistribution_betaBinomialMeasure_negativeBinomialMeasure
    {ι : Type*} {l : Filter ι} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {N : ι → ℕ} {b : ι → ℝ} (hb_pos : ∀ i, 0 < b i)
    (hN : Tendsto N l atTop)
    (hb : Tendsto (fun i ↦ b i / (N i : ℝ)) l (𝓝 (1 / ω))) :
    @TendstoInDistribution ι ℝ ℕ (fun _ ↦ ℕ) (fun _ ↦ inferInstance) inferInstance inferInstance
      inferInstance inferInstance (fun _ (k : ℕ) ↦ (k : ℝ)) l (Nat.cast : ℕ → ℝ)
      (fun i ↦ betaBinomialMeasure (N i) a (b i))
      (fun i ↦ isProbabilityMeasure_betaBinomialMeasure ha (hb_pos i) (N i))
      (negativeBinomialMeasure a (1 / (ω + 1)))
      (isProbabilityMeasure_negativeBinomialMeasure ha.le
        (one_div_pos.mpr (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith))) := by
  let _ (i : ι) : IsProbabilityMeasure (betaBinomialMeasure (N i) a (b i)) :=
    isProbabilityMeasure_betaBinomialMeasure ha (hb_pos i) (N i)
  let _ : IsProbabilityMeasure (negativeBinomialMeasure a (1 / (ω + 1))) :=
    isProbabilityMeasure_negativeBinomialMeasure ha.le
      (one_div_pos.mpr (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith))
  have hnat : TendstoInDistribution (fun _ (k : ℕ) ↦ k) l id
      (fun i ↦ betaBinomialMeasure (N i) a (b i)) (negativeBinomialMeasure a (1 / (ω + 1))) :=
    (tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
      (fun _ ↦ aemeasurable_id) aemeasurable_id).mpr
      (betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure ha hω hN hb)
  exact hnat.continuous_comp (continuous_of_discreteTopology (f := (Nat.cast : ℕ → ℝ)))

/-- Specialization of the Beta--Binomial double-scaling limit to `a = λ / ω` and
`b i = (n₀ i - λ) / ω` when `n₀ i / N i → 1`. -/
theorem betaBinomialMeasure_real_singleton_tendsto_of_n0
    {ι : Type*} {l : Filter ι} {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    {N : ι → ℕ} {n₀ : ι → ℝ} (hN : Tendsto N l atTop)
    (hn₀ : Tendsto (fun i ↦ n₀ i / (N i : ℝ)) l (𝓝 1)) (k : ℕ) :
    Tendsto (fun i ↦ (betaBinomialMeasure (N i) (lam / ω) ((n₀ i - lam) / ω)).real {k}) l
      (𝓝 ((negativeBinomialMeasure (lam / ω) (1 / (ω + 1))).real {k})) := by
  have hb : Tendsto (fun i ↦ ((n₀ i - lam) / ω) / (N i : ℝ)) l (𝓝 (1 / ω)) := by
    have hlam0 : Tendsto (fun i ↦ lam / (N i : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [sub_zero] using ((hn₀.sub hlam0).div_const ω).congr fun i ↦ by ring
  exact betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure
    (div_pos hlam hω) hω hN hb k

/-- Total-variation convergence for the `n₀`-parameterized Beta--Binomial double-scaling limit. -/
theorem tendsto_tvDist_betaBinomialMeasure_of_n0
    {ι : Type*} {l : Filter ι} {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    {N : ι → ℕ} {n₀ : ι → ℝ} (hN : Tendsto N l atTop)
    (hn₀ : Tendsto (fun i ↦ n₀ i / (N i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i ↦ tvDist (betaBinomialMeasure (N i) (lam / ω) ((n₀ i - lam) / ω))
      (negativeBinomialMeasure (lam / ω) (1 / (ω + 1)))) l (𝓝 0) := by
  have hb : Tendsto (fun i ↦ ((n₀ i - lam) / ω) / (N i : ℝ)) l (𝓝 (1 / ω)) := by
    have hlam0 : Tendsto (fun i ↦ lam / (N i : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [sub_zero] using ((hn₀.sub hlam0).div_const ω).congr fun i ↦ by ring
  exact tendsto_tvDist_betaBinomialMeasure_negativeBinomialMeasure
    (div_pos hlam hω) hω hN hb

/-! ### 3. Poisson limit, Logarithmic-Series jump limit, and infinitesimal NBD derivatives -/

private lemma tendsto_log_one_add_div_nhdsGT_zero :
    Tendsto (fun ω : ℝ ↦ Real.log (1 + ω) / ω) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun ω : ℝ ↦ Real.log (1 + ω)) 1 0 :=
    (((Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hslope : Tendsto (slope (fun ω : ℝ ↦ Real.log (1 + ω)) 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  refine (hslope.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).congr fun ω ↦ ?_
  simp [slope_def_field]

/-- **Negative Binomial to Poisson limit (`ω → 0⁺`)**: for `0 ≤ λ`, as `ω → 0⁺`,
`(negativeBinomialMeasure (λ / ω) (1 / (ω + 1))).real {k} → (poissonMeasure λ.toNNReal).real {k}`
for every `k : ℕ`. -/
theorem negativeBinomialMeasure_real_singleton_tendsto_poissonMeasure
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Tendsto (fun ω : ℝ ↦ (negativeBinomialMeasure (lam / ω) (1 / (ω + 1))).real {k})
      (𝓝[>] 0) (𝓝 ((poissonMeasure lam.toNNReal).real {k})) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [zero_div, Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω_pos : (0 : ℝ) < ω := hω
    rw [negativeBinomialMeasure_zero (one_div_pos.mpr (by linarith))
      (div_le_one_of_le₀ (by linarith) (by linarith))]
  · rw [poissonMeasure_real_singleton, Real.coe_toNNReal lam hlam]
    have hprod_lim : Tendsto (fun ω : ℝ ↦ ∏ j ∈ Finset.range k, (lam + (j : ℝ) * ω))
        (𝓝[>] 0) (𝓝 (lam ^ k)) := by
      have hterm (j : ℕ) : Tendsto (fun ω : ℝ ↦ lam + (j : ℝ) * ω) (𝓝[>] 0) (𝓝 lam) := by
        have hc : ContinuousAt (fun ω : ℝ ↦ lam + (j : ℝ) * ω) 0 := by fun_prop
        simpa only [mul_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Finset.prod_const, Finset.card_range] using
        tendsto_finsetProd (Finset.range k) fun j _ ↦ hterm j
    have hpow_lim : Tendsto (fun ω : ℝ ↦ ((ω + 1) ^ k)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ω : ℝ ↦ ((ω + 1) ^ k)⁻¹) 0 :=
        ((by fun_prop : ContinuousAt (fun ω : ℝ ↦ (ω + 1) ^ k) 0).inv₀ (by norm_num))
      simpa only [zero_add, one_pow, inv_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hexp_lim : Tendsto (fun ω : ℝ ↦ Real.exp (-lam * (Real.log (1 + ω) / ω)))
        (𝓝[>] 0) (𝓝 (Real.exp (-lam))) := by
      simpa only [mul_one, Function.comp_def] using
        (Real.continuous_exp.tendsto (-lam * 1)).comp
          ((tendsto_const_nhds (x := -lam)).mul tendsto_log_one_add_div_nhdsGT_zero)
    have hfull : Tendsto (fun ω : ℝ ↦
        (Real.exp (-lam * (Real.log (1 + ω) / ω)) *
          (∏ j ∈ Finset.range k, (lam + (j : ℝ) * ω)) * ((ω + 1) ^ k)⁻¹) / (k ! : ℝ))
        (𝓝[>] 0) (𝓝 (Real.exp (-lam) * lam ^ k / (k ! : ℝ))) := by
      simpa only [mul_one] using ((hexp_lim.mul hprod_lim).mul hpow_lim).div_const (k ! : ℝ)
    refine hfull.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω_pos : (0 : ℝ) < ω := hω
    have hr_pos : 0 < lam / ω := div_pos hlam_pos hω_pos
    have hp_pos : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
    have hp_le : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    rw [negativeBinomialMeasure_real_singleton hr_pos.le hp_pos hp_le k,
      negativeBinomialWeightReal_eq_gamma hr_pos.ne' k,
      show Real.Gamma ((k : ℝ) + lam / ω) = Real.Gamma (lam / ω + (k : ℕ)) by ring_nf,
      ← Real.prod_range_add_mul_Gamma hr_pos k]
    have hexp_eq : Real.rpow (1 / (ω + 1)) (lam / ω) =
        Real.exp (-lam * (Real.log (1 + ω) / ω)) := by
      rw [show Real.rpow (1 / (ω + 1)) (lam / ω) = (1 / (ω + 1)) ^ (lam / ω) from rfl,
        Real.rpow_def_of_pos hp_pos, one_div, Real.log_inv]
      congr 1; ring_nf
    have hprod_eq : ∏ j ∈ Finset.range k, (lam / ω + (j : ℝ)) =
        (∏ j ∈ Finset.range k, (lam + (j : ℝ) * ω)) / ω ^ k := by
      rw [show ω ^ k = ∏ _j ∈ Finset.range k, ω by simp, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp [hω_pos.ne']
    have h1p : (1 : ℝ) - 1 / (ω + 1) = ω / (ω + 1) := by field_simp; ring
    rw [hexp_eq, hprod_eq, h1p, div_pow]
    have hG : Real.Gamma (lam / ω) ≠ 0 := (Real.Gamma_pos_of_pos hr_pos).ne'
    have hkf : (k ! : ℝ) ≠ 0 := by positivity
    have hωk : ω ^ k ≠ 0 := pow_ne_zero k hω_pos.ne'
    have hω1k : (ω + 1) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    field_simp

/-- Total-variation convergence in the Negative Binomial to Poisson limit (`ω → 0⁺`). -/
theorem tendsto_tvDist_negativeBinomialMeasure_poissonMeasure {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun ω : ℝ ↦
      tvDist (negativeBinomialMeasure (lam / ω) (1 / (ω + 1))) (poissonMeasure lam.toNNReal))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_tvDist_zero_of_eventually_prob
    (eventually_nhdsWithin_of_forall fun _ hω ↦
      isProbabilityMeasure_negativeBinomialMeasure (div_nonneg hlam (le_of_lt hω))
        (one_div_pos.mpr (by linarith [Set.mem_Ioi.mp hω]))
        (div_le_one_of_le₀ (by linarith [Set.mem_Ioi.mp hω]) (by linarith [Set.mem_Ioi.mp hω])))
    (negativeBinomialMeasure_real_singleton_tendsto_poissonMeasure hlam)

/-- Weak convergence in `ProbabilityMeasure ℕ` in the Negative Binomial to Poisson limit. -/
theorem tendsto_probabilityMeasure_negativeBinomialMeasure_poissonMeasure
    {ι : Type*} {l : Filter ι} {lam : ℝ} (hlam : 0 ≤ lam)
    {ω : ι → ℝ} (hω_pos : ∀ i, 0 < ω i) (hω : Tendsto ω l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨negativeBinomialMeasure (lam / ω i) (1 / (ω i + 1)),
        isProbabilityMeasure_negativeBinomialMeasure (div_nonneg hlam (hω_pos i).le)
          (one_div_pos.mpr (by linarith [hω_pos i]))
          (div_le_one_of_le₀ (by linarith [hω_pos i]) (by linarith [hω_pos i]))⟩)
      l (𝓝 (poissonMeasure lam.toNNReal).toProbabilityMeasure) := by
  have hω_gt : Tendsto ω l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω (Eventually.of_forall hω_pos)
  refine tendsto_iff_forall_tendsto_singleton_anyFilter.mpr fun k ↦ ?_
  simpa only [Function.comp_def, ProbabilityMeasure.coe_mk, Measure.coe_toProbabilityMeasure]
    using (negativeBinomialMeasure_real_singleton_tendsto_poissonMeasure hlam k).comp hω_gt

/-- **Logarithmic-Series to Dirac(1) limit (`ω → 0⁺`)**: as `ω → 0⁺`, the singleton masses of
`logarithmicSeriesMeasure (ω / (ω + 1))` converge to `(Measure.dirac 1).real {k}`. -/
theorem logarithmicSeriesMeasure_real_singleton_tendsto_dirac_one (k : ℕ) :
    Tendsto (fun ω : ℝ ↦ (logarithmicSeriesMeasure (ω / (ω + 1))).real {k})
      (𝓝[>] 0) (𝓝 ((Measure.dirac 1 : Measure ℕ).real {k})) := by
  have hmass_eq : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      (logarithmicSeriesMeasure (ω / (ω + 1))).real {k} =
        ((ω / (ω + 1)) ^ k / (k : ℝ)) / Real.log (1 + ω) := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω_pos : (0 : ℝ) < ω := hω
    have hq0 : 0 < ω / (ω + 1) := div_pos hω_pos (by linarith)
    have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [logarithmicSeriesMeasure_real_singleton hq0 hq1 k, logarithmicSeriesWeightReal_eq_div]
    have h1q : 1 - ω / (ω + 1) = (1 + ω)⁻¹ := by field_simp; ring
    rw [h1q, Real.log_inv, neg_neg]
  rcases k with _ | _ | k
  · have hzero : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
        (logarithmicSeriesMeasure (ω / (ω + 1))).real {0} = 0 :=
      hmass_eq.mono fun ω hω ↦ by simpa using hω
    have hdir : (Measure.dirac 1 : Measure ℕ).real {0} = 0 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    rw [hdir]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  · have hdir : (Measure.dirac 1 : Measure ℕ).real {1} = 1 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 1)]
    rw [hdir]
    have hinv_log : Tendsto (fun ω : ℝ ↦ (Real.log (1 + ω) / ω)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [inv_one] using tendsto_log_one_add_div_nhdsGT_zero.inv₀ one_ne_zero
    have h1p : Tendsto (fun ω : ℝ ↦ (ω + 1)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ω : ℝ ↦ (ω + 1)⁻¹) 0 :=
        ((by fun_prop : ContinuousAt (fun ω : ℝ ↦ ω + 1) 0).inv₀ (by norm_num))
      simpa only [zero_add, inv_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ω : ℝ ↦ (ω + 1)⁻¹ * (Real.log (1 + ω) / ω)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [one_mul] using h1p.mul hinv_log
    refine hprod.congr' ?_
    filter_upwards [hmass_eq, self_mem_nhdsWithin] with ω hω hω_pos
    have hω0 : ω ≠ 0 := ne_of_gt hω_pos
    rw [hω]; simp only [zero_add, pow_one, Nat.cast_one, div_one]; field_simp
  · have hdir : (Measure.dirac 1 : Measure ℕ).real {k + 2} = 0 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton (k + 2))]
    rw [hdir]
    have hinv_log : Tendsto (fun ω : ℝ ↦ (Real.log (1 + ω) / ω)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [inv_one] using tendsto_log_one_add_div_nhdsGT_zero.inv₀ one_ne_zero
    have hfront : Tendsto (fun ω : ℝ ↦ ω ^ (k + 1) / (((k + 2 : ℕ) : ℝ) * (ω + 1) ^ (k + 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt
          (fun ω : ℝ ↦ ω ^ (k + 1) / (((k + 2 : ℕ) : ℝ) * (ω + 1) ^ (k + 2))) 0 := by
        fun_prop (disch := positivity)
      simpa only [zero_pow (Nat.succ_ne_zero k), zero_add, one_pow, mul_one, zero_div] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ω : ℝ ↦
        (ω ^ (k + 1) / (((k + 2 : ℕ) : ℝ) * (ω + 1) ^ (k + 2))) * (Real.log (1 + ω) / ω)⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hfront.mul hinv_log
    refine hprod.congr' ?_
    filter_upwards [hmass_eq, self_mem_nhdsWithin] with ω hω hω_pos
    have hω_gt : (0 : ℝ) < ω := hω_pos
    have hω0 : ω ≠ 0 := hω_gt.ne'
    rw [hω, div_pow, pow_succ ω (k + 1)]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hω1 : (ω + 1) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp

/-- Total-variation convergence of `logarithmicSeriesMeasure (ω / (ω + 1))` to
`Measure.dirac 1` as `ω → 0⁺`. -/
theorem tendsto_tvDist_logarithmicSeriesMeasure_dirac_one :
    Tendsto (fun ω : ℝ ↦ tvDist (logarithmicSeriesMeasure (ω / (ω + 1))) (Measure.dirac 1))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_tvDist_zero_of_eventually_prob
    (eventually_nhdsWithin_of_forall fun _ hω ↦
      isProbabilityMeasure_logarithmicSeriesMeasure
        (div_pos (Set.mem_Ioi.mp hω) (by linarith [Set.mem_Ioi.mp hω]))
        ((div_lt_one (by linarith [Set.mem_Ioi.mp hω])).mpr (by linarith [Set.mem_Ioi.mp hω])))
    logarithmicSeriesMeasure_real_singleton_tendsto_dirac_one

/-- Right-hand derivative at `dt = 0` of the zero-count NBD probability
`negativeBinomialWeightReal (λ * dt / ω) (1 / (ω + 1)) 0`. -/
theorem hasDerivWithinAt_negativeBinomialWeightReal_zero
    {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) :
    HasDerivWithinAt (fun dt ↦ negativeBinomialWeightReal (lam * dt / ω) (1 / (ω + 1)) 0)
      (-lam * Real.log (ω + 1) / ω) (Set.Ici 0) 0 := by
  let p : ℝ := 1 / (ω + 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by linarith)
  have hlog_p : Real.log p = -Real.log (ω + 1) := by dsimp only [p]; rw [one_div, Real.log_inv]
  have hlin : HasDerivAt (fun dt : ℝ ↦ Real.log p * (lam * dt / ω)) (Real.log p * (lam / ω)) 0 := by
    have h1 : HasDerivAt (fun dt : ℝ ↦ (lam / ω) * dt) (lam / ω) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (lam / ω)
    exact ((h1.const_mul (Real.log p)).congr_of_eventuallyEq
      (Eventually.of_forall fun dt ↦ by dsimp only; ring)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun dt : ℝ ↦ Real.exp (Real.log p * (lam * dt / ω)))
      (-lam * Real.log (ω + 1) / ω) 0 := by
    convert hlin.exp using 1
    rw [mul_zero, zero_div, mul_zero, Real.exp_zero, one_mul, hlog_p]
    ring
  refine hexp.hasDerivWithinAt.congr (fun dt hdt ↦ ?_) ?_
  · have hr_nn : 0 ≤ lam * dt / ω := div_nonneg (mul_nonneg hlam.le hdt) hω.le
    rw [negativeBinomialWeightReal_eq_coeff hr_nn 0, Ring.multichoose_zero_right, one_mul,
      pow_zero, mul_one, show Real.rpow p (lam * dt / ω) = p ^ (lam * dt / ω) from rfl,
      Real.rpow_def_of_pos hp_pos]
  · simp [negativeBinomialWeightReal_eq_coeff (le_refl 0) 0]

private lemma ascPochhammer_succ_eval_eq (k : ℕ) (r : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval r = r * ∏ j ∈ Finset.range k, (r + ((j + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp [ascPochhammer_one]
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Finset.prod_range_succ, Nat.cast_add_one]
    ring

private lemma prod_range_add_one_natCast (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) = (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- Right-hand derivative at `dt = 0` of the `(k + 1)`-count NBD probability
`negativeBinomialWeightReal (λ * dt / ω) (1 / (ω + 1)) (k + 1)`. -/
theorem hasDerivWithinAt_negativeBinomialWeightReal_succ
    {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) (k : ℕ) :
    HasDerivWithinAt
      (fun dt ↦ negativeBinomialWeightReal (lam * dt / ω) (1 / (ω + 1)) (k + 1))
      (lam / ((k + 1 : ℝ) * ω) * (ω / (ω + 1)) ^ (k + 1)) (Set.Ici 0) 0 := by
  let p : ℝ := 1 / (ω + 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by linarith)
  have h1p : 1 - p = ω / (ω + 1) := by dsimp only [p]; field_simp; ring
  let g : ℝ → ℝ := fun dt ↦
    ((lam / ω) / ((k + 1)! : ℝ)) *
      (∏ j ∈ Finset.range k, (lam * dt / ω + ((j + 1 : ℕ) : ℝ))) *
      Real.rpow p (lam * dt / ω) * (1 - p) ^ (k + 1)
  have hg_cont : ContinuousAt g 0 := by
    dsimp only [g]
    have hprod : ContinuousAt
        (fun dt ↦ ∏ j ∈ Finset.range k, (lam * dt / ω + ((j + 1 : ℕ) : ℝ))) 0 :=
      (continuous_finsetProd _ fun j _ ↦ by fun_prop).continuousAt
    have hrpow : ContinuousAt (fun dt ↦ Real.rpow p (lam * dt / ω)) 0 :=
      ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl hp_pos.ne')
    exact ((continuousAt_const.mul hprod).mul hrpow).mul continuousAt_const
  have hg_zero : g 0 = lam / ((k + 1 : ℝ) * ω) * (ω / (ω + 1)) ^ (k + 1) := by
    dsimp only [g]
    simp only [mul_zero, zero_div, zero_add]
    rw [prod_range_add_one_natCast, show Real.rpow p 0 = p ^ (0 : ℝ) from rfl,
      Real.rpow_zero, mul_one, h1p, Nat.factorial_succ]
    push_cast
    have hkf : (k ! : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hkf, hk1, hω.ne']
  have hderiv : HasDerivAt (fun dt : ℝ ↦ dt * g dt) (g 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hg_cont.continuousWithinAt : Tendsto g (𝓝[≠] 0) (𝓝 (g 0))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    have hdt0 : dt ≠ 0 := hdt
    simp [slope_def_field, hdt0]
  rw [hg_zero] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun dt hdt ↦ ?_) ?_
  · have hr_nn : 0 ≤ lam * dt / ω := div_nonneg (mul_nonneg hlam.le hdt) hω.le
    rw [negativeBinomialWeightReal_eq_coeff hr_nn (k + 1)]
    have hmc : (Ring.multichoose (lam * dt / ω) (k + 1) : ℝ) =
        (lam * dt / ω) * (∏ j ∈ Finset.range k, (lam * dt / ω + ((j + 1 : ℕ) : ℝ))) /
          ((k + 1)! : ℝ) := by
      have hpoch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (lam * dt / ω) (k + 1)
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
        ascPochhammer_succ_eval_eq] at hpoch
      have hk1f : ((k + 1)! : ℝ) ≠ 0 := by positivity
      exact (eq_div_iff hk1f).mpr (by rw [mul_comm, hpoch])
    rw [hmc]
    dsimp only [g]
    ring
  · simp [negativeBinomialWeightReal_eq_coeff (le_refl 0) (k + 1)]

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `a = 1, ω = 1, k = 0`:
`(betaBinomialMeasure n 1 n).real {0} → (negativeBinomialMeasure 1 (1 / 2)).real {0} = 1 / 2`. -/
theorem betaBinomialMeasure_limit_k_zero_witness :
    Tendsto (fun n : ℕ ↦ (betaBinomialMeasure n 1 (n : ℝ)).real {0}) atTop
        (𝓝 ((negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {0})) ∧
      (negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {0} = 1 / 2 := by
  have hlim : Tendsto (fun n : ℕ ↦ (betaBinomialMeasure n 1 (n : ℝ)).real {0}) atTop
      (𝓝 ((negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {0})) :=
    betaBinomialMeasure_real_singleton_tendsto_negativeBinomialMeasure zero_lt_one zero_lt_one
      tendsto_id (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hn0]⟩)) 0
  have hval : (negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {0} = 1 / 2 := by
    rw [negativeBinomialMeasure_real_singleton_zero zero_le_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hlim, hval⟩

/-- Non-vacuity correlation witness at symmetric prior `a = 1, b = 1`:
the intra-class Pearson correlation equals `1 / 3`. -/
theorem polyaUrnPairMeasure_correlation_one_one :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure 1 1] /
        (Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ); polyaUrnPairMeasure 1 1]) *
          Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure 1 1])) =
      1 / 3 := by
  rw [correlation_polyaUrnPairMeasure zero_lt_one zero_lt_one]
  norm_num

/-- Sharpness witness for the `b i / N i → 1 / ω` hypothesis: with `a = 1` and constant `b i = 1`
(so `b i / N i → 0`), `(betaBinomialMeasure n 1 1).real {0} = 1 / (n + 1) → 0`, whereas
`(negativeBinomialMeasure 1 (1 / (ω + 1))).real {0} = 1 / (ω + 1) ≠ 0` for every `ω > 0`. -/
theorem not_tendsto_betaBinomialMeasure_real_singleton_of_const_one {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun n : ℕ ↦ (betaBinomialMeasure n 1 1).real {0}) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ (betaBinomialMeasure n 1 1).real {0}) atTop
        (𝓝 ((negativeBinomialMeasure 1 (1 / (ω + 1))).real {0})) := by
  have heval (n : ℕ) : (betaBinomialMeasure n 1 1).real {0} = 1 / ((n : ℝ) + 1) := by
    rw [betaBinomialMeasure_real_singleton zero_lt_one zero_lt_one n 0]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, sub_zero,
      beta, Real.Gamma_one, mul_one]
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG : Real.Gamma (1 + (1 + (n : ℝ))) = ((n : ℝ) + 1) * Real.Gamma (1 + (n : ℝ)) := by
      rw [show 1 + (1 + (n : ℝ)) = (1 + (n : ℝ)) + 1 by ring, Real.Gamma_add_one (by positivity)]
      ring
    rw [hG2, hG]
    have hGn : Real.Gamma (1 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp
  have hzero : Tendsto (fun n : ℕ ↦ (betaBinomialMeasure n 1 1).real {0}) atTop (𝓝 0) := by
    simp_rw [heval]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hzero, fun hlim ↦ ?_⟩
  have hnbd : (negativeBinomialMeasure 1 (1 / (ω + 1))).real {0} = 1 / (ω + 1) := by
    rw [negativeBinomialMeasure_real_singleton_zero zero_le_one
      (one_div_pos.mpr (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith)),
      show ((1 / (ω + 1) : ℝ) ^ (1 : ℝ)) = 1 / (ω + 1) from Real.rpow_one _]
  have heq := tendsto_nhds_unique hzero hlim
  rw [hnbd] at heq
  exact (one_div_pos.mpr (by linarith) : 0 < 1 / (ω + 1)).ne heq

/-- Sharpness witness for `Tendsto N l atTop`: holding `N n = 1` constant while `b n = n` gives
mass `0` at `k = 2`, which cannot converge to the positive mass `1 / 8` of
`negativeBinomialMeasure 1 (1 / 2)` at `k = 2`. -/
theorem not_tendsto_betaBinomialMeasure_real_singleton_of_const_trials :
    ¬ Tendsto (fun n : ℕ ↦ (betaBinomialMeasure 1 1 (n : ℝ)).real {2}) atTop
      (𝓝 ((negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {2})) := by
  intro hlim
  have heval : ∀ᶠ n : ℕ in atTop, (betaBinomialMeasure 1 1 (n : ℝ)).real {2} = 0 :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [betaBinomialMeasure_real_singleton zero_lt_one (Nat.cast_pos.mpr hn) 1 2]
      simp⟩
  have hzero : Tendsto (fun n : ℕ ↦ (betaBinomialMeasure 1 1 (n : ℝ)).real {2}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (heval.mono fun _ h ↦ h.symm)
  have hpos : 0 < (negativeBinomialMeasure 1 (1 / ((1 : ℝ) + 1))).real {2} := by
    rw [negativeBinomialMeasure_real_singleton zero_le_one (by norm_num) (by norm_num) 2,
      (negativeBinomialWeightReal_pos_iff zero_le_one (by norm_num) (by norm_num) 2)]
    exact Or.inr ⟨zero_lt_one, by norm_num⟩
  exact hpos.ne (tendsto_nhds_unique hzero hlim)

end ProbabilityTheory
