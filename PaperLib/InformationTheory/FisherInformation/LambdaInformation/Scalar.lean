module

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar $\Lambda$-Information, Expectation Differentiation, and $\Lambda$-Efficiency Bounds

Scalar $\Lambda$-information of point and parameter-dependent estimators, centered test statistics,
$\Lambda$-efficiency relative to Fisher information, differentiation of parameter-dependent
expectations `(ET)' = ET' + E(Tu)` under `HasScoreAt` (with second-order, Lipschitz-derivative,
first-order Lipschitz, and `T(x) - g(s)` specializations), score-covariance and standardized
correlation identities, scalar $\Lambda$-information upper bounds with exact equality
characterizations, Fisher information of measurable statistics, and Bernoulli witnesses on `Bool`
and `Bool × Bool`.

## Main declarations

- `InformationTheory.pointEstimatorLambda`, `InformationTheory.centeredTestStat`,
  `InformationTheory.genEstimatorLambda`, `InformationTheory.pointEstimatorLambdaEff`,
  `InformationTheory.genEstimatorLambdaEff`: scalar $\Lambda$-information and $\Lambda$-efficiency.
- `InformationTheory.HasScoreAt.hasDerivAt_integral_param`,
  `InformationTheory.HasScoreAt.hasDerivAt_integral_param_of_secondOrder`,
  `InformationTheory.HasScoreAt.hasDerivAt_integral_param_of_lipschitzDeriv`,
  `InformationTheory.HasScoreAt.hasDerivAt_integral_param_of_lipschitz`,
  `InformationTheory.HasScoreAt.hasDerivAt_integral_sub_param`: expectation differentiation under
  `HasScoreAt`.
- `InformationTheory.HasScoreAt.integral_deriv_eq_neg_covariance`,
  `InformationTheory.HasScoreAt.integral_deriv_ae_eq_neg_covariance`,
  `InformationTheory.HasScoreAt.integral_div_sqrt_variance_eq_neg_corr_mul_sqrt_fisherInfo`,
  `InformationTheory.HasScoreAt.deriv_integral_div_sqrt_variance_eq_corr_mul_sqrt_fisherInfo`:
  score-covariance and standardized correlation identities.
- `InformationTheory.HasScoreAt.genEstimatorLambda_le_fisherInfo`,
  `InformationTheory.HasScoreAt.pointEstimatorLambda_le_fisherInfo`,
  `InformationTheory.HasScoreAt.genEstimatorLambda_eq_fisherInfo_iff`,
  `InformationTheory.HasScoreAt.pointEstimatorLambda_eq_fisherInfo_iff`,
  `InformationTheory.HasScoreAt.genEstimatorLambda_eq_fisherInfo_of_score`,
  `InformationTheory.HasScoreAt.fisherInfo_map_eq_genEstimatorLambda`: scalar $\Lambda$-bounds,
  equality characterizations, score attainment, and statistic Fisher information identity.
- `InformationTheory.pointEstimatorLambda_bernoulliIndicator`,
  `InformationTheory.genEstimatorLambda_bernoulliScoreFun`,
  `InformationTheory.exists_pointEstimatorLambda_lt_fisherInfo_bool_prod`: scalar Bernoulli
  witnesses.

## References

* Paul W. Vos, *Rethinking Mean Square Error: Information, Generalized Estimation, and the
  James-Stein Paradox*, arXiv:2412.08475 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace InformationTheory

section ScalarLambdaInfo
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scalar $\Lambda$-information of a point estimator $T : \Omega \to \mathbb{R}$ at $\theta$:
$\Lambda_T(\theta) := (\partial_\theta \mathbb{E}_{P_\theta}[T])^2 /
\mathrm{Var}_{P_\theta}(T)$. -/
noncomputable def pointEstimatorLambda (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) : ℝ :=
  (deriv (fun t ↦ ∫ x, T x ∂(P t)) θ) ^ 2 / variance T (P θ)

/-- Definitional unfolding of `pointEstimatorLambda`. -/
lemma pointEstimatorLambda_def (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    pointEstimatorLambda P T θ =
      (deriv (fun t ↦ ∫ x, T x ∂(P t)) θ) ^ 2 / variance T (P θ) := by rfl

/-- Nonnegativity of `pointEstimatorLambda`. -/
theorem pointEstimatorLambda_nonneg (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    0 ≤ pointEstimatorLambda P T θ := div_nonneg (sq_nonneg _) (variance_nonneg T (P θ))

/-- Affine invariance of `pointEstimatorLambda` under $T \mapsto c T + b$ ($c \neq 0$). -/
theorem pointEstimatorLambda_affine {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ c b : ℝ} (hc : c ≠ 0)
    (hprob : ∀ᶠ t in 𝓝 θ, IsProbabilityMeasure (P t))
    (hT_int : ∀ᶠ t in 𝓝 θ, Integrable T (P t)) :
    pointEstimatorLambda P (fun x ↦ c * T x + b) θ = pointEstimatorLambda P T θ := by
  have : IsProbabilityMeasure (P θ) := hprob.self_of_nhds
  have hev : (fun t ↦ ∫ x, c * T x + b ∂(P t)) =ᶠ[𝓝 θ] fun t ↦ c * (∫ x, T x ∂(P t)) + b := by
    filter_upwards [hprob, hT_int] with t ht_prob ht_int
    have : IsProbabilityMeasure (P t) := ht_prob
    rw [integral_add (ht_int.const_mul c) (integrable_const b), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hdiff_iff : DifferentiableAt ℝ (fun t ↦ c * (∫ x, T x ∂(P t)) + b) θ ↔
      DifferentiableAt ℝ (fun t ↦ ∫ x, T x ∂(P t)) θ := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.const_mul c).add_const b⟩
    have hinv : (fun t ↦ c⁻¹ * ((c * (∫ x, T x ∂(P t)) + b) - b)) =
        fun t ↦ ∫ x, T x ∂(P t) := by ext t; field_simp [hc]; ring
    exact hinv ▸ ((h.sub_const b).const_mul c⁻¹)
  have hderiv :
      deriv (fun t ↦ ∫ x, c * T x + b ∂(P t)) θ = c * deriv (fun t ↦ ∫ x, T x ∂(P t)) θ := by
    rw [hev.deriv_eq]
    by_cases hd : DifferentiableAt ℝ (fun t ↦ ∫ x, T x ∂(P t)) θ
    · rw [deriv_add_const, deriv_const_mul _ hd]
    · rw [deriv_zero_of_not_differentiableAt hd,
        deriv_zero_of_not_differentiableAt (fun h ↦ hd (hdiff_iff.mp h)), mul_zero]
  have hvar : variance (fun x ↦ c * T x + b) (P θ) = c ^ 2 * variance T (P θ) := by
    rw [variance_add_const (hT_int.self_of_nhds.aestronglyMeasurable.const_mul c) b,
      variance_const_mul c T (P θ)]
  rw [pointEstimatorLambda_def, pointEstimatorLambda_def, hderiv, hvar, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Unbiased specialization: if $\mathbb{E}_{P_s}[T] = s$ near $\theta$, then
$\Lambda_T(\theta) = \mathrm{Var}_{P_\theta}(T)^{-1}$. -/
theorem pointEstimatorLambda_of_unbiased {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ : ℝ}
    (hunb : ∀ᶠ s in 𝓝 θ, ∫ x, T x ∂(P s) = s) :
    pointEstimatorLambda P T θ = (variance T (P θ))⁻¹ := by
  rw [pointEstimatorLambda_def, EventuallyEq.deriv_eq hunb, deriv_id'', one_pow, one_div]

/-- Centered test statistic $x \mapsto T(x) - \mathbb{E}_{P_\theta}[T]$. -/
noncomputable def centeredTestStat (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ :=
  T x - ∫ y, T y ∂(P θ)

/-- Definitional unfolding of `centeredTestStat`. -/
lemma centeredTestStat_def (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    centeredTestStat P T θ = fun x ↦ T x - ∫ y, T y ∂(P θ) := by rfl

/-- Pointwise evaluation of `centeredTestStat`. -/
@[simp, grind =]
theorem centeredTestStat_apply (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) (x : Ω) :
    centeredTestStat P T θ x = T x - ∫ y, T y ∂(P θ) := by rfl

/-- The centered test statistic has zero expectation under $P_\theta$. -/
theorem integral_centeredTestStat {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : Integrable T (P θ)) :
    ∫ x, centeredTestStat P T θ x ∂(P θ) = 0 := by
  simp_rw [centeredTestStat_apply]
  rw [integral_sub hT (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Centering by $\mathbb{E}_{P_\theta}[T]$ preserves variance under $P_\theta$. -/
theorem variance_centeredTestStat {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : AEStronglyMeasurable T (P θ)) :
    variance (centeredTestStat P T θ) (P θ) = variance T (P θ) := by
  change variance (fun x ↦ T x - ∫ y, T y ∂(P θ)) (P θ) = variance T (P θ)
  exact variance_sub_const hT _

/-- Square-integrability of `centeredTestStat` under a finite measure. -/
theorem memLp_centeredTestStat {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ : ℝ}
    [IsFiniteMeasure (P θ)] (hT : MemLp T 2 (P θ)) :
    MemLp (centeredTestStat P T θ) 2 (P θ) := hT.sub (memLp_const _)

/-- Generalized scalar $\Lambda$-information of $t : \mathbb{R} \to \Omega \to \mathbb{R}$ at
$\theta$. -/
noncomputable def genEstimatorLambda (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  (∫ x, deriv (fun s ↦ t s x) θ ∂(P θ)) ^ 2 / variance (t θ) (P θ)

/-- Definitional unfolding of `genEstimatorLambda`. -/
lemma genEstimatorLambda_def (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) :
    genEstimatorLambda P t θ =
      (∫ x, deriv (fun s ↦ t s x) θ ∂(P θ)) ^ 2 / variance (t θ) (P θ) := by rfl

/-- Nonnegativity of `genEstimatorLambda`. -/
theorem genEstimatorLambda_nonneg (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) :
    0 ≤ genEstimatorLambda P t θ := div_nonneg (sq_nonneg _) (variance_nonneg (t θ) (P θ))

/-- Generalized $\Lambda$-information of `centeredTestStat P T` equals
`pointEstimatorLambda P T θ`. -/
theorem genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda {P : ℝ → Measure Ω}
    {T : Ω → ℝ} {θ : ℝ} [IsProbabilityMeasure (P θ)] (hT : AEStronglyMeasurable T (P θ))
    (hd : DifferentiableAt ℝ (fun s ↦ ∫ y, T y ∂(P s)) θ) :
    genEstimatorLambda P (centeredTestStat P T) θ = pointEstimatorLambda P T θ := by
  have hderiv : ∀ x : Ω, deriv (fun s ↦ centeredTestStat P T s x) θ =
      -deriv (fun s ↦ ∫ y, T y ∂(P s)) θ := fun x ↦
    ((hasDerivAt_const θ (T x)).sub hd.hasDerivAt).congr_deriv (zero_sub _) |>.deriv
  rw [genEstimatorLambda_def, pointEstimatorLambda_def, variance_centeredTestStat hT]
  simp_rw [hderiv]; rw [integral_const, probReal_univ, one_smul, neg_sq]

/-- Scalar $\Lambda$-efficiency of a point estimator $T$: $\Lambda_T(\theta) / I_P(\theta)$. -/
noncomputable def pointEstimatorLambdaEff (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) : ℝ :=
  pointEstimatorLambda P T θ / (fisherInfo P θ).toReal

/-- Definitional unfolding of `pointEstimatorLambdaEff`. -/
lemma pointEstimatorLambdaEff_def (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    pointEstimatorLambdaEff P T θ = pointEstimatorLambda P T θ / (fisherInfo P θ).toReal := by rfl

/-- Nonnegativity of `pointEstimatorLambdaEff`. -/
theorem pointEstimatorLambdaEff_nonneg (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    0 ≤ pointEstimatorLambdaEff P T θ :=
  div_nonneg (pointEstimatorLambda_nonneg P T θ) ENNReal.toReal_nonneg

/-- Affine invariance of `pointEstimatorLambdaEff` for $c T + b$ ($c \neq 0$). -/
theorem pointEstimatorLambdaEff_affine {P : ℝ → Measure Ω} {T : Ω → ℝ} {θ c b : ℝ} (hc : c ≠ 0)
    (hprob : ∀ᶠ t in 𝓝 θ, IsProbabilityMeasure (P t))
    (hT_int : ∀ᶠ t in 𝓝 θ, Integrable T (P t)) :
    pointEstimatorLambdaEff P (fun x ↦ c * T x + b) θ = pointEstimatorLambdaEff P T θ := by
  rw [pointEstimatorLambdaEff_def, pointEstimatorLambdaEff_def,
    pointEstimatorLambda_affine hc hprob hT_int]

/-- Scalar $\Lambda$-efficiency of $t$: $\Lambda_t(\theta) / I_P(\theta)$. -/
noncomputable def genEstimatorLambdaEff (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  genEstimatorLambda P t θ / (fisherInfo P θ).toReal

/-- Definitional unfolding of `genEstimatorLambdaEff`. -/
lemma genEstimatorLambdaEff_def (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) :
    genEstimatorLambdaEff P t θ = genEstimatorLambda P t θ / (fisherInfo P θ).toReal := by rfl

/-- Nonnegativity of `genEstimatorLambdaEff`. -/
theorem genEstimatorLambdaEff_nonneg (P : ℝ → Measure Ω) (t : ℝ → Ω → ℝ) (θ : ℝ) :
    0 ≤ genEstimatorLambdaEff P t θ :=
  div_nonneg (genEstimatorLambda_nonneg P t θ) ENNReal.toReal_nonneg

/-- Equality of `genEstimatorLambdaEff P (centeredTestStat P T) θ` and
`pointEstimatorLambdaEff P T θ`. -/
theorem genEstimatorLambdaEff_centeredTestStat_eq_pointEstimatorLambdaEff {P : ℝ → Measure Ω}
    {T : Ω → ℝ} {θ : ℝ} [IsProbabilityMeasure (P θ)] (hT : AEStronglyMeasurable T (P θ))
    (hd : DifferentiableAt ℝ (fun s ↦ ∫ y, T y ∂(P s)) θ) :
    genEstimatorLambdaEff P (centeredTestStat P T) θ = pointEstimatorLambdaEff P T θ := by
  rw [genEstimatorLambdaEff_def, pointEstimatorLambdaEff_def,
    genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda hT hd]

end ScalarLambdaInfo

section ScalarExpectationDeriv
variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def cutIn (L : Ω → ℝ) (K : ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  if |L x| ≤ K then f x else 0

private noncomputable def cutOut (L : Ω → ℝ) (K : ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  if |L x| ≤ K then 0 else f x

private lemma measurable_cutIn {L f : Ω → ℝ} (hL : Measurable L) (hf : Measurable f) (K : ℕ) :
    Measurable (cutIn L K f) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hL) measurable_const)
    hf measurable_const

private lemma measurable_cutOut {L f : Ω → ℝ} (hL : Measurable L) (hf : Measurable f) (K : ℕ) :
    Measurable (cutOut L K f) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hL) measurable_const)
    measurable_const hf

private lemma memLp_cut_bound {μ : Measure Ω} {L f : Ω → ℝ} (hL : Measurable L)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfL : ∀ x, |f x| ≤ C * L x) (hμ : MemLp L 2 μ)
    (K : ℕ) : MemLp (cutIn L K f) 2 μ ∧ MemLp (cutOut L K f) 2 μ := by
  have hmk : ∀ g, Measurable g → (∀ x, |g x| ≤ C * |L x|) → MemLp g 2 μ := fun g hg hbd ↦
    (hμ.norm.const_mul C).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hbd x)
  have hle : ∀ x, |f x| ≤ C * |L x| :=
    fun x ↦ (hfL x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  refine ⟨hmk _ (measurable_cutIn hL hf K) fun x ↦ ?_,
    hmk _ (measurable_cutOut hL hf K) fun x ↦ ?_⟩ <;> dsimp [cutIn, cutOut] <;> split_ifs
  · exact hle x
  · rw [abs_zero]; exact mul_nonneg hC (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg hC (abs_nonneg _)
  · exact hle x

private lemma integral_split_cut_sq {μ : Measure Ω} {L f : Ω → ℝ} (hL : Measurable L)
    (hf : Measurable f) (hμ : MemLp f 2 μ) (K : ℕ) :
    ∫ x, f x ^ 2 ∂μ = (∫ x, cutIn L K f x ^ 2 ∂μ) + ∫ x, cutOut L K f x ^ 2 ∂μ := by
  have hmk : ∀ g, Measurable g → (∀ x, |g x| ≤ |f x|) → MemLp g 2 μ := fun g hg hbd ↦
    hμ.abs.mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
  have hin := hmk _ (measurable_cutIn hL hf K) fun x ↦ by dsimp [cutIn]; split_ifs <;> simp
  have hout := hmk _ (measurable_cutOut hL hf K) fun x ↦ by dsimp [cutOut]; split_ifs <;> simp
  rw [show (fun x ↦ f x ^ 2) = fun x ↦ cutIn L K f x ^ 2 + cutOut L K f x ^ 2 by
    ext x; dsimp [cutIn, cutOut]; split_ifs <;> ring,
    integral_add hin.integrable_sq hout.integrable_sq]

private lemma abs_integral_sub_integral_le_of_bdd {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : Measurable f)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hfM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂Q - ∫ x, f x ∂P| ≤ M * (2 * ε⁻¹ * sqHellingerDist P Q + 4 * ε) := by
  let μ := P + Q
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hPf := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr ((integrable_const M).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hfM x)))
  have hQf := (integrable_toReal_rnDeriv_mul_iff hQμ).mpr ((integrable_const M).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hfM x)))
  have hP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
  have hQ_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))
  have hhell := integrable_sqHellingerIntegrand P Q
  let g : Ω → ℝ := fun x ↦ M * (ε⁻¹ * (√((P.rnDeriv μ x).toReal) -
    √((Q.rnDeriv μ x).toReal)) ^ 2 + 2 * ε * ((P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal))
  have hdom : Integrable g μ :=
    ((hhell.const_mul ε⁻¹).add ((hP_int.add hQ_int).const_mul (2 * ε))).const_mul M
  rw [← integral_toReal_rnDeriv_mul hQμ, ← integral_toReal_rnDeriv_mul hPμ, ← integral_sub hQf hPf]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hQf.sub hPf).abs hdom fun x ↦ ?_).trans_eq ?_)
  · dsimp only [Pi.sub_apply, g]
    set p := √((P.rnDeriv μ x).toReal); set q := √((Q.rnDeriv μ x).toReal)
    have hp2 : p ^ 2 = (P.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hq2 : q ^ 2 = (Q.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    rw [show (Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x =
        f x * ((q - p) * (q + p)) by rw [← hp2, ← hq2]; ring, abs_mul, abs_mul]
    have hsm : √ε⁻¹ * √ε = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hε.ne', Real.sqrt_one]
    have hsq : 0 ≤ (√ε⁻¹ * |q - p| - √ε * |q + p|) ^ 2 := sq_nonneg _
    have hid : (√ε⁻¹ * |q - p| - √ε * |q + p|) ^ 2 =
        ε⁻¹ * (p - q) ^ 2 - 2 * (|q - p| * |q + p|) + ε * (q + p) ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hε.le), Real.sq_sqrt hε.le,
        sq_abs, sq_abs]
      calc ε⁻¹ * (q - p) ^ 2 - 2 * (√ε⁻¹ * |q - p|) * (√ε * |q + p|) + ε * (q + p) ^ 2
          = ε⁻¹ * (p - q) ^ 2 - 2 * ((√ε⁻¹ * √ε) * (|q - p| * |q + p|)) + ε * (q + p) ^ 2 := by
              ring
        _ = _ := by rw [hsm, one_mul]
    have hqp : (q + p) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p - q)]
    rw [hid] at hsq
    have h_cs : |q - p| * |q + p| ≤ ε⁻¹ * (p - q) ^ 2 + 2 * ε * (p ^ 2 + q ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hqp hε.le,
        mul_nonneg (abs_nonneg (q - p)) (abs_nonneg (q + p)),
        mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg (p - q))]
    rw [hp2, hq2] at h_cs
    exact mul_le_mul (hfM x) h_cs (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
  · dsimp only [g, μ]
    have hi1 : Integrable (fun a ↦ ε⁻¹ * (√((P.rnDeriv (P + Q) a).toReal) -
        √((Q.rnDeriv (P + Q) a).toReal)) ^ 2) (P + Q) := hhell.const_mul ε⁻¹
    have hi2 : Integrable (fun a ↦ 2 * ε * ((P.rnDeriv (P + Q) a).toReal +
        (Q.rnDeriv (P + Q) a).toReal)) (P + Q) := (hP_int.add hQ_int).const_mul (2 * ε)
    rw [integral_const_mul, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_add hP_int hQ_int,
      Measure.integral_toReal_rnDeriv hPμ, Measure.integral_toReal_rnDeriv hQμ,
      probReal_univ, probReal_univ, sqHellingerDist_def]
    ring

private lemma tendsto_integral_bounded_zero {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {φ : ℝ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), Measurable (φ h))
    (hφ_bdd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ x, |φ h x| ≤ M)
    (hφ_lim : ∀ x, Tendsto (fun h ↦ φ h x) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun h ↦ ∫ x, φ h x ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let ε : ℝ := δ / (12 * (M + 1))
  have hε : 0 < ε := by positivity
  have h4Mε : 4 * M * ε < δ / 3 := by
    have heq : 4 * M * ε = (δ / 3) * (M / (M + 1)) := by
      dsimp [ε]; field_simp [show (0 : ℝ) < M + 1 by positivity]; ring
    have hlt : M / (M + 1) < 1 :=
      (div_lt_one (show (0 : ℝ) < M + 1 by positivity)).mpr (lt_add_one M)
    nlinarith
  have hPθ_lim : Tendsto (fun h ↦ ∫ x, φ h x ∂(P θ)) (𝓝[≠] 0) (𝓝 0) := by
    have hdc := tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ M) (hφ_meas.mono fun _ h ↦ h.aestronglyMeasurable)
      (hφ_bdd.mono fun _ hh ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hh x))
      (integrable_const (μ := P θ) M) (ae_of_all _ fun x ↦ hφ_lim x)
    simpa only [integral_zero] using hdc
  have hH_lim : Tendsto (fun h ↦ M * (2 * ε⁻¹ * sqHellingerDist (P θ) (P (θ + h)) + 4 * ε))
      (𝓝[≠] 0) (𝓝 (4 * M * ε)) := by
    rw [show 4 * M * ε = M * (4 * ε) by ring]
    simpa only [mul_zero, zero_add] using
      (((hP.tendsto_sqHellingerDist.mono_left nhdsWithin_le_nhds).const_mul (2 * ε⁻¹)).add_const
        (4 * ε)).const_mul M
  filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure, hφ_meas, hφ_bdd,
    hPθ_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 3)),
    hH_lim.eventually (gt_mem_nhds (by linarith : 4 * M * ε < δ / 3))] with
    h hh_prob hmeas hbdd hPθ hH
  have : IsProbabilityMeasure (P (θ + h)) := hh_prob
  have hdiff := abs_integral_sub_integral_le_of_bdd (P := P θ) (Q := P (θ + h))
    hmeas hM hε hbdd
  rw [Real.dist_eq, sub_zero] at hPθ ⊢
  linarith [abs_sub_le (∫ x, φ h x ∂(P (θ + h))) (∫ x, φ h x ∂(P θ)) 0,
    show |∫ x, φ h x ∂(P θ) - 0| = |∫ x, φ h x ∂(P θ)| by simp,
    show |∫ x, φ h x ∂(P (θ + h)) - 0| = |∫ x, φ h x ∂(P (θ + h))| by simp]

private lemma tendsto_cutOut_sq_zero {P : Measure Ω} {L : Ω → ℝ}
    (hL_meas : Measurable L) (hL_lp : MemLp L 2 P) :
    Tendsto (fun K : ℕ ↦ ∫ x, cutOut L K L x ^ 2 ∂P) atTop (𝓝 0) := by
  have hdc := tendsto_integral_of_dominated_convergence (f := fun _ : Ω ↦ (0 : ℝ))
    (fun x ↦ L x ^ 2)
    (fun K ↦ ((measurable_cutOut hL_meas hL_meas K).pow_const 2).aestronglyMeasurable)
    hL_lp.integrable_sq
    (fun K ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg (cutOut L K L x))]
      dsimp [cutOut]; split_ifs <;> [simp [sq_nonneg]; exact le_rfl])
    (ae_of_all _ fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|L x|⌉₊) fun K hK ↦ by
      dsimp [cutOut]; split_ifs with h
      · exact zero_pow two_ne_zero
      · exact absurd ((Nat.le_ceil |L x|).trans (Nat.cast_le.mpr hK)) h)
  rwa [integral_zero] at hdc

private lemma continuousAt_cutOut_L_sq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_lp : ∀ᶠ s in 𝓝 θ, MemLp L 2 (P s))
    (hL_cont : ContinuousAt (fun s ↦ ∫ x, L x ^ 2 ∂(P s)) θ) (K : ℕ) :
    ContinuousAt (fun s ↦ ∫ x, cutOut L K L x ^ 2 ∂(P s)) θ := by
  have h_in_cont : ContinuousAt (fun s ↦ ∫ x, cutIn L K L x ^ 2 ∂(P s)) θ := by
    refine (hP.hasDerivAt_integral_of_bdd ((measurable_cutIn hL_meas hL_meas K).pow_const 2)
      ⟨(K : ℝ) ^ 2, fun x ↦ ?_⟩).continuousAt
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp [cutIn]; split_ifs with h <;> [exact h; simp]
  have heq : ∀ {μ : Measure Ω}, MemLp L 2 μ →
      ∫ x, cutOut L K L x ^ 2 ∂μ = (∫ x, L x ^ 2 ∂μ) - ∫ x, cutIn L K L x ^ 2 ∂μ :=
    fun hμ ↦ by rw [integral_split_cut_sq hL_meas hL_meas hμ K, add_sub_cancel_left]
  rw [ContinuousAt, heq hL_lp.self_of_nhds]
  exact ((hL_cont.tendsto.sub h_in_cont.tendsto).congr'
    (hL_lp.mono fun _ hs ↦ (heq hs).symm))

private lemma continuousAt_integral_sq_of_bound {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {L f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hL_meas : Measurable L) (hL_lp : ∀ᶠ s in 𝓝 θ, MemLp L 2 (P s))
    (hL_cont : ContinuousAt (fun s ↦ ∫ x, L x ^ 2 ∂(P s)) θ)
    (hf_meas : Measurable f) (hfL : ∀ x, |f x| ≤ C * L x) :
    ContinuousAt (fun s ↦ ∫ x, f x ^ 2 ∂(P s)) θ := by
  have hf_lp : ∀ᶠ s in 𝓝 θ, MemLp f 2 (P s) := hL_lp.mono fun s hs ↦
    (hs.norm.const_mul C).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfL x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := ((tendsto_cutOut_sq_zero hL_meas hL_lp.self_of_nhds).eventually
    (gt_mem_nhds (by positivity : 0 < ε / (4 * (C ^ 2 + 1))))).exists
  have hC2_lt : C ^ 2 * (ε / (4 * (C ^ 2 + 1))) < ε / 4 := by
    have heq : C ^ 2 * (ε / (4 * (C ^ 2 + 1))) = (ε / 4) * (C ^ 2 / (C ^ 2 + 1)) := by
      field_simp [show (0 : ℝ) < C ^ 2 + 1 by positivity]
    have hlt : C ^ 2 / (C ^ 2 + 1) < 1 :=
      (div_lt_one (show (0 : ℝ) < C ^ 2 + 1 by positivity)).mpr (lt_add_one (C ^ 2))
    nlinarith
  have hC2K : C ^ 2 * ∫ x, cutOut L K L x ^ 2 ∂(P θ) < ε / 4 :=
    (mul_le_mul_of_nonneg_left hK.le (sq_nonneg C)).trans_lt hC2_lt
  have h_in_cont : ContinuousAt (fun s ↦ ∫ x, cutIn L K f x ^ 2 ∂(P s)) θ := by
    refine (hP.hasDerivAt_integral_of_bdd ((measurable_cutIn hL_meas hf_meas K).pow_const 2)
      ⟨(C * K) ^ 2, fun x ↦ ?_⟩).continuousAt
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [cutIn]; split_ifs with h
    · exact (hfL x).trans (mul_le_mul_of_nonneg_left ((le_abs_self (L x)).trans h) hC)
    · rw [abs_zero]; positivity
  have hout_le : ∀ {μ : Measure Ω}, MemLp L 2 μ →
      ∫ x, cutOut L K f x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, cutOut L K L x ^ 2 ∂μ := by
    intro μ hμ
    rw [← integral_const_mul]
    have hOf := (memLp_cut_bound hL_meas hf_meas hC hfL hμ K).2.integrable_sq
    have hOL_lp : MemLp (cutOut L K L) 2 μ :=
      hμ.abs.mono' (measurable_cutOut hL_meas hL_meas K).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; dsimp [cutOut]; split_ifs <;> simp)
    refine integral_mono hOf (hOL_lp.integrable_sq.const_mul _) fun x ↦ ?_
    rw [← sq_abs (cutOut L K f x), ← sq_abs (cutOut L K L x), ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp [cutOut]; split_ifs
    · rw [abs_zero]; positivity
    · exact (hfL x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  filter_upwards [hf_lp, hL_lp,
    h_in_cont.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)),
    (continuousAt_cutOut_L_sq hP hL_meas hL_lp hL_cont K).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (4 * (C ^ 2 + 1))))] with
    s hsf hsL hin hout
  have hC2s : C ^ 2 * ∫ x, cutOut L K L x ^ 2 ∂(P s) < ε / 2 := by
    rw [Real.dist_eq] at hout
    have hlt_L := (abs_lt.mp hout).2
    nlinarith [mul_le_mul_of_nonneg_left hlt_L.le (sq_nonneg C), sq_nonneg C]
  rw [Real.dist_eq, integral_split_cut_sq hL_meas hf_meas hsf K,
    integral_split_cut_sq hL_meas hf_meas hf_lp.self_of_nhds K]
  rw [Real.dist_eq] at hin
  have h1 := hout_le hsL; have h2 := hout_le hL_lp.self_of_nhds
  have h0_s : 0 ≤ ∫ x, cutOut L K f x ^ 2 ∂(P s) := integral_nonneg fun _ ↦ sq_nonneg _
  have h0_θ : 0 ≤ ∫ x, cutOut L K f x ^ 2 ∂(P θ) := integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp hin]

/-- Expectation differentiation for parameter-dependent $t : \mathbb{R} \to \Omega \to \mathbb{R}$
under `HasScoreAt P θ u` and $L^2$-remainder regularity: $(E[t])' = E[t'] + E[t_\theta u]$. -/
theorem HasScoreAt.hasDerivAt_integral_param {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ} (htθ_meas : Measurable (t θ))
    (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt (fun s ↦ ∫ x, t s x ∂(P s)) (∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ)) θ := by
  have h_tθ := hP.hasDerivAt_integral_of_continuousAt_integral_sq htθ_meas htθ_lp htθ_cont
  have h_t' := hP.hasDerivAt_integral_of_continuousAt_integral_sq ht'_meas ht'_lp ht'_cont
  have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0
  have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ * ((∫ x, t θ x ∂(P (θ + h))) - ∫ x, t θ x ∂(P θ)))
      (𝓝[≠] 0) (𝓝 (∫ x, t θ x * u x ∂(P θ))) := by
    simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp h_tθ
  have h2 : Tendsto (fun h : ℝ ↦ ∫ x, t' x ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 (∫ x, t' x ∂(P θ))) :=
    (h_t'.continuousAt.tendsto.comp hshift).mono_left nhdsWithin_le_nhds
  have h3_sq : Tendsto (fun h : ℝ ↦
      (h⁻¹ * ∫ x, (t (θ + h) x - t θ x - h * t' x) ∂(P (θ + h))) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rem
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure,
      nhdsWithin_le_nhds (hshift.eventually ht_lp), nhdsWithin_le_nhds (hshift.eventually htθ_lp),
      nhdsWithin_le_nhds (hshift.eventually ht'_lp), self_mem_nhdsWithin] with
      h hh_prob hh_t hh_tθ hh_t' _
    have : IsProbabilityMeasure (P (θ + h)) := hh_prob
    have h_r : MemLp (fun x ↦ h⁻¹ * (t (θ + h) x - t θ x - h * t' x)) 2 (P (θ + h)) :=
      ((hh_t.sub hh_tθ).sub (hh_t'.const_mul h)).const_mul h⁻¹
    have hv_nn := variance_nonneg (fun x ↦ h⁻¹ * (t (θ + h) x - t θ x - h * t' x)) (P (θ + h))
    rw [variance_eq_sub h_r] at hv_nn
    have hle := sub_nonneg.mp hv_nn
    simp_rw [integral_const_mul, Pi.pow_apply, mul_pow, integral_const_mul] at hle
    rwa [mul_pow]
  have h3 : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x, (t (θ + h) x - t θ x - h * t' x) ∂(P (θ + h)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h3_sq
    rw [Real.sqrt_zero] at hsqrt
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun h ↦ ?_)
    dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hsum := (h1.add h2).add h3
  rw [add_zero, add_comm (∫ x, t θ x * u x ∂(P θ)), hasDerivAt_iff_tendsto_slope_zero] at *
  refine hsum.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure,
    nhdsWithin_le_nhds (hshift.eventually ht_lp), nhdsWithin_le_nhds (hshift.eventually htθ_lp),
    nhdsWithin_le_nhds (hshift.eventually ht'_lp), self_mem_nhdsWithin] with
    h hh_prob hh_t hh_tθ hh_t' hh_ne
  have : IsProbabilityMeasure (P (θ + h)) := hh_prob
  have hh0 : h ≠ 0 := hh_ne
  have hi1 := hh_tθ.integrable one_le_two
  have hi2 := (hh_t'.integrable one_le_two).const_mul h
  have hi12 : Integrable (fun x ↦ t θ x + h * t' x) (P (θ + h)) := hi1.add hi2
  have hi3 : Integrable (fun x ↦ t (θ + h) x - t θ x - h * t' x) (P (θ + h)) :=
    ((hh_t.sub hh_tθ).sub (hh_t'.const_mul h)).integrable one_le_two
  have hsplit : ∫ x, t (θ + h) x ∂(P (θ + h)) =
      (∫ x, t θ x ∂(P (θ + h))) + h * ∫ x, t' x ∂(P (θ + h)) +
        ∫ x, (t (θ + h) x - t θ x - h * t' x) ∂(P (θ + h)) := by
    rw [show (fun x ↦ t (θ + h) x) =
        fun x ↦ (t θ x + h * t' x) + (t (θ + h) x - t θ x - h * t' x) by ext x; ring,
      integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
  rw [smul_eq_mul, hsplit]; field_simp [hh0]; ring

/-- Derivative formula for $s \mapsto \int t_s\,\mathrm{d}P_s$ at $\theta$. -/
theorem HasScoreAt.deriv_integral_param {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ} (htθ_meas : Measurable (t θ))
    (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0)) :
    deriv (fun s ↦ ∫ x, t s x ∂(P s)) θ = ∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ) :=
  (hP.hasDerivAt_integral_param htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp ht'_cont
    ht_lp ht_rem).deriv

/-- Second-order Taylor bound specialization of `HasScoreAt.hasDerivAt_integral_param`. -/
theorem HasScoreAt.hasDerivAt_integral_param_of_secondOrder {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' B : Ω → ℝ}
    (ht_meas : ∀ᶠ s in 𝓝 θ, Measurable (t s)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (hB_lp : ∀ᶠ s in 𝓝 θ, MemLp B 2 (P s)) (hB_bdd : ∃ C : ℝ, ∀ᶠ s in 𝓝 θ, ∫ x, B x ^ 2 ∂(P s) ≤ C)
    (ht_bound : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, |t (θ + h) x - t θ x - h * t' x| ≤ h ^ 2 * B x) :
    HasDerivAt (fun s ↦ ∫ x, t s x ∂(P s)) (∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ)) θ := by
  have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0
  have hsub : Tendsto (fun s : ℝ ↦ s - θ) (𝓝 θ) (𝓝 0) := by
    simpa only [sub_self] using (by fun_prop : Continuous fun s : ℝ ↦ s - θ).tendsto θ
  have ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s) := by
    filter_upwards [ht_meas, htθ_lp, ht'_lp, hB_lp, hsub.eventually ht_bound] with
      s hs_m hs_tθ hs_t' hs_B hs_bd
    have hbd' : ∀ x, |t s x - t θ x - (s - θ) * t' x| ≤ (s - θ) ^ 2 * B x := by
      simpa only [add_sub_cancel] using hs_bd
    have h_env : MemLp (fun x ↦ |t θ x| + |s - θ| * |t' x| + (s - θ) ^ 2 * |B x|) 2 (P s) :=
      (hs_tθ.abs.add (hs_t'.abs.const_mul |s - θ|)).add (hs_B.abs.const_mul ((s - θ) ^ 2))
    refine h_env.mono' hs_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have htri := abs_add_le (t s x - t θ x - (s - θ) * t' x) (t θ x + (s - θ) * t' x)
    rw [show (t s x - t θ x - (s - θ) * t' x) + (t θ x + (s - θ) * t' x) = t s x by ring] at htri
    have h1 := abs_add_le (t θ x) ((s - θ) * t' x); rw [abs_mul] at h1
    nlinarith [hbd' x, mul_le_mul_of_nonneg_left (le_abs_self (B x)) (sq_nonneg (s - θ))]
  obtain ⟨C, hC⟩ := hB_bdd
  have ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0) := by
    have hupper : Tendsto (fun h : ℝ ↦ h ^ 2 * C) (𝓝[≠] 0) (𝓝 0) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow two_ne_zero, zero_mul] using (hid.pow 2).mul_const C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      ?_
    filter_upwards [nhdsWithin_le_nhds (hshift.eventually ht_lp),
      nhdsWithin_le_nhds (hshift.eventually htθ_lp), nhdsWithin_le_nhds (hshift.eventually ht'_lp),
      nhdsWithin_le_nhds (hshift.eventually hB_lp), nhdsWithin_le_nhds (hshift.eventually hC),
      nhdsWithin_le_nhds ht_bound, self_mem_nhdsWithin] with
      h hh_t hh_tθ hh_t' hh_B hh_C hh_bd hh_ne
    have hh0 : h ≠ 0 := hh_ne
    have hint_le : ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h)) ≤
        h ^ 4 * ∫ x, B x ^ 2 ∂(P (θ + h)) := by
      rw [← integral_const_mul]
      refine integral_mono ((hh_t.sub hh_tθ).sub (hh_t'.const_mul h)).integrable_sq
        (hh_B.integrable_sq.const_mul (h ^ 4)) fun x ↦ ?_
      rw [← sq_abs (t (θ + h) x - t θ x - h * t' x),
        show h ^ 4 * B x ^ 2 = (h ^ 2 * B x) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd x) 2
    calc h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))
        ≤ h⁻¹ ^ 2 * (h ^ 4 * ∫ x, B x ^ 2 ∂(P (θ + h))) :=
            mul_le_mul_of_nonneg_left hint_le (sq_nonneg h⁻¹)
      _ = h ^ 2 * ∫ x, B x ^ 2 ∂(P (θ + h)) := by field_simp [hh0]
      _ ≤ h ^ 2 * C := mul_le_mul_of_nonneg_left hh_C (sq_nonneg h)
  exact hP.hasDerivAt_integral_param ht_meas.self_of_nhds htθ_lp htθ_cont
    ht'_meas ht'_lp ht'_cont ht_lp ht_rem

/-- Lipschitz-derivative corollary of `HasScoreAt.hasDerivAt_integral_param_of_secondOrder`. -/
theorem HasScoreAt.hasDerivAt_integral_param_of_lipschitzDeriv {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' L : Ω → ℝ}
    (ht_meas : ∀ᶠ s in 𝓝 θ, Measurable (t s)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (hL_lp : ∀ᶠ s in 𝓝 θ, MemLp L 2 (P s)) (hL_bdd : ∃ C : ℝ, ∀ᶠ s in 𝓝 θ, ∫ x, L x ^ 2 ∂(P s) ≤ C)
    (hdiff : ∃ r > (0 : ℝ), ∀ x, ∀ s ∈ Metric.ball θ r,
      HasDerivAt (fun z ↦ t z x) (deriv (fun z ↦ t z x) s) s ∧
        |deriv (fun z ↦ t z x) s - t' x| ≤ |s - θ| * L x) :
    HasDerivAt (fun s ↦ ∫ x, t s x ∂(P s)) (∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ)) θ := by
  obtain ⟨r, hr, hdiff_r⟩ := hdiff
  have hbound : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, |t (θ + h) x - t θ x - h * t' x| ≤ h ^ 2 * L x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh x
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    let g : ℝ → ℝ := fun s ↦ t s x - s * t' x
    have hmvt : ∀ s ∈ Set.uIcc θ (θ + h), s ∈ Metric.ball θ r ∧ |s - θ| ≤ |h| := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq]
      rcases le_or_gt h 0 with hh0 | hh0
      · rw [Set.uIcc_of_ge (by linarith)] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; rw [abs_of_nonpos hh0] at hh ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.1]⟩
      · rw [Set.uIcc_of_le (by linarith)] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; rw [abs_of_nonneg hh0.le] at hh ⊢
        exact ⟨by linarith [hs.2], by linarith [hs.2]⟩
    have hL_nn : 0 ≤ L x := by
      have hs0 : θ + r / 2 ∈ Metric.ball θ r := by
        rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        linarith
      have hle := (hdiff_r x (θ + r / 2) hs0).2
      rw [add_sub_cancel_left, abs_of_pos (half_pos hr)] at hle
      exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hle) (half_pos hr)
    have hmvt_ineq : ‖g (θ + h) - g θ‖ ≤ (|h| * L x) * ‖θ + h - θ‖ :=
      (convex_uIcc θ (θ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ ((hdiff_r x s (hmvt s hs).1).1.sub
          (((hasDerivAt_id s).mul_const (t' x)).congr_deriv (one_mul (t' x)))).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (hdiff_r x s (hmvt s hs).1).2.trans
            (mul_le_mul_of_nonneg_right (hmvt s hs).2 hL_nn))
        Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt_ineq
    rw [show g (θ + h) - g θ = t (θ + h) x - t θ x - h * t' x by dsimp [g]; ring] at hmvt_ineq
    calc |t (θ + h) x - t θ x - h * t' x| ≤ |h| * L x * |h| := hmvt_ineq
      _ = h ^ 2 * L x := by rw [← sq_abs h]; ring
  exact hP.hasDerivAt_integral_param_of_secondOrder ht_meas htθ_lp htθ_cont
    ht'_meas ht'_lp ht'_cont hL_lp hL_bdd hbound

/-- First-order Lipschitz corollary of `HasScoreAt.hasDerivAt_integral_param`: if
$|t_s(x) - t_\theta(x)| \le |s - \theta| L(x)$ near $\theta$ for an $L^2$-regular envelope $L$
with continuous second moment at $\theta$ and pointwise derivative $t'(x)$ at $\theta$, then
`(ET)' = ET' + E(Tu)`. -/
theorem HasScoreAt.hasDerivAt_integral_param_of_lipschitz {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' L : Ω → ℝ}
    (ht_meas : ∀ᶠ s in 𝓝 θ, Measurable (t s)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (hderiv : ∀ x, HasDerivAt (fun s ↦ t s x) (t' x) θ) (hL_meas : Measurable L)
    (hL_lp : ∀ᶠ s in 𝓝 θ, MemLp L 2 (P s))
    (hL_cont : ContinuousAt (fun s ↦ ∫ x, L x ^ 2 ∂(P s)) θ)
    (hlip : ∀ᶠ s in 𝓝 θ, ∀ x, |t s x - t θ x| ≤ |s - θ| * L x) :
    HasDerivAt (fun s ↦ ∫ x, t s x ∂(P s)) (∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ)) θ := by
  have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0
  have ht'_le : ∀ x, |t' x| ≤ L x := fun x ↦ by
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (t (θ + h) x - t θ x)) (𝓝[≠] 0) (𝓝 (t' x)) := by
      simpa only [smul_eq_mul] using (hderiv x).tendsto_slope_zero
    refine le_of_tendsto (continuous_abs.tendsto (t' x) |>.comp hslope) ?_
    filter_upwards [nhdsWithin_le_nhds (hshift.eventually hlip), self_mem_nhdsWithin] with
      h hh hh0
    dsimp only [Function.comp_def]; rw [abs_mul, abs_inv]
    have hpos : 0 < |h| := abs_pos.mpr hh0
    have h1 := mul_le_mul_of_nonneg_left (by simpa using hh x) (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1
  have ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s) := hL_lp.mono fun s hs ↦
    hs.norm.mono' ht'_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (ht'_le x).trans (le_abs_self _))
  have ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ :=
    continuousAt_integral_sq_of_bound hP zero_le_one hL_meas hL_lp hL_cont ht'_meas
      (fun x ↦ by simpa only [one_mul] using ht'_le x)
  have ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s) := by
    filter_upwards [ht_meas, htθ_lp, hL_lp, hlip] with s hm htθ hL hs
    have h_env : MemLp (fun x ↦ |t θ x| + |s - θ| * |L x|) 2 (P s) :=
      htθ.abs.add (hL.abs.const_mul |s - θ|)
    refine h_env.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have htri := abs_sub_le (t s x) (t θ x) 0
    simp only [sub_zero] at htri
    nlinarith [htri, hs x, mul_le_mul_of_nonneg_left (le_abs_self (L x)) (abs_nonneg (s - θ))]
  have ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0) := by
    let g : ℝ → Ω → ℝ := fun h x ↦ h⁻¹ * (t (θ + h) x - t θ x) - t' x
    have hg_le : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ x, |g h x| ≤ 2 * L x := by
      filter_upwards [nhdsWithin_le_nhds (hshift.eventually hlip), self_mem_nhdsWithin] with
        h hh hh0 x
      have hpos : 0 < |h| := abs_pos.mpr hh0
      have hq : |h⁻¹ * (t (θ + h) x - t θ x)| ≤ L x := by
        rw [abs_mul, abs_inv]
        have h1 := mul_le_mul_of_nonneg_left (by simpa using hh x) (inv_nonneg.mpr hpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1
      dsimp [g]; linarith [abs_sub (h⁻¹ * (t (θ + h) x - t θ x)) (t' x), ht'_le x]
    have hg_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), Measurable (g h) :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (hshift.eventually ht_meas)) fun _ hm ↦
        (measurable_const.mul (hm.sub ht_meas.self_of_nhds)).sub ht'_meas
    have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := ((tendsto_cutOut_sq_zero hL_meas hL_lp.self_of_nhds).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 16))).exists
    have h_in_tend : Tendsto (fun h ↦ ∫ x, cutIn L K (g h) x ^ 2 ∂(P (θ + h)))
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_integral_bounded_zero hP (M := (2 * K) ^ 2) (sq_nonneg _)
        (hg_meas.mono fun _ hm ↦ (measurable_cutIn hL_meas hm K).pow_const 2)
        (hg_le.mono fun _ hh x ↦ ?_) (fun x ↦ ?_)
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp [cutIn]; split_ifs with hLx
        · exact (hh x).trans (mul_le_mul_of_nonneg_left ((le_abs_self (L x)).trans hLx) zero_le_two)
        · rw [abs_zero]; positivity
      · dsimp [cutIn]; split_ifs
        · have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (t (θ + h) x - t θ x)) (𝓝[≠] 0) (𝓝 (t' x)) := by
            simpa only [smul_eq_mul] using (hderiv x).tendsto_slope_zero
          simpa only [sub_self, zero_pow two_ne_zero] using (hsl.sub_const (t' x)).pow 2
        · simp
    filter_upwards [nhdsWithin_le_nhds (hshift.eventually ht_lp),
      nhdsWithin_le_nhds (hshift.eventually htθ_lp), nhdsWithin_le_nhds (hshift.eventually ht'_lp),
      nhdsWithin_le_nhds (hshift.eventually hL_lp), hg_meas, hg_le,
      h_in_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)),
      ((continuousAt_cutOut_L_sq hP hL_meas hL_lp hL_cont K).tendsto.comp hshift).mono_left
        nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds (by linarith : ∫ x, cutOut L K L x ^ 2 ∂(P θ) < ε / 16)),
      self_mem_nhdsWithin] with
      h hh_t hh_tθ hh_t' hh_L hgm hgle hin hout hh_ne
    have hh0 : h ≠ 0 := hh_ne
    have hglp : MemLp (g h) 2 (P (θ + h)) := ((hh_t.sub hh_tθ).const_mul h⁻¹).sub hh_t'
    have hgout_lp := (memLp_cut_bound hL_meas hgm zero_le_two hgle hh_L K).2
    have hLout_lp : MemLp (cutOut L K L) 2 (P (θ + h)) :=
      hh_L.abs.mono' (measurable_cutOut hL_meas hL_meas K).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; dsimp [cutOut]; split_ifs <;> simp)
    have h_eq : h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h)) =
        ∫ x, g h x ^ 2 ∂(P (θ + h)) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [g]; field_simp [hh0]
    have h_out_le : ∫ x, cutOut L K (g h) x ^ 2 ∂(P (θ + h)) ≤
        4 * ∫ x, cutOut L K L x ^ 2 ∂(P (θ + h)) := by
      rw [← integral_const_mul]
      refine integral_mono hgout_lp.integrable_sq (hLout_lp.integrable_sq.const_mul 4) fun x ↦ ?_
      rw [← sq_abs (cutOut L K (g h) x), ← sq_abs (cutOut L K L x),
        show (4 : ℝ) * |cutOut L K L x| ^ 2 = (2 * |cutOut L K L x|) ^ 2 by ring]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp [cutOut]; split_ifs
      · rw [abs_zero]; positivity
      · exact (hgle x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
    dsimp only [Function.comp_def] at hout
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)), h_eq, integral_split_cut_sq hL_meas hgm hglp K]
    linarith
  exact hP.hasDerivAt_integral_param ht_meas.self_of_nhds htθ_lp htθ_cont
    ht'_meas ht'_lp ht'_cont ht_lp ht_rem

/-- Specialization of parameter-dependent expectation differentiation to $t_s(x) = T(x) - g(s)$. -/
theorem HasScoreAt.hasDerivAt_integral_sub_param {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ)
    {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' θ) :
    HasDerivAt (fun s ↦ ∫ x, (T x - g s) ∂(P s)) (-g' + ∫ x, T x * u x ∂(P θ)) θ := by
  have hev : (fun s ↦ ∫ x, (T x - g s) ∂(P s)) =ᶠ[𝓝 θ] fun s ↦ (∫ x, T x ∂(P s)) - g s := by
    filter_upwards [hP.eventually_nhds_isProbabilityMeasure, hT_lp] with s hs_prob hs_lp
    have : IsProbabilityMeasure (P s) := hs_prob
    rw [integral_sub (hs_lp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hd := (hP.hasDerivAt_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont).sub hg
  rw [add_comm (-g')]
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

end ScalarExpectationDeriv

section ScalarLambdaBounds
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma covariance_congr_left {μ : Measure Ω} {X Z Y : Ω → ℝ} (h : X =ᵐ[μ] Z) :
    cov[X, Y; μ] = cov[Z, Y; μ] := by
  simp_rw [covariance, integral_congr_ae h]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- For any $L^2(P_\theta)$ function $f$ under `HasScoreAt P θ u`,
$\int f u\,\mathrm{d}P_\theta = \mathrm{Cov}_{P_\theta}(f, u)$. -/
lemma HasScoreAt.integral_mul_score_eq_covariance {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {f : Ω → ℝ} (hf : MemLp f 2 (P θ)) :
    ∫ x, f x * u x ∂(P θ) = cov[f, u; P θ] := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [covariance_eq_sub hf (Lp.memLp u), hP.integral_eq_zero, mul_zero, sub_zero]; rfl

/-- Zero-mean score-covariance identity:
$\int t'\,\mathrm{d}P_\theta = -\mathrm{Cov}(t_\theta, u)$. -/
theorem HasScoreAt.integral_deriv_eq_neg_covariance {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0) : ∫ x, t' x ∂(P θ) = -cov[t θ, u; P θ] := by
  have hd := hP.hasDerivAt_integral_param htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp ht'_cont
    ht_lp ht_rem
  have hd0 : HasDerivAt (fun s ↦ ∫ x, t s x ∂(P s)) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ht_mean
  have hsum0 : ∫ x, t' x ∂(P θ) + ∫ x, t θ x * u x ∂(P θ) = 0 := hd.unique hd0
  rw [← hP.integral_mul_score_eq_covariance htθ_lp.self_of_nhds]; linarith

/-- Pointwise-derivative form of `HasScoreAt.integral_deriv_eq_neg_covariance`. -/
theorem HasScoreAt.integral_deriv_ae_eq_neg_covariance {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0)
    (ht_deriv : ∀ᵐ x ∂(P θ), HasDerivAt (fun s ↦ t s x) (t' x) θ) :
    ∫ x, deriv (fun s ↦ t s x) θ ∂(P θ) = -cov[t θ, u; P θ] := by
  rw [integral_congr_ae (ht_deriv.mono fun _ hx ↦ hx.deriv)]
  exact hP.integral_deriv_eq_neg_covariance htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp ht'_cont
    ht_lp ht_rem ht_mean

/-- Standardized correlation identity for a zero-mean parameter-dependent estimating function. -/
theorem HasScoreAt.integral_div_sqrt_variance_eq_neg_corr_mul_sqrt_fisherInfo
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {t : ℝ → Ω → ℝ} {t' : Ω → ℝ} (htθ_meas : Measurable (t θ))
    (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0) (hI : 0 < (fisherInfo P θ).toReal) :
    (∫ x, t' x ∂(P θ)) / √(variance (t θ) (P θ)) =
      -(cov[t θ, u; P θ] / (√(variance (t θ) (P θ)) * √(variance u (P θ)))) *
        √((fisherInfo P θ).toReal) := by
  rw [hP.integral_deriv_eq_neg_covariance htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp ht'_cont
    ht_lp ht_rem ht_mean, ← hP.toReal_fisherInfo_eq_variance]
  have hsq : √((fisherInfo P θ).toReal) ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  field_simp [hsq]

/-- Standardized correlation identity for a point estimator $T$. -/
theorem HasScoreAt.deriv_integral_div_sqrt_variance_eq_corr_mul_sqrt_fisherInfo
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ) (hI : 0 < (fisherInfo P θ).toReal) :
    deriv (fun s ↦ ∫ x, T x ∂(P s)) θ / √(variance T (P θ)) =
      (cov[T, u; P θ] / (√(variance T (P θ)) * √(variance u (P θ)))) *
        √((fisherInfo P θ).toReal) := by
  rw [hP.deriv_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont,
    hP.integral_mul_score_eq_covariance hT_lp.self_of_nhds, ← hP.toReal_fisherInfo_eq_variance]
  have hsq : √((fisherInfo P θ).toReal) ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  field_simp [hsq]

/-- Scalar $\Lambda$-information upper bound for generalized estimating functions:
$\Lambda_t(\theta) \le I_P(\theta)$. -/
theorem HasScoreAt.genEstimatorLambda_le_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0)
    (ht_deriv : ∀ᵐ x ∂(P θ), HasDerivAt (fun s ↦ t s x) (t' x) θ) :
    genEstimatorLambda P t θ ≤ (fisherInfo P θ).toReal := by
  have hcov := hP.integral_deriv_ae_eq_neg_covariance htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp
    ht'_cont ht_lp ht_rem ht_mean ht_deriv
  have hcr := hP.sq_integral_sub_mul_le_variance_mul_fisherInfo htθ_lp.self_of_nhds
  rw [← hP.integral_mul_eq_integral_sub_integral_mul htθ_lp.self_of_nhds,
    hP.integral_mul_score_eq_covariance htθ_lp.self_of_nhds] at hcr
  rw [genEstimatorLambda_def, hcov, neg_sq]
  rcases eq_or_lt_of_le (variance_nonneg (t θ) (P θ)) with h0 | hpos
  · rw [← h0, div_zero]; exact ENNReal.toReal_nonneg
  · exact (div_le_iff₀ hpos).mpr (by rwa [mul_comm (variance (t θ) (P θ))] at hcr)

/-- Generalized scalar $\Lambda$-efficiency is bounded by $1$ whenever $0 < I_P(\theta)$. -/
theorem HasScoreAt.genEstimatorLambdaEff_le_one {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0)
    (ht_deriv : ∀ᵐ x ∂(P θ), HasDerivAt (fun s ↦ t s x) (t' x) θ)
    (hI : 0 < (fisherInfo P θ).toReal) : genEstimatorLambdaEff P t θ ≤ 1 := by
  rw [genEstimatorLambdaEff_def, div_le_one hI]
  exact hP.genEstimatorLambda_le_fisherInfo htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp ht'_cont
    ht_lp ht_rem ht_mean ht_deriv

/-- Scalar $\Lambda$-information upper bound for point estimators:
$\Lambda_T(\theta) \le I_P(\theta)$. -/
theorem HasScoreAt.pointEstimatorLambda_le_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ) :
    pointEstimatorLambda P T θ ≤ (fisherInfo P θ).toReal := by
  have hcr := hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont
    (g := fun s ↦ ∫ x, T x ∂(P s)) EventuallyEq.rfl
  rw [pointEstimatorLambda_def]
  rcases eq_or_lt_of_le (variance_nonneg T (P θ)) with h0 | hpos
  · rw [← h0, div_zero]; exact ENNReal.toReal_nonneg
  · exact (div_le_iff₀ hpos).mpr (by rwa [mul_comm (variance T (P θ))] at hcr)

/-- Point-estimator scalar $\Lambda$-efficiency is bounded by $1$ whenever $0 < I_P(\theta)$. -/
theorem HasScoreAt.pointEstimatorLambdaEff_le_one {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ) (hI : 0 < (fisherInfo P θ).toReal) :
    pointEstimatorLambdaEff P T θ ≤ 1 := by
  rw [pointEstimatorLambdaEff_def, div_le_one hI]
  exact hP.pointEstimatorLambda_le_fisherInfo hT_meas hT_lp hT_cont

/-- Equality characterization in the generalized scalar $\Lambda$-information bound when
$0 < \mathrm{Var}_{P_\theta}(t_\theta)$ and $0 < I_P(\theta)$. -/
theorem HasScoreAt.genEstimatorLambda_eq_fisherInfo_iff_ae {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0)
    (ht_deriv : ∀ᵐ x ∂(P θ), HasDerivAt (fun s ↦ t s x) (t' x) θ)
    (hvar : 0 < variance (t θ) (P θ)) (hI : 0 < (fisherInfo P θ).toReal) :
    genEstimatorLambda P t θ = (fisherInfo P θ).toReal ↔
      ∀ᵐ x ∂(P θ), t θ x =
        ((-∫ x, deriv (fun s ↦ t s x) θ ∂(P θ)) / (fisherInfo P θ).toReal) * u x := by
  have hu : ‖u‖ ≠ 0 := fun h0 ↦ by
    rw [hP.toReal_fisherInfo, h0, sq, mul_zero] at hI; exact lt_irrefl 0 hI
  have hcov := hP.integral_deriv_ae_eq_neg_covariance htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp
    ht'_cont ht_lp ht_rem ht_mean ht_deriv
  have hc_eq : ∫ x, t θ x * u x ∂(P θ) = -∫ x, deriv (fun s ↦ t s x) θ ∂(P θ) := by
    rw [hP.integral_mul_score_eq_covariance htθ_lp.self_of_nhds, hcov, neg_neg]
  have hcr := hP.sq_integral_sub_mul_eq_variance_mul_norm_sq_iff htθ_lp.self_of_nhds hu
  simp_rw [ht_mean.self_of_nhds, sub_zero] at hcr
  rw [hc_eq, ← hP.toReal_fisherInfo] at hcr
  rw [genEstimatorLambda_def, div_eq_iff hvar.ne', mul_comm (fisherInfo P θ).toReal,
    ← neg_sq (∫ x, deriv (fun s ↦ t s x) θ ∂(P θ))]
  exact hcr

/-- Existence-of-scalar equality characterization in the generalized $\Lambda$-information bound
when $0 < I_P(\theta)$. -/
theorem HasScoreAt.genEstimatorLambda_eq_fisherInfo_iff {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ} {t' : Ω → ℝ}
    (htθ_meas : Measurable (t θ)) (htθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (t θ) 2 (P s))
    (htθ_cont : ContinuousAt (fun s ↦ ∫ x, t θ x ^ 2 ∂(P s)) θ) (ht'_meas : Measurable t')
    (ht'_lp : ∀ᶠ s in 𝓝 θ, MemLp t' 2 (P s))
    (ht'_cont : ContinuousAt (fun s ↦ ∫ x, t' x ^ 2 ∂(P s)) θ)
    (ht_lp : ∀ᶠ s in 𝓝 θ, MemLp (t s) 2 (P s)) (ht_rem : Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ x, (t (θ + h) x - t θ x - h * t' x) ^ 2 ∂(P (θ + h))) (𝓝[≠] 0) (𝓝 0))
    (ht_mean : ∀ᶠ s in 𝓝 θ, ∫ x, t s x ∂(P s) = 0)
    (ht_deriv : ∀ᵐ x ∂(P θ), HasDerivAt (fun s ↦ t s x) (t' x) θ)
    (hI : 0 < (fisherInfo P θ).toReal) :
    genEstimatorLambda P t θ = (fisherInfo P θ).toReal ↔
      ∃ a : ℝ, a ≠ 0 ∧ ∀ᵐ x ∂(P θ), t θ x = a * u x := by
  constructor
  · intro heq
    have hpos_var : 0 < variance (t θ) (P θ) := by
      rcases eq_or_lt_of_le (variance_nonneg (t θ) (P θ)) with h0 | hpos
      · rw [genEstimatorLambda_def, ← h0, div_zero] at heq; linarith
      · exact hpos
    have hae := (hP.genEstimatorLambda_eq_fisherInfo_iff_ae htθ_meas htθ_lp htθ_cont
      ht'_meas ht'_lp ht'_cont ht_lp ht_rem ht_mean ht_deriv hpos_var hI).mp heq
    refine ⟨(-∫ x, deriv (fun s ↦ t s x) θ ∂(P θ)) / (fisherInfo P θ).toReal, ?_, hae⟩
    intro h0
    have hae0 : (t θ : Ω → ℝ) =ᵐ[P θ] 0 := hae.mono fun x hx ↦ by
      change t θ x = 0; rw [hx, h0, zero_mul]
    exact hpos_var.ne' (by rw [variance_congr hae0, variance_zero])
  · rintro ⟨a, ha, hae⟩
    have hcov := hP.integral_deriv_ae_eq_neg_covariance htθ_meas htθ_lp htθ_cont ht'_meas ht'_lp
      ht'_cont ht_lp ht_rem ht_mean ht_deriv
    have hvar : variance (t θ) (P θ) = a ^ 2 * (fisherInfo P θ).toReal := by
      rw [variance_congr hae, variance_const_mul, hP.toReal_fisherInfo_eq_variance]
    have hprod : (fun x ↦ t θ x * u x) =ᵐ[P θ] fun x ↦ a * (u x ^ 2) :=
      hae.mono fun x hx ↦ by dsimp only; rw [hx]; ring
    have hcov_eq : cov[t θ, u; P θ] = a * (fisherInfo P θ).toReal := by
      rw [← hP.integral_mul_score_eq_covariance htθ_lp.self_of_nhds, integral_congr_ae hprod,
        integral_const_mul, ← hP.toReal_fisherInfo_eq_integral_sq]
    rw [genEstimatorLambda_def, hcov, neg_sq, hcov_eq, hvar, mul_pow]; field_simp [ha]

/-- Equality characterization in the point-estimator scalar $\Lambda$-information bound when
$0 < \mathrm{Var}_{P_\theta}(T)$ and $0 < I_P(\theta)$. -/
theorem HasScoreAt.pointEstimatorLambda_eq_fisherInfo_iff_ae {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ)
    (hvar : 0 < variance T (P θ)) (hI : 0 < (fisherInfo P θ).toReal) :
    pointEstimatorLambda P T θ = (fisherInfo P θ).toReal ↔
      ∀ᵐ x ∂(P θ), T x - ∫ y, T y ∂(P θ) =
        (deriv (fun s ↦ ∫ y, T y ∂(P s)) θ / (fisherInfo P θ).toReal) * u x := by
  rw [pointEstimatorLambda_def, div_eq_iff hvar.ne', mul_comm (fisherInfo P θ).toReal]
  exact hP.sq_deriv_eq_variance_mul_fisherInfo_iff hT_meas hT_lp hT_cont EventuallyEq.rfl hI

/-- Affine-in-score equality characterization for `pointEstimatorLambda` when $0 < I_P(\theta)$. -/
theorem HasScoreAt.pointEstimatorLambda_eq_fisherInfo_iff {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ x, T x ^ 2 ∂(P s)) θ) (hI : 0 < (fisherInfo P θ).toReal) :
    pointEstimatorLambda P T θ = (fisherInfo P θ).toReal ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ᵐ x ∂(P θ), T x = a * u x + b := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  constructor
  · intro heq
    have hpos_var : 0 < variance T (P θ) := by
      rcases eq_or_lt_of_le (variance_nonneg T (P θ)) with h0 | hpos
      · rw [pointEstimatorLambda_def, ← h0, div_zero] at heq; linarith
      · exact hpos
    have hae := (hP.pointEstimatorLambda_eq_fisherInfo_iff_ae hT_meas hT_lp hT_cont hpos_var
      hI).mp heq
    refine ⟨deriv (fun s ↦ ∫ y, T y ∂(P s)) θ / (fisherInfo P θ).toReal,
      ∫ y, T y ∂(P θ), ?_, hae.mono fun x hx ↦ by linarith⟩
    intro h0
    have hae0 : (fun x ↦ T x - ∫ y, T y ∂(P θ)) =ᵐ[P θ] 0 := hae.mono fun x hx ↦ by
      change T x - ∫ y, T y ∂(P θ) = 0; rw [hx, h0, zero_mul]
    exact hpos_var.ne' (by rw [← variance_sub_const hT_meas.aestronglyMeasurable _,
      variance_congr hae0, variance_zero])
  · rintro ⟨a, b, ha, hae⟩
    have hvar : variance T (P θ) = a ^ 2 * (fisherInfo P θ).toReal := by
      rw [variance_congr hae, variance_add_const ((Lp.memLp u).aestronglyMeasurable.const_mul a),
        variance_const_mul, hP.toReal_fisherInfo_eq_variance]
    have hd : deriv (fun s ↦ ∫ y, T y ∂(P s)) θ = a * (fisherInfo P θ).toReal := by
      rw [hP.deriv_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont,
        hP.integral_mul_score_eq_covariance hT_lp.self_of_nhds, covariance_congr_left hae,
        covariance_add_const_left ((Lp.memLp u).integrable one_le_two |>.const_mul a) b,
        covariance_const_mul_left, covariance_self (Lp.memLp u).aemeasurable,
        ← hP.toReal_fisherInfo_eq_variance]
    rw [pointEstimatorLambda_def, hd, hvar, mul_pow]; field_simp [ha]

/-- Score attainment of generalized scalar $\Lambda$-information. -/
theorem HasScoreAt.genEstimatorLambda_eq_fisherInfo_of_score {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ}
    (hI : 0 < (fisherInfo P θ).toReal) (ht_ae : (t θ : Ω → ℝ) =ᵐ[P θ] u)
    (ht'_eq : ∫ x, deriv (fun s ↦ t s x) θ ∂(P θ) = -variance u (P θ)) :
    genEstimatorLambda P t θ = (fisherInfo P θ).toReal := by
  rw [genEstimatorLambda_def, ht'_eq, neg_sq, variance_congr ht_ae,
    ← hP.toReal_fisherInfo_eq_variance]
  field_simp [hI.ne']

/-- Unit $\Lambda$-efficiency at the parametric score. -/
theorem HasScoreAt.genEstimatorLambdaEff_eq_one_of_score {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {t : ℝ → Ω → ℝ}
    (hI : 0 < (fisherInfo P θ).toReal) (ht_ae : (t θ : Ω → ℝ) =ᵐ[P θ] u)
    (ht'_eq : ∫ x, deriv (fun s ↦ t s x) θ ∂(P θ) = -variance u (P θ)) :
    genEstimatorLambdaEff P t θ = 1 := by
  rw [genEstimatorLambdaEff_def, hP.genEstimatorLambda_eq_fisherInfo_of_score hI ht_ae ht'_eq,
    div_self hI.ne']

/-- Fisher information identity for a statistic $r : \Omega \to \mathcal{Y}$:
$I_Q(\theta) = \mathrm{Var}_{Q_\theta}(u_R) = -\int u_R'\,\mathrm{d}Q_\theta =
\Lambda_{u_{R,\mathrm{param}}}(\theta)$. -/
theorem HasScoreAt.fisherInfo_map_eq_genEstimatorLambda {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure Ω} {θ : ℝ} (r : Ω → 𝒴) {uR : Lp ℝ 2 ((P θ).map r)}
    (hQ : HasScoreAt (fun s ↦ (P s).map r) θ uR) {uR_param : ℝ → 𝒴 → ℝ} {uR' : 𝒴 → ℝ}
    (hu_meas : Measurable (uR_param θ)) (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param θ) 2 ((P s).map r))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, uR_param θ y ^ 2 ∂((P s).map r)) θ)
    (hu'_meas : Measurable uR') (hu'_lp : ∀ᶠ s in 𝓝 θ, MemLp uR' 2 ((P s).map r))
    (hu'_cont : ContinuousAt (fun s ↦ ∫ y, uR' y ^ 2 ∂((P s).map r)) θ)
    (hu_param_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param s) 2 ((P s).map r))
    (hu_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (uR_param (θ + h) y - uR_param θ y - h * uR' y) ^ 2 ∂((P (θ + h)).map r)) (𝓝[≠] 0) (𝓝 0))
    (hu_mean : ∀ᶠ s in 𝓝 θ, ∫ y, uR_param s y ∂((P s).map r) = 0)
    (hu_ae : (uR_param θ : 𝒴 → ℝ) =ᵐ[(P θ).map r] uR)
    (hu_deriv : ∀ᵐ y ∂((P θ).map r), HasDerivAt (fun s ↦ uR_param s y) (uR' y) θ) :
    (fisherInfo (fun s ↦ (P s).map r) θ).toReal = variance uR ((P θ).map r) ∧
      variance uR ((P θ).map r) = -∫ y, uR' y ∂((P θ).map r) ∧
      -∫ y, uR' y ∂((P θ).map r) = genEstimatorLambda (fun s ↦ (P s).map r) uR_param θ := by
  let Q : ℝ → Measure 𝒴 := fun s ↦ (P s).map r
  have h1 : (fisherInfo Q θ).toReal = variance uR (Q θ) := hQ.toReal_fisherInfo_eq_variance
  have hcov := hQ.integral_deriv_eq_neg_covariance hu_meas hu_lp hu_cont hu'_meas hu'_lp hu'_cont
    hu_param_lp hu_rem hu_mean
  have hcov_var : cov[uR_param θ, uR; Q θ] = variance uR (Q θ) := by
    rw [covariance_congr_left hu_ae, covariance_self (Lp.memLp uR).aemeasurable]
  have h2 : variance uR (Q θ) = -∫ y, uR' y ∂(Q θ) := by linarith
  have h3 : -∫ y, uR' y ∂(Q θ) = genEstimatorLambda Q uR_param θ := by
    rw [genEstimatorLambda_def, integral_congr_ae (hu_deriv.mono fun _ hy ↦ hy.deriv),
      variance_congr hu_ae]
    rcases eq_or_lt_of_le (variance_nonneg uR (Q θ)) with hv0 | hv_pos
    · rw [← h2, ← hv0, div_zero]
    · rw [← neg_sq (∫ y, uR' y ∂(Q θ)), ← h2, sq, mul_div_cancel_right₀ _ hv_pos.ne']
  exact ⟨h1, h2, h3⟩

/-- Combining the statistic Fisher information identity with data processing yields
$\Lambda_{u_{R,\mathrm{param}}}(\theta) \le I_P(\theta)$. -/
theorem HasScoreAt.genEstimatorLambda_map_le_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {r : Ω → 𝒴}
    (hr : Measurable r) {uR : Lp ℝ 2 ((P θ).map r)}
    (hQ : HasScoreAt (fun s ↦ (P s).map r) θ uR) {uR_param : ℝ → 𝒴 → ℝ} {uR' : 𝒴 → ℝ}
    (hu_meas : Measurable (uR_param θ)) (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param θ) 2 ((P s).map r))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, uR_param θ y ^ 2 ∂((P s).map r)) θ)
    (hu'_meas : Measurable uR') (hu'_lp : ∀ᶠ s in 𝓝 θ, MemLp uR' 2 ((P s).map r))
    (hu'_cont : ContinuousAt (fun s ↦ ∫ y, uR' y ^ 2 ∂((P s).map r)) θ)
    (hu_param_lp : ∀ᶠ s in 𝓝 θ, MemLp (uR_param s) 2 ((P s).map r))
    (hu_rem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 * ∫ y,
      (uR_param (θ + h) y - uR_param θ y - h * uR' y) ^ 2 ∂((P (θ + h)).map r)) (𝓝[≠] 0) (𝓝 0))
    (hu_mean : ∀ᶠ s in 𝓝 θ, ∫ y, uR_param s y ∂((P s).map r) = 0)
    (hu_ae : (uR_param θ : 𝒴 → ℝ) =ᵐ[(P θ).map r] uR)
    (hu_deriv : ∀ᵐ y ∂((P θ).map r), HasDerivAt (fun s ↦ uR_param s y) (uR' y) θ) :
    genEstimatorLambda (fun s ↦ (P s).map r) uR_param θ ≤ (fisherInfo P θ).toReal := by
  obtain ⟨h1, h2, h3⟩ := hQ.fisherInfo_map_eq_genEstimatorLambda r hu_meas hu_lp hu_cont hu'_meas
    hu'_lp hu'_cont hu_param_lp hu_rem hu_mean hu_ae hu_deriv
  rw [← h3, ← h2, ← h1]
  exact ENNReal.toReal_mono hP.fisherInfo_ne_top (hP.fisherInfo_map_le hr hQ)

end ScalarLambdaBounds

section ScalarWitnesses

/-- Exact attainment of Fisher information by `pointEstimatorLambda` on the Bernoulli model. -/
theorem pointEstimatorLambda_bernoulliIndicator {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    pointEstimatorLambda bernoulliParamMeasure bernoulliIndicator θ =
      (fisherInfo bernoulliParamMeasure θ).toReal := by
  have hev : (fun t ↦ ∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure t)) =ᶠ[𝓝 θ] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact integral_bernoulliIndicator_bernoulliParamMeasure ht.1.le
  rw [pointEstimatorLambda_def, hev.deriv_eq, deriv_id, one_pow,
    variance_bernoulliIndicator_bernoulliParamMeasure ⟨hθ.1.le, hθ.2.le⟩,
    fisherInfo_bernoulliParamMeasure hθ,
    ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))).le]

/-- Unit $\Lambda$-efficiency of `bernoulliIndicator` on $(0, 1)$. -/
theorem pointEstimatorLambdaEff_bernoulliIndicator {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    pointEstimatorLambdaEff bernoulliParamMeasure bernoulliIndicator θ = 1 := by
  have hfi : 0 < (fisherInfo bernoulliParamMeasure θ).toReal := by
    rw [fisherInfo_bernoulliParamMeasure hθ,
      ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))).le]
    exact one_div_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))
  rw [pointEstimatorLambdaEff_def, pointEstimatorLambda_bernoulliIndicator hθ, div_self hfi.ne']

/-- Score attainment of generalized scalar $\Lambda$-information for `bernoulliScoreFun` on
$(0, 1)$. -/
theorem genEstimatorLambda_bernoulliScoreFun {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    genEstimatorLambda bernoulliParamMeasure bernoulliScoreFun θ =
      (fisherInfo bernoulliParamMeasure θ).toReal := by
  have hB := hasScoreAt_bernoulliParamMeasure hθ
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hI : 0 < (fisherInfo bernoulliParamMeasure θ).toReal := by
    rw [fisherInfo_bernoulliParamMeasure hθ,
      ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos hθ.1 h1m)).le]
    exact one_div_pos.mpr (mul_pos hθ.1 h1m)
  have hd_true : deriv (fun s ↦ bernoulliScoreFun s true) θ = -θ ^ (-2 : ℤ) := by
    simp_rw [bernoulliScoreFun_true]
    rw [deriv_inv, zpow_neg, zpow_two, ← sq]
  have hd_false : deriv (fun s ↦ bernoulliScoreFun s false) θ = -(1 - θ) ^ (-2 : ℤ) := by
    simp_rw [bernoulliScoreFun_false]
    have hd1 := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ))
    have hd := ((hd1.inv h1m.ne').neg).deriv
    have hd' : deriv (fun s : ℝ ↦ -(1 - s)⁻¹) θ = -(-(-1 : ℝ) / (1 - θ) ^ 2) := by
      rw [show (fun s : ℝ ↦ -(1 - s)⁻¹) = -(((fun _ : ℝ ↦ (1 : ℝ)) - id)⁻¹) from rfl]
      simpa using hd
    rw [hd', zpow_neg, zpow_two]; ring
  have hint : ∫ b, deriv (fun s ↦ bernoulliScoreFun s b) θ ∂(bernoulliParamMeasure θ) =
      -variance (bernoulliScore θ) (bernoulliParamMeasure θ) := by
    rw [← hB.toReal_fisherInfo_eq_variance, fisherInfo_bernoulliParamMeasure hθ,
      ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos hθ.1 h1m)).le,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, hd_true, hd_false]
    simp only [smul_eq_mul, Measure.real, bernoulliParamMeasure_singleton_true,
      bernoulliParamMeasure_singleton_false, ENNReal.toReal_ofReal hθ.1.le,
      ENNReal.toReal_ofReal h1m.le, zpow_neg, zpow_two]
    field_simp [hθ.1.ne', h1m.ne']; ring
  exact hB.genEstimatorLambda_eq_fisherInfo_of_score hI (coeFn_bernoulliScore θ).symm hint

/-- Unit generalized $\Lambda$-efficiency of `bernoulliScoreFun` on $(0, 1)$. -/
theorem genEstimatorLambdaEff_bernoulliScoreFun {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    genEstimatorLambdaEff bernoulliParamMeasure bernoulliScoreFun θ = 1 := by
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hI : 0 < (fisherInfo bernoulliParamMeasure θ).toReal := by
    rw [fisherInfo_bernoulliParamMeasure hθ,
      ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos hθ.1 h1m)).le]
    exact one_div_pos.mpr (mul_pos hθ.1 h1m)
  rw [genEstimatorLambdaEff_def, genEstimatorLambda_bernoulliScoreFun hθ, div_self hI.ne']

/-- Concrete witness on `Bool × Bool` of strict scalar $\Lambda$-information loss. -/
theorem exists_pointEstimatorLambda_lt_fisherInfo_bool_prod :
    ∃ (P : ℝ → Measure (Bool × Bool)) (θ : ℝ) (T : Bool × Bool → ℝ),
      (∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u) ∧ 0 < pointEstimatorLambda P T θ ∧
      pointEstimatorLambda P T θ < (fisherInfo P θ).toReal ∧
      pointEstimatorLambdaEff P T θ < 1 := by
  let P : ℝ → Measure (Bool × Bool) :=
    fun t ↦ (bernoulliParamMeasure t).prod (bernoulliParamMeasure t)
  let T : Bool × Bool → ℝ := fun p ↦ if p.1 && p.2 then 1 else 0
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hB := hasScoreAt_bernoulliParamMeasure hmem
  have hP : HasScoreAt P (1 / 2) _ := hB.prod hB
  have hev : (fun t ↦ ∫ p, T p ∂(P t)) =ᶠ[𝓝 (1 / 2 : ℝ)] fun t ↦ t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    have : IsProbabilityMeasure (bernoulliParamMeasure t) :=
      isProbabilityMeasure_bernoulliParamMeasure ⟨ht.1.le, ht.2.le⟩
    have hsp : ∀ p : Bool × Bool, T p = bernoulliIndicator p.1 * bernoulliIndicator p.2 :=
      fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> simp [T]
    simp_rw [hsp]; rw [integral_prod_mul bernoulliIndicator bernoulliIndicator,
      integral_bernoulliIndicator_bernoulliParamMeasure ht.1.le, sq]
  have hderiv : deriv (fun t ↦ ∫ p, T p ∂(P t)) (1 / 2) = 1 := by
    have hd : deriv (fun t : ℝ ↦ t ^ 2) (1 / 2) = 1 := by
      rw [show (fun t : ℝ ↦ t ^ 2) = id ^ 2 from rfl]
      simp
    rw [hev.deriv_eq, hd]
  have hvar : variance T (P (1 / 2)) = 3 / 16 := by
    have : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2)) :=
      isProbabilityMeasure_bernoulliParamMeasure ⟨hmem.1.le, hmem.2.le⟩
    rw [variance_eq_sub MemLp.of_discrete]
    have hsq : ∀ p : Bool × Bool, T p ^ 2 = T p := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> simp [T]
    change (∫ p, T p ^ 2 ∂(P (1 / 2))) - (∫ p, T p ∂(P (1 / 2))) ^ 2 = 3 / 16
    simp_rw [hsq]; rw [show ∫ p, T p ∂(P (1 / 2)) = (1 / 2 : ℝ) ^ 2 from hev.self_of_nhds]; norm_num
  have hfi : (fisherInfo P (1 / 2)).toReal = 8 := by
    rw [hB.fisherInfo_prod hB, fisherInfo_bernoulliParamMeasure hmem,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨P, 1 / 2, T, ⟨_, hP⟩, ?_, ?_, ?_⟩
  · rw [pointEstimatorLambda_def, hderiv, hvar]; norm_num
  · rw [pointEstimatorLambda_def, hderiv, hvar, hfi]; norm_num
  · rw [pointEstimatorLambdaEff_def, pointEstimatorLambda_def, hderiv, hvar, hfi]; norm_num

end ScalarWitnesses

end InformationTheory
