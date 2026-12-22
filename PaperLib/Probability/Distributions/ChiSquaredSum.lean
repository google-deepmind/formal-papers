module

public import PaperLib.Probability.Distributions.FisherBingham
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Linear Combinations of Scaled Noncentral Chi-Squared Distributions

This module develops the probability theory of positive linear combinations of independent
noncentral chi-squared random variables, together with their Laplace transforms, Gaussian
quadratic-form representation, continuous Lebesgue probability densities, and Fisher–Bingham
integral representation:

1. **Scaled noncentral chi-squared laws and linear combinations (`scaledNoncentralChiSqMeasure`,
   `chiSquaredLinCombMeasure`)**: pushforward measures `c * X` for `X ~ χ²_k(l)` and finite
   convolution sums `∑ i, c i * X_i` with `X_i ~ χ²_{k i}(l i)`, probability normalization,
   almost-sure nonnegativity, scaling invariance, additivity over disjoint index unions
   (`Sum.elim`), exponential integrability, and closed-form Laplace transforms.
2. **Gaussian quadratic-form equivalence and Lebesgue density (`chiSquaredLinCombPDFReal`,
   `chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian`, `chiSquaredLinCombMeasure_eq_withDensity`,
   `chiSquaredLinCombPDFReal_eq_fisherBinghamConst`)**: for positive scale weights `c i > 0`,
   integer degrees `n i > 0`, and noncentralities `l i : ℝ≥0`, the linear combination
   `∑ i, c i * χ²_{n i}(l i)` coincides with the law of `‖Y‖ ^ 2` for a diagonal
   positive-definite multivariate Gaussian vector `Y` on `EuclideanSpace ℝ (Σ i : ι, Fin (n i))`,
   admits a continuous Lebesgue PDF on `(0, ∞)`, expresses its density explicitly via
   `ProbabilityTheory.fisherBinghamConst`, and specializes cleanly to the inverse-precision
   Fisher–Bingham `(θ, γ)` parameterization `c i = (2 * θ i)⁻¹`, `l i = γ i ^ 2 / (2 * θ i)`.
3. **Exponential special case (`chiSquaredLinCombPDFReal_fin_one_two_zero`,
   `chiSquaredLinCombMeasure_fin_one_two_zero`)**: the single-component degree-two central case
   reduces to the exponential distribution `expMeasure (2 * c)⁻¹` and its density
   `(2 * c)⁻¹ * Real.exp (-(2 * c)⁻¹ * s)`.

## Main declarations

* `PaperLib.ProbabilityTheory.scaledNoncentralChiSqMeasure`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure`
* `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_map_const_mul`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_sum_elim`,
  `PaperLib.ProbabilityTheory.integrable_exp_neg_mul_chiSquaredLinCombMeasure`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_chiSquaredLinCombMeasure`
* `PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal`,
  `PaperLib.ProbabilityTheory.continuousOn_chiSquaredLinCombPDFReal_Ioi`,
  `PaperLib.ProbabilityTheory.measurable_chiSquaredLinCombPDFReal`
* `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_eq_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_of_hasLaw_chiSquaredLinCombMeasure`,
  `PaperLib.ProbabilityTheory.integral_chiSquaredLinCombPDFReal_eq_one`,
  `PaperLib.ProbabilityTheory.integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_eq_fisherBinghamConst`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_precision_eq_fisherBinghamConst`
* `PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_fin_one_two_zero`,
  `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_fin_one_two_zero`

## References

* J. P. Imhof, "Computing the distribution of quadratic forms in normal variables",
  *Biometrika* 48 (1961), 419–426.
* A. M. Mathai and S. B. Provost, *Quadratic Forms in Random Variables: Theory and Applications*,
  Marcel Dekker, 1992, Chapter 4.
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  second edition, Wiley, 1995, Chapter 29.
* Alfred Kume, Tomonari Sei, Andrew T. A. Wood, *A branch cut approach to the probability
  density and distribution functions of a linear combination of central and non-central
  Chi-square random variables*, arXiv:2305.07434 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scaled Noncentral Chi-Squared Measures and Linear Combinations -/

section ScaledAndLinComb

/-- Distribution of `c * X` where `X ~ noncentralChiSquaredMeasure k l`. -/
def scaledNoncentralChiSqMeasure (c k : ℝ) (l : ℝ≥0) : Measure ℝ :=
  (TauCeti.Probability.noncentralChiSquaredMeasure k l).map (c * ·)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.scaledNoncentralChiSqMeasure`. -/
theorem scaledNoncentralChiSqMeasure_def (c k : ℝ) (l : ℝ≥0) :
    scaledNoncentralChiSqMeasure c k l =
      (TauCeti.Probability.noncentralChiSquaredMeasure k l).map (c * ·) := by
  rw [scaledNoncentralChiSqMeasure]

private lemma isFiniteMeasure_noncentralChiSquaredMeasure (k : ℝ) (l : ℝ≥0) :
    IsFiniteMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) := by
  by_cases hk : 0 ≤ k
  · have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk l
    infer_instance
  · rw [TauCeti.Probability.noncentralChiSquaredMeasure_of_neg (lt_of_not_ge hk)]
    infer_instance

private lemma isFiniteMeasure_scaledNoncentralChiSqMeasure (c k : ℝ) (l : ℝ≥0) :
    IsFiniteMeasure (scaledNoncentralChiSqMeasure c k l) := by
  have : IsFiniteMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
    isFiniteMeasure_noncentralChiSquaredMeasure k l
  rw [scaledNoncentralChiSqMeasure_def]
  infer_instance

/-- For nonnegative degree `k`, `scaledNoncentralChiSqMeasure c k l` is a probability measure. -/
theorem isProbabilityMeasure_scaledNoncentralChiSqMeasure (c : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (l : ℝ≥0) : IsProbabilityMeasure (scaledNoncentralChiSqMeasure c k l) := by
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  rw [scaledNoncentralChiSqMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma ae_nonneg_map {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h : ∀ᵐ x ∂μ, 0 ≤ f x) : ∀ᵐ y ∂μ.map f, 0 ≤ y := by
  have hset : MeasurableSet {x : ℝ | ¬ 0 ≤ x} :=
    (measurableSet_le measurable_const measurable_id).compl
  rw [ae_iff, Measure.map_apply hf hset]
  exact ae_iff.mp h

/-- For `0 ≤ c` and `0 ≤ k`, `scaledNoncentralChiSqMeasure c k l` is almost surely nonnegative. -/
theorem ae_nonneg_scaledNoncentralChiSqMeasure {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (l : ℝ≥0) :
    ∀ᵐ x ∂scaledNoncentralChiSqMeasure c k l, 0 ≤ x := by
  rw [scaledNoncentralChiSqMeasure_def]
  refine ae_nonneg_map (by fun_prop) ?_
  have hnn : ∀ᵐ x ∂TauCeti.Probability.noncentralChiSquaredMeasure k l, 0 ≤ x := by
    rw [TauCeti.Probability.noncentralChiSquaredMeasure_eq_sum hk]
    exact Measure.ae_sum_iff.2 fun _ ↦
      Measure.ae_smul_measure (TauCeti.Probability.ae_nonneg_chiSquaredMeasure _) _
  filter_upwards [hnn] with x hx
  exact mul_nonneg hc hx

/-- Scaling `scaledNoncentralChiSqMeasure c k l` by `s` multiplies the scale parameter by `s`. -/
@[simp]
theorem scaledNoncentralChiSqMeasure_map_const_mul (c k : ℝ) (l : ℝ≥0) (s : ℝ) :
    (scaledNoncentralChiSqMeasure c k l).map (s * ·) =
      scaledNoncentralChiSqMeasure (s * c) k l := by
  rw [scaledNoncentralChiSqMeasure_def, scaledNoncentralChiSqMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [mul_assoc]

/-- Exponential integrability of `Real.exp (-t * x)` under `scaledNoncentralChiSqMeasure c k l`
for `0 < c`, `0 ≤ k`, and `-(2 * c)⁻¹ < t`. -/
theorem integrable_exp_neg_mul_scaledNoncentralChiSqMeasure {c k t : ℝ} (hc : 0 < c)
    (hk : 0 ≤ k) (l : ℝ≥0) (ht : -(2 * c)⁻¹ < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (scaledNoncentralChiSqMeasure c k l) := by
  have hc2 : 0 < 2 * c := by positivity
  have hmul : -1 < 2 * c * t := by
    have h := mul_lt_mul_of_pos_left ht hc2
    rwa [mul_neg, mul_inv_cancel₀ hc2.ne'] at h
  have htc : -t * c < 2⁻¹ := by linarith
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hmgf := TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hk l htc
  have hpos : 0 < mgf id (TauCeti.Probability.noncentralChiSquaredMeasure k l) (-t * c) := by
    rw [hmgf]
    have h1 : 0 < 1 - 2 * (-t * c) := by linarith
    positivity
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-t * c) * x))
      (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
    mgf_pos_iff.mp hpos
  rw [scaledNoncentralChiSqMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  ring_nf

/-- Laplace transform of `scaledNoncentralChiSqMeasure c k l` for `0 < c`, `0 ≤ k`, and
`-(2 * c)⁻¹ < t`. -/
theorem integral_exp_neg_mul_scaledNoncentralChiSqMeasure {c k t : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (l : ℝ≥0) (ht : -(2 * c)⁻¹ < t) :
    ∫ x : ℝ, Real.exp (-t * x) ∂scaledNoncentralChiSqMeasure c k l =
      (1 + 2 * c * t) ^ (-(k / 2)) * Real.exp (-((l : ℝ) * c * t) / (1 + 2 * c * t)) := by
  have hc2 : 0 < 2 * c := by positivity
  have hmul : -1 < 2 * c * t := by
    have h := mul_lt_mul_of_pos_left ht hc2
    rwa [mul_neg, mul_inv_cancel₀ hc2.ne'] at h
  have htc : -t * c < 2⁻¹ := by linarith
  have hmgf := TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hk l htc
  simp only [mgf, id_eq] at hmgf
  rw [scaledNoncentralChiSqMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ ↦ Real.exp (-t * (c * x))) =
      fun x : ℝ ↦ Real.exp ((-t * c) * x) := by
    funext x
    ring_nf
  rw [heq, hmgf]
  have hden : 1 - 2 * (-t * c) = 1 + 2 * c * t := by ring
  rw [hden]
  congr 2
  ring

/-- Distribution of the weighted sum `∑ i, c i * X_i` where `X_i` are independent noncentral
chi-squared random variables with degrees `k i` and noncentralities `l i`. -/
def chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] (c k : ι → ℝ) (l : ι → ℝ≥0) :
    Measure ℝ :=
  (Measure.pi fun i : ι ↦ scaledNoncentralChiSqMeasure (c i) (k i) (l i)).map
    fun x ↦ ∑ i : ι, x i

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure`. -/
theorem chiSquaredLinCombMeasure_def {ι : Type*} [Fintype ι] (c k : ι → ℝ) (l : ι → ℝ≥0) :
    chiSquaredLinCombMeasure c k l =
      (Measure.pi fun i : ι ↦ scaledNoncentralChiSqMeasure (c i) (k i) (l i)).map
        fun x ↦ ∑ i : ι, x i := by
  rw [chiSquaredLinCombMeasure]

/-- For nonnegative degrees `k i`, `chiSquaredLinCombMeasure c k l` is a probability measure. -/
theorem isProbabilityMeasure_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0) :
    IsProbabilityMeasure (chiSquaredLinCombMeasure c k l) := by
  have : ∀ i : ι, IsProbabilityMeasure (scaledNoncentralChiSqMeasure (c i) (k i) (l i)) :=
    fun i ↦ isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (hk i) (l i)
  rw [chiSquaredLinCombMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For nonnegative weights `c i` and nonnegative degrees `k i`,
`chiSquaredLinCombMeasure c k l` is almost surely nonnegative. -/
theorem ae_nonneg_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] {c k : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0) :
    ∀ᵐ x ∂chiSquaredLinCombMeasure c k l, 0 ≤ x := by
  have : ∀ i : ι, IsProbabilityMeasure (scaledNoncentralChiSqMeasure (c i) (k i) (l i)) :=
    fun i ↦ isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (hk i) (l i)
  rw [chiSquaredLinCombMeasure_def]
  refine ae_nonneg_map (by fun_prop) ?_
  have hcoord : ∀ i : ι, ∀ᵐ x : ι → ℝ
      ∂(Measure.pi fun j : ι ↦ scaledNoncentralChiSqMeasure (c j) (k j) (l j)), 0 ≤ x i :=
    fun i ↦
      Measure.tendsto_eval_ae_ae.eventually
        (ae_nonneg_scaledNoncentralChiSqMeasure (hc i) (hk i) (l i))
  filter_upwards [Filter.eventually_all.2 hcoord] with x hx
  exact Finset.sum_nonneg fun i _ ↦ hx i

/-- Scaling `chiSquaredLinCombMeasure c k l` by `s` multiplies the scale weights `c` by `s`. -/
@[simp]
theorem chiSquaredLinCombMeasure_map_const_mul {ι : Type*} [Fintype ι] (c k : ι → ℝ)
    (l : ι → ℝ≥0) (s : ℝ) :
    (chiSquaredLinCombMeasure c k l).map (s * ·) =
      chiSquaredLinCombMeasure (fun i ↦ s * c i) k l := by
  rw [chiSquaredLinCombMeasure_def, chiSquaredLinCombMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((s * ·) ∘ fun x : ι → ℝ ↦ ∑ i : ι, x i) =
      (fun y : ι → ℝ ↦ ∑ i : ι, y i) ∘ (fun (x : ι → ℝ) i ↦ s * x i) := by
    funext x
    simp [Finset.mul_sum]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have : ∀ i : ι, SigmaFinite ((scaledNoncentralChiSqMeasure (c i) (k i) (l i)).map (s * ·)) :=
    fun i ↦ by
      rw [scaledNoncentralChiSqMeasure_map_const_mul]
      have : IsFiniteMeasure (scaledNoncentralChiSqMeasure (s * c i) (k i) (l i)) :=
        isFiniteMeasure_scaledNoncentralChiSqMeasure _ _ _
      infer_instance
  rw [Measure.pi_map_pi fun i ↦ (measurable_const_mul s).aemeasurable]
  congr 1
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  exact scaledNoncentralChiSqMeasure_map_const_mul (c i) (k i) (l i) s

/-- Exponential integrability of `Real.exp (-t * x)` under `chiSquaredLinCombMeasure c k l` for
`∀ i, 0 < c i` and `∀ i, -(2 * c i)⁻¹ < t`. -/
theorem integrable_exp_neg_mul_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι]
    {c k : ι → ℝ} (hc : ∀ i, 0 < c i) (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0)
    {t : ℝ} (ht : ∀ i, -(2 * c i)⁻¹ < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (chiSquaredLinCombMeasure c k l) := by
  have : ∀ i : ι, IsProbabilityMeasure (scaledNoncentralChiSqMeasure (c i) (k i) (l i)) :=
    fun i ↦ isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (hk i) (l i)
  have hprod : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, Real.exp (-t * x i))
      (Measure.pi fun i : ι ↦ scaledNoncentralChiSqMeasure (c i) (k i) (l i)) :=
    MeasureTheory.Integrable.fintype_prod
      (μ := fun i : ι ↦ scaledNoncentralChiSqMeasure (c i) (k i) (l i))
      (f := fun (_ : ι) (x : ℝ) ↦ Real.exp (-t * x)) fun i ↦
        integrable_exp_neg_mul_scaledNoncentralChiSqMeasure (hc i) (hk i) (l i) (ht i)
  rw [chiSquaredLinCombMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.mul_sum, Real.exp_sum]

/-- Closed-form Laplace transform of `chiSquaredLinCombMeasure c k l` for `∀ i, 0 < c i` and
`∀ i, -(2 * c i)⁻¹ < t`. -/
theorem integral_exp_neg_mul_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι]
    {c k : ι → ℝ} (hc : ∀ i, 0 < c i) (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0)
    {t : ℝ} (ht : ∀ i, -(2 * c i)⁻¹ < t) :
    ∫ x : ℝ, Real.exp (-t * x) ∂chiSquaredLinCombMeasure c k l =
      ∏ i : ι, (1 + 2 * c i * t) ^ (-(k i / 2)) *
        Real.exp (-((l i : ℝ) * c i * t) / (1 + 2 * c i * t)) := by
  have : ∀ i : ι, IsProbabilityMeasure (scaledNoncentralChiSqMeasure (c i) (k i) (l i)) :=
    fun i ↦ isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (hk i) (l i)
  rw [chiSquaredLinCombMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun x : ι → ℝ ↦ Real.exp (-t * ∑ i : ι, x i)) =
      fun x : ι → ℝ ↦ ∏ i : ι, Real.exp (-t * x i) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : ι ↦ ℝ)
    (fun i x ↦ Real.exp (-t * x))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact integral_exp_neg_mul_scaledNoncentralChiSqMeasure (hc i) (hk i) (l i) (ht i)

private lemma ext_of_ae_nonneg_of_forall_integral_exp_neg_natCast_mul_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ n : ℕ, ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂μ =
      ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂ν) :
    μ = ν := by
  have hmap : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    have : IsFiniteMeasure (μ.map Real.toNNReal) := inferInstance
    have : IsFiniteMeasure (ν.map Real.toNNReal) := inferInstance
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    have hL : ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂(μ.map Real.toNNReal) =
        ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂μ := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae ?_
      filter_upwards [hμ] with x hx
      simp [Real.coe_toNNReal x hx]
    have hR : ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂(ν.map Real.toNNReal) =
        ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂ν := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae ?_
      filter_upwards [hν] with x hx
      simp [Real.coe_toNNReal x hx]
    rw [hL, hR, h n]
  have hcoe := congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hmap
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hcoe
  have hμid : μ.map (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) = μ := by
    have hid : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[μ] id := by
      filter_upwards [hμ] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hid, Measure.map_id]
  have hνid : ν.map (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) = ν := by
    have hid : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[ν] id := by
      filter_upwards [hν] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hid, Measure.map_id]
  rwa [hμid, hνid] at hcoe

/-- Disjoint-sum additivity of `chiSquaredLinCombMeasure` as measure convolution. -/
theorem chiSquaredLinCombMeasure_sum_elim {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c₁ k₁ : ι → ℝ} (hc₁ : ∀ i, 0 < c₁ i) (hk₁ : ∀ i, 0 ≤ k₁ i) (l₁ : ι → ℝ≥0)
    {c₂ k₂ : κ → ℝ} (hc₂ : ∀ j, 0 < c₂ j) (hk₂ : ∀ j, 0 ≤ k₂ j) (l₂ : κ → ℝ≥0) :
    chiSquaredLinCombMeasure (Sum.elim c₁ c₂) (Sum.elim k₁ k₂) (Sum.elim l₁ l₂) =
      chiSquaredLinCombMeasure c₁ k₁ l₁ ∗ chiSquaredLinCombMeasure c₂ k₂ l₂ := by
  have hcs : ∀ p : ι ⊕ κ, 0 < Sum.elim c₁ c₂ p := Sum.rec hc₁ hc₂
  have hks : ∀ p : ι ⊕ κ, 0 ≤ Sum.elim k₁ k₂ p := Sum.rec hk₁ hk₂
  have hprobL : IsProbabilityMeasure
      (chiSquaredLinCombMeasure (Sum.elim c₁ c₂) (Sum.elim k₁ k₂) (Sum.elim l₁ l₂)) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure _ hks _
  have hprob1 : IsProbabilityMeasure (chiSquaredLinCombMeasure c₁ k₁ l₁) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure _ hk₁ _
  have hprob2 : IsProbabilityMeasure (chiSquaredLinCombMeasure c₂ k₂ l₂) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure _ hk₂ _
  have hae1 : ∀ᵐ x ∂chiSquaredLinCombMeasure c₁ k₁ l₁, 0 ≤ x :=
    ae_nonneg_chiSquaredLinCombMeasure (fun i ↦ (hc₁ i).le) hk₁ l₁
  have hae2 : ∀ᵐ y ∂chiSquaredLinCombMeasure c₂ k₂ l₂, 0 ≤ y :=
    ae_nonneg_chiSquaredLinCombMeasure (fun j ↦ (hc₂ j).le) hk₂ l₂
  have haeL : ∀ᵐ z ∂chiSquaredLinCombMeasure (Sum.elim c₁ c₂) (Sum.elim k₁ k₂)
      (Sum.elim l₁ l₂), 0 ≤ z :=
    ae_nonneg_chiSquaredLinCombMeasure (fun p ↦ (hcs p).le) hks _
  have haeR : ∀ᵐ z ∂(chiSquaredLinCombMeasure c₁ k₁ l₁ ∗
      chiSquaredLinCombMeasure c₂ k₂ l₂), 0 ≤ z := by
    rw [Measure.conv]
    refine ae_nonneg_map (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1,
      Measure.quasiMeasurePreserving_snd.ae hae2] with p hp1 hp2
    exact add_nonneg hp1 hp2
  refine ext_of_ae_nonneg_of_forall_integral_exp_neg_natCast_mul_eq haeL haeR fun n ↦ ?_
  have hn1 : ∀ i, -(2 * c₁ i)⁻¹ < (n : ℝ) := fun i ↦
    lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr (mul_pos two_pos (hc₁ i)))) (Nat.cast_nonneg n)
  have hn2 : ∀ j, -(2 * c₂ j)⁻¹ < (n : ℝ) := fun j ↦
    lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr (mul_pos two_pos (hc₂ j)))) (Nat.cast_nonneg n)
  have hns : ∀ p, -(2 * Sum.elim c₁ c₂ p)⁻¹ < (n : ℝ) := Sum.rec hn1 hn2
  rw [integral_exp_neg_mul_chiSquaredLinCombMeasure hcs hks _ hns, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun p : ℝ × ℝ ↦ Real.exp (-(n : ℝ) * (p.1 + p.2))) =
      fun p : ℝ × ℝ ↦ Real.exp (-(n : ℝ) * p.1) * Real.exp (-(n : ℝ) * p.2) := by
    funext p
    rw [mul_add, Real.exp_add]
  rw [hexp, MeasureTheory.integral_prod_mul (fun x ↦ Real.exp (-(n : ℝ) * x))
    (fun y ↦ Real.exp (-(n : ℝ) * y)),
    integral_exp_neg_mul_chiSquaredLinCombMeasure hc₁ hk₁ l₁ hn1,
    integral_exp_neg_mul_chiSquaredLinCombMeasure hc₂ hk₂ l₂ hn2]

end ScaledAndLinComb

/-! ### 2. Gaussian Quadratic-Form Equivalence and Continuous Lebesgue Density -/

section DensityAndGaussian

/-- Real-valued Lebesgue probability density of the linear combination `∑ i, c i * X_i` with
`X_i ~ χ²_{n i}(l i)`, defined via the polar Gaussian squared-norm density
`gaussianNormSqPDFReal` on `Σ i : ι, Fin (n i)` and vanishing outside
`Nonempty ι ∧ (∀ i, 0 < c i) ∧ (∀ i, 0 < n i) ∧ 0 < s`. -/
def chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ)
    (l : ι → ℝ≥0) (s : ℝ) : ℝ := by
  classical
  exact if Nonempty ι ∧ (∀ i, 0 < c i) ∧ (∀ i, 0 < n i) ∧ 0 < s then
    gaussianNormSqPDFReal
      (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹)
      (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
        Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ)))
      s
  else 0

/-- On its positive support (`Nonempty ι`, `∀ i, 0 < c i`, `∀ i, 0 < n i`, `0 < s`),
`chiSquaredLinCombPDFReal` reduces directly to `gaussianNormSqPDFReal`. -/
@[simp]
theorem chiSquaredLinCombPDFReal_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0)
    {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal c n l s =
      gaussianNormSqPDFReal
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹)
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
          Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ)))
        s := by
  classical
  rw [chiSquaredLinCombPDFReal]
  split_ifs with h
  · convert rfl
  · exact absurd ⟨‹Nonempty ι›, hc, hn, hs⟩ h

/-- Outside its positive support, `chiSquaredLinCombPDFReal` vanishes. -/
theorem chiSquaredLinCombPDFReal_of_not {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ)
    (l : ι → ℝ≥0) {s : ℝ} (h : ¬ (Nonempty ι ∧ (∀ i, 0 < c i) ∧ (∀ i, 0 < n i) ∧ 0 < s)) :
    chiSquaredLinCombPDFReal c n l s = 0 := by
  classical
  rw [chiSquaredLinCombPDFReal]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- `chiSquaredLinCombPDFReal` vanishes for `s ≤ 0`. -/
@[simp]
theorem chiSquaredLinCombPDFReal_of_nonpos {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ)
    (l : ι → ℝ≥0) {s : ℝ} (hs : s ≤ 0) :
    chiSquaredLinCombPDFReal c n l s = 0 :=
  chiSquaredLinCombPDFReal_of_not c n l fun h ↦ not_lt_of_ge hs h.2.2.2

/-- `chiSquaredLinCombPDFReal` is always nonnegative. -/
theorem chiSquaredLinCombPDFReal_nonneg {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ)
    (l : ι → ℝ≥0) (s : ℝ) : 0 ≤ chiSquaredLinCombPDFReal c n l s := by
  classical
  rw [chiSquaredLinCombPDFReal]
  split_ifs with h
  · exact gaussianNormSqPDFReal_nonneg _ _ _
  · exact le_rfl

/-- On its positive support (`Nonempty ι`, `∀ i, 0 < c i`, `∀ i, 0 < n i`, `0 < s`),
`chiSquaredLinCombPDFReal` is strictly positive. -/
theorem chiSquaredLinCombPDFReal_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0)
    {s : ℝ} (hs : 0 < s) : 0 < chiSquaredLinCombPDFReal c n l s := by
  classical
  rw [chiSquaredLinCombPDFReal_of_pos hc hn l hs]
  have hne : Nonempty (Σ i : ι, Fin (n i)) :=
    ⟨⟨Classical.arbitrary ι, ⟨0, hn _⟩⟩⟩
  have hA : (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹).PosDef :=
    Matrix.PosDef.diagonal fun p ↦ inv_pos.mpr (mul_pos two_pos (hc p.1))
  exact gaussianNormSqPDFReal_pos hA _ hs

private lemma chiSquaredLinCombPDFReal_eq_gaussianNormSqPDFReal {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ}
    (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0) (s : ℝ) :
    chiSquaredLinCombPDFReal c n l s =
      gaussianNormSqPDFReal
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹)
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
          Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ)))
        s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [chiSquaredLinCombPDFReal_of_nonpos c n l hs, gaussianNormSqPDFReal_of_nonpos _ _ hs]
  · exact chiSquaredLinCombPDFReal_of_pos hc hn l hs

/-- `chiSquaredLinCombPDFReal c n l` is continuous on `(0, ∞)`. -/
theorem continuousOn_chiSquaredLinCombPDFReal_Ioi {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (n : ι → ℕ) (l : ι → ℝ≥0) : ContinuousOn (chiSquaredLinCombPDFReal c n l) (Ioi 0) := by
  classical
  by_cases h : Nonempty ι ∧ (∀ i, 0 < c i) ∧ (∀ i, 0 < n i)
  · rcases h with ⟨hne, hc, hn⟩
    have hEq : Set.EqOn (chiSquaredLinCombPDFReal c n l)
        (gaussianNormSqPDFReal
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹)
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ))))
        (Ioi 0) :=
      fun s _ ↦ chiSquaredLinCombPDFReal_eq_gaussianNormSqPDFReal hc hn l s
    exact (continuousOn_gaussianNormSqPDFReal_Ioi _ _).congr hEq
  · have hEq : Set.EqOn (chiSquaredLinCombPDFReal c n l) 0 (Ioi 0) := by
      intro s _
      exact chiSquaredLinCombPDFReal_of_not c n l fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    exact continuousOn_const.congr hEq

/-- `chiSquaredLinCombPDFReal c n l` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ)
    (l : ι → ℝ≥0) : Measurable (chiSquaredLinCombPDFReal c n l) := by
  classical
  by_cases h : Nonempty ι ∧ (∀ i, 0 < c i) ∧ (∀ i, 0 < n i)
  · rcases h with ⟨hne, hc, hn⟩
    have hfn : chiSquaredLinCombPDFReal c n l =
        gaussianNormSqPDFReal
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ (2 * c p.1)⁻¹)
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ))) :=
      funext fun s ↦ chiSquaredLinCombPDFReal_eq_gaussianNormSqPDFReal hc hn l s
    rw [hfn]
    exact measurable_gaussianNormSqPDFReal _ _
  · have hfn : chiSquaredLinCombPDFReal c n l = 0 := by
      funext s
      exact chiSquaredLinCombPDFReal_of_not c n l fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [hfn]
    exact measurable_const

/-- Equivalence between a positive linear combination of noncentral chi-squared distributions and
the squared Euclidean norm of a diagonal positive-definite multivariate Gaussian vector. -/
theorem chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0) :
    chiSquaredLinCombMeasure c (fun i ↦ (n i : ℝ)) l =
      (multivariateGaussian
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
          Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ)))
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ c p.1)).map
        fun y ↦ ‖y‖ ^ 2 := by
  let κ := Σ i : ι, Fin (n i)
  let m : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun p : κ ↦ Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ))
  let m₀ : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun p : κ ↦ Real.sqrt ((l p.1 : ℝ) / (n p.1 : ℝ))
  let L : Matrix κ κ ℝ := Matrix.diagonal fun p : κ ↦ Real.sqrt (c p.1)
  have hLm : L.toEuclideanLin m₀ + 0 = m := by
    ext p
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_diagonal, L, m₀, m]
    rw [← Real.sqrt_mul (hc p.1).le, mul_div_assoc]
  have hcov : L * (1 : Matrix κ κ ℝ) * L.transpose = Matrix.diagonal fun p : κ ↦ c p.1 := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [L, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single p]
      · simp [Real.mul_self_sqrt (hc p.1).le]
      · intro r _ hrp
        simp [hrp.symm]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    · simp only [L, Matrix.mul_apply, Matrix.diagonal_apply, hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hpr : p = r
      · subst hpr
        simp [hpq]
      · simp [hpr]
  have hGauss : multivariateGaussian m (Matrix.diagonal fun p : κ ↦ c p.1) =
      (multivariateGaussian m₀ (1 : Matrix κ κ ℝ)).map (fun x ↦ L.toEuclideanLin x + 0) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian m₀ Matrix.PosSemidef.one L 0,
      hLm, hcov]
  have hnorm_sq : ((multivariateGaussian m (Matrix.diagonal fun p : κ ↦ c p.1)).map
      fun y ↦ ‖y‖ ^ 2) =
      chiSquaredLinCombMeasure (fun p : κ ↦ c p.1) (fun _ : κ ↦ 1) (fun p : κ ↦ ‖m₀ p‖₊ ^ 2) := by
    rw [hGauss, TauCeti.Probability.multivariateGaussian_one_eq_map_pi m₀,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun x : κ → ℝ ↦
        ‖L.toEuclideanLin (WithLp.toLp 2 x) + 0‖ ^ 2) =
        (fun z : κ → ℝ ↦ ∑ p : κ, z p) ∘
          fun (x : κ → ℝ) (p : κ) ↦ c p.1 * x p ^ 2 := by
      funext x
      simp only [Function.comp_apply, add_zero]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_diagonal]
      rw [mul_pow, Real.sq_sqrt (hc p.1).le]
    have hcomp' : ((fun y : EuclideanSpace ℝ κ ↦ ‖y‖ ^ 2) ∘
        fun x : EuclideanSpace ℝ κ ↦ L.toEuclideanLin x + 0) ∘ WithLp.toLp 2 =
        (fun z : κ → ℝ ↦ ∑ p : κ, z p) ∘
          fun (x : κ → ℝ) (p : κ) ↦ c p.1 * x p ^ 2 := hcomp
    rw [hcomp', ← Measure.map_map (by fun_prop) (by fun_prop)]
    have : ∀ p : κ, SigmaFinite
        ((gaussianReal (m₀ p) 1).map fun t : ℝ ↦ c p.1 * t ^ 2) := fun p ↦ by
      have : IsProbabilityMeasure
          ((gaussianReal (m₀ p) 1).map fun t : ℝ ↦ c p.1 * t ^ 2) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      infer_instance
    rw [Measure.pi_map_pi (f := fun (p : κ) (t : ℝ) ↦ c p.1 * t ^ 2)
        (fun p ↦ (by fun_prop : Measurable fun t : ℝ ↦ c p.1 * t ^ 2).aemeasurable),
      chiSquaredLinCombMeasure_def]
    congr 1
    refine congrArg Measure.pi (funext fun p ↦ ?_)
    have hsub : (fun t : ℝ ↦ c p.1 * t ^ 2) = (c p.1 * ·) ∘ (· ^ 2) := rfl
    rw [hsub, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.gaussianReal_map_sq_noncentral (m₀ p),
      scaledNoncentralChiSqMeasure_def]
  rw [hnorm_sq]
  have hcκ : ∀ p : κ, 0 < c p.1 := fun p ↦ hc p.1
  have hkκ : ∀ _ : κ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hkι : ∀ i : ι, (0 : ℝ) ≤ (n i : ℝ) := fun i ↦ Nat.cast_nonneg _
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure c (fun i ↦ (n i : ℝ)) l) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure c hkι l
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure (fun p : κ ↦ c p.1)
      (fun _ : κ ↦ 1) (fun p : κ ↦ ‖m₀ p‖₊ ^ 2)) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure _ hkκ _
  refine ext_of_ae_nonneg_of_forall_integral_exp_neg_natCast_mul_eq
    (ae_nonneg_chiSquaredLinCombMeasure (fun i ↦ (hc i).le) hkι l)
    (ae_nonneg_chiSquaredLinCombMeasure (fun p ↦ (hcκ p).le) hkκ _) fun k ↦ ?_
  have hkι_lt : ∀ i : ι, -(2 * c i)⁻¹ < (k : ℝ) := fun i ↦
    lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr (mul_pos two_pos (hc i)))) (Nat.cast_nonneg k)
  have hkκ_lt : ∀ p : κ, -(2 * c p.1)⁻¹ < (k : ℝ) := fun p ↦ hkι_lt p.1
  rw [integral_exp_neg_mul_chiSquaredLinCombMeasure hc hkι l hkι_lt,
    integral_exp_neg_mul_chiSquaredLinCombMeasure hcκ hkκ _ hkκ_lt]
  symm
  rw [Fintype.prod_sigma (fun p : κ ↦ (1 + 2 * c p.1 * k) ^ (-((1 : ℝ) / 2)) *
    Real.exp (-(((‖m₀ p‖₊ ^ 2 : ℝ≥0) : ℝ) * c p.1 * k) / (1 + 2 * c p.1 * k)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∀ j : Fin (n i),
      (1 + 2 * c i * k) ^ (-((1 : ℝ) / 2)) *
        Real.exp (-(((‖m₀ ⟨i, j⟩‖₊ ^ 2 : ℝ≥0) : ℝ) * c i * k) / (1 + 2 * c i * k)) =
      (1 + 2 * c i * k) ^ (-((1 : ℝ) / 2)) *
        Real.exp (-(((l i : ℝ) / (n i : ℝ)) * c i * k) / (1 + 2 * c i * k)) := by
    intro j
    congr 4
    simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, m₀]
    have hsq : Real.sqrt ((l i : ℝ) / (n i : ℝ)) ^ 2 = (l i : ℝ) / (n i : ℝ) :=
      Real.sq_sqrt (div_nonneg (l i).val_nonneg (Nat.cast_nonneg (n i)))
    rw [hsq]
  simp_rw [hconst, Finset.prod_const, Finset.card_fin, mul_pow]
  have hck : 0 ≤ 1 + 2 * c i * k := by positivity [hc i]
  have hp1 : ((1 + 2 * c i * k) ^ (-((1 : ℝ) / 2))) ^ (n i) =
      (1 + 2 * c i * k) ^ (-((n i : ℝ) / 2)) := by
    rw [← Real.rpow_mul_natCast hck]
    congr 1
    ring
  have hp2 : (Real.exp (-(((l i : ℝ) / (n i : ℝ)) * c i * k) / (1 + 2 * c i * k))) ^ (n i) =
      Real.exp (-((l i : ℝ) * c i * k) / (1 + 2 * c i * k)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have hni : (n i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn i)).ne'
    field_simp [hni]
  rw [hp1, hp2]

/-- Density presentation of `chiSquaredLinCombMeasure` with integer degrees `n i > 0`,
positive scale weights `c i > 0`, and noncentralities `l i : ℝ≥0`. -/
theorem chiSquaredLinCombMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0) :
    chiSquaredLinCombMeasure c (fun i ↦ (n i : ℝ)) l =
      volume.withDensity fun s ↦ ENNReal.ofReal (chiSquaredLinCombPDFReal c n l s) := by
  classical
  let κ := Σ i : ι, Fin (n i)
  let A : Matrix κ κ ℝ := Matrix.diagonal fun p : κ ↦ (2 * c p.1)⁻¹
  have hne : Nonempty κ := ⟨⟨Classical.arbitrary ι, ⟨0, hn _⟩⟩⟩
  have hA : A.PosDef := Matrix.PosDef.diagonal fun p ↦ inv_pos.mpr (mul_pos two_pos (hc p.1))
  have hAinv : A⁻¹ = Matrix.diagonal fun p : κ ↦ 2 * c p.1 :=
    Matrix.inv_eq_right_inv (by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [A, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        field_simp [(hc p.1).ne']
      · simp [A, hpq])
  have hcov : (2 : ℝ)⁻¹ • A⁻¹ = Matrix.diagonal fun p : κ ↦ c p.1 := by
    rw [hAinv]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  rw [chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian hc hn l, ← hcov,
    multivariateGaussian_map_norm_sq_eq_withDensity hA]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact congrArg ENNReal.ofReal (chiSquaredLinCombPDFReal_eq_gaussianNormSqPDFReal hc hn l s).symm

/-- A random variable distributed as `chiSquaredLinCombMeasure c n l` with `c i > 0` and
`n i > 0` admits a Lebesgue PDF on `ℝ`. -/
theorem hasPDF_of_hasLaw_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (chiSquaredLinCombMeasure c (fun i ↦ (n i : ℝ)) l) P) :
    HasPDF X P volume := by
  refine HasLaw.hasPDF ?_ (measurable_chiSquaredLinCombPDFReal c n l).ennreal_ofReal.aemeasurable
  rwa [← chiSquaredLinCombMeasure_eq_withDensity hc hn l]

/-- Total integral of `chiSquaredLinCombPDFReal c n l` over `ℝ` equals `1`. -/
theorem integral_chiSquaredLinCombPDFReal_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0) :
    ∫ s : ℝ, chiSquaredLinCombPDFReal c n l s = 1 := by
  have hk : ∀ i : ι, (0 : ℝ) ≤ (n i : ℝ) := fun i ↦ Nat.cast_nonneg _
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure c (fun i ↦ (n i : ℝ)) l) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure c hk l
  have h := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume)
    (measurable_chiSquaredLinCombPDFReal c n l).aemeasurable
    (Filter.Eventually.of_forall fun s ↦ chiSquaredLinCombPDFReal_nonneg c n l s)
    (fun _ : ℝ ↦ (1 : ℝ))
  rw [← chiSquaredLinCombMeasure_eq_withDensity hc hn l] at h
  simpa using h.symm

/-- Laplace transform of `chiSquaredLinCombPDFReal c n l` over `(0, ∞)` for
`∀ i, -(2 * c i)⁻¹ < t`. -/
theorem integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (l : ι → ℝ≥0)
    {t : ℝ} (ht : ∀ i, -(2 * c i)⁻¹ < t) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-t * s) * chiSquaredLinCombPDFReal c n l s =
      ∏ i : ι, (1 + 2 * c i * t) ^ (-((n i : ℝ) / 2)) *
        Real.exp (-((l i : ℝ) * c i * t) / (1 + 2 * c i * t)) := by
  have hzero : ∀ s ∉ Ioi (0 : ℝ),
      Real.exp (-t * s) * chiSquaredLinCombPDFReal c n l s = 0 := by
    intro s hs
    have hsle : s ≤ 0 := not_lt.mp (by simpa [mem_Ioi] using hs)
    simp [chiSquaredLinCombPDFReal_of_nonpos c n l hsle]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hdens := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume)
    (measurable_chiSquaredLinCombPDFReal c n l).aemeasurable
    (Filter.Eventually.of_forall fun s ↦ chiSquaredLinCombPDFReal_nonneg c n l s)
    (fun s : ℝ ↦ Real.exp (-t * s))
  change _ = ∫ x : ℝ, chiSquaredLinCombPDFReal c n l x • Real.exp (-t * x) at hdens
  rw [← chiSquaredLinCombMeasure_eq_withDensity hc hn l] at hdens
  have hcomm : (fun s : ℝ ↦ Real.exp (-t * s) * chiSquaredLinCombPDFReal c n l s) =
      fun s : ℝ ↦ chiSquaredLinCombPDFReal c n l s • Real.exp (-t * s) := by
    funext s
    rw [smul_eq_mul, mul_comm]
  change ∫ s : ℝ, Real.exp (-t * s) * chiSquaredLinCombPDFReal c n l s = _
  rw [hcomm, ← hdens]
  exact integral_exp_neg_mul_chiSquaredLinCombMeasure hc (fun i ↦ Nat.cast_nonneg _) l ht

private lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Explicit expression of `chiSquaredLinCombPDFReal` in terms of `fisherBinghamConst`. -/
theorem chiSquaredLinCombPDFReal_eq_fisherBinghamConst {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (l : ι → ℝ≥0) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal c n l s =
      (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2) *
        (∏ i : ι, (2 * c i) ^ (-((n i : ℝ) / 2))) *
        Real.exp (-(∑ i : ι, (l i : ℝ)) / 2) *
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        fisherBinghamConst
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s / (2 * c p.1))
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt (s * (l p.1 : ℝ) / (c p.1 * (n p.1 : ℝ)))) := by
  let κ := Σ i : ι, Fin (n i)
  let A : Matrix κ κ ℝ := Matrix.diagonal fun p : κ ↦ (2 * c p.1)⁻¹
  let m : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun p : κ ↦ Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ))
  have hne : Nonempty κ := ⟨⟨Classical.arbitrary ι, ⟨0, hn _⟩⟩⟩
  have hA : A.PosDef := Matrix.PosDef.diagonal fun p ↦ inv_pos.mpr (mul_pos two_pos (hc p.1))
  rw [chiSquaredLinCombPDFReal_of_pos hc hn l hs, gaussianNormSqPDFReal_of_pos hA m hs]
  have hcard : (Fintype.card κ : ℝ) = ∑ i : ι, (n i : ℝ) := by
    simp [κ, Fintype.card_sigma, Fintype.card_fin]
  have hdet : Real.sqrt A.det = ∏ i : ι, (2 * c i) ^ (-((n i : ℝ) / 2)) := by
    rw [Matrix.det_diagonal, Fintype.prod_sigma (fun p : κ ↦ (2 * c p.1)⁻¹)]
    have hinner : ∀ i : ι, ∏ _ : Fin (n i), (2 * c i)⁻¹ = ((2 * c i)⁻¹) ^ n i := fun i ↦ by
      simp [Finset.prod_const]
    simp_rw [hinner]
    rw [Real.sqrt_eq_rpow, finset_prod_rpow _ _ _ fun i _ ↦ pow_nonneg
      (inv_nonneg.mpr (mul_pos two_pos (hc i)).le) _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hci2 : 0 ≤ (2 * c i)⁻¹ := inv_nonneg.mpr (mul_pos two_pos (hc i)).le
    rw [← Real.rpow_natCast ((2 * c i)⁻¹) (n i), ← Real.rpow_mul hci2, Real.inv_rpow
      (mul_pos two_pos (hc i)).le, ← Real.rpow_neg (mul_pos two_pos (hc i)).le]
    congr 1
    ring
  have hquad : ⟪m, A.toEuclideanLin m⟫_ℝ = (∑ i : ι, (l i : ℝ)) / 2 := by
    have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self
      (𝕜 := ℝ) (fun p : κ ↦ (2 * c p.1)⁻¹) m
    simp only [RCLike.re_to_real] at hre
    have hre' : ⟪(Matrix.diagonal fun p : κ ↦ (2 * c p.1)⁻¹).toEuclideanLin m, m⟫_ℝ =
        ∑ p : κ, ‖m p‖ ^ 2 * (2 * c p.1)⁻¹ := hre
    rw [real_inner_comm]
    change ⟪(Matrix.diagonal fun p : κ ↦ (2 * c p.1)⁻¹).toEuclideanLin m, m⟫_ℝ =
      (∑ i : ι, (l i : ℝ)) / 2
    rw [hre', Fintype.sum_sigma (fun p : κ ↦ ‖m p‖ ^ 2 * (2 * c p.1)⁻¹), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ j : Fin (n i), ‖m ⟨i, j⟩‖ ^ 2 * (2 * c i)⁻¹ =
        (l i : ℝ) / (2 * (n i : ℝ)) := fun j ↦ by
      simp only [m, Real.norm_eq_abs, sq_abs]
      have hsq : Real.sqrt (c i * (l i : ℝ) / (n i : ℝ)) ^ 2 =
          c i * (l i : ℝ) / (n i : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (hc i).le (l i).val_nonneg) (Nat.cast_nonneg (n i)))
      rw [hsq]
      have hni : (n i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn i)).ne'
      field_simp [(hc i).ne', hni]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hni : (n i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn i)).ne'
    field_simp [hni]
  have hsA : s • A = Matrix.diagonal fun p : κ ↦ s / (2 * c p.1) := by
    ext p q
    by_cases hpq : p = q <;> simp [A, hpq, div_eq_mul_inv]
  have hlin : (2 * Real.sqrt s) • A.toEuclideanLin m =
      WithLp.toLp 2 fun p : κ ↦ Real.sqrt (s * (l p.1 : ℝ) / (c p.1 * (n p.1 : ℝ))) := by
    ext p
    simp only [A, m, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hcp : 0 < c p.1 := hc p.1
    have hnp : 0 < (n p.1 : ℝ) := Nat.cast_pos.mpr (hn p.1)
    have hl : 0 ≤ (l p.1 : ℝ) := (l p.1).val_nonneg
    have h1 : 2 * Real.sqrt s * ((2 * c p.1)⁻¹ *
        Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ))) =
        Real.sqrt (s / c p.1 ^ 2) * Real.sqrt (c p.1 * (l p.1 : ℝ) / (n p.1 : ℝ)) := by
      rw [Real.sqrt_div hs.le, Real.sqrt_sq hcp.le]
      field_simp [hcp.ne']
    rw [h1, ← Real.sqrt_mul (div_nonneg hs.le (sq_nonneg _))]
    congr 1
    field_simp [hcp.ne', hnp.ne']
  rw [hcard, hdet, hquad, hsA, hlin]
  congr 2
  ring

private lemma fisherBinghamConst_diagonal_abs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d w : κ → ℝ) :
    fisherBinghamConst (Matrix.diagonal d) (WithLp.toLp 2 fun p ↦ |w p|) =
      fisherBinghamConst (Matrix.diagonal d) (WithLp.toLp 2 w) := by
  let sgn : κ → ℝ := fun p ↦ if w p < 0 then -1 else 1
  have hsgn_sq : ∀ p, sgn p ^ 2 = 1 := fun p ↦ by
    by_cases h : w p < 0 <;> simp [sgn, h]
  have hsgn_mul : ∀ p, sgn p * w p = |w p| := fun p ↦ by
    by_cases h : w p < 0
    · simp [sgn, h, abs_of_neg h]
    · simp [sgn, h, abs_of_nonneg (not_lt.mp h)]
  let U : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ sgn p * x p
      invFun := fun x ↦ WithLp.toLp 2 fun p ↦ sgn p * x p
      map_add' := fun x y ↦ by
        ext p
        change sgn p * (x p + y p) = sgn p * x p + sgn p * y p
        exact mul_add (sgn p) (x p) (y p)
      map_smul' := fun r x ↦ by
        ext p
        change sgn p * (r * x p) = r * (sgn p * x p)
        exact mul_left_comm (sgn p) r (x p)
      left_inv := fun x ↦ by
        ext p
        change sgn p * (sgn p * x p) = x p
        rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
      right_inv := fun x ↦ by
        ext p
        change sgn p * (sgn p * x p) = x p
        rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change (sgn p * x p) ^ 2 = x p ^ 2
        rw [mul_pow, hsgn_sq, one_mul] }
  have hU : ∀ x : EuclideanSpace ℝ κ,
      ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ =
        ⟪U x, (Matrix.diagonal d).toEuclideanLin (U x)⟫_ℝ := by
    intro x
    have hL := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d x
    have hR := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d (U x)
    simp only [RCLike.re_to_real] at hL hR
    have hL' : ⟪(Matrix.diagonal d).toEuclideanLin x, x⟫_ℝ = ∑ p : κ, ‖x p‖ ^ 2 * d p := hL
    have hR' : ⟪(Matrix.diagonal d).toEuclideanLin (U x), U x⟫_ℝ =
        ∑ p : κ, ‖U x p‖ ^ 2 * d p := hR
    rw [real_inner_comm, hL', real_inner_comm, hR']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ‖x p‖ ^ 2 * d p = ‖sgn p * x p‖ ^ 2 * d p
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, hsgn_sq, one_mul]
  have hsymm : U.symm (WithLp.toLp 2 w) = WithLp.toLp 2 fun p ↦ |w p| := by
    ext p
    change sgn p * w p = |w p|
    exact hsgn_mul p
  rw [← hsymm]
  exact fisherBinghamConst_linearIsometryEquiv U (Matrix.diagonal d) (WithLp.toLp 2 w)
    (Matrix.diagonal d) hU

/-- Inverse-precision Fisher–Bingham specialization of
`chiSquaredLinCombPDFReal_eq_fisherBinghamConst` with scale weights `c i = (2 * θ i)⁻¹` and
noncentralities `l i = γ i ^ 2 / (2 * θ i)`. -/
theorem chiSquaredLinCombPDFReal_precision_eq_fisherBinghamConst {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ}
    (hn : ∀ i, 0 < n i) (γ : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i),
          div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) s =
      (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2) *
        (∏ i : ι, (θ i) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) *
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        fisherBinghamConst
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1)
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) := by
  have hc : ∀ i, 0 < (2 * θ i)⁻¹ := fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))
  let l : ι → ℝ≥0 :=
    fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  change chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n l s = _
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hc hn l hs]
  have hprod : (∏ i : ι, (2 * (2 * θ i)⁻¹) ^ (-((n i : ℝ) / 2))) =
      ∏ i : ι, (θ i) ^ ((n i : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h2 : 2 * (2 * θ i)⁻¹ = (θ i)⁻¹ := by field_simp [(hθ i).ne']
    rw [h2, Real.inv_rpow (hθ i).le, ← Real.rpow_neg (hθ i).le, neg_neg]
  have hsum : -(∑ i : ι, (l i : ℝ)) / 2 = -∑ i : ι, γ i ^ 2 / (4 * θ i) := by
    have hl : ∀ i : ι, (l i : ℝ) = γ i ^ 2 / (2 * θ i) := fun _ ↦ rfl
    simp_rw [hl]
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiag : (fun p : Σ i : ι, Fin (n i) ↦ s / (2 * (2 * θ p.1)⁻¹)) =
      fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1 := by
    funext p
    field_simp [(hθ p.1).ne']
  have hvec : (fun p : Σ i : ι, Fin (n i) ↦
      Real.sqrt (s * (l p.1 : ℝ) / ((2 * θ p.1)⁻¹ * (n p.1 : ℝ)))) =
      fun p : Σ i : ι, Fin (n i) ↦ |Real.sqrt s * γ p.1 / Real.sqrt (n p.1)| := by
    funext p
    have hni : 0 < (n p.1 : ℝ) := Nat.cast_pos.mpr (hn p.1)
    have hl : (l p.1 : ℝ) = γ p.1 ^ 2 / (2 * θ p.1) := rfl
    have hEq : s * (l p.1 : ℝ) / ((2 * θ p.1)⁻¹ * (n p.1 : ℝ)) =
        (Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) ^ 2 := by
      rw [hl, div_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [(hθ p.1).ne', hni.ne']
    rw [hEq, Real.sqrt_sq_eq_abs]
  rw [hprod, hsum, hdiag]
  have hfb : fisherBinghamConst
      (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1)
      (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
        Real.sqrt (s * (l p.1 : ℝ) / ((2 * θ p.1)⁻¹ * (n p.1 : ℝ)))) =
      fisherBinghamConst
        (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1)
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
          Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) := by
    have hveq : (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
        Real.sqrt (s * (l p.1 : ℝ) / ((2 * θ p.1)⁻¹ * (n p.1 : ℝ)))) =
        WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
          |Real.sqrt s * γ p.1 / Real.sqrt (n p.1)| := by
      ext p
      exact congrFun hvec p
    rw [hveq]
    exact fisherBinghamConst_diagonal_abs _ _
  rw [hfb]

end DensityAndGaussian

/-! ### 3. Exponential Special Case -/

section ExponentialSpecialCase

/-- Closed-form exponential density for `p = Fin 1`, `n = ![2]`, `l = 0`, `c > 0`, `s > 0`. -/
theorem chiSquaredLinCombPDFReal_fin_one_two_zero {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    chiSquaredLinCombPDFReal (fun _ : Fin 1 ↦ c) ![2] 0 s =
      (2 * c)⁻¹ * Real.exp (-(2 * c)⁻¹ * s) := by
  have hn : ∀ i : Fin 1, 0 < ![2] i := fun i ↦ by
    fin_cases i
    norm_num
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst (fun _ ↦ hc) hn 0 hs]
  have hsum : (∑ i : Fin 1, ((![2] i : ℕ) : ℝ)) = 2 := by simp
  have hprod : (∏ i : Fin 1, (2 * c) ^ (-(((![2] i : ℕ) : ℝ) / 2))) = (2 * c)⁻¹ := by
    simp [Real.rpow_neg_one]
  have hzero : -(∑ i : Fin 1, ((0 : Fin 1 → ℝ≥0) i : ℝ)) / 2 = 0 := by simp
  have hfb : fisherBinghamConst
      (Matrix.diagonal fun p : Σ i : Fin 1, Fin (![2] i) ↦ s / (2 * c))
      (WithLp.toLp 2 fun p : Σ i : Fin 1, Fin (![2] i) ↦
        Real.sqrt (s * ((0 : Fin 1 → ℝ≥0) p.1 : ℝ) / (c * ((![2] p.1 : ℕ) : ℝ)))) =
      2 * Real.pi * Real.exp (-(s / (2 * c))) := by
    have hdiag : (Matrix.diagonal fun p : Σ i : Fin 1, Fin (![2] i) ↦ s / (2 * c)) =
        (0 : Matrix (Σ i : Fin 1, Fin (![2] i)) (Σ i : Fin 1, Fin (![2] i)) ℝ) +
          (s / (2 * c)) • 1 := by
      ext p q
      by_cases hpq : p = q <;> simp [hpq]
    have hvec : (WithLp.toLp 2 fun p : Σ i : Fin 1, Fin (![2] i) ↦
        Real.sqrt (s * ((0 : Fin 1 → ℝ≥0) p.1 : ℝ) / (c * ((![2] p.1 : ℕ) : ℝ)))) = 0 := by
      ext p
      simp
    rw [hdiag, hvec, ← binghamConst_def, binghamConst_add_smul_one, binghamConst_zero,
      TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace]
    have hcard : Fintype.card (Σ i : Fin 1, Fin (![2] i)) = 2 := by decide
    rw [hcard, ENNReal.toReal_ofReal (by positivity)]
    norm_num
    ring
  rw [hsum, hprod, hzero, hfb]
  norm_num
  rw [Real.rpow_neg_one]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2c : (0 : ℝ) < 2 * c := mul_pos two_pos hc
  field_simp [hpi.ne', h2c.ne']

/-- Single-component degree-two central linear combination reduces to `expMeasure (2 * c)⁻¹`. -/
theorem chiSquaredLinCombMeasure_fin_one_two_zero {c : ℝ} (hc : 0 < c) :
    chiSquaredLinCombMeasure (fun _ : Fin 1 ↦ c) ![2] 0 = expMeasure (2 * c)⁻¹ := by
  rw [chiSquaredLinCombMeasure_def]
  have : IsProbabilityMeasure (scaledNoncentralChiSqMeasure c 2 0) :=
    isProbabilityMeasure_scaledNoncentralChiSqMeasure _ (by norm_num) 0
  have hcongr : (Measure.pi fun i : Fin 1 ↦
      scaledNoncentralChiSqMeasure c (![(2 : ℝ)] i) ((0 : Fin 1 → ℝ≥0) i)) =
      Measure.pi fun _ : Fin 1 ↦ scaledNoncentralChiSqMeasure c 2 0 := by
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    fin_cases i
    rfl
  have hsum : (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, x i) = Function.eval (0 : Fin 1) := by
    funext x
    simp
  rw [hcongr, hsum,
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 ↦ scaledNoncentralChiSqMeasure c 2 0) 0).map_eq,
    scaledNoncentralChiSqMeasure_def,
    TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
    TauCeti.Probability.chiSquaredMeasure_two,
    TauCeti.Probability.expMeasure_map_const_mul hc]
  congr 1
  field_simp [hc.ne']

end ExponentialSpecialCase

end PaperLib.ProbabilityTheory
