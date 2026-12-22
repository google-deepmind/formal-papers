module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Resampling.Bootstrap
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.StrongLaw
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Empirical Moments, Bootstrap Laws of Large Numbers, and Bootstrap Central Limit Theorem

This module builds on `TauCeti.finiteMean`, `TauCeti.covMatrix`,
`TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.Probability.empiricalFiniteMeasure`,
`ProbabilityTheory.bootstrapSampleLaw`, and `ProbabilityTheory.genInvCdf` to formalize:

1. Coordinate projection of `TauCeti.finiteMean ℝ`, exact formulas and positive semidefiniteness for
   `TauCeti.covMatrix` on `TauCeti.Probability.empiricalMeasureOfFintype` and
   `TauCeti.Probability.empiricalFiniteMeasure`, and strong laws of large numbers (almost sure and
   in measure) for pairwise independent identically distributed observations.
2. Conditional bootstrap weak laws of large numbers for `TauCeti.finiteMean ℝ` and empirical
   `TauCeti.covMatrix`, together with the Bickel–Freedman–Singh multivariate, univariate, and
   Studentized bootstrap central limit theorems under finite second moments and general resample
   sizes `r n + 1`.
3. Varying-center strict-Fréchet and $C^1$ stochastic delta method in normed spaces and `ℝ`, plus
   affine rescaling and symmetry identities for `ProbabilityTheory.genInvCdf` and pushforward CDFs.

## Main declarations

- `ProbabilityTheory.finiteMean_apply`,
  `ProbabilityTheory.covMatrix_empiricalMeasureOfFintype_apply`,
  `ProbabilityTheory.covMatrix_empiricalFiniteMeasure_isEmpty`,
  `ProbabilityTheory.covMatrix_empiricalFiniteMeasure_apply`,
  `ProbabilityTheory.posSemidef_covMatrix_empiricalMeasureOfFintype`,
  `ProbabilityTheory.posSemidef_covMatrix_empiricalFiniteMeasure`,
  `ProbabilityTheory.ae_tendsto_finiteMean`, `ProbabilityTheory.tendstoInMeasure_finiteMean`,
  `ProbabilityTheory.ae_tendsto_covMatrix_empiricalMeasureOfFintype`,
  `ProbabilityTheory.tendstoInMeasure_covMatrix_empiricalMeasureOfFintype_apply`: coordinate mean,
  empirical-measure covariance matrix identities, and strong consistency.
- `ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_finiteMean_sub`,
  `ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_finiteMean`,
  `ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_covMatrix`,
  `ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_covMatrix_sub`: conditional bootstrap weak
  consistency of resampled means and empirical covariances for almost every sample path.
- `ProbabilityTheory.ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian` (and
  `_of_pairwise`), `ProbabilityTheory.ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal`
  (and `_of_pairwise`),
  `ProbabilityTheory.ae_tendstoInDistribution_bootstrap_std_finiteMean_gaussianReal`:
  Bickel–Freedman–Singh multivariate, scalar, and Studentized bootstrap central limit theorems.
- `MeasureTheory.tendsto_measureReal_norm_smul_sub_fderiv_ge_of_tendsto`,
  `MeasureTheory.TendstoInDistribution.smul_sub_of_hasStrictFDerivAt`,
  `MeasureTheory.TendstoInDistribution.mul_sub_of_hasStrictDerivAt`,
  `MeasureTheory.TendstoInDistribution.mul_sub_of_hasDerivAt_of_continuousAt`,
  `ProbabilityTheory.IsCdf.genInvCdf_comp_mul_sub`,
  `ProbabilityTheory.IsCdf.genInvCdf_one_sub_eq_neg_of_symm`,
  `ProbabilityTheory.cdf_map_comp_mul_sub`: varying-center stochastic delta method and quantile
  rescaling/symmetry identities.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Empirical Sample Mean, Empirical Covariance, and Strong Consistency -/

section EmpiricalMoments

/-- Coordinate evaluation of `TauCeti.finiteMean ℝ` on `EuclideanSpace ℝ ι`. -/
theorem finiteMean_apply {κ ι : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι) (a : ι) :
    TauCeti.finiteMean ℝ x a = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, x i a := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) a) x Finset.univ

private lemma memLp_id_empiricalMeasureOfFintype {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (p : ℝ≥0∞) (x : κ → E) :
    MemLp (id : E → E) p (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
  let C : ℝ := ∑ i : κ, ‖x i‖
  refine MemLp.of_bound aestronglyMeasurable_id C ?_
  rw [ae_iff]
  have hm : MeasurableSet {z : E | ¬ ‖id z‖ ≤ C} := by
    simpa only [id_eq, not_le] using (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hm]
  have hzero (i : κ) : ({z : E | ¬ ‖id z‖ ≤ C}).indicator (1 : E → ℝ≥0∞) (x i) = 0 := by
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_not, id_eq]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)
  simp_rw [hzero]
  simp

/-- Coordinate entry formula for `TauCeti.covMatrix` of `empiricalMeasureOfFintype x`. -/
theorem covMatrix_empiricalMeasureOfFintype_apply {κ ι : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → EuclideanSpace ℝ ι) (a b : ι) :
    TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ ι)) a b =
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, (x i a - TauCeti.finiteMean ℝ x a) * (x i b - TauCeti.finiteMean ℝ x b) := by
  let μ : Measure (EuclideanSpace ℝ ι) := TauCeti.Probability.empiricalMeasureOfFintype x
  have hm_coord (c : ι) : Measurable (fun z : EuclideanSpace ℝ ι ↦ z c) :=
    (measurable_pi_apply c).comp (measurable_ofLp 2 (ι → ℝ))
  have hcoord (c : ι) : ∫ z : EuclideanSpace ℝ ι, z c ∂μ = TauCeti.finiteMean ℝ x c := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (hm_coord c).stronglyMeasurable,
      finiteMean_apply, smul_eq_mul]
  rw [TauCeti.covMatrix_apply, covariance, hcoord a, hcoord b]
  have hsm_prod : StronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦
      (z a - TauCeti.finiteMean ℝ x a) * (z b - TauCeti.finiteMean ℝ x b)) :=
    (((hm_coord a).sub_const _).mul ((hm_coord b).sub_const _)).stronglyMeasurable
  simpa [μ, smul_eq_mul] using
    TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x) hsm_prod

/-- On an empty index type, the covariance matrix of `empiricalFiniteMeasure x` is `0`. -/
theorem covMatrix_empiricalFiniteMeasure_isEmpty {κ ι : Type*} [Fintype κ] [IsEmpty κ]
    (x : κ → EuclideanSpace ℝ ι) :
    TauCeti.covMatrix
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ ι)) = 0 := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty]
  ext a b
  simp [TauCeti.covMatrix_apply, covariance]

/-- Coordinate entry formula for `TauCeti.covMatrix` of `empiricalFiniteMeasure x` for arbitrary
finite index types `κ` (including empty `κ`). -/
theorem covMatrix_empiricalFiniteMeasure_apply {κ ι : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) (a b : ι) :
    TauCeti.covMatrix
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ ι)) a b =
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, (x i a - TauCeti.finiteMean ℝ x a) * (x i b - TauCeti.finiteMean ℝ x b) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [covMatrix_empiricalFiniteMeasure_isEmpty, Matrix.zero_apply, Fintype.card_eq_zero,
      Nat.cast_zero, inv_zero, zero_mul]
  · have heq :
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ ι)) =
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ ι)) := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    rw [heq]
    exact covMatrix_empiricalMeasureOfFintype_apply x a b

/-- For every nonempty finite sample `x : κ → EuclideanSpace ℝ ι` (`[Finite ι]`),
`TauCeti.covMatrix (empiricalMeasureOfFintype x)` is positive semidefinite. -/
theorem posSemidef_covMatrix_empiricalMeasureOfFintype {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Finite ι] (x : κ → EuclideanSpace ℝ ι) :
    (TauCeti.covMatrix
      (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ ι))).PosSemidef := by
  cases nonempty_fintype ι
  exact TauCeti.posSemidef_covMatrix _ (memLp_id_empiricalMeasureOfFintype 2 x)

/-- For every finite sample `x : κ → EuclideanSpace ℝ ι` (`[Finite ι]`), including `κ` empty,
`TauCeti.covMatrix (empiricalFiniteMeasure x)` is positive semidefinite. -/
theorem posSemidef_covMatrix_empiricalFiniteMeasure {κ ι : Type*} [Fintype κ] [Finite ι]
    (x : κ → EuclideanSpace ℝ ι) :
    (TauCeti.covMatrix
      (TauCeti.Probability.empiricalFiniteMeasure x :
        Measure (EuclideanSpace ℝ ι))).PosSemidef := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [covMatrix_empiricalFiniteMeasure_isEmpty]
    exact Matrix.PosSemidef.zero
  · have heq :
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ ι)) =
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ ι)) := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    rw [heq]
    exact posSemidef_covMatrix_empiricalMeasureOfFintype x

private lemma covMatrix_empiricalMeasureOfFintype_apply_eq_sub {κ ι : Type*} [Fintype κ]
    [Nonempty κ] (x : κ → EuclideanSpace ℝ ι) (a b : ι) :
    TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ ι)) a b =
      ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, x i a * x i b) -
        TauCeti.finiteMean ℝ x a * TauCeti.finiteMean ℝ x b := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [covMatrix_empiricalMeasureOfFintype_apply]
  have hsum : ∑ i : κ, (x i a - TauCeti.finiteMean ℝ x a) * (x i b - TauCeti.finiteMean ℝ x b) =
      (∑ i : κ, x i a * x i b) -
        TauCeti.finiteMean ℝ x b * (∑ i : κ, x i a) -
        TauCeti.finiteMean ℝ x a * (∑ i : κ, x i b) +
        (Fintype.card κ : ℝ) * (TauCeti.finiteMean ℝ x a * TauCeti.finiteMean ℝ x b) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hxa : ∑ i : κ, x i a = (Fintype.card κ : ℝ) * TauCeti.finiteMean ℝ x a := by
    rw [finiteMean_apply, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  have hxb : ∑ i : κ, x i b = (Fintype.card κ : ℝ) * TauCeti.finiteMean ℝ x b := by
    rw [finiteMean_apply, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsum, hxa, hxb]
  field_simp [hcard]
  ring

/-- **Strong consistency of the empirical sample mean**: for pairwise independent, identically
distributed integrable Banach-space random vectors `X`, `TauCeti.finiteMean ℝ` along `Fin (n + 1)`
converges almost surely to `∫ ω', X 0 ω' ∂P`. -/
theorem ae_tendsto_finiteMean {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω → E} (hint : Integrable (X 0) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω))
      atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
  filter_upwards [strong_law_ae X hint hindep hident] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]

/-- **Consistency in measure of the empirical sample mean**: under a probability measure `P`,
pairwise independent identically distributed integrable random vectors satisfy
`TendstoInMeasure P` of `TauCeti.finiteMean ℝ` to the population mean. -/
theorem tendstoInMeasure_finiteMean {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hint : Integrable (X 0) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P (fun n ω ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω))
      atTop (fun _ ↦ ∫ ω', X 0 ω' ∂P) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) (ae_tendsto_finiteMean hint hindep hident)
  simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    ((hident i.val).integrable_iff.mpr hint).aestronglyMeasurable).const_smul
    (((n + 1 : ℕ) : ℝ)⁻¹)

private lemma integrable_coord_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hLp : MemLp X 2 P) (a b : ι) :
    Integrable (fun ω ↦ X ω a * X ω b) P :=
  ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hLp).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hLp)

private lemma covMatrix_map_eq_sub_integral {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} (hLp : MemLp X 2 P)
    (a b : ι) :
    TauCeti.covMatrix (P.map X) a b =
      (∫ ω, X ω a * X ω b ∂P) - (∫ ω, X ω a ∂P) * (∫ ω, X ω b ∂P) := by
  have ha : MemLp (fun ω ↦ X ω a) 2 P := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hLp
  have hb : MemLp (fun ω ↦ X ω b) 2 P := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hLp
  rw [covMatrix_map_apply hLp, covariance_eq_sub ha hb]
  rfl

/-- **Strong consistency of the empirical covariance matrix**: for pairwise independent,
identically distributed `L²` random vectors `X : ℕ → Ω → EuclideanSpace ℝ ι`,
`TauCeti.covMatrix (empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.1 ω))` converges almost
surely to `TauCeti.covMatrix (P.map (X 0))`. -/
theorem ae_tendsto_covMatrix_empiricalMeasureOfFintype {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hLp : MemLp (X 0) 2 P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
          Measure (EuclideanSpace ℝ ι)))
      atTop (𝓝 (TauCeti.covMatrix (P.map (X 0)))) := by
  have hmean := ae_tendsto_finiteMean (hLp.integrable one_le_two) hindep hident
  have hprod : ∀ᵐ ω ∂P, ∀ a b : ι,
      Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), X i.val ω a * X i.val ω b)
        atTop (𝓝 (∫ ω', X 0 ω' a * X 0 ω' b ∂P)) := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦ z a * z b) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) b).measurable)
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul] using
      ae_tendsto_finiteMean (X := fun i ω ↦ X i ω a * X i ω b)
        (integrable_coord_mul hLp a b) (fun i j hij ↦ (hindep hij).comp hmeas hmeas)
        (fun i ↦ (hident i).comp hmeas)
  filter_upwards [hmean, hprod] with ω hω_mean hω_prod
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  simp_rw [covMatrix_empiricalMeasureOfFintype_apply_eq_sub, Fintype.card_fin,
    covMatrix_map_eq_sub_integral hLp a b]
  have hcoord (c : ι) :
      Tendsto (fun n ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω) c)
        atTop (𝓝 (∫ ω', X 0 ω' c ∂P)) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.tendsto _).comp hω_mean
    rwa [← (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm (hLp.integrable one_le_two)] at h1
  exact (hω_prod a b).sub ((hcoord a).mul (hcoord b))

/-- **Consistency in measure of empirical covariance entries**: for pairwise independent,
identically distributed `L²` random vectors `X`, every entry of
`TauCeti.covMatrix (empiricalMeasureOfFintype ...)` converges in `P`-measure to
`TauCeti.covMatrix (P.map (X 0)) a b`. -/
theorem tendstoInMeasure_covMatrix_empiricalMeasureOfFintype_apply {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hLp : MemLp (X 0) 2 P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (a b : ι) :
    TendstoInMeasure P
      (fun n ω ↦ TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
          Measure (EuclideanSpace ℝ ι)) a b)
      atTop (fun _ ↦ TauCeti.covMatrix (P.map (X 0)) a b) := by
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
          Measure (EuclideanSpace ℝ ι)) a b)
      atTop (𝓝 (TauCeti.covMatrix (P.map (X 0)) a b)) := by
    filter_upwards [ae_tendsto_covMatrix_empiricalMeasureOfFintype hLp hindep hident] with ω hω
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω a) b
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) hae
  have hXi (i : Fin (n + 1)) (c : ι) : AEStronglyMeasurable (fun ω ↦ X i.val ω c) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp_aestronglyMeasurable
      (((hident i.val).integrable_iff.mpr (hLp.integrable one_le_two)).aestronglyMeasurable)
  have hmean_meas (c : ι) : AEStronglyMeasurable
      (fun ω ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω) c) P := by
    simp_rw [finiteMean_apply, Fintype.card_fin]
    exact aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hXi i c)
  simp_rw [covMatrix_empiricalMeasureOfFintype_apply, Fintype.card_fin]
  exact aestronglyMeasurable_const.mul
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hXi i a).sub (hmean_meas a)).mul ((hXi i b).sub (hmean_meas b)))

end EmpiricalMoments

/-! ### 2. Bootstrap Law of Large Numbers and Bickel–Freedman–Singh Bootstrap CLT -/

section BootstrapWLLNAndCLT

private lemma iIndepFun_bootstrapSampleLaw_eval {m n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (x : Fin (n + 1) → α) {f : Fin (m + 1) → α → β}
    (hf : ∀ j, Measurable (f j)) :
    iIndepFun (fun (j : Fin (m + 1)) (y : Fin (m + 1) → α) ↦ f j (y j))
      (bootstrapSampleLaw (Fin (m + 1)) x) := by
  rw [bootstrapSampleLaw_eq_pi]
  exact iIndepFun_pi fun j ↦ (hf j).aemeasurable

private lemma integral_eval_bootstrapSampleLaw {m n : ℕ} {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : Fin (n + 1) → α)
    (j : Fin (m + 1)) {g : α → E} (hg : StronglyMeasurable g) :
    ∫ y : Fin (m + 1) → α, g (y j) ∂bootstrapSampleLaw (Fin (m + 1)) x =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), g (x i) := by
  rw [bootstrapSampleLaw_eq_pi]
  have hmp := measurePreserving_eval
    (fun _ : Fin (m + 1) ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)) j
  rw [← integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable, hmp.map_eq,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hg, Fintype.card_fin]

private lemma memLp_two_eval_bootstrapSampleLaw {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (x : Fin (n + 1) → E) (j : Fin (m + 1)) :
    MemLp (fun y : Fin (m + 1) → E ↦ y j) 2 (bootstrapSampleLaw (Fin (m + 1)) x) := by
  rw [bootstrapSampleLaw_eq_pi]
  exact (memLp_id_empiricalMeasureOfFintype 2 x).comp_measurePreserving
    (measurePreserving_eval _ j)

private lemma memLp_two_finiteMean_sub_bootstrapSampleLaw {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (x : Fin (n + 1) → E) (c : E) :
    MemLp (fun y : Fin (n + 1) → E ↦ TauCeti.finiteMean ℝ y - c) 2
      (bootstrapSampleLaw (Fin (n + 1)) x) := by
  have hsum : MemLp (fun y : Fin (n + 1) → E ↦ TauCeti.finiteMean ℝ y) 2
      (bootstrapSampleLaw (Fin (n + 1)) x) := by
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    exact (memLp_finsetSum Finset.univ fun j _ ↦
      memLp_two_eval_bootstrapSampleLaw x j).const_smul _
  exact hsum.sub (memLp_const c)

private lemma integral_norm_finiteMean_sub_sq_bootstrapSampleLaw_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : Fin (n + 1) → E) {C : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ C) :
    ∫ y : Fin (n + 1) → E, ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x‖ ^ 2
        ∂bootstrapSampleLaw (Fin (n + 1)) x ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * C) ^ 2 := by
  let P_b := bootstrapSampleLaw (Fin (n + 1)) x
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hmean_norm : ‖TauCeti.finiteMean ℝ x‖ ≤ C := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ i : Fin (n + 1), x i‖
          ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖x i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx i) (inv_nonneg.mpr hn_pos.le)
      _ = C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']
  let W : Fin (n + 1) → (Fin (n + 1) → E) → E := fun j y ↦ y j - TauCeti.finiteMean ℝ x
  have hW_bound (i : Fin (n + 1)) : ‖x i - TauCeti.finiteMean ℝ x‖ ≤ 2 * C := by
    calc
      ‖x i - TauCeti.finiteMean ℝ x‖ ≤ ‖x i‖ + ‖TauCeti.finiteMean ℝ x‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hx i) hmean_norm
      _ = 2 * C := by ring
  have hW_Lp (j : Fin (n + 1)) : MemLp (W j) 2 P_b :=
    (memLp_two_eval_bootstrapSampleLaw x j).sub (memLp_const _)
  have hW_mean (j : Fin (n + 1)) : ∫ y, W j y ∂P_b = 0 := by
    dsimp only [W]
    rw [integral_eval_bootstrapSampleLaw x j (g := fun z ↦ z - TauCeti.finiteMean ℝ x)
        (stronglyMeasurable_id.sub stronglyMeasurable_const),
      TauCeti.sum_sub_finiteMean, smul_zero]
  have hW_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin (n + 1))))
      fun i j ↦ W i ⟂ᵢ[P_b] W j := by
    have hi := iIndepFun_bootstrapSampleLaw_eval (m := n) x
      (f := fun _ z ↦ z - TauCeti.finiteMean ℝ x)
      (fun _ ↦ measurable_id.sub measurable_const)
    exact fun i _ j _ hij ↦ hi.indepFun hij
  have hnorm_eq (y : Fin (n + 1) → E) :
      ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x‖ ^ 2 =
        (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin (n + 1), W j y‖ ^ 2 := by
    have hsum_eq : TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x =
        ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), W j y := by
      rw [← TauCeti.finiteMean_sub_const y (TauCeti.finiteMean ℝ x),
        TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  simp_rw [hnorm_eq, integral_const_mul]
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun j _ ↦ hW_Lp j)
    (fun j _ ↦ hW_mean j) hW_indep]
  have hj_le (j : Fin (n + 1)) : ∫ y, ‖W j y‖ ^ 2 ∂P_b ≤ (2 * C) ^ 2 := by
    dsimp only [W]
    rw [integral_eval_bootstrapSampleLaw x j (g := fun z ↦ ‖z - TauCeti.finiteMean ℝ x‖ ^ 2)
      ((continuous_id.sub continuous_const).norm.pow 2).stronglyMeasurable, smul_eq_mul]
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖x i - TauCeti.finiteMean ℝ x‖ ^ 2
          ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), (2 * C) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hW_bound i) 2)
          (inv_nonneg.mpr hn_pos.le)
      _ = (2 * C) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']
  calc
    (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ j : Fin (n + 1), ∫ y, ‖W j y‖ ^ 2 ∂P_b
        ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ _ : Fin (n + 1), (2 * C) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j) (sq_nonneg _)
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * C) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']

private lemma map_bootstrapSampleLaw_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : α → β} (hg : Measurable g)
    (x : κ → α) :
    (bootstrapSampleLaw ι x).map (fun y j ↦ g (y j)) =
      bootstrapSampleLaw ι (g ∘ x) := by
  rw [bootstrapSampleLaw_eq_pi, bootstrapSampleLaw_eq_pi,
    Measure.pi_map_pi fun _ : ι ↦ hg.aemeasurable]
  congr 1; funext j
  exact congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.map_empiricalMeasureOfFintype hg x)

/-- **Conditional bootstrap weak law of large numbers (sample-mean centering)**: for pairwise
independent, identically distributed integrable random vectors `X : ℕ → Ω → E` in a
finite-dimensional real inner product Borel space `E`, for `P`-almost every `ω` and every `ε > 0`,
the conditional bootstrap probability that `‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n‖ ≥ ε`
tends to `0` as `n → ∞`. -/
theorem ae_tendsto_bootstrapSampleLaw_finiteMean_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hint : Integrable (X 0) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤
          ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)‖})
        atTop (𝓝 0) := by
  let truncLe (M : ℕ) (z : E) : E := if ‖z‖ ≤ (M : ℝ) then z else 0
  let truncGt (M : ℕ) (z : E) : E := if ‖z‖ ≤ (M : ℝ) then 0 else z
  have hmeas_le (M : ℕ) : Measurable (truncLe M) :=
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      measurable_id measurable_const
  have hmeas_gt_E (M : ℕ) : Measurable (truncGt M) :=
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      measurable_const measurable_id
  have hmeas_gt (M : ℕ) : Measurable (fun z : E ↦ ‖truncGt M z‖) := (hmeas_gt_E M).norm
  have hbound_gt (M : ℕ) (z : E) : ‖truncGt M z‖ ≤ ‖z‖ := by
    dsimp only [truncGt]; split_ifs <;> simp
  have hint_gt (M : ℕ) : Integrable (fun ω ↦ ‖truncGt M (X 0 ω)‖) P :=
    hint.norm.mono' (((hmeas_gt M).comp_aemeasurable
      hint.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound_gt M (X 0 ω))
  have htend_M : Tendsto (fun M : ℕ ↦ ∫ ω, ‖truncGt M (X 0 ω)‖ ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖X 0 ω‖) (fun M ↦ (hint_gt M).aestronglyMeasurable) hint.norm
      (fun M ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound_gt M (X 0 ω))
      (Eventually.of_forall fun ω ↦ Tendsto.congr' (f₁ := fun _ ↦ (0 : ℝ)) (by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖X 0 ω‖
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ‖X 0 ω‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
        simp [truncGt, hle]) tendsto_const_nhds)
  have hae_tail : ∀ᵐ ω ∂P, ∀ M : ℕ,
      Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (X i.val ω)‖)
        atTop (𝓝 (∫ ω', ‖truncGt M (X 0 ω')‖ ∂P)) := by
    rw [ae_all_iff]; intro M
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul] using
      ae_tendsto_finiteMean (X := fun i ω ↦ ‖truncGt M (X i ω)‖) (hint_gt M)
        (fun i j hij ↦ (hindep hij).comp (hmeas_gt M) (hmeas_gt M))
        (fun i ↦ (hident i).comp (hmeas_gt M))
  filter_upwards [hae_tail] with ω hω ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  have hc_pos : 0 < ε * η / 16 := by positivity
  obtain ⟨M, hM⟩ := (htend_M.eventually (gt_mem_nhds hc_pos)).exists
  have hev_tail := (hω M).eventually
    (gt_mem_nhds (hM.trans (by linarith : ε * η / 16 < ε * η / 8)))
  have htend_l2 :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * (M : ℝ)) ^ 2 / (ε / 2) ^ 2)
        atTop (𝓝 0) := by
    have h0 : (0 : ℝ) * (2 * (M : ℝ)) ^ 2 / (ε / 2) ^ 2 = 0 := by ring
    rw [← h0]
    exact ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const
        ((2 * (M : ℝ)) ^ 2)).div_const ((ε / 2) ^ 2)
  filter_upwards [hev_tail, htend_l2.eventually (gt_mem_nhds (half_pos hη))] with n hn_tail hn_l2
  let x : Fin (n + 1) → E := fun i ↦ X i.val ω
  let P_b := bootstrapSampleLaw (Fin (n + 1)) x
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsplit (z : E) : z = truncLe M z + truncGt M z := by
    dsimp only [truncLe, truncGt]; split_ifs <;> simp
  have hfiniteMean_add (u v : Fin (n + 1) → E) :
      TauCeti.finiteMean ℝ (fun i ↦ u i + v i) =
        TauCeti.finiteMean ℝ u + TauCeti.finiteMean ℝ v := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib, smul_add]
  have hmean_split (y : Fin (n + 1) → E) :
      TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x =
        (TauCeti.finiteMean ℝ (truncLe M ∘ y) - TauCeti.finiteMean ℝ (truncLe M ∘ x)) +
          (TauCeti.finiteMean ℝ (truncGt M ∘ y) - TauCeti.finiteMean ℝ (truncGt M ∘ x)) := by
    have hy : y = fun j ↦ truncLe M (y j) + truncGt M (y j) := funext fun j ↦ hsplit (y j)
    have hx' : x = fun j ↦ truncLe M (x j) + truncGt M (x j) := funext fun j ↦ hsplit (x j)
    conv_lhs => rw [hy, hx']
    rw [hfiniteMean_add, hfiniteMean_add, add_sub_add_comm]
    rfl
  have hsub_set :
      {y : Fin (n + 1) → E | ε ≤ ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x‖} ⊆
        {y | (ε / 2) ^ 2 ≤
            ‖TauCeti.finiteMean ℝ (truncLe M ∘ y) - TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2} ∪
          {y | ε / 2 ≤
            ‖TauCeti.finiteMean ℝ (truncGt M ∘ y) - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖} := by
    intro y hy
    simp only [mem_ofPred_eq, mem_union] at hy ⊢
    by_contra! hlt
    have h1 :
        ‖TauCeti.finiteMean ℝ (truncLe M ∘ y) - TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ <
          ε / 2 := by
      nlinarith [hlt.1,
        norm_nonneg (TauCeti.finiteMean ℝ (truncLe M ∘ y) - TauCeti.finiteMean ℝ (truncLe M ∘ x))]
    have h2 : ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x‖ < ε := by
      rw [hmean_split]
      exact (norm_add_le _ _).trans_lt ((add_lt_add h1 hlt.2).trans_eq (add_halves ε))
    exact not_le_of_gt h2 hy
  have hcont_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → E) → E) := by
    rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → E) → E) =
        fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
      funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
    exact continuous_const.smul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
  have hp1 : P_b.real {y | (ε / 2) ^ 2 ≤
      ‖TauCeti.finiteMean ℝ (truncLe M ∘ y) -
        TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2} < η / 2 := by
    let P_le := bootstrapSampleLaw (Fin (n + 1)) (truncLe M ∘ x)
    have hmap := map_bootstrapSampleLaw_pi (ι := Fin (n + 1)) (hmeas_le M) x
    have hmeas_set : MeasurableSet
        {z : Fin (n + 1) → E | (ε / 2) ^ 2 ≤
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2} :=
      isClosed_le continuous_const (((hcont_emp.sub continuous_const).norm).pow 2) |>.measurableSet
    have hpi_meas : Measurable (fun y : Fin (n + 1) → E ↦ truncLe M ∘ y) :=
      measurable_pi_iff.mpr fun j ↦ (hmeas_le M).comp (measurable_pi_apply j)
    have heq_prob : P_b.real {y | (ε / 2) ^ 2 ≤
        ‖TauCeti.finiteMean ℝ (truncLe M ∘ y) -
          TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2} =
        P_le.real {z | (ε / 2) ^ 2 ≤
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2} := by
      simp only [Measure.real]
      congr 1
      rw [show (P_le : Measure (Fin (n + 1) → E)) =
        P_b.map (fun y : Fin (n + 1) → E ↦ truncLe M ∘ y) from hmap.symm,
        Measure.map_apply hpi_meas hmeas_set]
      rfl
    rw [heq_prob]
    have hint_sq : Integrable
        (fun z : Fin (n + 1) → E ↦
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncLe M ∘ x)‖ ^ 2) P_le :=
      (memLp_two_finiteMean_sub_bootstrapSampleLaw (truncLe M ∘ x) _).integrable_norm_pow
        two_ne_zero
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P_le)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq ((ε / 2) ^ 2)
    have hl2 := integral_norm_finiteMean_sub_sq_bootstrapSampleLaw_le (truncLe M ∘ x)
      (C := (M : ℝ)) fun i ↦ by
        dsimp only [Function.comp_apply, truncLe]; split_ifs with h <;> simp [h]
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    exact ((le_div_iff₀' hε2).mpr (hmarkov.trans hl2)).trans_lt hn_l2
  have hp2 : P_b.real {y | ε / 2 ≤
      ‖TauCeti.finiteMean ℝ (truncGt M ∘ y) - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖} < η / 2 := by
    let P_gt := bootstrapSampleLaw (Fin (n + 1)) (truncGt M ∘ x)
    have hmap := map_bootstrapSampleLaw_pi (ι := Fin (n + 1)) (hmeas_gt_E M) x
    have hmeas_set : MeasurableSet
        {z : Fin (n + 1) → E | ε / 2 ≤
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖} :=
      isClosed_le continuous_const ((hcont_emp.sub continuous_const).norm) |>.measurableSet
    have hpi_meas : Measurable (fun y : Fin (n + 1) → E ↦ truncGt M ∘ y) :=
      measurable_pi_iff.mpr fun j ↦ (hmeas_gt_E M).comp (measurable_pi_apply j)
    have heq_prob : P_b.real {y | ε / 2 ≤
        ‖TauCeti.finiteMean ℝ (truncGt M ∘ y) - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖} =
        P_gt.real {z | ε / 2 ≤
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖} := by
      simp only [Measure.real]
      congr 1
      rw [show (P_gt : Measure (Fin (n + 1) → E)) =
        P_b.map (fun y : Fin (n + 1) → E ↦ truncGt M ∘ y) from hmap.symm,
        Measure.map_apply hpi_meas hmeas_set]
      rfl
    rw [heq_prob]
    have hint_n : Integrable
        (fun z : Fin (n + 1) → E ↦
          ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖) P_gt :=
      ((memLp_two_finiteMean_sub_bootstrapSampleLaw
        (truncGt M ∘ x) _).integrable one_le_two).norm
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P_gt)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_n (ε / 2)
    have hpt (z : Fin (n + 1) → E) :
        ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖ ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ‖z j‖ +
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖ := by
      calc
        ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖
            ≤ ‖TauCeti.finiteMean ℝ z‖ + ‖TauCeti.finiteMean ℝ (truncGt M ∘ x)‖ := norm_sub_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ‖z j‖ +
              ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖ := by
          gcongr <;>
          · rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    have hint_zj (j : Fin (n + 1)) : Integrable (fun z : Fin (n + 1) → E ↦ ‖z j‖) P_gt :=
      ((memLp_two_eval_bootstrapSampleLaw (truncGt M ∘ x) j).integrable one_le_two).norm
    have hint_rhs : Integrable (fun z : Fin (n + 1) → E ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ‖z j‖ +
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖) P_gt :=
      ((integrable_finsetSum Finset.univ fun j _ ↦ hint_zj j).const_mul _).add
        (integrable_const _)
    have hint_le : ∫ z, ‖TauCeti.finiteMean ℝ z - TauCeti.finiteMean ℝ (truncGt M ∘ x)‖ ∂P_gt ≤
        2 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖) := by
      refine (integral_mono hint_n hint_rhs hpt).trans_eq ?_
      rw [integral_add ((integrable_finsetSum Finset.univ fun j _ ↦ hint_zj j).const_mul _)
        (integrable_const _), integral_const_mul,
        integral_finsetSum Finset.univ fun j _ ↦ hint_zj j, integral_const, probReal_univ,
        one_smul]
      have hj_eq (j : Fin (n + 1)) : ∫ z, ‖z j‖ ∂P_gt =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖ := by
        simpa only [smul_eq_mul, Function.comp_apply] using
          integral_eval_bootstrapSampleLaw (truncGt M ∘ x) j continuous_norm.stronglyMeasurable
      simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
      ring
    have hε2 : 0 < ε / 2 := half_pos hε
    have hcalc : 2 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖truncGt M (x i)‖) / (ε / 2) <
        η / 2 := by
      rw [div_lt_iff₀ hε2]
      linarith [hn_tail]
    exact ((le_div_iff₀' hε2).mpr (hmarkov.trans hint_le)).trans_lt hcalc
  exact (measureReal_mono hsub_set).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hp1 hp2).trans_eq (add_halves η)))

/-- **Conditional bootstrap weak law of large numbers (population-mean target)**: under the
hypotheses of `ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_finiteMean_sub`, for `P`-almost
every `ω` and every `ε > 0`, the conditional bootstrap probability that
`‖TauCeti.finiteMean ℝ y - ∫ ω', X 0 ω' ∂P‖ ≥ ε` tends to `0` as `n → ∞`. -/
theorem ae_tendsto_bootstrapSampleLaw_finiteMean {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hint : Integrable (X 0) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤ ‖TauCeti.finiteMean ℝ y - ∫ ω', X 0 ω' ∂P‖})
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_finiteMean hint hindep hident,
    ae_tendsto_bootstrapSampleLaw_finiteMean_sub hint hindep hident] with ω hω_mean hω_boot ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [(hω_boot (ε / 2) (half_pos hε)).eventually (gt_mem_nhds hη),
    hω_mean.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn_boot hn_mean
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [dist_eq_norm] at hn_mean
  have hsub : {y : Fin (n + 1) → E | ε ≤ ‖TauCeti.finiteMean ℝ y - ∫ ω', X 0 ω' ∂P‖} ⊆
      {y | ε / 2 ≤
        ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)‖} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have htri := norm_sub_le_norm_sub_add_norm_sub (TauCeti.finiteMean ℝ y)
      (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)) (∫ ω', X 0 ω' ∂P)
    linarith
  have hn_boot' : (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
      {y | ε / 2 ≤
        ‖TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)‖} < η := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hn_boot
  exact (measureReal_mono hsub).trans_lt hn_boot'

private lemma tendsto_measureReal_abs_sub_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : (n : ℕ) → Ω n → ℝ}
    {a b : ℝ}
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {y | ε ≤ |A n y - a|}) atTop (𝓝 0))
    (hB : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {y | ε ≤ |B n y - b|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {y | ε ≤ |(A n y - B n y) - (a - b)|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hA (ε / 2) (half_pos hε)).add (hB (ε / 2) (half_pos hε)))
  have hsub : {y | ε ≤ |(A n y - B n y) - (a - b)|} ⊆
      {y | ε / 2 ≤ |A n y - a|} ∪ {y | ε / 2 ≤ |B n y - b|} := fun y hy ↦ by
    simp only [mem_ofPred_eq, mem_union] at hy ⊢
    by_contra! hlt
    have htri : |(A n y - B n y) - (a - b)| ≤ |A n y - a| + |B n y - b| := by
      have : (A n y - B n y) - (a - b) = (A n y - a) - (B n y - b) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_abs_mul_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : (n : ℕ) → Ω n → ℝ}
    {a b : ℝ}
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {y | ε ≤ |A n y - a|}) atTop (𝓝 0))
    (hB : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {y | ε ≤ |B n y - b|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {y | ε ≤ |A n y * B n y - a * b|}) atTop (𝓝 0) := by
  let M : ℝ := |a| + |b| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hA δ hδ).add (hB δ hδ))
  have hsub : {y | ε ≤ |A n y * B n y - a * b|} ⊆
      {y | δ ≤ |A n y - a|} ∪ {y | δ ≤ |B n y - b|} := fun y hy ↦ by
    simp only [mem_ofPred_eq, mem_union] at hy ⊢
    by_contra! hlt
    have hBy : |B n y| ≤ |b| + 1 := by
      have h1 : |B n y| - |b| ≤ |B n y - b| := abs_sub_abs_le_abs_sub (B n y) b
      have h2 : δ ≤ 1 := min_le_left _ _
      linarith [hlt.2]
    have hprod : |A n y * B n y - a * b| ≤ |A n y - a| * |B n y| + |a| * |B n y - b| := by
      have : A n y * B n y - a * b = (A n y - a) * B n y + a * (B n y - b) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hle_M : |A n y - a| * |B n y| + |a| * |B n y - b| ≤ δ * M := by
      have h1 : |A n y - a| * |B n y| ≤ δ * (|b| + 1) :=
        mul_le_mul hlt.1.le hBy (abs_nonneg _) hδ.le
      have h2 : |a| * |B n y - b| ≤ |a| * δ := mul_le_mul_of_nonneg_left hlt.2.le (abs_nonneg a)
      linarith
    have hδM : δ * M ≤ ε / 2 := by
      calc
        δ * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
        _ = ε / 2 := by field_simp [hM.ne']
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Conditional bootstrap consistency of the empirical covariance matrix (population target)**:
for pairwise independent, identically distributed `L²` random vectors `X`, for `P`-almost every
`ω`, all coordinates `a, b : ι`, and every `ε > 0`, the conditional bootstrap probability that
`|TauCeti.covMatrix (empiricalMeasureOfFintype y) a b - TauCeti.covMatrix (P.map (X 0)) a b| ≥ ε`
tends to `0`. -/
theorem ae_tendsto_bootstrapSampleLaw_covMatrix {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hLp : MemLp (X 0) 2 P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤
          |TauCeti.covMatrix
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b -
            TauCeti.covMatrix (P.map (X 0)) a b|})
        atTop (𝓝 0) := by
  have hcoord_boot : ∀ᵐ ω ∂P, ∀ (c : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤ |TauCeti.finiteMean ℝ y c - ∫ ω', X 0 ω' c ∂P|}) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro c
    have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ z c) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).measurable
    have hc_int : Integrable (fun ω ↦ X 0 ω c) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hLp).integrable one_le_two
    filter_upwards [ae_tendsto_bootstrapSampleLaw_finiteMean (X := fun i ω ↦ X i ω c) hc_int
      (fun i j hij ↦ (hindep hij).comp hm hm) (fun i ↦ (hident i).comp hm)] with ω hω ε hε
    refine (hω ε hε).congr fun n ↦ ?_
    let x : Fin (n + 1) → EuclideanSpace ℝ ι := fun i ↦ X i.val ω
    have hmap := map_bootstrapSampleLaw_pi (ι := Fin (n + 1)) hm x
    have hmeas_set : MeasurableSet
        {z : Fin (n + 1) → ℝ | ε ≤ |TauCeti.finiteMean ℝ z - ∫ ω', X 0 ω' c ∂P|} := by
      have hc_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by
            rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
      exact isClosed_le continuous_const ((hc_emp.sub continuous_const).abs) |>.measurableSet
    have hpi_m : Measurable (fun y : Fin (n + 1) → EuclideanSpace ℝ ι ↦ fun j ↦ y j c) :=
      measurable_pi_iff.mpr fun j ↦ hm.comp (measurable_pi_apply j)
    have hcomp : (fun i : Fin (n + 1) ↦ X i.val ω c) =
        (fun z : EuclideanSpace ℝ ι ↦ z c) ∘ x := rfl
    simp only [Measure.real, Real.norm_eq_abs]
    congr 1
    rw [hcomp, ← hmap, Measure.map_apply hpi_m hmeas_set]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [finiteMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
  have hprod_boot : ∀ᵐ ω ∂P, ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤ |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), y j a * y j b) -
          ∫ ω', X 0 ω' a * X 0 ω' b ∂P|}) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ z a * z b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).measurable.mul (EuclideanSpace.proj (𝕜 := ℝ) b).measurable
    filter_upwards [ae_tendsto_bootstrapSampleLaw_finiteMean
      (X := fun i ω ↦ X i ω a * X i ω b) (integrable_coord_mul hLp a b)
      (fun i j hij ↦ (hindep hij).comp hm hm) (fun i ↦ (hident i).comp hm)] with ω hω ε hε
    refine (hω ε hε).congr fun n ↦ ?_
    let x : Fin (n + 1) → EuclideanSpace ℝ ι := fun i ↦ X i.val ω
    have hmap := map_bootstrapSampleLaw_pi (ι := Fin (n + 1)) hm x
    have hmeas_set : MeasurableSet
        {z : Fin (n + 1) → ℝ | ε ≤ |TauCeti.finiteMean ℝ z - ∫ ω', X 0 ω' a * X 0 ω' b ∂P|} := by
      have hc_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by
            rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
      exact isClosed_le continuous_const ((hc_emp.sub continuous_const).abs) |>.measurableSet
    have hpi_m : Measurable (fun y : Fin (n + 1) → EuclideanSpace ℝ ι ↦ fun j ↦ y j a * y j b) :=
      measurable_pi_iff.mpr fun j ↦ hm.comp (measurable_pi_apply j)
    have hcomp : (fun i : Fin (n + 1) ↦ X i.val ω a * X i.val ω b) =
        (fun z : EuclideanSpace ℝ ι ↦ z a * z b) ∘ x := rfl
    simp only [Measure.real, Real.norm_eq_abs]
    congr 1
    rw [hcomp, ← hmap, Measure.map_apply hpi_m hmeas_set]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, TauCeti.finiteMean_eq_inv_smul_sum,
      Fintype.card_fin, smul_eq_mul]
  filter_upwards [hcoord_boot, hprod_boot] with ω hω_c hω_p a b ε hε
  simp_rw [covMatrix_empiricalMeasureOfFintype_apply_eq_sub, Fintype.card_fin,
    covMatrix_map_eq_sub_integral hLp a b]
  exact tendsto_measureReal_abs_sub_sub (hω_p a b)
    (fun δ hδ ↦ tendsto_measureReal_abs_mul_sub (hω_c a) (hω_c b) hδ) hε

/-- **Conditional bootstrap consistency of the empirical covariance matrix (sample-covariance
centering)**: under the hypotheses of
`ProbabilityTheory.ae_tendsto_bootstrapSampleLaw_covMatrix`, for `P`-almost every `ω`,
`|TauCeti.covMatrix (empiricalMeasureOfFintype y) a b -
  TauCeti.covMatrix (empiricalMeasureOfFintype x_n) a b|` converges to `0` in conditional
bootstrap probability. -/
theorem ae_tendsto_bootstrapSampleLaw_covMatrix_sub {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hLp : MemLp (X 0) 2 P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
        {y | ε ≤ |TauCeti.covMatrix
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b -
          TauCeti.covMatrix
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
              Measure (EuclideanSpace ℝ ι)) a b|})
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_covMatrix_empiricalMeasureOfFintype hLp hindep hident,
    ae_tendsto_bootstrapSampleLaw_covMatrix hLp hindep hident] with ω hω_cov hω_boot a b ε hε
  have hω_ab := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω_cov a) b
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [(hω_boot a b (ε / 2) (half_pos hε)).eventually (gt_mem_nhds hη),
    hω_ab.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn_boot hn_cov
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [Real.dist_eq] at hn_cov
  have hsub : {y : Fin (n + 1) → EuclideanSpace ℝ ι | ε ≤ |TauCeti.covMatrix
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b -
      TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
          Measure (EuclideanSpace ℝ ι)) a b|} ⊆
      {y | ε / 2 ≤ |TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b -
        TauCeti.covMatrix (P.map (X 0)) a b|} := fun y hy ↦ by
    simp only [mem_ofPred_eq] at hy ⊢
    have htri := abs_sub_le
      (TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b)
      (TauCeti.covMatrix (P.map (X 0)) a b)
      (TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i.val ω) :
          Measure (EuclideanSpace ℝ ι)) a b)
    rw [abs_sub_comm (TauCeti.covMatrix (P.map (X 0)) a b)] at htri
    linarith
  have hn_boot' : (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)).real
      {y | ε / 2 ≤ |TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclideanSpace ℝ ι)) a b -
        TauCeti.covMatrix (P.map (X 0)) a b|} < η := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hn_boot
  exact (measureReal_mono hsub).trans_lt hn_boot'

private lemma continuous_finiteMean_fin {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Continuous (TauCeti.finiteMean ℝ : (Fin (m + 1) → E) → E) := by
  rw [show (TauCeti.finiteMean ℝ : (Fin (m + 1) → E) → E) =
      fun z ↦ ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), z i from
    funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
  exact continuous_const.smul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)

/-- **Generalized Bickel–Freedman–Singh multivariate bootstrap central limit theorem**: for
pairwise independent, identically distributed random vectors `X : ℕ → Ω → EuclideanSpace ℝ ι`
with finite second moment `MemLp (X 0) 2 P` and resample sizes `r n + 1` (`r n → ∞`), for
`P`-almost every sample path `ω`, under
`bootstrapSampleLaw (Fin (r n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)`, the centered scaled bootstrap
sample mean `√(r n + 1 : ℝ) • (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n)` converges in
distribution as `n → ∞` to any `Z` with law
`multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))`. -/
theorem ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian_of_pairwise
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (r n + 1) → EuclideanSpace ℝ ι) ↦
        √(r n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) P' := by
  let μ₀ : EuclideanSpace ℝ ι := ∫ ω', X 0 ω' ∂P
  let tailSq (M : ℕ) (z : EuclideanSpace ℝ ι) : ℝ :=
    if (M + 1 : ℝ) < ‖z - μ₀‖ then ‖z - μ₀‖ ^ 2 else 0
  have hmeas_tail (M : ℕ) : Measurable (tailSq M) := Measurable.ite
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    ((continuous_id.sub continuous_const).norm.pow 2).measurable measurable_const
  have hint_norm_sq : Integrable (fun ω ↦ ‖X 0 ω - μ₀‖ ^ 2) P :=
    (hLp.sub (memLp_const μ₀)).integrable_norm_pow two_ne_zero
  have hbound_tail (M : ℕ) (z : EuclideanSpace ℝ ι) : |tailSq M z| ≤ ‖z - μ₀‖ ^ 2 := by
    dsimp only [tailSq]; split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · simp
  have hint_tail (M : ℕ) : Integrable (fun ω ↦ tailSq M (X 0 ω)) P :=
    hint_norm_sq.mono' (((hmeas_tail M).comp_aemeasurable
      hLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ hbound_tail M (X 0 ω))
  have htend_tail_M : Tendsto (fun M : ℕ ↦ ∫ ω, tailSq M (X 0 ω) ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖X 0 ω - μ₀‖ ^ 2) (fun M ↦ (hint_tail M).aestronglyMeasurable) hint_norm_sq
      (fun M ↦ Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound_tail M (X 0 ω))
      (Eventually.of_forall fun ω ↦ Tendsto.congr' (f₁ := fun _ ↦ (0 : ℝ)) (by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖X 0 ω - μ₀‖
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ¬ (M + 1 : ℝ) < ‖X 0 ω - μ₀‖ :=
          not_lt.mpr (hM₀.trans ((Nat.cast_le.mpr hM).trans (by linarith)))
        simp [tailSq, hle]) tendsto_const_nhds)
  have hae_tail : ∀ᵐ ω ∂P, ∀ M : ℕ,
      Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), tailSq M (X i.val ω))
        atTop (𝓝 (∫ ω', tailSq M (X 0 ω') ∂P)) := ae_all_iff.mpr fun M ↦ by
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul] using
      ae_tendsto_finiteMean (X := fun i ω ↦ tailSq M (X i ω)) (hint_tail M)
        (fun i j hij ↦ (hindep hij).comp (hmeas_tail M) (hmeas_tail M))
        (fun i ↦ (hident i).comp (hmeas_tail M))
  filter_upwards [ae_tendsto_finiteMean (hLp.integrable one_le_two) hindep hident,
    ae_tendsto_covMatrix_empiricalMeasureOfFintype hLp hindep hident, hae_tail] with
    ω hω_mean hω_cov hω_tail
  let x (n : ℕ) : Fin (n + 1) → EuclideanSpace ℝ ι := fun i ↦ X i.val ω
  let P_b (n : ℕ) := bootstrapSampleLaw (Fin (r n + 1)) (x n)
  let Y (n : ℕ) (j : ℕ) (y : Fin (r n + 1) → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
    if hj : j < r n + 1 then (√(r n + 1 : ℝ))⁻¹ • (y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)) else 0
  have hY_Lp (n : ℕ) (j : ℕ) (hj : j < r n + 1) : MemLp (Y n j) 2 (P_b n) := by
    rw [show Y n j = fun y ↦ (√(r n + 1 : ℝ))⁻¹ • (y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)) from
      funext fun _ ↦ dite_eq_left hj]
    exact ((memLp_two_eval_bootstrapSampleLaw (x n) ⟨j, hj⟩).sub
      (memLp_const (TauCeti.finiteMean ℝ (x n)))).const_smul (√(r n + 1 : ℝ))⁻¹
  have hY_indep (n : ℕ) : iIndepFun ((Finset.range (r n + 1)).restrict (Y n)) (P_b n) := by
    let g : Finset.range (r n + 1) → Fin (r n + 1) :=
        fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have hpre := (iIndepFun_bootstrapSampleLaw_eval (m := r n) (x n)
      (f := fun _ z ↦ (√(r n + 1 : ℝ))⁻¹ • (z - TauCeti.finiteMean ℝ (x n)))
      (fun _ ↦ by fun_prop)).precomp (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) :
        Function.Injective g)
    refine hpre.congr fun j ↦ Eventually.of_forall fun y ↦ ?_
    dsimp only [Finset.restrict, Y, g]; split_ifs with hj
    · rfl
    · exact absurd (Finset.mem_range.mp j.property) hj
  have hY_mean (n : ℕ) (j : ℕ) (hj : j < r n + 1) : ∫ y, Y n j y ∂P_b n = 0 := by
    rw [show Y n j = fun y ↦ (√(r n + 1 : ℝ))⁻¹ • (y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)) from
        funext fun _ ↦ dite_eq_left hj,
      integral_smul, integral_eval_bootstrapSampleLaw (x n) ⟨j, hj⟩
        (g := fun z ↦ z - TauCeti.finiteMean ℝ (x n))
        (stronglyMeasurable_id.sub stronglyMeasurable_const),
      TauCeti.sum_sub_finiteMean, smul_zero, smul_zero]
  have hY_cov (a b : ι) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (r n + 1), ∫ y, Y n j y a * Y n j y b ∂P_b n)
        atTop (𝓝 (TauCeti.covMatrix (P.map (X 0)) a b)) := by
    refine (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω_cov a) b).congr'
      (Eventually.of_forall fun n ↦ ?_)
    have hrn_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
    let Sn := TauCeti.covMatrix
      (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure (EuclideanSpace ℝ ι))
    have hj_eq (j : ℕ) (hj : j < r n + 1) :
        ∫ y, Y n j y a * Y n j y b ∂P_b n = ((r n : ℝ) + 1)⁻¹ * Sn a b := by
      have hpt (y : Fin (r n + 1) → EuclideanSpace ℝ ι) :
          Y n j y a * Y n j y b = ((r n : ℝ) + 1)⁻¹ *
            ((y ⟨j, hj⟩ a - TauCeti.finiteMean ℝ (x n) a) *
              (y ⟨j, hj⟩ b - TauCeti.finiteMean ℝ (x n) b)) := by
        simp only [Y, hj, ↓reduceDIte, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hsq : ((√(r n + 1 : ℝ))⁻¹) ^ 2 = ((r n : ℝ) + 1)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hrn_pos.le]
        linear_combination (y ⟨j, hj⟩ a - TauCeti.finiteMean ℝ (x n) a) *
          (y ⟨j, hj⟩ b - TauCeti.finiteMean ℝ (x n) b) * hsq
      simp_rw [hpt, integral_const_mul]
      have hsm : StronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦
          (z a - TauCeti.finiteMean ℝ (x n) a) * (z b - TauCeti.finiteMean ℝ (x n) b)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.sub continuous_const)).stronglyMeasurable
      dsimp only [Sn]; rw [integral_eval_bootstrapSampleLaw (x n) ⟨j, hj⟩ hsm, smul_eq_mul,
        covMatrix_empiricalMeasureOfFintype_apply (x n) a b, Fintype.card_fin]
    calc Sn a b = ((r n + 1 : ℕ) : ℝ) * (((r n : ℝ) + 1)⁻¹ * Sn a b) := by
          push_cast; rw [mul_inv_cancel_left₀ hrn_pos.ne']
      _ = ∑ j ∈ Finset.range (r n + 1), ∫ y, Y n j y a * Y n j y b ∂P_b n := by
          rw [Finset.sum_congr rfl fun j hj ↦ hj_eq j (Finset.mem_range.mp hj),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hY_lind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (r n + 1),
        ∫ y in {y | ε < ‖Y n j y‖}, ‖Y n j y‖ ^ 2 ∂P_b n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨M, hM⟩ := (htend_tail_M.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).exists
    have hM1_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    have htend_sqrt : Tendsto (fun n : ℕ ↦ ε * √(r n + 1 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hr).atTop_add tendsto_const_nhds))
    filter_upwards [hω_mean.eventually (Metric.ball_mem_nhds μ₀ hM1_pos),
      (hω_tail M).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η / 8)),
      htend_sqrt.eventually (eventually_gt_atTop (2 * (M + 1 : ℝ)))] with n hn_mean hn_tail hn_sq
    have hrn_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
    have hsqrt_pos : (0 : ℝ) < √(r n + 1 : ℝ) := Real.sqrt_pos.mpr hrn_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)]
    let g_n (z : EuclideanSpace ℝ ι) : ℝ :=
      if ε * √(r n + 1 : ℝ) < ‖z - TauCeti.finiteMean ℝ (x n)‖ then
        ‖z - TauCeti.finiteMean ℝ (x n)‖ ^ 2
      else 0
    have hg_sm : StronglyMeasurable g_n := StronglyMeasurable.ite
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      ((continuous_id.sub continuous_const).norm.pow 2).stronglyMeasurable stronglyMeasurable_const
    have hj_lind (j : ℕ) (hj : j < r n + 1) :
        ∫ y in {y | ε < ‖Y n j y‖}, ‖Y n j y‖ ^ 2 ∂P_b n =
          ((r n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g_n (x n i)) := by
      have hm_set : MeasurableSet {y : Fin (r n + 1) → EuclideanSpace ℝ ι | ε < ‖Y n j y‖} := by
        have hc : Continuous (Y n j) := by
          rw [show Y n j = fun y ↦ (√(r n + 1 : ℝ))⁻¹ •
              (y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)) from funext fun _ ↦ dite_eq_left hj]
          fun_prop
        exact (isOpen_lt continuous_const hc.norm).measurableSet
      rw [← integral_indicator hm_set]
      have hpt (y : Fin (r n + 1) → EuclideanSpace ℝ ι) : Set.indicator {y | ε < ‖Y n j y‖}
          (fun y ↦ ‖Y n j y‖ ^ 2) y = ((r n : ℝ) + 1)⁻¹ * g_n (y ⟨j, hj⟩) := by
        have hYn : ‖Y n j y‖ = (√(r n + 1 : ℝ))⁻¹ * ‖y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)‖ := by
          simp only [Y, hj, ↓reduceDIte, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        have hiff : ε < ‖Y n j y‖ ↔
            ε * √(r n + 1 : ℝ) < ‖y ⟨j, hj⟩ - TauCeti.finiteMean ℝ (x n)‖ := by
          rw [hYn, inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
        by_cases hcond : ε < ‖Y n j y‖
        · rw [Set.indicator_of_mem hcond, hYn, mul_pow, inv_pow, Real.sq_sqrt hrn_pos.le]
          simp [g_n, hiff.mp hcond]
        · rw [Set.indicator_of_notMem hcond]; simp [g_n, mt hiff.mpr hcond]
      simp_rw [hpt, integral_const_mul]
      rw [integral_eval_bootstrapSampleLaw (x n) ⟨j, hj⟩ hg_sm, smul_eq_mul]
    have hsum_eq : ∑ j ∈ Finset.range (r n + 1),
        ∫ y in {y | ε < ‖Y n j y‖}, ‖Y n j y‖ ^ 2 ∂P_b n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g_n (x n i) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hj_lind j (Finset.mem_range.mp hj), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul,
        show ((r n + 1 : ℕ) : ℝ) = (r n : ℝ) + 1 from by push_cast; rfl,
        mul_inv_cancel_left₀ hrn_pos.ne']
    rw [hsum_eq]; rw [dist_eq_norm] at hn_mean
    have hgi_le (i : Fin (n + 1)) : g_n (x n i) ≤ 4 * tailSq M (x n i) := by
      dsimp only [g_n, tailSq]; split_ifs with h1 h2
      · have htri : ‖x n i - TauCeti.finiteMean ℝ (x n)‖ ≤ ‖x n i - μ₀‖ + (M + 1 : ℝ) := by
          have h := norm_sub_le_norm_sub_add_norm_sub (x n i) μ₀ (TauCeti.finiteMean ℝ (x n))
          rw [norm_sub_rev μ₀] at h; exact h.trans (add_le_add_right hn_mean.le _)
        have hlt2 : ‖x n i - TauCeti.finiteMean ℝ (x n)‖ ≤ 2 * ‖x n i - μ₀‖ := by linarith
        nlinarith [norm_nonneg (x n i - TauCeti.finiteMean ℝ (x n)), norm_nonneg (x n i - μ₀)]
      · exfalso
        have htri : ‖x n i - TauCeti.finiteMean ℝ (x n)‖ < 2 * (M + 1 : ℝ) := by
          have h := norm_sub_le_norm_sub_add_norm_sub (x n i) μ₀ (TauCeti.finiteMean ℝ (x n))
          rw [norm_sub_rev μ₀] at h
          linarith [not_lt.mp h2]
        linarith
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · positivity
    rw [Real.dist_eq] at hn_tail
    have htail_lt : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), tailSq M (x n i) < η / 4 := by
      linarith [abs_lt.mp hn_tail, (show ∫ ω', tailSq M (X 0 ω') ∂P < η / 8 from hM)]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), g_n (x n i)
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), 4 * tailSq M (x n i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgi_le i) (by positivity)
      _ = 4 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), tailSq M (x n i)) := by
          rw [← Finset.mul_sum]; ring
      _ < 4 * (η / 4) := by linarith
      _ = η := by ring
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (posSemidef_covMatrix_map hLp) hY_Lp hY_indep hY_mean hY_lind hY_cov hZ
  have hsum_id (n : ℕ) (y : Fin (r n + 1) → EuclideanSpace ℝ ι) :
      ∑ j ∈ Finset.range (r n + 1), Y n j y =
        √(r n + 1 : ℝ) • (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x n)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hfin : ∑ i : Fin (r n + 1), Y n i.val y =
        (√(r n + 1 : ℝ))⁻¹ • ∑ i : Fin (r n + 1), (y i - TauCeti.finiteMean ℝ (x n)) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
    have hdiff : ∑ i : Fin (r n + 1), (y i - TauCeti.finiteMean ℝ (x n)) =
        ((r n + 1 : ℕ) : ℝ) • (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x n)) := by
      rw [Finset.sum_sub_distrib, TauCeti.sum_eq_card_smul_finiteMean (R := ℝ), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sub]
    rw [hfin, hdiff, smul_smul]; congr 1; push_cast; rw [inv_mul_eq_div, Real.div_sqrt]
  simpa only [hsum_id] using hclt

/-- **Bickel–Freedman–Singh multivariate bootstrap central limit theorem**: for mutually
independent, identically distributed random vectors `X : ℕ → Ω → EuclideanSpace ℝ ι` with finite
second moment `MemLp (X 0) 2 P`, for `P`-almost every sample path `ω`, under
`bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)`, the centered scaled bootstrap
sample mean `√(n + 1 : ℝ) • (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n)` converges in
distribution as `n → ∞` to any `Z` with law
`multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))`. -/
theorem ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ ι) ↦
        √(n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) P' :=
  ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian_of_pairwise tendsto_id
    (fun _ _ hij ↦ hindep.indepFun hij) hident hLp hZ

/-- **Generalized univariate Bickel–Freedman–Singh bootstrap central limit theorem**: for pairwise
independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P`
and resample sizes `r n + 1` with `r n → ∞`, for `P`-almost every `ω`,
`√(r n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n)` under
`bootstrapSampleLaw (Fin (r n + 1)) x_n` converges in distribution to
`gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩`. -/
theorem ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal_of_pairwise
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (r n + 1) → ℝ) ↦
        √(r n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) P' := by
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single () (1 : ℝ))
  let X_vec : ℕ → Ω → EuclideanSpace ℝ Unit := fun i ω ↦ emb (X i ω)
  have hLp_vec : MemLp (X_vec 0) 2 P := emb.comp_memLp' hLp
  let S : Matrix Unit Unit ℝ := TauCeti.covMatrix (P.map (X_vec 0))
  have hS : S.PosSemidef := posSemidef_covMatrix_map hLp_vec
  have hS_unit : S () () = Var[X 0; P] := by
    dsimp only [S]; rw [covMatrix_map_apply hLp_vec () ()]
    simp_rw [show ∀ ω, X_vec 0 ω () = X 0 ω from fun ω ↦ by simp [X_vec, emb]]
    exact covariance_self hLp.aemeasurable
  let Z_vec : EuclideanSpace ℝ Unit → EuclideanSpace ℝ Unit := id
  have hclt := ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian_of_pairwise
    (P' := multivariateGaussian 0 S) (X := X_vec) (Z := Z_vec) hr
    (fun i j hij ↦ (hindep hij).comp emb.measurable emb.measurable)
    (fun i ↦ (hident i).comp emb.measurable) hLp_vec (HasLaw.id (μ := multivariateGaussian 0 S))
  filter_upwards [hclt] with ω hω
  let proj : EuclideanSpace ℝ Unit →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) ()
  have hproj_td := hω.continuous_comp proj.continuous
  let x_r (n : ℕ) : Fin (n + 1) → ℝ := fun i ↦ X i.val ω
  have hmap_law (n : ℕ) :
      ((bootstrapSampleLaw (Fin (r n + 1)) (fun i : Fin (n + 1) ↦ X_vec i.val ω)).map
        (fun y ↦ proj (√(r n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X_vec i.val ω))))) =
      ((bootstrapSampleLaw (Fin (r n + 1)) (x_r n)).map
        (fun y ↦ √(r n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x_r n)))) := by
    have hpi := map_bootstrapSampleLaw_pi (ι := Fin (r n + 1)) emb.measurable (x_r n)
    have hcont_emp := continuous_finiteMean_fin (m := r n) (E := EuclideanSpace ℝ Unit)
    have hm1 : Measurable (fun y : Fin (r n + 1) → EuclideanSpace ℝ Unit ↦
        proj (√(r n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (emb ∘ x_r n)))) :=
      (by fun_prop : Continuous _).measurable
    have hpi_emb : Measurable (fun (y : Fin (r n + 1) → ℝ) j ↦ emb (y j)) :=
      measurable_pi_iff.mpr fun j ↦ emb.measurable.comp (measurable_pi_apply j)
    rw [show (fun i : Fin (n + 1) ↦ X_vec i.val ω) = emb ∘ x_r n from rfl, ← hpi,
      Measure.map_map hm1 hpi_emb]
    congr 1; ext y; simp [proj, emb, x_r, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  have hlim_law : (multivariateGaussian 0 S).map (proj ∘ Z_vec) = P'.map Z := by
    let u : EuclideanSpace ℝ Unit := EuclideanSpace.single () 1
    have hinner : proj ∘ Z_vec = fun z ↦ ⟪z, u⟫ := by
      ext z; simp [proj, Z_vec, u, PiLp.inner_apply]
    rw [hinner, map_inner_right_multivariateGaussian 0 u hS, inner_zero_left, hZ.map_eq]
    congr 1; ext; simp [u, Matrix.mulVec, dotProduct, hS_unit]
  have haemeas_n (n : ℕ) : AEMeasurable
      (fun y : Fin (r n + 1) → ℝ ↦
        √(r n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x_r n)))
      (bootstrapSampleLaw (Fin (r n + 1)) (x_r n)) :=
    (continuous_const.mul ((continuous_finiteMean_fin (m := r n) (E := ℝ)).sub
      continuous_const)).measurable.aemeasurable
  refine ⟨haemeas_n, hZ.aemeasurable, ?_⟩
  have hprob_n (n : ℕ) : IsProbabilityMeasure
      ((bootstrapSampleLaw (Fin (r n + 1)) (x_r n)).map
        (fun y ↦ √(r n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x_r n)))) :=
    (Measure.isProbabilityMeasure_map_iff (haemeas_n n)).mpr inferInstance
  let μ_n : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(bootstrapSampleLaw (Fin (r n + 1)) (x_r n)).map
      (fun y ↦ √(r n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (x_r n))),
      hprob_n n⟩
  let μ_lim : ProbabilityMeasure ℝ := ⟨(multivariateGaussian 0 S).map (proj ∘ Z_vec),
    (Measure.isProbabilityMeasure_map_iff hproj_td.aemeasurable_limit).mpr inferInstance⟩
  have hcongr : Tendsto μ_n atTop (𝓝 μ_lim) :=
    hproj_td.tendsto.congr fun n ↦ Subtype.ext (hmap_law n)
  rwa [show μ_lim = (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) from
    Subtype.ext hlim_law] at hcongr

/-- **Univariate Bickel–Freedman–Singh bootstrap central limit theorem**: for mutually
independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P`,
for `P`-almost every `ω`, `√(n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n)` under
`bootstrapSampleLaw (Fin (n + 1)) x_n` converges in distribution to
`gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩`. -/
theorem ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦
        √(n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) P' :=
  ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal_of_pairwise tendsto_id
    (fun _ _ hij ↦ hindep.indepFun hij) hident hLp hZ

/-- **Studentized Bickel–Freedman–Singh bootstrap central limit theorem**: for pairwise
independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P`
and `Var[X 0; P] ≠ 0`, and resample sizes `r n + 1` with `r n → ∞`, for `P`-almost every `ω`,
the Studentized bootstrap sample mean under
`bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.1 ω)` converges in distribution
to `gaussianReal 0 1`. -/
theorem ae_tendstoInDistribution_bootstrap_std_finiteMean_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (r n + 1) → ℝ) ↦
        (√(((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin (n + 1),
            (X k.val ω - TauCeti.finiteMean ℝ (fun l : Fin (n + 1) ↦ X l.val ω)) ^ 2))⁻¹ *
          (√(r n + 1 : ℝ) *
            (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun k : Fin (n + 1) ↦ X k.val ω))))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)) P' := by
  let v : ℝ := Var[X 0; P]
  have hv_pos : 0 < v := lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm
  have : IsProbabilityMeasure (gaussianReal 0 ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨v, hv_pos.le⟩
  let c : ℝ := √v
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
  have hc2 : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = ⟨v, hv_pos.le⟩ := NNReal.eq (Real.sq_sqrt hv_pos.le)
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single () (1 : ℝ))
  let X_vec : ℕ → Ω → EuclideanSpace ℝ Unit := fun i ω ↦ emb (X i ω)
  have hLp_vec : MemLp (X_vec 0) 2 P := emb.comp_memLp' hLp
  have hS_unit : TauCeti.covMatrix (P.map (X_vec 0)) () () = v := by
    rw [covMatrix_map_apply hLp_vec () ()]
    have heval (ω : Ω) : X_vec 0 ω () = X 0 ω := by simp [X_vec, emb]
    simp_rw [heval]
    exact covariance_self hLp.aemeasurable
  have hcov_ae := ae_tendsto_covMatrix_empiricalMeasureOfFintype hLp_vec
    (fun i j hij ↦ (hindep hij).comp emb.measurable emb.measurable)
    (fun i ↦ (hident i).comp emb.measurable)
  have hboot_ae := ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal_of_pairwise
    hr hindep hident hLp (HasLaw.id (μ := gaussianReal 0 ⟨v, hv_pos.le⟩))
  filter_upwards [hcov_ae, hboot_ae] with ω hω_cov hω_boot
  have hvar : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1),
      (X k.val ω - TauCeti.finiteMean ℝ (fun l : Fin (n + 1) ↦ X l.val ω)) ^ 2) atTop (𝓝 v) := by
    have hcov_unit := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω_cov ()) ())
    rw [hS_unit] at hcov_unit
    refine hcov_unit.congr fun n ↦ ?_
    rw [covMatrix_empiricalMeasureOfFintype_apply _ () (), Fintype.card_fin]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : X_vec k.val ω () = X k.val ω := by simp [X_vec, emb]
    have hmean :
        TauCeti.finiteMean ℝ (fun l : Fin (n + 1) ↦ X_vec l.val ω) () =
          TauCeti.finiteMean ℝ (fun l : Fin (n + 1) ↦ X l.val ω) := by
      rw [finiteMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [X_vec, emb]
    rw [hk, hmean, ← sq]
  let s : (n : ℕ) → (Fin (r n + 1) → ℝ) → ℝ := fun n _ ↦ √(((n + 1 : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin (n + 1), (X k.val ω - TauCeti.finiteMean ℝ (fun l : Fin (n + 1) ↦ X l.val ω)) ^ 2)
  have hs_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (bootstrapSampleLaw (Fin (r n + 1))
      (fun k : Fin (n + 1) ↦ X k.val ω)).real {y | ε ≤ |s n y - c|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [(Metric.tendsto_nhds.mp ((Real.continuous_sqrt.tendsto v).comp hvar)) ε hε]
        with n hn
      rw [show {y : Fin (r n + 1) → ℝ | ε ≤ |s n y - c|} = ∅ from by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa [Real.dist_eq, s] using hn, measureReal_empty]
  simpa only [div_eq_inv_mul, s] using tendstoInDistribution_div_gaussianReal_std hc_pos hω_boot
    (hc2 ▸ HasLaw.id (μ := gaussianReal 0 ⟨v, hv_pos.le⟩)) hZ (fun _ ↦ aemeasurable_const)
    hs_prob

end BootstrapWLLNAndCLT

end ProbabilityTheory

/-! ### 3. Varying-Center Strict-Fréchet and $C^1$ Stochastic Delta Method -/

namespace MeasureTheory

section VaryingCenterDelta

variable {ι E F Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {r : ι → ℝ} {T : (i : ι) → Ω i → E} {μ_seq : ι → E} {μ : E} {Z : Ω' → E}

private lemma exists_eventually_measureReal_norm_ge_lt_of_tendsto
    (hTZ : TendstoInDistribution (fun i ω ↦ r i • (T i ω - μ_seq i)) l Z P P') {η : ℝ}
    (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l, (P i).real {ω | R ≤ ‖r i • (T i ω - μ_seq i)‖} < η := by
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x (hx : (b : ℝ) + 1 ≤ ‖x‖) ↦
    show (a : ℝ) + 1 ≤ ‖x‖ from le_trans (by gcongr : (a : ℝ) + 1 ≤ (b : ℝ) + 1) hx
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]; obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun i ↦ ((P i).map (fun ω ↦ r i • (T i ω - μ_seq i))) (C M)) <
      ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hTZ.tendsto (hC_closed M)).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hTZ.forall_aemeasurable i)
    (hC_closed M).measurableSet] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

/-- **Varying-center asymptotic strict-Fréchet linearization in probability**. -/
theorem tendsto_measureReal_norm_smul_sub_fderiv_ge_of_tendsto
    {g : E → F} {g' : E →L[ℝ] F} (hr : Tendsto r l atTop) (hμ : Tendsto μ_seq l (𝓝 μ))
    (hTZ : TendstoInDistribution (fun i ω ↦ r i • (T i ω - μ_seq i)) l Z P P')
    (hg : HasStrictFDerivAt g g' μ) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (g (T i ω) - g (μ_seq i)) - g' (r i • (T i ω - μ_seq i))‖}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt_of_tendsto hTZ hη
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1; have hc_pos : 0 < ε / (2 * R) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hc_pos)
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / (δ / 2))),
    hμ.eventually (Metric.ball_mem_nhds μ (half_pos hδ_pos))] with i hi hri hμi
  have hri_pos : 0 < r i := (div_pos hR_pos (half_pos hδ_pos)).trans hri
  have hsub : {ω : Ω i | ε ≤ ‖r i • (g (T i ω) - g (μ_seq i)) - g' (r i • (T i ω - μ_seq i))‖} ⊆
      {ω : Ω i | R ≤ ‖r i • (T i ω - μ_seq i)‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    have hnorm_diff : ‖T i ω - μ_seq i‖ < δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hri_pos.le] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans ((div_lt_iff₀ (half_pos hδ_pos)).mp hri)) hri_pos.le
    have hdist_T : dist (T i ω) μ < δ := by
      rw [dist_eq_norm, show T i ω - μ = (T i ω - μ_seq i) + (μ_seq i - μ) by abel]
      have htri : ‖(T i ω - μ_seq i) + (μ_seq i - μ)‖ ≤ ‖T i ω - μ_seq i‖ + ‖μ_seq i - μ‖ :=
        norm_add_le _ _
      have hμ_lt : ‖μ_seq i - μ‖ < δ / 2 := by rwa [← dist_eq_norm]
      linarith
    have hpair : dist (T i ω, μ_seq i) (μ, μ) < δ := by
      rw [Prod.dist_eq]; exact max_lt hdist_T (hμi.trans (half_lt_self hδ_pos))
    have hlt_eps : ‖r i • (g (T i ω) - g (μ_seq i)) - g' (r i • (T i ω - μ_seq i))‖ < ε := by
      rw [show r i • (g (T i ω) - g (μ_seq i)) - g' (r i • (T i ω - μ_seq i)) =
          r i • (g (T i ω) - g (μ_seq i) - g' (T i ω - μ_seq i)) by rw [map_smul, ← smul_sub],
        norm_smul, Real.norm_of_nonneg hri_pos.le]
      calc r i * ‖g (T i ω) - g (μ_seq i) - g' (T i ω - μ_seq i)‖
          ≤ r i * (ε / (2 * R) * ‖T i ω - μ_seq i‖) :=
            mul_le_mul_of_nonneg_left (hδ hpair) hri_pos.le
        _ = ε / (2 * R) * ‖r i • (T i ω - μ_seq i)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hri_pos.le]; ring
        _ ≤ ε / (2 * R) * R := mul_le_mul_of_nonneg_left hlt.le hc_pos.le
        _ = ε / 2 := by field_simp [hR_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hlt_eps hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub (measure_ne_top (P i) _)).trans_lt hi

/-- **Varying-center normed-space stochastic delta method**. -/
theorem TendstoInDistribution.smul_sub_of_hasStrictFDerivAt
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] [l.IsCountablyGenerated]
    {g : E → F} {g' : E →L[ℝ] F}
    (hTZ : TendstoInDistribution (fun i ω ↦ r i • (T i ω - μ_seq i)) l Z P P')
    (hr : Tendsto r l atTop) (hμ : Tendsto μ_seq l (𝓝 μ))
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (P i)) (hg : HasStrictFDerivAt g g' μ) :
    TendstoInDistribution (fun i ω ↦ r i • (g (T i ω) - g (μ_seq i))) l (fun ω' ↦ g' (Z ω')) P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge (hTZ.continuous_comp g'.continuous)
    (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hgT i).sub_const (g (μ_seq i))))
    fun ε hε ↦ by simpa only [Function.comp_def, dist_eq_norm] using
      tendsto_measureReal_norm_smul_sub_fderiv_ge_of_tendsto hr hμ hTZ hg hε

/-- **Scalar varying-center strict-differentiability delta method**. -/
theorem TendstoInDistribution.mul_sub_of_hasStrictDerivAt [l.IsCountablyGenerated]
    {T : (i : ι) → Ω i → ℝ} {μ_seq : ι → ℝ} {μ d : ℝ} {Z : Ω' → ℝ} {g : ℝ → ℝ}
    (hTZ : TendstoInDistribution (fun i ω ↦ r i * (T i ω - μ_seq i)) l Z P P')
    (hr : Tendsto r l atTop) (hμ : Tendsto μ_seq l (𝓝 μ))
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (P i)) (hg : HasStrictDerivAt g d μ) :
    TendstoInDistribution (fun i ω ↦ r i * (g (T i ω) - g (μ_seq i))) l (fun ω' ↦ d * Z ω')
      P P' := by
  simpa only [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply, mul_comm _ d] using
    hTZ.smul_sub_of_hasStrictFDerivAt hr hμ hgT hg.hasStrictFDerivAt

/-- **Scalar varying-center $C^1$ stochastic delta method**. -/
theorem TendstoInDistribution.mul_sub_of_hasDerivAt_of_continuousAt [l.IsCountablyGenerated]
    {T : (i : ι) → Ω i → ℝ} {μ_seq : ι → ℝ} {μ : ℝ} {Z : Ω' → ℝ} {g g' : ℝ → ℝ}
    (hTZ : TendstoInDistribution (fun i ω ↦ r i * (T i ω - μ_seq i)) l Z P P')
    (hr : Tendsto r l atTop) (hμ : Tendsto μ_seq l (𝓝 μ))
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (P i))
    (hg_deriv : ∀ᶠ x in 𝓝 μ, HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' μ) :
    TendstoInDistribution (fun i ω ↦ r i * (g (T i ω) - g (μ_seq i))) l
      (fun ω' ↦ g' μ * Z ω') P P' :=
  hTZ.mul_sub_of_hasStrictDerivAt hr hμ hgT
    (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hg_deriv hg'_cont)

end VaryingCenterDelta

end MeasureTheory

/-! ### 4. Affine Rescaling and Symmetry Identities for Quantiles and Pushforward CDFs -/

namespace ProbabilityTheory

section BootstrapQuantiles

/-- Positive affine rescaling of `ProbabilityTheory.genInvCdf`. -/
theorem IsCdf.genInvCdf_comp_mul_sub {F : ℝ → ℝ} (hF : IsCdf F) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    genInvCdf (fun t ↦ F (r * (t - c))) β = c + r⁻¹ * genInvCdf F β := by
  rw [show (fun t : ℝ ↦ F (r * (t - c))) = fun t : ℝ ↦ F ((t - c) / r⁻¹) by
    funext t; rw [div_inv_eq_mul, mul_comm],
    hF.genInvCdf_comp_sub_div c (inv_pos.mpr hr) hβ0 hβ1, add_comm]

/-- Reflection identity for `ProbabilityTheory.genInvCdf` of a symmetric continuous strictly
increasing cumulative distribution function. -/
theorem IsCdf.genInvCdf_one_sub_eq_neg_of_symm {H : ℝ → ℝ} (hH : IsCdf H) (hH_cont : Continuous H)
    (hH_strict : StrictMono H) (hH_symm : ∀ x : ℝ, H (-x) = 1 - H x)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : genInvCdf H (1 - β) = -genInvCdf H β :=
  hH_strict.injective (by rw [hH.apply_genInvCdf hH_cont (by linarith) (by linarith), hH_symm,
    hH.apply_genInvCdf hH_cont hβ0 hβ1])

/-- Pushforward CDF scaling identity. -/
theorem cdf_map_comp_mul_sub {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {θ : Ω' → ℝ} (hθ : AEMeasurable θ Q) (c : ℝ) {r : ℝ}
    (hr : 0 < r) (t : ℝ) : cdf (Q.map θ) t = cdf (Q.map (fun y ↦ r * (θ y - c))) (r * (t - c)) := by
  rw [← sublevelCdf_eq_cdf_map hθ t,
    ← sublevelCdf_eq_cdf_map ((hθ.sub_const c).const_mul r) (r * (t - c)),
    sublevelCdf_apply, sublevelCdf_apply]
  congr 2; ext y; simp only [mul_le_mul_iff_right₀ hr, sub_le_sub_iff_right]

end BootstrapQuantiles

end ProbabilityTheory
