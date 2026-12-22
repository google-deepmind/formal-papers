module

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Pólya Uniform Orthant Convergence and Studentized Covariance Whitening

This module establishes the multivariate Pólya uniform orthant convergence theorem on
`EuclideanSpace ℝ ι` (`[Fintype ι]`), quantitative Lipschitz regularity of the standard normal
orthant cumulative distribution function, coordinatewise Slutsky orthant perturbation bounds, and
uniform orthant convergence of Studentized inverse-covariance-square-root whitened statistics:

1. **Multivariate cumulative distribution function and standard normal orthant product**:
   `ProbabilityTheory.orthantCdf μ t = μ.real {x | ∀ j, x j ≤ t j}`, coordinatewise marginal
   subadditivity, null-frontier regularity under atomless coordinate marginals,
   `ProbabilityTheory.multivariateStdNormalCdf t = ∏ j, cdf (gaussianReal 0 1) (t j)`, exact
   orthant mass `(multivariateGaussian 0 1).real {x | ∀ j, x j ≤ t j} = multivariateStdNormalCdf t`,
   and `(√(2 * π))⁻¹` coordinate-sum Lipschitz bounds.
2. **Multivariate Pólya uniform orthant convergence theorem**: inclusion–exclusion representation of
   half-open rectangular boxes via orthant corners, weak convergence from pointwise orthant
   convergence along arbitrary filters, uniform `sSup` orthant convergence along weakly convergent
   families whose limit has atomless coordinate marginals, and the exact distributional equivalence
   `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant`.
3. **Coordinatewise Slutsky orthant perturbation and Studentized covariance whitening**:
   deterministic finite-sample orthant sandwich bounds, invariance of uniform orthant convergence
   under coordinatewise convergence in probability, and uniform orthant convergence of
   `ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Σ_hat i ω))⁻¹ (X i ω)` when `X i → N(0, Σ)` in
   distribution (`Σ.PosDef`) and symmetric estimators `Σ_hat i → Σ` entrywise in probability.
4. **Non-vacuity witnesses**: `[Nontrivial]` positive and negative witnesses on
   `EuclideanSpace ℝ (Fin 2)` with a non-diagonal correlated `2 × 2` positive-definite covariance
   matrix and perturbed consistent symmetric covariance estimators.

## Main declarations

* `ProbabilityTheory.orthantCdf`, `ProbabilityTheory.multivariateStdNormalCdf`,
  `ProbabilityTheory.multivariateGaussian_zero_one_real_orthant`,
  `ProbabilityTheory.abs_multivariateStdNormalCdf_sub_le_sum`,
  `ProbabilityTheory.multivariateStdNormalCdf_add_const_sub_le`.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_tendsto_orthantCdf`,
  `MeasureTheory.ProbabilityMeasure.tendsto_sSup_abs_orthantCdf_sub_of_tendsto`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_sSup_abs_orthantCdf_sub`,
  `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff_sSup_orthant`,
  `ProbabilityTheory.tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant`.
* `ProbabilityTheory.sSup_orthant_sub_multivariateStdNormalCdf_le`,
  `ProbabilityTheory.tendsto_sSup_orthant_of_tendsto_prob_coord_sub`,
  `ProbabilityTheory.tendstoInDistribution_inv_cfc_sqrt_hat_multivariateGaussian`,
  `ProbabilityTheory.tendsto_sSup_orthant_inv_cfc_sqrt_hat`.
* `ProbabilityTheory.exists_multivariatePolya_whitening_witness`,
  `ProbabilityTheory.exists_not_tendsto_sSup_orthant_shift_witness`.

## References

* Harvey Klyne, Rajen D. Shah, *Average partial effect estimation using double machine
  learning*, arXiv:2308.09207 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Multivariate Cumulative Distribution Function and Standard Normal Orthant Product -/

namespace ProbabilityTheory
section MultivariateCdf
/-- Multivariate cumulative distribution function of a Borel measure `μ` on `EuclideanSpace ℝ ι`,
evaluated on the closed lower orthant `{x | ∀ j, x j ≤ t j}`. -/
noncomputable def orthantCdf {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (t : ι → ℝ) : ℝ :=
  μ.real {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j}

theorem orthantCdf_def {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (t : ι → ℝ) :
    orthantCdf μ t = μ.real {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} := by rfl

theorem orthantCdf_apply {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (t : ι → ℝ) :
    orthantCdf μ t = μ.real {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} := by rfl

private lemma isClosed_orthant {ι : Type*} (t : ι → ℝ) :
    IsClosed {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} := by
  have heq : {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} =
      ⋂ j : ι, {x : EuclideanSpace ℝ ι | x j ≤ t j} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) continuous_const

private lemma measurable_coord_euclideanSpace {ι : Type*} [Finite ι] (j : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ x j) :=
  ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma measurableSet_orthant {ι : Type*} [Finite ι] (t : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} :=
  (isClosed_orthant t).measurableSet

/-- `orthantCdf μ t` is always nonnegative. -/
theorem orthantCdf_nonneg {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (t : ι → ℝ) :
    0 ≤ orthantCdf μ t :=
  measureReal_nonneg

/-- On a finite measure space, `orthantCdf μ t` is bounded above by the total mass
`μ.real Set.univ`. -/
theorem orthantCdf_le_measureReal_univ {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (t : ι → ℝ) :
    orthantCdf μ t ≤ μ.real Set.univ :=
  measureReal_mono (Set.subset_univ _)

/-- For a probability measure `μ`, `orthantCdf μ t ≤ 1`. -/
theorem orthantCdf_le_one {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (t : ι → ℝ) :
    orthantCdf μ t ≤ 1 :=
  (orthantCdf_le_measureReal_univ μ t).trans_eq (by simp)

/-- For a finite measure `μ`, `orthantCdf μ` is componentwise monotone. -/
theorem orthantCdf_mono {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    Monotone (orthantCdf μ) := fun _ _ htu ↦
  measureReal_mono fun _ hx j ↦ (hx j).trans (htu j)

/-- Pushforward evaluation of `orthantCdf` along a `P`-a.e. measurable random vector
`X : Ω → EuclideanSpace ℝ ι` (`[Finite ι]`). -/
theorem orthantCdf_map {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) (t : ι → ℝ) :
    orthantCdf (P.map X) t = P.real {ω | ∀ j, X ω j ≤ t j} := by
  simp only [orthantCdf_apply, Measure.real,
    Measure.map_apply_of_aemeasurable hX (measurableSet_orthant t)]
  rfl

/-- For finite measures `μ` and `ν`, `t ↦ |orthantCdf μ t - orthantCdf ν t|` is bounded
above on `ι → ℝ`. -/
theorem bddAbove_range_abs_orthantCdf_sub {ι : Type*}
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun t : ι → ℝ ↦ |orthantCdf μ t - orthantCdf ν t|) :=
  ⟨μ.real Set.univ + ν.real Set.univ, by
    rintro _ ⟨t, rfl⟩
    exact (abs_sub _ _).trans <| add_le_add
      ((abs_of_nonneg (orthantCdf_nonneg μ t)).trans_le
        (orthantCdf_le_measureReal_univ μ t))
      ((abs_of_nonneg (orthantCdf_nonneg ν t)).trans_le
        (orthantCdf_le_measureReal_univ ν t))⟩

/-- For any finite measure `P` and bounded target function `G : (ι → ℝ) → ℝ` with `G t ∈ [0, 1]`,
`t ↦ |P.real {ω | ∀ j, X ω j ≤ t j} - G t|` is bounded above on `ι → ℝ`. -/
theorem bddAbove_range_abs_orthant_sub {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    {G : (ι → ℝ) → ℝ} (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    BddAbove (Set.range fun t : ι → ℝ ↦ |P.real {ω | ∀ j, X ω j ≤ t j} - G t|) :=
  ⟨P.real Set.univ + 1, by
    rintro _ ⟨t, rfl⟩
    exact (abs_sub _ _).trans <| add_le_add
      ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))
      ((abs_of_nonneg (hG0 t)).trans_le (hG1 t))⟩

/-- **Coordinatewise marginal subadditivity of `orthantCdf`**: for a probability measure `μ` on
`EuclideanSpace ℝ ι` (`[Fintype ι]`) and `t ≤ u` in `ι → ℝ`, the orthant increment
`orthantCdf μ u - orthantCdf μ t` is bounded by the sum of the 1D coordinate marginal CDF
increments. -/
theorem orthantCdf_sub_le_sum_cdf_map {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {t u : ι → ℝ} (htu : t ≤ u) :
    orthantCdf μ u - orthantCdf μ t ≤
      ∑ j : ι, (cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (u j) -
        cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (t j)) := by
  let A : Set (EuclideanSpace ℝ ι) := {x | ∀ j, x j ≤ t j}
  let B : Set (EuclideanSpace ℝ ι) := {x | ∀ j, x j ≤ u j}
  have hAB : A ⊆ B := fun _ hx j ↦ (hx j).trans (htu j)
  have hdiff : orthantCdf μ u - orthantCdf μ t = μ.real (B \ A) :=
    (measureReal_sdiff (μ := μ) hAB (measurableSet_orthant t)).symm
  have hsub : B \ A ⊆ ⋃ j : ι, {x : EuclideanSpace ℝ ι | x j ∈ Set.Ioc (t j) (u j)} := by
    intro x ⟨hxB, hxA⟩
    simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hxA
    obtain ⟨j, hj⟩ := hxA
    exact Set.mem_iUnion.mpr ⟨j, hj, hxB j⟩
  rw [hdiff]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hproj : Measurable (fun x : EuclideanSpace ℝ ι ↦ x j) := measurable_coord_euclideanSpace j
  let _ : IsProbabilityMeasure (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have heq : μ.real {x : EuclideanSpace ℝ ι | x j ∈ Set.Ioc (t j) (u j)} =
      (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)).real (Set.Ioc (t j) (u j)) := by
    simp only [Measure.real, Measure.map_apply hproj measurableSet_Ioc]; rfl
  rw [heq, Measure.measureReal_Ioc_eq_cdf_sub _ (htu j)]

/-- If every 1D coordinate marginal `μ.map (fun x ↦ x j)` (`[Finite ι]`) has no atoms, then every
closed lower orthant `{x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j}` is a `μ`-continuity set (its
topological frontier has `μ`-measure zero). -/
theorem measure_frontier_orthant_eq_zero {ι : Type*} [Finite ι]
    (μ : Measure (EuclideanSpace ℝ ι))
    (hatom : ∀ j : ι, NullSingletonClass (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)))
    (t : ι → ℝ) :
    μ (frontier {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j}) = 0 := by
  let O : Set (EuclideanSpace ℝ ι) := {x | ∀ j, x j ≤ t j}
  let U : Set (EuclideanSpace ℝ ι) := {x | ∀ j, x j < t j}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : ι, {x : EuclideanSpace ℝ ι | x j < t j} := by ext x; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  have hUO : U ⊆ interior O := hU_open.subset_interior_iff.mpr fun _ hx j ↦ (hx j).le
  have hfront : frontier O ⊆ ⋃ j : ι, {x : EuclideanSpace ℝ ι | x j = t j} := by
    intro x ⟨hx_cl, hx_int⟩
    have hxO : x ∈ O := by
      have hcl : closure O = O := (isClosed_orthant t).closure_eq
      rwa [hcl] at hx_cl
    have hxU : x ∉ U := fun h ↦ hx_int (hUO h)
    simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at hxU
    obtain ⟨j, hj⟩ := hxU
    exact Set.mem_iUnion.mpr ⟨j, le_antisymm (hxO j) hj⟩
  refine measure_mono_null hfront ((measure_iUnion_null_iff).mpr fun j ↦ ?_)
  have hproj : Measurable (fun x : EuclideanSpace ℝ ι ↦ x j) := measurable_coord_euclideanSpace j
  have hpre : {x : EuclideanSpace ℝ ι | x j = t j} =
      (fun x : EuclideanSpace ℝ ι ↦ x j) ⁻¹' ({t j} : Set ℝ) := rfl
  let _ : NullSingletonClass (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) := hatom j
  rw [hpre, ← Measure.map_apply hproj (measurableSet_singleton (t j))]
  exact measure_singleton (t j)
end MultivariateCdf

section MultivariateStdNormalCdf
/-- Standard multivariate Gaussian cumulative distribution function on `ι → ℝ` (`[Fintype ι]`),
defined as the coordinate product `∏ j : ι, cdf (gaussianReal 0 1) (t j)`. -/
noncomputable def multivariateStdNormalCdf {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ :=
  ∏ j : ι, cdf (gaussianReal 0 1) (t j)

theorem multivariateStdNormalCdf_def {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    multivariateStdNormalCdf t = ∏ j : ι, cdf (gaussianReal 0 1) (t j) := by rfl

theorem multivariateStdNormalCdf_apply {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    multivariateStdNormalCdf t = ∏ j : ι, cdf (gaussianReal 0 1) (t j) := by rfl

/-- `multivariateStdNormalCdf t` is nonnegative for all `t : ι → ℝ`. -/
theorem multivariateStdNormalCdf_nonneg {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    0 ≤ multivariateStdNormalCdf t :=
  Finset.prod_nonneg fun j _ ↦ cdf_nonneg (gaussianReal 0 1) (t j)

/-- `multivariateStdNormalCdf t ≤ 1` for all `t : ι → ℝ`. -/
theorem multivariateStdNormalCdf_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    multivariateStdNormalCdf t ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ cdf_nonneg (gaussianReal 0 1) (t j))
    fun j _ ↦ cdf_le_one (gaussianReal 0 1) (t j)

/-- `multivariateStdNormalCdf` is componentwise monotone on `ι → ℝ`. -/
theorem multivariateStdNormalCdf_mono {ι : Type*} [Fintype ι] :
    Monotone (multivariateStdNormalCdf (ι := ι)) := fun t _ htu ↦
  Finset.prod_le_prod₀ (fun j _ ↦ cdf_nonneg (gaussianReal 0 1) (t j))
    fun j _ ↦ monotone_cdf (gaussianReal 0 1) (htu j)

/-- `multivariateStdNormalCdf` is continuous on `ι → ℝ`. -/
theorem continuous_multivariateStdNormalCdf {ι : Type*} [Fintype ι] :
    Continuous (multivariateStdNormalCdf (ι := ι)) := by
  have h1d : Continuous (cdf (gaussianReal 0 1)) :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  exact continuous_finsetProd Finset.univ fun j _ ↦ h1d.comp (continuous_apply j)

/-- **Standard multivariate Gaussian orthant factorization**: under `multivariateGaussian 0 1` on
`EuclideanSpace ℝ ι`, the real mass of the lower orthant `{x | ∀ j, x j ≤ t j}` equals
`multivariateStdNormalCdf t = ∏ j : ι, cdf (gaussianReal 0 1) (t j)`. -/
theorem multivariateGaussian_zero_one_real_orthant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) :
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).real {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} =
      multivariateStdNormalCdf t := by
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.real,
    Measure.map_apply htoLp_meas (measurableSet_orthant t)]
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
      {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} = Set.univ.pi (fun j : ι ↦ Set.Iic (t j)) := by
    ext y; simp [Pi.le_def]
  rw [hpre, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [multivariateStdNormalCdf_apply, cdf_eq_real, Measure.real]

/-- Under `multivariateGaussian 0 1` on `EuclideanSpace ℝ ι`, `orthantCdf` equals
`multivariateStdNormalCdf`. -/
theorem orthantCdf_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) :
    orthantCdf (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) t = multivariateStdNormalCdf t :=
  multivariateGaussian_zero_one_real_orthant t

/-- **Coordinate-sum Lipschitz bound for `multivariateStdNormalCdf`**: for all `u, t : ι → ℝ`,
`|multivariateStdNormalCdf u - multivariateStdNormalCdf t| ≤ (√(2 * π))⁻¹ * ∑ j, |u j - t j|`. -/
theorem abs_multivariateStdNormalCdf_sub_le_sum {ι : Type*} [Fintype ι] (u t : ι → ℝ) :
    |multivariateStdNormalCdf u - multivariateStdNormalCdf t| ≤
      (√(2 * π))⁻¹ * ∑ j : ι, |u j - t j| := by
  have hunit (v : ι → ℝ) (j : ι) (_ : j ∈ Finset.univ) : |cdf (gaussianReal 0 1) (v j)| ≤ 1 := by
    rw [abs_of_nonneg (cdf_nonneg (gaussianReal 0 1) (v j))]
    exact cdf_le_one (gaussianReal 0 1) (v j)
  calc
    |multivariateStdNormalCdf u - multivariateStdNormalCdf t|
        ≤ ∑ j : ι, |cdf (gaussianReal 0 1) (u j) - cdf (gaussianReal 0 1) (t j)| :=
      TauCeti.abs_prod_sub_prod_le_sum_abs_sub Finset.univ (hunit u) (hunit t)
    _ ≤ ∑ j : ι, (√(2 * π))⁻¹ * |u j - t j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [NNReal.coe_one, mul_one] using
        abs_cdf_gaussianReal_sub_le 0 (v := 1) one_ne_zero (u j) (t j)
    _ = (√(2 * π))⁻¹ * ∑ j : ι, |u j - t j| := (Finset.mul_sum _ _ _).symm

/-- **Quantitative uniform-shift Lipschitz bound for `multivariateStdNormalCdf`**: for `0 ≤ δ` and
`t : ι → ℝ`, shifting every coordinate by `δ` increases `multivariateStdNormalCdf` by at most
`card ι * (√(2 * π))⁻¹ * δ ≤ card ι * δ`. -/
theorem multivariateStdNormalCdf_add_const_sub_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    0 ≤ multivariateStdNormalCdf (fun j ↦ t j + δ) - multivariateStdNormalCdf t ∧
      multivariateStdNormalCdf (fun j ↦ t j + δ) - multivariateStdNormalCdf t ≤
        (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ ∧
      multivariateStdNormalCdf (fun j ↦ t j + δ) - multivariateStdNormalCdf t ≤
        (Fintype.card ι : ℝ) * δ := by
  have hmono : multivariateStdNormalCdf t ≤ multivariateStdNormalCdf (fun j ↦ t j + δ) :=
    multivariateStdNormalCdf_mono fun j ↦ by linarith
  have h1 : multivariateStdNormalCdf (fun j ↦ t j + δ) - multivariateStdNormalCdf t ≤
      (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ := by
    have habs := abs_multivariateStdNormalCdf_sub_le_sum (fun j ↦ t j + δ) t
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at habs
    have hsum : (∑ j : ι, |(t j + δ) - t j|) = (Fintype.card ι : ℝ) * δ := by
      simp [abs_of_nonneg hδ]
    exact habs.trans_eq (by rw [hsum]; ring)
  have hinv_le : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [Real.two_le_pi]))
  have h2 : (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ ≤ (Fintype.card ι : ℝ) * δ :=
    (by gcongr : (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ ≤ (Fintype.card ι : ℝ) * 1 * δ).trans_eq
      (by ring)
  exact ⟨sub_nonneg.mpr hmono, h1, h1.trans h2⟩
end MultivariateStdNormalCdf
end ProbabilityTheory

/-! ### 2. Multivariate Pólya Uniform Orthant Convergence Theorem -/

section MultivariatePolyaHelpers
private lemma sum_powerset_neg_one_pow_card {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    (∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card) = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction with
  | empty => simp
  | insert j₀ T₀ hj₀ _ =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_nonempty j₀ T₀).ne_empty,
      Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hcancel : (∑ x ∈ T₀.powerset, (-1 : ℝ) ^ (insert j₀ x).card) =
          -(∑ x ∈ T₀.powerset, (-1 : ℝ) ^ x.card) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ hj₀ (Finset.mem_powerset.mp hx h)), pow_succ]
        ring
      rw [hcancel, add_neg_cancel]
    · intro x hx y hy hxy
      simpa only [Finset.erase_insert (fun h ↦ hj₀ (Finset.mem_powerset.mp hx h)),
        Finset.erase_insert (fun h ↦ hj₀ (Finset.mem_powerset.mp hy h))] using
        congrArg (fun s ↦ s.erase j₀) hxy
    · rw [Finset.disjoint_left]; intro s hs1 hs2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs2
      exact hj₀ (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self j₀ x))

private lemma indicator_halfOpenBox_eq_sum_orthant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : a ≤ b) (x : EuclideanSpace ℝ ι) :
    ({y : EuclideanSpace ℝ ι | ∀ j, a j < y j ∧ y j ≤ b j}).indicator
        (fun _ ↦ (1 : ℝ)) x =
      ∑ S : Finset ι, (-1 : ℝ) ^ S.card *
        ({y : EuclideanSpace ℝ ι | ∀ j, y j ≤ if j ∈ S then a j else b j}).indicator
          (fun _ ↦ (1 : ℝ)) x := by
  by_cases hxb : ∀ j, x j ≤ b j
  · let T : Finset ι := Finset.univ.filter fun j ↦ x j ≤ a j
    have hmem_orth (S : Finset ι) :
        (∀ j, x j ≤ if j ∈ S then a j else b j) ↔ S ⊆ T :=
      ⟨fun h j hjS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hjS] using h j⟩,
        fun hST j ↦ by
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte]; exact (Finset.mem_filter.mp (hST hjS)).2
          · simp only [hjS, ↓reduceIte]; exact hxb j⟩
    have hrhs : (∑ S : Finset ι, (-1 : ℝ) ^ S.card *
          ({y : EuclideanSpace ℝ ι | ∀ j, y j ≤ if j ∈ S then a j else b j}).indicator
            (fun _ ↦ (1 : ℝ)) x) = ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card := by
      rw [← Finset.sum_subset (Finset.subset_univ T.powerset)]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hxS : x ∈ {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ if j ∈ S then a j else b j} :=
          (hmem_orth S).mpr (Finset.mem_powerset.mp hS)
        simp [Set.indicator_of_mem hxS]
      · intro S _ hSnot
        have hxS : x ∉ {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ if j ∈ S then a j else b j} :=
          fun h ↦ hSnot (Finset.mem_powerset.mpr ((hmem_orth S).mp h))
        simp [Set.indicator_of_notMem hxS]
    rw [hrhs, sum_powerset_neg_one_pow_card T]
    by_cases hT : T = ∅
    · have hbox : x ∈ {y : EuclideanSpace ℝ ι | ∀ j, a j < y j ∧ y j ≤ b j} := fun j ↦
        ⟨lt_of_not_ge fun hle ↦ Finset.notMem_empty j
          (hT ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩), hxb j⟩
      simp [hT, Set.indicator_of_mem hbox]
    · obtain ⟨j, hjT⟩ := Finset.ne_empty_iff_nonempty.mp hT
      have hnbox : x ∉ {y : EuclideanSpace ℝ ι | ∀ j, a j < y j ∧ y j ≤ b j} :=
        fun hx ↦ not_lt_of_ge (Finset.mem_filter.mp hjT).2 (hx j).1
      simp [hT, Set.indicator_of_notMem hnbox]
  · have hnbox : x ∉ {y : EuclideanSpace ℝ ι | ∀ j, a j < y j ∧ y j ≤ b j} :=
      fun hx ↦ hxb fun j ↦ (hx j).2
    rw [Set.indicator_of_notMem hnbox]
    push Not at hxb
    obtain ⟨j₀, hj₀⟩ := hxb
    symm; refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hnot : x ∉ {y : EuclideanSpace ℝ ι | ∀ j, y j ≤ if j ∈ S then a j else b j} := fun hx ↦ by
      have hle := hx j₀
      by_cases hjS : j₀ ∈ S <;> simp only [hjS, ↓reduceIte] at hle
      · exact not_lt_of_ge (hle.trans (hab j₀)) hj₀
      · exact not_lt_of_ge hle hj₀
    simp [Set.indicator_of_notMem hnot]

private lemma measurableSet_halfOpenBox {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ j, a j < x j ∧ x j ≤ b j} := by
  have heq : {x : EuclideanSpace ℝ ι | ∀ j, a j < x j ∧ x j ≤ b j} =
      ⋂ j : ι, (fun x : EuclideanSpace ℝ ι ↦ x j) ⁻¹' Set.Ioc (a j) (b j) := by ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun j ↦
    (ProbabilityTheory.measurable_coord_euclideanSpace j) measurableSet_Ioc

private lemma measureReal_halfOpenBox_eq_sum_orthantCdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν] {a b : ι → ℝ} (hab : a ≤ b) :
    ν.real {x : EuclideanSpace ℝ ι | ∀ j, a j < x j ∧ x j ≤ b j} =
      ∑ S : Finset ι, (-1 : ℝ) ^ S.card *
        orthantCdf ν (fun j ↦ if j ∈ S then a j else b j) := by
  let B : Set (EuclideanSpace ℝ ι) := {x | ∀ j, a j < x j ∧ x j ≤ b j}
  let O : Finset ι → Set (EuclideanSpace ℝ ι) :=
    fun S ↦ {x | ∀ j, x j ≤ if j ∈ S then a j else b j}
  have hO_meas (S : Finset ι) : MeasurableSet (O S) :=
    ProbabilityTheory.measurableSet_orthant (fun j ↦ if j ∈ S then a j else b j)
  have hint_O (S : Finset ι) :
      Integrable (fun x ↦ (-1 : ℝ) ^ S.card * (O S).indicator (fun _ ↦ (1 : ℝ)) x) ν :=
    ((integrable_const (1 : ℝ)).indicator (hO_meas S)).const_mul _
  have h1 : ν.real B = ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
    rw [integral_indicator_const (1 : ℝ) (measurableSet_halfOpenBox a b), smul_eq_mul, mul_one]
  have hpt : (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x) =
      fun x ↦ ∑ S : Finset ι, (-1 : ℝ) ^ S.card * (O S).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; exact indicator_halfOpenBox_eq_sum_orthant hab x
  rw [h1, hpt, integral_finsetSum Finset.univ fun S _ ↦ hint_O S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hO_meas S), smul_eq_mul, mul_one,
    orthantCdf_apply]

private lemma exists_halfOpenCells_approx_bcf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : BoundedContinuousFunction (EuclideanSpace ℝ ι) ℝ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ (N : ℕ) (lo hi : (ι → Fin N) → ι → ℝ) (pt : (ι → Fin N) → EuclideanSpace ℝ ι),
      (∀ α, lo α ≤ hi α) ∧
      ∀ (ν : Measure (EuclideanSpace ℝ ι)), IsProbabilityMeasure ν →
        |(∫ x, F x ∂ν) -
            ∑ α : ι → Fin N, F (pt α) * ν.real {x | ∀ j, lo α j < x j ∧ x j ≤ hi α j}| ≤
          η + ‖F‖ * ν.real {x : EuclideanSpace ℝ ι | ∀ j, -R < x j ∧ x j ≤ R}ᶜ := by
  let K : Set (EuclideanSpace ℝ ι) := {x | ∀ j, x j ∈ Set.Icc (-R) R}
  have hK_compact : IsCompact K := by
    have heq : K = (WithLp.toLp 2) '' (Set.univ.pi fun _ : ι ↦ Set.Icc (-R) R) := by
      ext x; constructor
      · exact fun hx ↦ ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩
      · rintro ⟨y, hy, rfl⟩ j; exact hy j (Set.mem_univ j)
    rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨δ, hδ_pos, hδF⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous F.continuous.continuousOn) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R * √((Fintype.card ι : ℝ) + 1) / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let w : ℝ := 2 * R / (N : ℝ)
  have hw_pos : 0 < w := div_pos (by positivity) hN_pos
  have hw_lt : √((Fintype.card ι : ℝ) + 1) * w < δ := by
    have : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    have h1 := (div_lt_iff₀ hδ_pos).mp (hN₀.trans this)
    dsimp only [w]; rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith
  let lo : (ι → Fin N) → ι → ℝ := fun α j ↦ -R + (α j : ℝ) * w
  let hi : (ι → Fin N) → ι → ℝ := fun α j ↦ -R + ((α j : ℝ) + 1) * w
  let cell : (ι → Fin N) → Set (EuclideanSpace ℝ ι) :=
    fun α ↦ {x | ∀ j, lo α j < x j ∧ x j ≤ hi α j}
  let pt : (ι → Fin N) → EuclideanSpace ℝ ι := fun α ↦ WithLp.toLp 2 (hi α)
  let cubeR : Set (EuclideanSpace ℝ ι) := {x | ∀ j, -R < x j ∧ x j ≤ R}
  have hcell_disj : ∀ α β : ι → Fin N, α ≠ β → Disjoint (cell α) (cell β) := by
    intro α β hne; rw [Set.disjoint_left]; intro x hxα hxβ; apply hne; ext j; by_contra hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : ((α j : ℕ) : ℝ) + 1 ≤ ((β j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [(hxα j).2, (hxβ j).1, show hi α j ≤ lo β j by dsimp [hi, lo]; nlinarith]
    · have hle : ((β j : ℕ) : ℝ) + 1 ≤ ((α j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [(hxβ j).2, (hxα j).1, show hi β j ≤ lo α j by dsimp [hi, lo]; nlinarith]
  have hcell_cover (x : EuclideanSpace ℝ ι) (hx : x ∈ cubeR) : ∃ α : ι → Fin N, x ∈ cell α := by
    have hcoord (j : ι) : ∃ k : Fin N, -R + (k : ℝ) * w < x j ∧ x j ≤ -R + ((k : ℝ) + 1) * w := by
      let u : ℝ := (x j + R) / w
      have hu_pos : 0 < u := div_pos (by linarith [(hx j).1]) hw_pos
      have hu_le : u ≤ (N : ℝ) := by
        rw [div_le_iff₀ hw_pos]; linarith [(hx j).2, mul_div_cancel₀ (2 * R) hN_pos.ne']
      have hceil_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
      have hceil_le : ⌈u⌉₊ ≤ N := Nat.ceil_le.mpr hu_le
      let k : Fin N := ⟨⌈u⌉₊ - 1, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · have hk_lt : (k : ℝ) < u := Nat.lt_ceil.mp (by dsimp [k]; omega)
        linarith [(lt_div_iff₀ hw_pos).mp hk_lt]
      · have hk_eq : ((k : ℕ) : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
          exact_mod_cast (show (k : ℕ) + 1 = ⌈u⌉₊ by dsimp [k]; omega)
        have hu_le_k : u ≤ (k : ℝ) + 1 := hk_eq.symm ▸ Nat.le_ceil u
        linarith [(div_le_iff₀ hw_pos).mp hu_le_k]
    choose α hα using hcoord; exact ⟨α, hα⟩
  have hpt_K (α : ι → Fin N) : pt α ∈ K := fun j ↦ by
    have hk_le : ((α j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (α j).isLt
    have hNw : (N : ℝ) * w = 2 * R := mul_div_cancel₀ _ hN_pos.ne'
    exact ⟨le_add_of_nonneg_right (by positivity), by dsimp [hi]; nlinarith⟩
  have hcell_F (α : ι → Fin N) (x : EuclideanSpace ℝ ι) (hx : x ∈ cell α) :
      |F x - F (pt α)| ≤ η := by
    have hxK : x ∈ K := fun j ↦
      ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (α j : ℝ) * w)).trans (hx j).1.le,
        (hx j).2.trans (hpt_K α j).2⟩
    have hsq : dist x (pt α) ^ 2 ≤ (Fintype.card ι : ℝ) * w ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc
        ∑ j : ι, dist (x j) ((pt α) j) ^ 2 ≤ ∑ _ : ι, w ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.dist_eq]
          refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 2
          have hxj := hx j; dsimp [lo, hi] at hxj ⊢; exact ⟨by linarith, by linarith⟩
        _ = (Fintype.card ι : ℝ) * w ^ 2 := by simp [nsmul_eq_mul]
    have hlt_sq : dist x (pt α) ^ 2 < (√((Fintype.card ι : ℝ) + 1) * w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hw_pos]
    have hdist : dist x (pt α) < δ :=
      (by nlinarith [dist_nonneg (x := x) (y := pt α),
        mul_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 1)) hw_pos] :
        dist x (pt α) < √((Fintype.card ι : ℝ) + 1) * w).trans hw_lt
    exact (Real.dist_eq (F x) (F (pt α)) ▸ hδF x hxK (pt α) (hpt_K α) hdist).le
  refine ⟨N, lo, hi, pt, fun α j ↦ by dsimp [lo, hi]; linarith, fun ν hν ↦ ?_⟩
  let _ : IsProbabilityMeasure ν := hν
  let G : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ ∑ α : ι → Fin N, (cell α).indicator (fun _ ↦ F (pt α)) x
  have hFG_bound (x : EuclideanSpace ℝ ι) :
      |F x - G x| ≤ η + ‖F‖ * cubeRᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ cubeR
    · obtain ⟨α₀, hxα₀⟩ := hcell_cover x hx
      have hGx : G x = F (pt α₀) := by
        dsimp only [G]; rw [Finset.sum_eq_single α₀]
        · exact Set.indicator_of_mem hxα₀ _
        · exact fun β _ hβ ↦
            Set.indicator_of_notMem (Set.disjoint_left.mp (hcell_disj α₀ β hβ.symm) hxα₀) _
        · exact fun hmem ↦ (hmem (Finset.mem_univ α₀)).elim
      rw [hGx, Set.indicator_of_notMem (show x ∉ cubeRᶜ by simp [hx]), mul_zero, add_zero]
      exact hcell_F α₀ x hxα₀
    · have hGx : G x = 0 := Finset.sum_eq_zero fun α _ ↦
        Set.indicator_of_notMem (fun hxα ↦ hx fun j ↦
          ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hxα j).1,
            (hxα j).2.trans (hpt_K α j).2⟩) _
      rw [hGx, sub_zero, Set.indicator_of_mem (show x ∈ cubeRᶜ from hx), mul_one]
      have hFx : |F x| ≤ ‖F‖ := (Real.norm_eq_abs (F x)).symm.trans_le (F.norm_coe_le_norm x)
      linarith
  have hint_cell (α : ι → Fin N) :
      Integrable ((cell α).indicator (fun _ : EuclideanSpace ℝ ι ↦ F (pt α))) ν :=
    (integrable_const (F (pt α))).indicator (measurableSet_halfOpenBox (lo α) (hi α))
  have hint_G : Integrable G ν := integrable_finsetSum Finset.univ fun α _ ↦ hint_cell α
  have hG_int : (∫ x, G x ∂ν) = ∑ α : ι → Fin N, F (pt α) * ν.real (cell α) := by
    rw [integral_finsetSum Finset.univ fun α _ ↦ hint_cell α]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_halfOpenBox (lo α) (hi α)), smul_eq_mul, mul_comm]
  have hcube_meas : MeasurableSet cubeR := measurableSet_halfOpenBox (fun _ ↦ -R) (fun _ ↦ R)
  have hrhs_int : Integrable (fun x ↦ η + ‖F‖ * cubeRᶜ.indicator (fun _ ↦ (1 : ℝ)) x) ν :=
    (integrable_const η).add (((integrable_const (1 : ℝ)).indicator hcube_meas.compl).const_mul ‖F‖)
  have hF_int : Integrable F ν := BoundedContinuousFunction.integrable ν F
  rw [← hG_int, ← integral_sub hF_int hint_G, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono ((hF_int.sub hint_G).norm) hrhs_int fun x ↦ ?_).trans ?_)
  · simpa only [Pi.sub_apply, Real.norm_eq_abs] using hFG_bound x
  · rw [integral_add (integrable_const η)
        (((integrable_const (1 : ℝ)).indicator hcube_meas.compl).const_mul ‖F‖),
      integral_const, smul_eq_mul, integral_const_mul,
      integral_indicator_const (1 : ℝ) hcube_meas.compl, smul_eq_mul, mul_one]
    have huniv : ν.real Set.univ = 1 := by simp
    rw [huniv, one_mul]

private lemma exists_orthant_grid_of_noAtoms {ι : Type*} [Finite ι] [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (hatom : ∀ j : ι, NullSingletonClass (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)))
    {η : ℝ} (hη : 0 < η) :
    ∃ (a b : ℝ) (M : ℕ) (q : Fin (M + 1) → ℝ),
      a < b ∧
      (∀ j : ι, cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) a < η) ∧
      (∀ j : ι, 1 - cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) b < η) ∧
      ∀ t : ι → ℝ, (∀ j, a ≤ t j) →
        ∃ G_lo G_hi : ι → Fin (M + 1),
          (∀ j, q (G_lo j) ≤ min (t j) b) ∧
          (∀ j, min (t j) b ≤ q (G_hi j)) ∧
          ∀ j, cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (q (G_hi j)) -
            cdf (μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (q (G_lo j)) ≤ η := by
  cases nonempty_fintype ι
  let μj : ι → Measure ℝ := fun j ↦ μ.map (fun x : EuclideanSpace ℝ ι ↦ x j)
  have hμj_prob (j : ι) : IsProbabilityMeasure (μj j) :=
    (Measure.isProbabilityMeasure_map_iff
      (ProbabilityTheory.measurable_coord_euclideanSpace j).aemeasurable).mpr inferInstance
  let Fj : ι → ℝ → ℝ := fun j ↦ cdf (μj j)
  have hFj_cont (j : ι) : Continuous (Fj j) := by
    let _ := hμj_prob j; let _ := hatom j; exact Measure.continuous_cdf_of_noAtoms (μj j)
  have htail_bot (j : ι) : ∃ aj : ℝ, Fj j aj < η := by
    let _ := hμj_prob j
    exact ((tendsto_cdf_atBot (μj j)).eventually (gt_mem_nhds hη)).exists
  have htail_top (j : ι) : ∃ bj : ℝ, 1 - η < Fj j bj := by
    let _ := hμj_prob j
    exact ((tendsto_cdf_atTop (μj j)).eventually (lt_mem_nhds (by linarith : 1 - η < 1))).exists
  choose aj haj using htail_bot; choose bj hbj using htail_top
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty aj
  let b : ℝ := max (a + 1) (Finset.univ.sup' Finset.univ_nonempty bj)
  have hab_lt : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha_bound (j : ι) : Fj j a < η := by
    let _ := hμj_prob j
    exact (monotone_cdf (μj j) (Finset.inf'_le aj (Finset.mem_univ j))).trans_lt (haj j)
  have hb_bound (j : ι) : 1 - Fj j b < η := by
    let _ := hμj_prob j
    have hle_b : bj j ≤ b :=
      (Finset.le_sup' bj (Finset.mem_univ j)).trans (le_max_right (a + 1) _)
    linarith [monotone_cdf (μj j) hle_b, hbj j]
  have hunif (j : ι) : ∃ δj > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist x y < δj → dist (Fj j x) (Fj j y) < η :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hFj_cont j).continuousOn) η hη
  choose δj hδj_pos hδj using hunif
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / δ₀)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let step : ℝ := (b - a) / (M : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab_lt) hM_pos
  have hstep_lt : step < δ₀ := by
    have : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self M₀
    exact (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀' hδ₀_pos).mp (hM₀.trans this))
  let q : Fin (M + 1) → ℝ := fun m ↦ a + (m : ℝ) * step
  have hq_last : q (Fin.last M) = b := by dsimp [q, step]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  have hq_Icc (m : Fin (M + 1)) : q m ∈ Set.Icc a b := by
    have hm_le : ((m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hMs : (M : ℝ) * step = b - a := mul_div_cancel₀ _ hM_pos.ne'
    exact ⟨le_add_of_nonneg_right (by positivity), by dsimp [q]; nlinarith⟩
  have hq_inc (j : ι) (m : Fin M) : Fj j (q m.succ) - Fj j (q m.castSucc) < η := by
    have hdist_q : dist (q m.succ) (q m.castSucc) < δj j := by
      have heq : dist (q m.succ) (q m.castSucc) = step := by
        rw [Real.dist_eq]; dsimp [q]; push_cast
        rw [show a + ((m : ℝ) + 1) * step - (a + (m : ℝ) * step) = step by ring,
          abs_of_pos hstep_pos]
      rw [heq]; exact hstep_lt.trans_le (Finset.inf'_le δj (Finset.mem_univ j))
    have hdF := hδj j (q m.succ) (hq_Icc m.succ) (q m.castSucc) (hq_Icc m.castSucc) hdist_q
    rw [Real.dist_eq] at hdF; exact (le_abs_self _).trans_lt hdF
  refine ⟨a, b, M, q, hab_lt, ha_bound, hb_bound, fun t hlow ↦ ?_⟩
  have hbracket (j : ι) : ∃ m_lo m_hi : Fin (M + 1),
      q m_lo ≤ min (t j) b ∧ min (t j) b ≤ q m_hi ∧ Fj j (q m_hi) - Fj j (q m_lo) ≤ η := by
    have ha_le : a ≤ min (t j) b := le_min (hlow j) hab_lt.le
    by_cases htop : min (t j) b = b
    · exact ⟨Fin.last M, Fin.last M, by rw [hq_last, htop], by rw [hq_last, htop],
        by rw [sub_self]; exact hη.le⟩
    · have hlt_b : min (t j) b < b := lt_of_le_of_ne (min_le_right (t j) b) htop
      let u : ℝ := (min (t j) b - a) / step
      have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha_le) hstep_pos.le
      have hu_lt : u < (M : ℝ) := by
        rw [div_lt_iff₀ hstep_pos]; linarith [mul_div_cancel₀ (b - a) hM_pos.ne']
      let k : Fin M := ⟨⌊u⌋₊, (Nat.floor_lt hu_nn).mpr hu_lt⟩
      refine ⟨k.castSucc, k.succ, ?_, ?_, (hq_inc j k).le⟩
      · have hmul := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hu_nn)
        dsimp [q] at *; linarith
      · have hmul := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one u)
        dsimp [q] at *; push_cast; linarith
  choose G_lo G_hi hG_lo hG_hi hG_inc using hbracket
  exact ⟨G_lo, G_hi, hG_lo, hG_hi, hG_inc⟩
end MultivariatePolyaHelpers

namespace MeasureTheory.ProbabilityMeasure
section MultivariatePolya
variable {ι κ : Type*} [Finite ι] {l : Filter κ}
  {μs : κ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
  {μ : ProbabilityMeasure (EuclideanSpace ℝ ι)}

/-- **Pointwise orthant convergence implies weak convergence**: along any filter `l`, if
`orthantCdf (μs i) t → orthantCdf μ t` for every `t : ι → ℝ`, then `μs` converges weakly
to `μ` on `EuclideanSpace ℝ ι`. -/
theorem tendsto_of_forall_tendsto_orthantCdf
    (h : ∀ t : ι → ℝ,
      Tendsto (fun i ↦ orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t)
        l (𝓝 (orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t))) :
    Tendsto μs l (𝓝 μ) := by
  classical
  cases nonempty_fintype ι
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro F
  rw [Metric.tendsto_nhds]; intro ε hε
  have hbox_lim {a b : ι → ℝ} (hab : a ≤ b) :
      Tendsto (fun i ↦ (μs i : Measure (EuclideanSpace ℝ ι)).real
          {x | ∀ j, a j < x j ∧ x j ≤ b j}) l
        (𝓝 ((μ : Measure (EuclideanSpace ℝ ι)).real {x | ∀ j, a j < x j ∧ x j ≤ b j})) := by
    simp_rw [measureReal_halfOpenBox_eq_sum_orthantCdf _ hab]
    exact tendsto_finsetSum Finset.univ fun S _ ↦
      (h (fun j ↦ if j ∈ S then a j else b j)).const_mul _
  let η : ℝ := ε / (2 * ‖F‖ + 4)
  have hη_pos : 0 < η := by positivity
  let cube : ℕ → Set (EuclideanSpace ℝ ι) :=
    fun M ↦ {x | ∀ j, -((M : ℝ) + 1) < x j ∧ x j ≤ (M : ℝ) + 1}
  have hcube_meas (M : ℕ) : MeasurableSet (cube M) :=
    measurableSet_halfOpenBox (fun _ ↦ -((M : ℝ) + 1)) (fun _ ↦ (M : ℝ) + 1)
  have hcube_mono : Monotone cube := fun M₁ M₂ hM x hx j ↦ by
    have hle : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
    exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hcube_iUnion : (⋃ M : ℕ, cube M) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine ⟨M, fun j ↦ ?_⟩
    have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have habs : |x j| < (M : ℝ) + 1 := by linarith
    exact ⟨neg_lt_of_abs_lt habs, le_of_lt (lt_of_abs_lt habs)⟩
  have hμ_cube : Tendsto (fun M : ℕ ↦ (μ : Measure (EuclideanSpace ℝ ι)).real (cube M))
      atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := (μ : Measure (EuclideanSpace ℝ ι))) hcube_mono
    rw [hcube_iUnion, measure_univ] at h1
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  obtain ⟨M, hM_gt⟩ := ((hμ_cube.eventually (lt_mem_nhds (by linarith : 1 - η < 1)))).exists
  let R : ℝ := (M : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hμ_compl : (μ : Measure (EuclideanSpace ℝ ι)).real (cube M)ᶜ < η := by
    rw [measureReal_compl (hcube_meas M)]
    have huniv : (μ : Measure (EuclideanSpace ℝ ι)).real Set.univ = 1 := by simp
    linarith
  have hμs_compl_ev : ∀ᶠ i in l,
      (μs i : Measure (EuclideanSpace ℝ ι)).real (cube M)ᶜ < η := by
    have hlim := hbox_lim (a := fun _ : ι ↦ -R) (b := fun _ : ι ↦ R) (fun _ ↦ by linarith)
    filter_upwards [hlim.eventually (lt_mem_nhds hM_gt)] with i hi
    rw [measureReal_compl (hcube_meas M)]
    have huniv : (μs i : Measure (EuclideanSpace ℝ ι)).real Set.univ = 1 := by simp
    change (μs i : Measure (EuclideanSpace ℝ ι)).real Set.univ -
      (μs i : Measure (EuclideanSpace ℝ ι)).real (cube M) < η
    linarith
  obtain ⟨N, lo, hi, pt, hlo_hi, happrox⟩ := exists_halfOpenCells_approx_bcf F hR_pos hη_pos
  let cell : (ι → Fin N) → Set (EuclideanSpace ℝ ι) :=
    fun α ↦ {x | ∀ j, lo α j < x j ∧ x j ≤ hi α j}
  have hsum_lim : Tendsto
      (fun i ↦ ∑ α : ι → Fin N, F (pt α) * (μs i : Measure (EuclideanSpace ℝ ι)).real (cell α)) l
      (𝓝 (∑ α : ι → Fin N, F (pt α) * (μ : Measure (EuclideanSpace ℝ ι)).real (cell α))) :=
    tendsto_finsetSum Finset.univ fun α _ ↦ (hbox_lim (hlo_hi α)).const_mul (F (pt α))
  filter_upwards [hμs_compl_ev, (Metric.tendsto_nhds.mp hsum_lim) η hη_pos] with i hi_compl hi_sum
  rw [Real.dist_eq]; rw [Real.dist_eq] at hi_sum
  have h1 := happrox (μs i : Measure (EuclideanSpace ℝ ι)) inferInstance
  have h2 := happrox (μ : Measure (EuclideanSpace ℝ ι)) inferInstance
  have hmul1 := mul_le_mul_of_nonneg_left hi_compl.le (norm_nonneg F)
  have hmul2 := mul_le_mul_of_nonneg_left hμ_compl.le (norm_nonneg F)
  have htri : |(∫ x, F x ∂(μs i : Measure (EuclideanSpace ℝ ι))) -
        (∫ x, F x ∂(μ : Measure (EuclideanSpace ℝ ι)))| < (2 * ‖F‖ + 3) * η := by
    linarith [abs_sub_le (∫ x, F x ∂(μs i : Measure _))
        (∑ α : ι → Fin N, F (pt α) * (μs i : Measure _).real (cell α))
        (∫ x, F x ∂(μ : Measure _)),
      abs_sub_le (∑ α : ι → Fin N, F (pt α) * (μs i : Measure _).real (cell α))
        (∑ α : ι → Fin N, F (pt α) * (μ : Measure _).real (cell α))
        (∫ x, F x ∂(μ : Measure _)),
      abs_sub_comm (∫ x, F x ∂(μ : Measure _))
        (∑ α : ι → Fin N, F (pt α) * (μ : Measure _).real (cell α))]
  refine htri.trans ?_
  dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg F]
end MultivariatePolya

private lemma orthantCdf_le_cdf_map_of_lt {ι : Type*} [Finite ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] {t : ι → ℝ} {a : ℝ} {j₀ : ι}
    (hj₀ : t j₀ < a) :
    orthantCdf ν t ≤ cdf (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j₀)) a := by
  have hproj := ProbabilityTheory.measurable_coord_euclideanSpace (ι := ι) j₀
  let _ : IsProbabilityMeasure (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j₀)) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have hsub : {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} ⊆ {x | x j₀ ≤ a} :=
    fun x hx ↦ (hx j₀).trans hj₀.le
  refine (measureReal_mono hsub).trans_eq ?_
  rw [cdf_eq_real, Measure.real, Measure.real, Measure.map_apply hproj measurableSet_Iic]; rfl

private lemma orthantCdf_sub_min_le {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] (t : ι → ℝ) {b c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ j : ι, 1 - cdf (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j)) b ≤ c) :
    orthantCdf ν t - orthantCdf ν (fun j ↦ min (t j) b) ≤ (Fintype.card ι : ℝ) * c := by
  refine (orthantCdf_sub_le_sum_cdf_map ν (fun j ↦ min_le_left (t j) b)).trans ?_
  calc
    (∑ j : ι, (cdf (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (t j) -
        cdf (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (min (t j) b))) ≤ ∑ _ : ι, c := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hproj := ProbabilityTheory.measurable_coord_euclideanSpace (ι := ι) j
      let _ : IsProbabilityMeasure (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j)) :=
        (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
      by_cases htb : t j ≤ b
      · rw [min_eq_left htb, sub_self]; exact hc
      · rw [min_eq_right (le_of_not_ge htb)]
        linarith [cdf_le_one (ν.map (fun x : EuclideanSpace ℝ ι ↦ x j)) (t j), hb j]
    _ = (Fintype.card ι : ℝ) * c := by simp [nsmul_eq_mul]

section MultivariatePolya
variable {ι κ : Type*} [Finite ι] {l : Filter κ}
  {μs : κ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
  {μ : ProbabilityMeasure (EuclideanSpace ℝ ι)}

/-- **Multivariate Pólya uniform orthant convergence theorem (forward direction)**: along any filter
`l`, if `μs → μ` weakly on `EuclideanSpace ℝ ι` and every 1D coordinate marginal of `μ` is atomless,
then `sSup_t |orthantCdf (μs i) t - orthantCdf μ t| → 0`. -/
theorem tendsto_sSup_abs_orthantCdf_sub_of_tendsto
    (hatom : ∀ j : ι, NullSingletonClass
      ((μ : Measure (EuclideanSpace ℝ ι)).map (fun x : EuclideanSpace ℝ ι ↦ x j)))
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
      |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
        orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t|)) l (𝓝 0) := by
  cases nonempty_fintype ι
  by_cases hι : Nonempty ι
  · let _ : Nonempty ι := hι
    have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    rw [Metric.tendsto_nhds]; intro ε hε
    let d : ℝ := (Fintype.card ι : ℝ)
    let η : ℝ := ε / (8 * d)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨a, b, M, q, hab_lt, ha_bound, hb_bound, hbracket⟩ :=
      exists_orthant_grid_of_noAtoms (μ : Measure (EuclideanSpace ℝ ι)) hatom hη_pos
    have horth_lim (t : ι → ℝ) :
        Tendsto (fun i ↦ orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t) l
          (𝓝 (orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t)) := by
      have hnull_pm : μ (frontier {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j}) = 0 := by
        simp [ProbabilityMeasure.coeFn_def,
          ProbabilityTheory.measure_frontier_orthant_eq_zero (μ : Measure _) hatom t]
      have hp := NNReal.tendsto_coe.mpr
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h hnull_pm)
      have hcoe (ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          (ν {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} : ℝ) =
            orthantCdf (ν : Measure (EuclideanSpace ℝ ι)) t := by
        rw [ProbabilityMeasure.coeFn_def, orthantCdf_apply, Measure.real]; rfl
      simpa only [hcoe] using hp
    have hmarg_lim (j : ι) (x₀ : ℝ) :
        Tendsto (fun i ↦ cdf ((μs i : Measure (EuclideanSpace ℝ ι)).map
            (fun x : EuclideanSpace ℝ ι ↦ x j)) x₀) l
          (𝓝 (cdf ((μ : Measure (EuclideanSpace ℝ ι)).map
            (fun x : EuclideanSpace ℝ ι ↦ x j)) x₀)) := by
      have hcont_j : Continuous (fun x : EuclideanSpace ℝ ι ↦ x j) :=
        (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
      have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h hcont_j
      let _ : NullSingletonClass (↑(μ.map fun x : EuclideanSpace ℝ ι ↦ x j) : Measure ℝ) := hatom j
      exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hmap_lim
        (Measure.continuous_cdf_of_noAtoms _).continuousAt
    have hgrid_ev : ∀ᶠ i in l, ∀ G : ι → Fin (M + 1),
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) (fun j ↦ q (G j)) -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) (fun j ↦ q (G j))| < η :=
      eventually_all.mpr fun G ↦ by
        simpa only [Real.dist_eq] using
          (Metric.tendsto_nhds.mp (horth_lim (fun j ↦ q (G j)))) η hη_pos
    have hmarg_a_ev : ∀ᶠ i in l, ∀ j : ι,
        cdf ((μs i : Measure (EuclideanSpace ℝ ι)).map (fun x ↦ x j)) a < 2 * η :=
      eventually_all.mpr fun j ↦ by
        filter_upwards [(Metric.tendsto_nhds.mp (hmarg_lim j a)) η hη_pos] with i hi
        rw [Real.dist_eq] at hi; linarith [(abs_lt.mp hi).2, ha_bound j]
    have hmarg_b_ev : ∀ᶠ i in l, ∀ j : ι,
        1 - cdf ((μs i : Measure (EuclideanSpace ℝ ι)).map (fun x ↦ x j)) b < 2 * η :=
      eventually_all.mpr fun j ↦ by
        filter_upwards [(Metric.tendsto_nhds.mp (hmarg_lim j b)) η hη_pos] with i hi
        rw [Real.dist_eq] at hi; linarith [(abs_lt.mp hi).1, hb_bound j]
    filter_upwards [hgrid_ev, hmarg_a_ev, hmarg_b_ev] with i hi_grid hi_a hi_b
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨t, rfl⟩; exact abs_nonneg _)]
    have hη_le : η ≤ d * η := le_mul_of_one_le_left hη_pos.le hd1
    have hpt_bound (t : ι → ℝ) :
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t| ≤ 5 * d * η := by
      by_cases hlow : ∃ j₀ : ι, t j₀ < a
      · obtain ⟨j₀, hj₀⟩ := hlow
        have h1 := orthantCdf_le_cdf_map_of_lt (μ : Measure _) hj₀
        have h2 := orthantCdf_le_cdf_map_of_lt (μs i : Measure _) hj₀
        have hnn1 := orthantCdf_nonneg (μs i : Measure (EuclideanSpace ℝ ι)) t
        have hnn2 := orthantCdf_nonneg (μ : Measure (EuclideanSpace ℝ ι)) t
        have ha1 := ha_bound j₀; have ha2 := hi_a j₀
        rw [abs_le]
        exact ⟨by linarith only [hnn1, h1, ha1, hη_le, hη_pos],
          by linarith only [hnn2, h2, ha2, hη_le, hη_pos]⟩
      · push Not at hlow
        let t' : ι → ℝ := fun j ↦ min (t j) b
        have ht'_le : t' ≤ t := fun j ↦ min_le_left (t j) b
        have hdiff_μ : orthantCdf (μ : Measure _) t -
            orthantCdf (μ : Measure _) t' ≤ d * η :=
          orthantCdf_sub_min_le _ t hη_pos.le fun j ↦ (hb_bound j).le
        have hdiff_μs : orthantCdf (μs i : Measure _) t -
            orthantCdf (μs i : Measure _) t' ≤ 2 * d * η :=
          (orthantCdf_sub_min_le (μs i : Measure (EuclideanSpace ℝ ι)) t (b := b) (c := 2 * η)
            (by positivity) fun j ↦ (hi_b j).le).trans_eq (by dsimp [d]; ring)
        obtain ⟨G_lo, G_hi, hG_lo, hG_hi, hG_inc⟩ := hbracket t hlow
        let u_lo : ι → ℝ := fun j ↦ q (G_lo j)
        let u_hi : ι → ℝ := fun j ↦ q (G_hi j)
        have hμ_gap : orthantCdf (μ : Measure _) u_hi -
            orthantCdf (μ : Measure _) u_lo ≤ d * η :=
          (orthantCdf_sub_le_sum_cdf_map _ (fun j ↦ (hG_lo j).trans (hG_hi j))).trans
            ((Finset.sum_le_sum fun j _ ↦ hG_inc j).trans_eq (by simp [d, nsmul_eq_mul]))
        have hμs_lo := orthantCdf_mono (μs i : Measure _) hG_lo
        have hμs_hi := orthantCdf_mono (μs i : Measure _) hG_hi
        have hμ_lo := orthantCdf_mono (μ : Measure _) hG_lo
        have hμ_hi := orthantCdf_mono (μ : Measure _) hG_hi
        have hg_lo := abs_lt.mp (hi_grid G_lo); have hg_hi := abs_lt.mp (hi_grid G_hi)
        have ht'_diff : |orthantCdf (μs i : Measure _) t' -
            orthantCdf (μ : Measure _) t'| ≤ 2 * d * η :=
          abs_le.mpr ⟨by linarith only [hμs_lo, hμ_hi, hg_lo.1, hμ_gap, hη_le],
            by linarith only [hμs_hi, hμ_lo, hg_hi.2, hμ_gap, hη_le]⟩
        have hnn_μ := sub_nonneg.mpr (orthantCdf_mono (μ : Measure _) ht'_le)
        have hnn_μs := sub_nonneg.mpr (orthantCdf_mono (μs i : Measure _) ht'_le)
        rw [abs_le] at ht'_diff ⊢
        exact ⟨by linarith only [ht'_diff.1, hdiff_μ, hnn_μs, hη_le, hη_pos],
          by linarith only [ht'_diff.2, hdiff_μs, hnn_μ, hη_le, hη_pos]⟩
    have hsup_le : sSup (Set.range fun t : ι → ℝ ↦
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t|) ≤ 5 * d * η :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hpt_bound t)
    have h58 : 5 * d * η < ε := by
      dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith [mul_pos hε hd_pos]
    exact hsup_le.trans_lt h58
  · have _ : IsEmpty ι := not_nonempty_iff.mp hι
    refine tendsto_const_nhds.congr fun i ↦ ?_
    symm
    have hpt (t : ι → ℝ) :
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t| = 0 := by
      have huniv : {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} = Set.univ := by
        ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ j ↦ IsEmpty.elim ‹IsEmpty ι› j⟩
      rw [orthantCdf_apply, orthantCdf_apply, huniv]; simp
    have hrange : (Set.range fun t : ι → ℝ ↦
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t|) = {0} := by
      ext y; exact ⟨by rintro ⟨t, rfl⟩; exact hpt t, by rintro rfl; exact ⟨0, hpt 0⟩⟩
    rw [hrange, csSup_singleton]

/-- **Multivariate Pólya uniform orthant convergence characterization**: along any filter `l`, for
a limit probability measure `μ` on `EuclideanSpace ℝ ι` with atomless 1D coordinate marginals, weak
convergence `μs → μ` is equivalent to uniform `sSup` convergence of `orthantCdf` over `ι → ℝ`.
-/
theorem tendsto_iff_tendsto_sSup_abs_orthantCdf_sub
    (hatom : ∀ j : ι, NullSingletonClass
      ((μ : Measure (EuclideanSpace ℝ ι)).map (fun x : EuclideanSpace ℝ ι ↦ x j))) :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
        |orthantCdf (μs i : Measure (EuclideanSpace ℝ ι)) t -
          orthantCdf (μ : Measure (EuclideanSpace ℝ ι)) t|)) l (𝓝 0) where
  mp := tendsto_sSup_abs_orthantCdf_sub_of_tendsto hatom
  mpr h := tendsto_of_forall_tendsto_orthantCdf fun t ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun _ ↦ (Real.norm_eq_abs _).trans_le <|
          le_csSup (bddAbove_range_abs_orthantCdf_sub _ _) ⟨t, rfl⟩) h
end MultivariatePolya
end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory
section MultivariateGaussianPolya
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nullSingletonClass_map_coord_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ j : ι, 0 < S j j) (j : ι) :
    NullSingletonClass ((multivariateGaussian m S).map (fun x : EuclideanSpace ℝ ι ↦ x j)) := by
  rw [(measurePreserving_eval_multivariateGaussian (μ := m) hS (i := j)).map_eq]
  have hv : (S j j).toNNReal ≠ 0 := by
    intro h0
    have h1 : ((S j j).toNNReal : ℝ) = 0 := by exact_mod_cast h0
    rw [Real.coe_toNNReal _ (hdiag j).le] at h1
    exact (hdiag j).ne' h1
  exact nullSingletonClass_gaussianReal hv

/-- **Multivariate Gaussian Pólya uniform orthant characterization**: for `S.PosDef`, convergence in
distribution of `X i : Ω i → EuclideanSpace ℝ ι` (`AEMeasurable`) to `Z` with law
`multivariateGaussian m S` along any filter `l` is equivalent to uniform `sSup` orthant convergence
to `orthantCdf (multivariateGaussian m S)`. -/
theorem tendstoInDistribution_multivariateGaussian_iff_sSup_orthant
    {κ Ω' : Type*} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter κ} {X : (i : κ) → Ω i → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : HasLaw Z (multivariateGaussian m S) P') :
    TendstoInDistribution X l Z P P' ↔
      Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
        |(P i).real {ω | ∀ j, X i ω j ≤ t j} -
          orthantCdf (multivariateGaussian m S) t|)) l (𝓝 0) := by
  let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    (multivariateGaussian m S).toProbabilityMeasure
  let μ_seq : κ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun i ↦
    letI : IsProbabilityMeasure ((P i).map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
    ((P i).map (X i)).toProbabilityMeasure
  have : IsProbabilityMeasure (P'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hZ_eq : (P'.map Z).toProbabilityMeasure = μ_lim :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  have hatom (j : ι) : NullSingletonClass
      ((μ_lim : Measure (EuclideanSpace ℝ ι)).map (fun x : EuclideanSpace ℝ ι ↦ x j)) :=
    nullSingletonClass_map_coord_multivariateGaussian m hS.posSemidef (fun _ ↦ hS.diag_pos) j
  have htd_iff : TendstoInDistribution X l Z P P' ↔ Tendsto μ_seq l (𝓝 μ_lim) := by
    constructor
    · intro htd
      have ht : Tendsto μ_seq l (𝓝 (P'.map Z).toProbabilityMeasure) := htd.tendsto
      rwa [hZ_eq] at ht
    · intro hlim
      refine ⟨hX, hZ.aemeasurable, ?_⟩
      rwa [hZ_eq]
  rw [htd_iff, MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_sSup_abs_orthantCdf_sub
    hatom]
  refine tendsto_congr fun i ↦ ?_
  congr 1; ext y; simp only [Set.mem_range]
  refine exists_congr fun t ↦ ?_
  change |orthantCdf ((P i).map (X i)) t -
      orthantCdf (multivariateGaussian m S) t| = y ↔ _
  rw [orthantCdf_map (hX i) t]

/-- **Standard Multivariate Gaussian Pólya uniform orthant characterization**: convergence in
distribution of `X i : Ω i → EuclideanSpace ℝ ι` (`AEMeasurable`) to `Z` with law
`multivariateGaussian 0 1` along any filter `l` is equivalent to uniform `sSup` convergence of
`(P i).real {ω | ∀ j, X i ω j ≤ t j}` to `multivariateStdNormalCdf t`. -/
theorem tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant
    {κ Ω' : Type*} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter κ} {X : (i : κ) → Ω i → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P') :
    TendstoInDistribution X l Z P P' ↔
      Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
        |(P i).real {ω | ∀ j, X i ω j ≤ t j} - multivariateStdNormalCdf t|)) l (𝓝 0) := by
  simpa only [orthantCdf_multivariateGaussian_zero_one] using
    tendstoInDistribution_multivariateGaussian_iff_sSup_orthant Matrix.PosDef.one hX hZ
end MultivariateGaussianPolya
end ProbabilityTheory


/-! ### 3. Coordinatewise Slutsky Orthant Perturbation and Studentized Covariance Whitening -/

namespace ProbabilityTheory
section OrthantSlutskyAndWhitening
/-- **Quantitative finite-sample coordinatewise Slutsky orthant perturbation inequality**: for any
random vectors `X Y : Ω → EuclideanSpace ℝ ι` on a probability space `(Ω, P)` and any threshold
`δ ≥ 0`, the uniform `sSup` orthant distance of `Y` to `multivariateStdNormalCdf` is bounded by that
of `X` plus `(Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ + ∑ j, P.real {ω | δ < |Y ω j - X ω j|}`. -/
theorem sSup_orthant_sub_multivariateStdNormalCdf_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → EuclideanSpace ℝ ι) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup (Set.range fun t : ι → ℝ ↦
        |P.real {ω | ∀ j, Y ω j ≤ t j} - multivariateStdNormalCdf t|) ≤
      sSup (Set.range fun t : ι → ℝ ↦
        |P.real {ω | ∀ j, X ω j ≤ t j} - multivariateStdNormalCdf t|) +
      (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ +
      ∑ j : ι, P.real {ω | δ < |Y ω j - X ω j|} := by
  let Δ : ℝ := sSup (Set.range fun t : ι → ℝ ↦
    |P.real {ω | ∀ j, X ω j ≤ t j} - multivariateStdNormalCdf t|)
  let L : ℝ := (Fintype.card ι : ℝ) * (√(2 * π))⁻¹ * δ
  let E : Set Ω := ⋃ j : ι, {ω | δ < |Y ω j - X ω j|}
  have hE_le : P.real E ≤ ∑ j : ι, P.real {ω | δ < |Y ω j - X ω j|} :=
    measureReal_iUnion_fintype_le _
  have hbdd := bddAbove_range_abs_orthant_sub P X multivariateStdNormalCdf_nonneg
    multivariateStdNormalCdf_le_one
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hsub_hi : {ω : Ω | ∀ j, Y ω j ≤ t j} ⊆ {ω : Ω | ∀ j, X ω j ≤ t j + δ} ∪ E := fun ω hY ↦ by
    by_cases hωE : ω ∈ E
    · exact Or.inr hωE
    · refine Or.inl fun j ↦ ?_
      have hle : |Y ω j - X ω j| ≤ δ :=
        not_lt.mp fun hgt ↦ hωE (Set.mem_iUnion.mpr ⟨j, hgt⟩)
      linarith [(abs_le.mp hle).1, hY j]
  have hsub_lo : {ω : Ω | ∀ j, X ω j ≤ t j - δ} ⊆ {ω : Ω | ∀ j, Y ω j ≤ t j} ∪ E := fun ω hX ↦ by
    by_cases hωE : ω ∈ E
    · exact Or.inr hωE
    · refine Or.inl fun j ↦ ?_
      have hle : |Y ω j - X ω j| ≤ δ :=
        not_lt.mp fun hgt ↦ hωE (Set.mem_iUnion.mpr ⟨j, hgt⟩)
      linarith [(abs_le.mp hle).2, hX j]
  have hP_hi : P.real {ω | ∀ j, Y ω j ≤ t j} ≤
      P.real {ω | ∀ j, X ω j ≤ t j + δ} + P.real E :=
    (measureReal_mono hsub_hi).trans (measureReal_union_le _ _)
  have hP_lo : P.real {ω | ∀ j, X ω j ≤ t j - δ} ≤
      P.real {ω | ∀ j, Y ω j ≤ t j} + P.real E :=
    (measureReal_mono hsub_lo).trans (measureReal_union_le _ _)
  have hX_hi : |P.real {ω | ∀ j, X ω j ≤ t j + δ} -
      multivariateStdNormalCdf (fun j ↦ t j + δ)| ≤ Δ :=
    le_csSup hbdd ⟨fun j ↦ t j + δ, rfl⟩
  have hX_lo : |P.real {ω | ∀ j, X ω j ≤ t j - δ} -
      multivariateStdNormalCdf (fun j ↦ t j - δ)| ≤ Δ :=
    le_csSup hbdd ⟨fun j ↦ t j - δ, rfl⟩
  have hlip_hi : multivariateStdNormalCdf (fun j ↦ t j + δ) - multivariateStdNormalCdf t ≤ L :=
    (multivariateStdNormalCdf_add_const_sub_le t hδ).2.1
  have hlip_lo : multivariateStdNormalCdf t - multivariateStdNormalCdf (fun j ↦ t j - δ) ≤ L := by
    have heq : (fun j ↦ (t j - δ) + δ) = t := by ext j; ring
    simpa only [heq] using (multivariateStdNormalCdf_add_const_sub_le (fun j ↦ t j - δ) hδ).2.1
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hX_lo).1], by linarith [(abs_le.mp hX_hi).2]⟩

/-- **Invariance of uniform standard-normal orthant convergence under coordinatewise convergence in
probability**: along any filter `l` across varying probability spaces `(Ω i, P i)`, if `X i` has
uniform `sSup` orthant convergence to `multivariateStdNormalCdf` and `(Y i ω j - X i ω j) → 0` in
`(P i).real`-probability for every coordinate `j : ι`, then `Y i` also has uniform `sSup` orthant
convergence to `multivariateStdNormalCdf`. -/
theorem tendsto_sSup_orthant_of_tendsto_prob_coord_sub {ι κ : Type*} [Fintype ι]
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter κ}
    {X Y : (i : κ) → Ω i → EuclideanSpace ℝ ι}
    (hX : Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
      |(P i).real {ω | ∀ j, X i ω j ≤ t j} - multivariateStdNormalCdf t|)) l (𝓝 0))
    (hdiff : ∀ j : ι, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | δ < |Y i ω j - X i ω j|}) l (𝓝 0)) :
    Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
      |(P i).real {ω | ∀ j, Y i ω j ≤ t j} - multivariateStdNormalCdf t|)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℝ := (Fintype.card ι : ℝ)
  let δ : ℝ := ε / (3 * (d + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hL_lt : d * (√(2 * π))⁻¹ * δ < ε / 3 := by
    have hinv_le : (√(2 * π))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity)),
        Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.two_le_pi]
    have hd_nn : 0 ≤ d := by positivity
    have h1 : d * (√(2 * π))⁻¹ * δ ≤ d * 1 * δ := by gcongr
    have h2 : d * 1 * δ < ε / 3 := by
      dsimp only [δ]
      rw [mul_one, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h1.trans_lt h2
  have hsum_lim : Tendsto (fun i ↦ ∑ j : ι, (P i).real {ω | δ < |Y i ω j - X i ω j|}) l (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum Finset.univ fun j _ ↦ hdiff j δ hδ_pos
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hX) (ε / 3) hε3,
    (Metric.tendsto_nhds.mp hsum_lim) (ε / 3) hε3] with i hiX hiS
  rw [Real.dist_eq, sub_zero] at hiX hiS ⊢
  rw [abs_of_nonneg (Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, rfl⟩; exact abs_nonneg _)]
    at hiX ⊢
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)] at hiS
  have hle := sSup_orthant_sub_multivariateStdNormalCdf_le (P i) (X i) (Y i) hδ_pos.le
  linarith

private lemma tendsto_measure_inv_cfc_sqrt_entrywise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter κ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {S_hat : (i : κ) → Ω i → Matrix ι ι ℝ}
    (hS_hat_herm : ∀ i, ∀ᵐ ω ∂(P i), (S_hat i ω).IsHermitian)
    (hS_hat_prob : ∀ r c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |S_hat i ω r c - S r c|}) l (𝓝 0))
    (r c : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |(CFC.sqrt (S_hat i ω))⁻¹ r c - (CFC.sqrt S)⁻¹ r c|}) l (𝓝 0) := by
  let B₀ : Matrix ι ι ℝ := (CFC.sqrt S)⁻¹
  have hcont : Tendsto (fun M : Matrix ι ι ℝ ↦ (CFC.sqrt M)⁻¹)
      (𝓝[{M : Matrix ι ι ℝ | M.IsHermitian}] S) (𝓝 B₀) :=
    hS.tendsto_inv_cfc_sqrt_of_isHermitian (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin
  have hU_open : IsOpen {B : Matrix ι ι ℝ | |B r c - B₀ r c| < ε} :=
    isOpen_lt (((Continuous.matrix_elem continuous_id r c).sub continuous_const).abs)
      continuous_const
  have hmem : {M : Matrix ι ι ℝ | |(CFC.sqrt M)⁻¹ r c - B₀ r c| < ε} ∈
      𝓝[{M : Matrix ι ι ℝ | M.IsHermitian}] S :=
    hcont.eventually (hU_open.mem_nhds (by simp [B₀, hε]))
  obtain ⟨V, hV_open, hSV, hV_sub⟩ := mem_nhdsWithin.mp hmem
  let φ : EuclideanSpace ℝ (ι × ι) → Matrix ι ι ℝ := fun v ↦ Matrix.of fun p q ↦ v (p, q)
  have hφ_cont : Continuous φ :=
    continuous_pi fun p ↦ continuous_pi fun q ↦
      (continuous_apply (p, q)).comp (PiLp.continuous_ofLp 2 _)
  let v₀ : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 fun p : ι × ι ↦ S p.1 p.2
  have hφ_v₀ : φ v₀ = S := by ext p q; rfl
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (hV_open.preimage hφ_cont) v₀ (by simpa only [Set.mem_preimage, hφ_v₀])
  have hN_pos : (0 : ℝ) < (Fintype.card (ι × ι) : ℝ) + 1 := by positivity
  let η : ℝ := δ / (2 * √((Fintype.card (ι × ι) : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
  have hle (i : κ) : (P i).real
      {ω | ε ≤ |(CFC.sqrt (S_hat i ω))⁻¹ r c - B₀ r c|} ≤
      ∑ p : ι × ι, (P i).real {ω | η ≤ |S_hat i ω p.1 p.2 - S p.1 p.2|} := by
    have hsub : {ω : Ω i | ε ≤ |(CFC.sqrt (S_hat i ω))⁻¹ r c - B₀ r c|} ⊆
        {ω : Ω i | ¬ (S_hat i ω).IsHermitian} ∪
          ⋃ p : ι × ι, {ω : Ω i | η ≤ |S_hat i ω p.1 p.2 - S p.1 p.2|} := fun ω hω ↦ by
      by_cases hherm : (S_hat i ω).IsHermitian
      · refine Or.inr ?_
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        let v : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 fun p : ι × ι ↦ S_hat i ω p.1 p.2
        have hsq : dist v v₀ ^ 2 < δ ^ 2 := by
          rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have h1 : ∑ p : ι × ι, dist (v p) (v₀ p) ^ 2 ≤ (Fintype.card (ι × ι) : ℝ) * η ^ 2 := by
            calc
              ∑ p : ι × ι, dist (v p) (v₀ p) ^ 2 ≤ ∑ _ : ι × ι, η ^ 2 :=
                Finset.sum_le_sum fun p _ ↦ by
                  rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hnot p).le 2
              _ = (Fintype.card (ι × ι) : ℝ) * η ^ 2 := by simp [nsmul_eq_mul]
          have h2 : (Fintype.card (ι × ι) : ℝ) * η ^ 2 < δ ^ 2 := by
            dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc',
              div_lt_iff₀ (by positivity)]
            nlinarith [sq_pos_of_pos hδ_pos]
          exact h1.trans_lt h2
        have hdist : dist v v₀ < δ := by nlinarith [dist_nonneg (x := v) (y := v₀)]
        have hvV : S_hat i ω ∈ V := by
          have hφv : φ v = S_hat i ω := by ext p q; rfl
          exact hφv ▸ hball (Metric.mem_ball.mpr hdist)
        exact not_lt_of_ge (show ε ≤ _ from hω) (hV_sub ⟨hvV, hherm⟩)
      · exact Or.inl hherm
    have hnull : (P i).real {ω : Ω i | ¬ (S_hat i ω).IsHermitian} = 0 := by
      rw [Measure.real, ae_iff.mp (hS_hat_herm i), ENNReal.toReal_zero]
    calc
      (P i).real {ω | ε ≤ |(CFC.sqrt (S_hat i ω))⁻¹ r c - B₀ r c|}
          ≤ (P i).real {ω : Ω i | ¬ (S_hat i ω).IsHermitian} +
              (P i).real (⋃ p : ι × ι, {ω : Ω i | η ≤ |S_hat i ω p.1 p.2 - S p.1 p.2|}) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ ∑ p : ι × ι, (P i).real {ω | η ≤ |S_hat i ω p.1 p.2 - S p.1 p.2|} := by
        rw [hnull, zero_add]; exact measureReal_iUnion_fintype_le _
  have hsum_lim : Tendsto
      (fun i ↦ ∑ p : ι × ι, (P i).real {ω | η ≤ |S_hat i ω p.1 p.2 - S p.1 p.2|}) l (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (ι × ι)) fun p _ ↦ hS_hat_prob p.1 p.2 η hη_pos
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hsum_lim

/-- **Studentized covariance whitening distributional convergence (in-probability consistent
Hermitian covariance estimators)**: along a countably generated filter `l` across varying
probability spaces `(Ω i, P i)`, if `X i → Y` in distribution where `HasLaw Y (N(0, S)) P'` with
`S.PosDef`, and `S_hat i` are `(P i)`-a.e. measurable, a.e. Hermitian, and converge entrywise to `S`
in `(P i).real`-probability, then `((CFC.sqrt (S_hat i ω))⁻¹).toEuclideanLin (X i ω)` converges in
distribution to `Z` with `HasLaw Z (multivariateGaussian 0 1) P''`. -/
theorem tendstoInDistribution_inv_cfc_sqrt_hat_multivariateGaussian
    {ι κ Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter κ} [l.IsCountablyGenerated]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {X : (i : κ) → Ω i → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    {Z : Ω'' → EuclideanSpace ℝ ι} {S_hat : (i : κ) → Ω i → Matrix ι ι ℝ}
    (hXY : TendstoInDistribution X l Y P P')
    (hY : HasLaw Y (multivariateGaussian 0 S) P')
    (hS_hat : ∀ i, AEMeasurable (S_hat i) (P i))
    (hS_hat_herm : ∀ i, ∀ᵐ ω ∂(P i), (S_hat i ω).IsHermitian)
    (hS_hat_prob : ∀ r c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |S_hat i ω r c - S r c|}) l (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P'') :
    TendstoInDistribution
      (fun i ω ↦ ((CFC.sqrt (S_hat i ω))⁻¹).toEuclideanLin (X i ω)) l Z P P'' := by
  let A : (i : κ) → Ω i → Matrix ι ι ℝ := fun i ω ↦ (CFC.sqrt (S_hat i ω))⁻¹
  let A₀ : Matrix ι ι ℝ := (CFC.sqrt S)⁻¹
  have hA_meas (i : κ) : AEMeasurable (A i) (P i) := by
    open scoped Matrix.Norms.L2Operator in
    exact (TauCeti.measurable_matrix_inv.comp CFC.measurable_sqrt).comp_aemeasurable (hS_hat i)
  have hA_prob (r c : ι) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω r c - A₀ r c|}) l (𝓝 0) :=
    tendsto_measure_inv_cfc_sqrt_entrywise hS hS_hat_herm hS_hat_prob r c hε
  have hfwd := hXY.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA_meas hA_prob
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ A₀.toEuclideanLin x) :=
    A₀.toEuclideanLin.toContinuousLinearMap.continuous
  have hmap_A₀ : P'.map (fun ω' ↦ A₀.toEuclideanLin (Y ω')) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    change P'.map ((fun x ↦ A₀.toEuclideanLin x) ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hY.aemeasurable,
      hY.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hS.posSemidef A₀ 0
    have hcov : A₀ * S * A₀ᵀ = 1 := by
      dsimp only [A₀]; rw [hS.inv_cfc_sqrt_transpose, hS.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
    simpa only [add_zero, map_zero, hcov] using haff
  have : IsProbabilityMeasure (P''.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P'.map (fun ω' ↦ A₀.toEuclideanLin (Y ω'))) :=
    (Measure.isProbabilityMeasure_map_iff
      (hcont.measurable.comp_aemeasurable hY.aemeasurable)).mpr inferInstance
  have hpm_eq : (P'.map (fun ω' ↦ A₀.toEuclideanLin (Y ω'))).toProbabilityMeasure =
      (P''.map Z).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hmap_A₀.trans hZ.map_eq.symm)
  refine ⟨hfwd.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have ht := hfwd.tendsto; rwa [hpm_eq] at ht

/-- **Studentized covariance whitening uniform orthant convergence theorem**: along a countably
generated filter `l` across varying probability spaces `(Ω i, P i)`, if `X i → Y` in distribution
where `HasLaw Y (multivariateGaussian 0 S) P'` (`S.PosDef`), and `S_hat i` are `(P i)`-a.e.
measurable, a.e. Hermitian, and converge entrywise to `S` in `(P i).real`-probability, then the
Studentized statistics `((CFC.sqrt (S_hat i ω))⁻¹).toEuclideanLin (X i ω)` satisfy uniform `sSup`
orthant convergence to `multivariateStdNormalCdf`. -/
theorem tendsto_sSup_orthant_inv_cfc_sqrt_hat
    {ι κ Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter κ} [l.IsCountablyGenerated]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {X : (i : κ) → Ω i → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    {S_hat : (i : κ) → Ω i → Matrix ι ι ℝ}
    (hXY : TendstoInDistribution X l Y P P')
    (hY : HasLaw Y (multivariateGaussian 0 S) P')
    (hS_hat : ∀ i, AEMeasurable (S_hat i) (P i))
    (hS_hat_herm : ∀ i, ∀ᵐ ω ∂(P i), (S_hat i ω).IsHermitian)
    (hS_hat_prob : ∀ r c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |S_hat i ω r c - S r c|}) l (𝓝 0)) :
    Tendsto (fun i ↦ sSup (Set.range fun t : ι → ℝ ↦
      |(P i).real {ω | ∀ j, ((CFC.sqrt (S_hat i ω))⁻¹).toEuclideanLin (X i ω) j ≤ t j} -
        multivariateStdNormalCdf t|)) l (𝓝 0) := by
  let μ_std : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  have htd := tendstoInDistribution_inv_cfc_sqrt_hat_multivariateGaussian
    (P'' := μ_std) hS hXY hY hS_hat hS_hat_herm hS_hat_prob HasLaw.id
  exact (tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant
    htd.forall_aemeasurable HasLaw.id).mp htd
end OrthantSlutskyAndWhitening

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
/-- **Active positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: there exist a correlated
non-diagonal positive-definite `2 × 2` covariance matrix `S` (`S 0 1 ≠ 0`), a probability measure
`P`, random vectors `X n`, and genuinely perturbed Hermitian covariance estimators `S_hat n ≠ S`
converging entrywise to `S` such that the Studentized inverse-square-root statistics satisfy uniform
`sSup` orthant convergence to `multivariateStdNormalCdf`. -/
theorem exists_multivariatePolya_whitening_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
        (S : Matrix (Fin 2) (Fin 2) ℝ)
        (X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (S_hat : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
        S.PosDef ∧ S 0 1 ≠ 0 ∧
        (∀ n ω, S_hat n ω ≠ S) ∧
        (∀ n ω, (S_hat n ω).IsHermitian) ∧
        Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : Fin 2 → ℝ ↦
          |(P : Measure (EuclideanSpace ℝ (Fin 2))).real
              {ω | ∀ j, ((CFC.sqrt (S_hat n ω))⁻¹).toEuclideanLin (X n ω) j ≤ t j} -
            multivariateStdNormalCdf t|)) atTop (𝓝 0) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hS_herm : S.IsHermitian := by
    ext i j; simp [S, eq_comm]
  have hS_pos : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hquad : star x ⬝ᵥ S *ᵥ x = (x 0) ^ 2 + (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨P₀, inferInstance⟩
  let X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω
  let S_hat : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n _ ↦ S + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS01 : S 0 1 ≠ 0 := by simp [S]
  have hS_hat_ne (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : S_hat n ω ≠ S := fun hEq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    simp only [S_hat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hS_hat_herm (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : (S_hat n ω).IsHermitian := by
    ext i j; simp [S_hat, S, Matrix.one_apply, eq_comm]
  have hXY : TendstoInDistribution X atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P₀) P₀ :=
    ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
  have hprob (r c : Fin 2) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n : ℕ ↦ P₀.real {ω | ε ≤ |S_hat n ω r c - S r c|}) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn; symm
    have hlt : |S_hat n 0 r c - S r c| < ε := by
      have hinv_lt : ((n : ℝ) + 1)⁻¹ < ε := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact (inv_lt_comm₀ hε (by positivity)).mp (by linarith)
      by_cases hrc : r = c
      · subst hrc
        simp only [S_hat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, add_sub_cancel_left]
        rwa [abs_of_pos (by positivity)]
      · simp only [S_hat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hrc,
          smul_eq_mul, mul_zero, add_zero, sub_self, abs_zero]; exact hε
    have hempty : {ω : EuclideanSpace ℝ (Fin 2) | ε ≤ |S_hat n ω r c - S r c|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hlt
    simp [hempty]
  exact ⟨inferInstance, P, S, X, S_hat, hS_pos, hS01, hS_hat_ne, hS_hat_herm,
    tendsto_sSup_orthant_inv_cfc_sqrt_hat hS_pos hXY HasLaw.id (fun _ ↦ aemeasurable_const)
      (fun n ↦ ae_of_all _ (hS_hat_herm n)) hprob⟩

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`**: a non-vanishing coordinate shift breaks
uniform `sSup` orthant convergence to `multivariateStdNormalCdf`, and weak convergence to an atomic
Dirac measure fails uniform `orthantCdf` convergence when the atomless-marginal hypothesis of
Pólya's theorem is omitted. -/
theorem exists_not_tendsto_sSup_orthant_shift_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
          (X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (∀ n, AEMeasurable (X n) (P : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
        ¬ Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : Fin 2 → ℝ ↦
          |(P : Measure (EuclideanSpace ℝ (Fin 2))).real {ω | ∀ j, X n ω j ≤ t j} -
            multivariateStdNormalCdf t|)) atTop (𝓝 0)) ∧
      (∃ (μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
          (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))),
        Tendsto μs atTop (𝓝 μ) ∧
        ¬ Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : Fin 2 → ℝ ↦
          |orthantCdf (μs n : Measure (EuclideanSpace ℝ (Fin 2))) t -
            orthantCdf (μ : Measure (EuclideanSpace ℝ (Fin 2))) t|)) atTop (𝓝 0)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨P₀, inferInstance⟩
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
    let X₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω + c
    have hX₀_meas : AEMeasurable X₀ P₀ :=
      (continuous_id.add continuous_const).measurable.aemeasurable
    let X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ X₀
    refine ⟨P, X, fun _ ↦ hX₀_meas, fun hlim ↦ ?_⟩
    have htd : TendstoInDistribution X atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P₀) P₀ :=
      (tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant
        (fun _ ↦ hX₀_meas) HasLaw.id).mpr hlim
    let μ_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦
      ⟨P₀.map X₀, (Measure.isProbabilityMeasure_map_iff hX₀_meas).mpr inferInstance⟩
    let μ_id : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      ⟨P₀.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
    have ht : Tendsto μ_seq atTop (𝓝 μ_id) := htd.tendsto
    have hpm_eq := tendsto_nhds_unique ht tendsto_const_nhds
    have hmap_eq : P₀.map X₀ = P₀.map id :=
      congrArg (fun ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) ↦
        (ν : Measure (EuclideanSpace ℝ (Fin 2)))) hpm_eq.symm
    have haff : P₀.map X₀ = multivariateGaussian c (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one (1 : Matrix (Fin 2) (Fin 2) ℝ) c
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + c) = X₀ := by
        ext ω j; simp [X₀, Matrix.toEuclideanLin]
      simpa only [hfun, zero_add, map_zero, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one] using h1
    rw [haff, Measure.map_id] at hmap_eq
    have heval := congrArg
      (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0))
      hmap_eq
    rw [(measurePreserving_eval_multivariateGaussian (μ := c) Matrix.PosSemidef.one
        (i := (0 : Fin 2))).map_eq,
      (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
        Matrix.PosSemidef.one (i := (0 : Fin 2))).map_eq] at heval
    have hint := congrArg (fun ν : Measure ℝ ↦ ∫ x : ℝ, x ∂ν) heval
    have hc0 : c 0 = 1 := rfl
    have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hc0, hz0, integral_id_gaussianReal, integral_id_gaussianReal] at hint
    norm_num at hint
  · let pt : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ ((n : ℝ) + 1)⁻¹
    let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun n ↦ ⟨Measure.dirac (pt n), inferInstance⟩
    let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨Measure.dirac 0, inferInstance⟩
    have hpt_lim : Tendsto pt atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto (0 : Fin 2 → ℝ)).comp
        (tendsto_pi_nhds.mpr fun _ ↦ hinv)
    have hweak : Tendsto μs atTop (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro F
      simp_rw [show ∀ n, (∫ x, F x ∂(μs n : Measure _)) = F (pt n) from fun n ↦ integral_dirac _ _,
        show (∫ x, F x ∂(μ : Measure _)) = F 0 from integral_dirac _ 0]
      exact (F.continuous.tendsto 0).comp hpt_lim
    refine ⟨μs, μ, hweak, fun hsup ↦ ?_⟩
    have hge_one (n : ℕ) :
        1 ≤ sSup (Set.range fun t : Fin 2 → ℝ ↦
          |orthantCdf (μs n : Measure (EuclideanSpace ℝ (Fin 2))) t -
            orthantCdf (μ : Measure (EuclideanSpace ℝ (Fin 2))) t|) := by
      let O₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ j, x j ≤ (0 : Fin 2 → ℝ) j}
      have hnot : pt n ∉ O₀ := fun h ↦
        not_le_of_gt (by dsimp [pt]; positivity : (0 : ℝ) < (pt n) 0) (h 0)
      have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ O₀ := fun _ ↦ le_rfl
      have hc_s : orthantCdf (μs n : Measure (EuclideanSpace ℝ (Fin 2))) 0 = 0 := by
        rw [orthantCdf_apply, Measure.real]; change ((Measure.dirac (pt n)) O₀).toReal = 0
        rw [Measure.dirac_apply' _ (ProbabilityTheory.measurableSet_orthant 0),
          Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
      have hc_0 : orthantCdf (μ : Measure (EuclideanSpace ℝ (Fin 2))) 0 = 1 := by
        rw [orthantCdf_apply, Measure.real]
        change ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) O₀).toReal = 1
        rw [Measure.dirac_apply' _ (ProbabilityTheory.measurableSet_orthant 0),
          Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
      have h1 : |orthantCdf (μs n : Measure (EuclideanSpace ℝ (Fin 2))) 0 -
          orthantCdf (μ : Measure (EuclideanSpace ℝ (Fin 2))) 0| = 1 := by
        rw [hc_s, hc_0]; norm_num
      exact h1 ▸ le_csSup (bddAbove_range_abs_orthantCdf_sub _ _) ⟨0, rfl⟩
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hsup) (1 / 2) (by norm_num)).exists
    rw [Real.dist_eq, sub_zero] at hn
    linarith [hge_one n, le_abs_self (sSup (Set.range fun t : Fin 2 → ℝ ↦
      |orthantCdf (μs n : Measure (EuclideanSpace ℝ (Fin 2))) t -
        orthantCdf (μ : Measure (EuclideanSpace ℝ (Fin 2))) t|))]
end Witnesses
end ProbabilityTheory
