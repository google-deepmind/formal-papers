module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import PaperLib.Probability.GaussianComparison.Slepian
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Slepian's Normal Comparison Inequality

Slepian's normal comparison inequality (1962) compares two centered Gaussian distributions on
$\mathbb{R}^\iota$ with equal coordinate variances and ordered off-diagonal covariances: if
$S, S' \in \mathbb{R}^{\iota \times \iota}$ are positive semidefinite (possibly singular) with
$S_{ii} = S'_{ii}$ for all $i$ and $S_{ij} \le S'_{ij}$ for all $i \ne j$, then
$\mathcal{N}(0, S)(\{x : \forall i,\, x_i \le t_i\}) \le
\mathcal{N}(0, S')(\{x : \forall i,\, x_i \le t_i\})$ for every $t \in \mathbb{R}^\iota$.
Building on `PaperLib.Probability.GaussianComparison.Slepian`, this module exposes the
off-diagonal covariance API for Kahane's separable comparison inequality, lower and upper orthant
comparisons for `multivariateGaussian 0 S`, and `HasGaussianLaw` orthant, maximum-tail, and
expected-maximum inequalities on `EuclideanSpace ℝ ι`.

## Main declarations

- `ProbabilityTheory.multivariateGaussian_integral_prod_le_of_cov_le`: Kahane's separable Gaussian
  comparison inequality for products of bounded nonincreasing $C^2$ coordinate functions.
- `ProbabilityTheory.multivariateGaussian_real_orthant_le_of_cov_le`,
  `ProbabilityTheory.multivariateGaussian_orthant_le_of_cov_le`, and
  `ProbabilityTheory.multivariateGaussian_upperOrthant_le_of_cov_le`: Slepian's lower- and
  upper-orthant comparison inequalities for `multivariateGaussian 0 S`.
- `ProbabilityTheory.HasGaussianLaw.measureReal_forall_le_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.measure_forall_le_of_cov_le`,
  `ProbabilityTheory.HasGaussianLaw.measureReal_sSup_range_le_of_cov_le`, and
  `ProbabilityTheory.HasGaussianLaw.integral_sSup_range_ge_of_cov_le`: random-vector orthant,
  maximum-tail, and expected-maximum Slepian inequalities on `EuclideanSpace ℝ ι`.

## References

* Miles E. Lopes, Junwen Yao, *A Sharp Lower-tail Bound for Gaussian Maxima with Application to
  Bootstrap Methods in High Dimensions*, arXiv:1809.08539 (2018) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Kahane Separable Comparison and Orthant Inequalities -/

section OrthantComparison

/-- **Kahane's separable Gaussian comparison inequality**: if `S, S' : Matrix ι ι ℝ` are positive
semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j` for all
`i ≠ j`, and each `f i : ℝ → ℝ` is twice continuously differentiable taking values in `[0, 1]` with
`deriv (f i) ≤ 0` and bounded first and second derivatives, then
`∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S) ≤`
`∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S')`. -/
theorem multivariateGaussian_integral_prod_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i) (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j)
    {f : ι → ℝ → ℝ} (hf_smooth : ∀ i, ContDiff ℝ 2 (f i))
    (hf_nonneg : ∀ i u, 0 ≤ f i u) (hf_le_one : ∀ i u, f i u ≤ 1)
    (hf_deriv_nonpos : ∀ i u, deriv (f i) u ≤ 0)
    (hf_deriv_bdd : ∀ i, ∃ B, ∀ u, |deriv (f i) u| ≤ B)
    (hf_deriv2_bdd : ∀ i, ∃ B, ∀ u, |deriv (deriv (f i)) u| ≤ B) :
    ∫ x, (∏ i : ι, f i (x i)) ∂(multivariateGaussian 0 S) ≤
      ∫ x, (∏ i : ι, f i (x i)) ∂(multivariateGaussian 0 S') :=
  multivariateGaussian_integral_prod_le_of_entrywise_le hS hS' hdiag hoff f
    hf_smooth hf_nonneg hf_le_one hf_deriv_nonpos hf_deriv_bdd hf_deriv2_bdd

private lemma measurableSet_lowerOrthant {ι : Type*} [Countable ι] (t : ι → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} := by
  have h_eq : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ t i} := by ext x; simp
  rw [h_eq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (PiLp.continuous_apply 2 _ i).measurable
    measurable_const

/-- **Slepian's normal comparison inequality (real-valued lower orthant form)**: if
`S, S' : Matrix ι ι ℝ` are positive semidefinite (possibly singular) with `S i i = S' i i` for all
`i` and `S i j ≤ S' i j` for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`(multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} ≤`
`(multivariateGaussian 0 S').real {x | ∀ i, x i ≤ t i}`. -/
theorem multivariateGaussian_real_orthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 S').real {x | ∀ i, x i ≤ t i} :=
  multivariateGaussian_real_le_of_entrywise_le 0 hS hS' hdiag
    (fun i j ↦ if hij : i = j then hij ▸ (hdiag i).le else hoff i j hij) t

/-- **Slepian's normal comparison inequality (lower orthants)**: if `S, S' : Matrix ι ι ℝ` are
positive semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j`
for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`multivariateGaussian 0 S {x | ∀ i, x i ≤ t i} ≤`
`multivariateGaussian 0 S' {x | ∀ i, x i ≤ t i}`. -/
theorem multivariateGaussian_orthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    multivariateGaussian 0 S {x | ∀ i, x i ≤ t i} ≤
      multivariateGaussian 0 S' {x | ∀ i, x i ≤ t i} :=
  multivariateGaussian_le_of_entrywise_le 0 hS hS' hdiag
    (fun i j ↦ if hij : i = j then hij ▸ (hdiag i).le else hoff i j hij) t

/-- **Slepian's normal comparison inequality (upper orthants)**: if `S, S' : Matrix ι ι ℝ` are
positive semidefinite (possibly singular) with `S i i = S' i i` for all `i` and `S i j ≤ S' i j`
for all `i ≠ j`, then for every threshold vector `t : ι → ℝ`,
`multivariateGaussian 0 S {x | ∀ i, t i ≤ x i} ≤`
`multivariateGaussian 0 S' {x | ∀ i, t i ≤ x i}`. -/
theorem multivariateGaussian_upperOrthant_le_of_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hdiag : ∀ i : ι, S i i = S' i i)
    (hoff : ∀ i j : ι, i ≠ j → S i j ≤ S' i j) (t : ι → ℝ) :
    multivariateGaussian 0 S {x | ∀ i, t i ≤ x i} ≤
      multivariateGaussian 0 S' {x | ∀ i, t i ≤ x i} := by
  have hU_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, t i ≤ x i} := by
    have h_eq : {x : EuclideanSpace ℝ ι | ∀ i, t i ≤ x i} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | t i ≤ x i} := by ext x; simp
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (PiLp.continuous_apply 2 _ i).measurable
  have hpre : (fun x : EuclideanSpace ℝ ι ↦ -x) ⁻¹' {x | ∀ i, t i ≤ x i} =
      {x | ∀ i, x i ≤ -t i} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, PiLp.neg_apply]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg (M : Matrix ι ι ℝ) : multivariateGaussian 0 M {x | ∀ i, t i ≤ x i} =
      multivariateGaussian 0 M {x | ∀ i, x i ≤ -t i} := by
    conv_lhs => rw [← IsGaussian.map_neg_eq_self (multivariateGaussian 0 M)
      integral_id_multivariateGaussian, Measure.map_apply measurable_neg hU_meas, hpre]
  rw [hneg S, hneg S']
  exact multivariateGaussian_orthant_le_of_cov_le hS hS' hdiag hoff (-t)

end OrthantComparison

/-! ### Random-Vector (`HasGaussianLaw`) Forms, Maxima, and Expected Maxima -/

section RandomVectorSlepian

private lemma HasGaussianLaw.map_eq_multivariateGaussian_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P)
    (hmean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) :
    P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS : (TauCeti.covMatrix (P.map X)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := P.map X))
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [← hproj, integral_map hX.aemeasurable (PiLp.continuous_apply 2 _ i).aestronglyMeasurable,
      hmean i, PiLp.zero_apply]
  apply IsGaussian.ext
  · simp only [id_eq, hmap_mean, integral_id_multivariateGaussian]
  · ext u w
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) IsGaussian.memLp_two_id u w,
      covarianceBilin_multivariateGaussian hS]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma covMatrix_map_apply_eq_cov {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) (i j : ι) :
    TauCeti.covMatrix (P.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  cases nonempty_fintype ι
  rw [TauCeti.covMatrix_apply, covariance_map
    (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
    (PiLp.continuous_apply 2 _ j).aestronglyMeasurable hX]
  rfl

/-- **Random-vector Slepian's inequality (real-valued probability form)**: if
`X : Ω → EuclideanSpace ℝ ι` and `Y : Ω' → EuclideanSpace ℝ ι` have centered Gaussian laws with
matching coordinate variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` for all `i ≠ j`,
then `P.real {ω | ∀ i, X ω i ≤ t i} ≤ P'.real {ω' | ∀ i, Y ω' i ≤ t i}` for every `t : ι → ℝ`. -/
theorem HasGaussianLaw.measureReal_forall_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ι → ℝ) :
    P.real {ω | ∀ i, X ω i ≤ t i} ≤ P'.real {ω' | ∀ i, Y ω' i ≤ t i} := by
  classical
  cases nonempty_fintype ι
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have : IsGaussian (P'.map Y) := hY.isGaussian_map
  have hS := TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  have hS' := TauCeti.posSemidef_covMatrix (P'.map Y) IsGaussian.memLp_two_id
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ t i} :=
    measurableSet_lowerOrthant t
  have hdiag (i : ι) : TauCeti.covMatrix (P.map X) i i = TauCeti.covMatrix (P'.map Y) i i := by
    have hXi : AEMeasurable (fun ω ↦ X ω i) P :=
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hX.aemeasurable
    have hYi : AEMeasurable (fun ω' ↦ Y ω' i) P' :=
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hY.aemeasurable
    rw [covMatrix_map_apply_eq_cov hX.aemeasurable, covMatrix_map_apply_eq_cov hY.aemeasurable,
      covariance_self hXi, covariance_self hYi, hvar i]
  have hoff (i j : ι) (hij : i ≠ j) :
      TauCeti.covMatrix (P.map X) i j ≤ TauCeti.covMatrix (P'.map Y) i j := by
    rw [covMatrix_map_apply_eq_cov hX.aemeasurable, covMatrix_map_apply_eq_cov hY.aemeasurable]
    exact hcov i j hij
  have hX_pre : {ω | ∀ i, X ω i ≤ t i} = X ⁻¹' {x | ∀ i, x i ≤ t i} := rfl
  have hY_pre : {ω' | ∀ i, Y ω' i ≤ t i} = Y ⁻¹' {x | ∀ i, x i ≤ t i} := rfl
  rw [hX_pre, hY_pre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable hK_meas,
    ← map_measureReal_apply_of_aemeasurable hY.aemeasurable hK_meas,
    hX.map_eq_multivariateGaussian_zero hX_mean, hY.map_eq_multivariateGaussian_zero hY_mean]
  exact multivariateGaussian_real_orthant_le_of_cov_le hS hS' hdiag hoff t

/-- **Random-vector Slepian's inequality (`ℝ≥0∞` measure form)**: if `X : Ω → EuclideanSpace ℝ ι`
and `Y : Ω' → EuclideanSpace ℝ ι` have centered Gaussian laws with matching coordinate variances
and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` for all `i ≠ j`, then
`P {ω | ∀ i, X ω i ≤ t i} ≤ P' {ω' | ∀ i, Y ω' i ≤ t i}` for every `t : ι → ℝ`. -/
theorem HasGaussianLaw.measure_forall_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ι → ℝ) :
    P {ω | ∀ i, X ω i ≤ t i} ≤ P' {ω' | ∀ i, Y ω' i ≤ t i} := by
  cases nonempty_fintype ι
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have hreal := hX.measureReal_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov t
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_toReal (measure_ne_top P' _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma sSup_range_eq_finset_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    sSup (Set.range z) = Finset.univ.sup' Finset.univ_nonempty z :=
  le_antisymm
    (csSup_le (Set.range_nonempty z)
      (by rintro _ ⟨i, rfl⟩; exact Finset.le_sup' z (Finset.mem_univ i)))
    (Finset.sup'_le _ _ fun i _ ↦ le_csSup (Set.finite_range z).bddAbove ⟨i, rfl⟩)

/-- **Slepian's inequality for the distribution of the coordinate maximum**: for nonempty finite `ι`
and centered Gaussian random vectors `X, Y` on `EuclideanSpace ℝ ι` with matching coordinate
variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` (`i ≠ j`),
`P.real {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} ≤`
`P'.real {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t}` for every `t : ℝ`. -/
theorem HasGaussianLaw.measureReal_sSup_range_le_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι] [Nonempty ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P'])
    (t : ℝ) :
    P.real {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} ≤
      P'.real {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t} := by
  cases nonempty_fintype ι
  have heq_X : {ω | sSup (Set.range fun i ↦ X ω i) ≤ t} = {ω | ∀ i, X ω i ≤ t} := by
    ext ω; simp [sSup_range_eq_finset_sup', Finset.sup'_le_iff]
  have heq_Y : {ω' | sSup (Set.range fun i ↦ Y ω' i) ≤ t} = {ω' | ∀ i, Y ω' i ≤ t} := by
    ext ω'; simp [sSup_range_eq_finset_sup', Finset.sup'_le_iff]
  rw [heq_X, heq_Y]
  exact hX.measureReal_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov fun _ ↦ t

/-- **Slepian's inequality for expected maxima**: for nonempty finite `ι` and centered Gaussian
random vectors `X : Ω → EuclideanSpace ℝ ι` and `Y : Ω' → EuclideanSpace ℝ ι` with matching
coordinate variances and `cov[X · i, X · j; P] ≤ cov[Y · i, Y · j; P']` (`i ≠ j`),
`∫ ω', sSup (Set.range fun i ↦ Y ω' i) ∂P' ≤ ∫ ω, sSup (Set.range fun i ↦ X ω i) ∂P`. -/
theorem HasGaussianLaw.integral_sSup_range_ge_of_cov_le {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι] [Nonempty ι]
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hX_mean : ∀ i : ι, ∫ ω, X ω i ∂P = 0) (hY_mean : ∀ i : ι, ∫ ω', Y ω' i ∂P' = 0)
    (hvar : ∀ i : ι, Var[fun ω ↦ X ω i; P] = Var[fun ω' ↦ Y ω' i; P'])
    (hcov : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ≤ cov[fun ω' ↦ Y ω' i, fun ω' ↦ Y ω' j; P']) :
    ∫ ω', sSup (Set.range fun i ↦ Y ω' i) ∂P' ≤
      ∫ ω, sSup (Set.range fun i ↦ X ω i) ∂P := by
  cases nonempty_fintype ι
  set ν : Measure (EuclideanSpace ℝ ι) := P.map X
  set ν' : Measure (EuclideanSpace ℝ ι) := P'.map Y
  have : IsGaussian ν := hX.isGaussian_map
  have : IsGaussian ν' := hY.isGaussian_map
  let M (z : EuclideanSpace ℝ ι) : ℝ := sSup (Set.range fun i ↦ z i)
  have hM_cont : Continuous M := by
    dsimp only [M]; simp_rw [sSup_range_eq_finset_sup']
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ PiLp.continuous_apply 2 _ i
  have hM_int (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ₀] : Integrable M μ₀ := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      ((IsGaussian.memLp_dual μ₀ (EuclideanSpace.proj i) 2 (by simp)).integrable one_le_two).norm)
      |>.mono' hM_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [M]; rw [Real.norm_eq_abs, sSup_range_eq_finset_sup']
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ z i
    rw [hi₀]
    exact Finset.single_le_sum (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  have hcdf_le (t : ℝ) : ν {z | M z ≤ t} ≤ ν' {z | M z ≤ t} := by
    have hM_meas : MeasurableSet {z : EuclideanSpace ℝ ι | M z ≤ t} :=
      (isClosed_le hM_cont continuous_const).measurableSet
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hM_meas,
      Measure.map_apply_of_aemeasurable hY.aemeasurable hM_meas]
    have heq_X : X ⁻¹' {z | M z ≤ t} = {ω | ∀ i, X ω i ≤ t} := by
      ext ω; simp [M, sSup_range_eq_finset_sup', Finset.sup'_le_iff]
    have heq_Y : Y ⁻¹' {z | M z ≤ t} = {ω' | ∀ i, Y ω' i ≤ t} := by
      ext ω'; simp [M, sSup_range_eq_finset_sup', Finset.sup'_le_iff]
    rw [heq_X, heq_Y]
    exact hX.measure_forall_le_of_cov_le hY hX_mean hY_mean hvar hcov fun _ ↦ t
  let Mp (z : EuclideanSpace ℝ ι) : ℝ := max (M z) 0
  let Mn (z : EuclideanSpace ℝ ι) : ℝ := max (-M z) 0
  have hM_ν : Integrable M ν := hM_int ν
  have hM_ν' : Integrable M ν' := hM_int ν'
  have hMp_ν : Integrable Mp ν := hM_ν.pos_part
  have hMp_ν' : Integrable Mp ν' := hM_ν'.pos_part
  have hMn_ν : Integrable Mn ν := hM_ν.neg_part
  have hMn_ν' : Integrable Mn ν' := hM_ν'.neg_part
  have hMp_nn (z : EuclideanSpace ℝ ι) : 0 ≤ Mp z := le_max_right (M z) 0
  have hMn_nn (z : EuclideanSpace ℝ ι) : 0 ≤ Mn z := le_max_right (-M z) 0
  have hMp_le : ∫ z, Mp z ∂ν' ≤ ∫ z, Mp z ∂ν := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hMp_nn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hMp_ν' (.of_forall hMp_nn),
      ofReal_integral_eq_lintegral_ofReal hMp_ν (.of_forall hMp_nn),
      lintegral_eq_lintegral_meas_lt ν' (.of_forall hMp_nn) hMp_ν'.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall hMp_nn) hMp_ν.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hset : {z | u < Mp z} = {z | M z ≤ u}ᶜ := by
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, Mp, lt_max_iff]
      exact ⟨fun h ↦ h.elim not_le.mpr fun h0 ↦ by linarith, fun h ↦ Or.inl (lt_of_not_ge h)⟩
    have hmeas_le : MeasurableSet {z | M z ≤ u} :=
      (isClosed_le hM_cont continuous_const).measurableSet
    rw [hset, measure_compl hmeas_le (measure_ne_top ν' _),
      measure_compl hmeas_le (measure_ne_top ν _), measure_univ, measure_univ]
    exact tsub_le_tsub_left (hcdf_le u) 1
  have hMn_le : ∫ z, Mn z ∂ν ≤ ∫ z, Mn z ∂ν' := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hMn_nn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hMn_ν (.of_forall hMn_nn),
      ofReal_integral_eq_lintegral_ofReal hMn_ν' (.of_forall hMn_nn),
      lintegral_eq_lintegral_meas_lt ν (.of_forall hMn_nn) hMn_ν.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν' (.of_forall hMn_nn) hMn_ν'.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    let Sseq (n : ℕ) : Set (EuclideanSpace ℝ ι) := {z | M z ≤ -u - ((n : ℝ) + 1)⁻¹}
    have hmono_S : Monotone Sseq := fun m n hmn z hz ↦ by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      change M z ≤ -u - ((n : ℝ) + 1)⁻¹
      have hz' : M z ≤ -u - ((m : ℝ) + 1)⁻¹ := hz
      linarith
    have hunion : {z | u < Mn z} = ⋃ n : ℕ, Sseq n := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, Mn, lt_max_iff, Sseq]
      constructor
      · rintro (h | h)
        · have hδ : 0 < -u - M z := by linarith
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-u - M z))
          refine ⟨n, ?_⟩
          have hlt : ((n : ℝ) + 1)⁻¹ < -u - M z := by
            rw [one_div] at hn; exact inv_lt_of_inv_lt₀ hδ (by linarith)
          linarith
        · linarith
      · rintro ⟨n, hn⟩
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        exact Or.inl (by linarith)
    rw [hunion, hmono_S.measure_iUnion, hmono_S.measure_iUnion]
    exact iSup_mono fun n ↦ hcdf_le (-u - ((n : ℝ) + 1)⁻¹)
  have hsplit (μ₀ : Measure (EuclideanSpace ℝ ι)) (hInt : Integrable M μ₀) :
      ∫ z, M z ∂μ₀ = ∫ z, Mp z ∂μ₀ - ∫ z, Mn z ∂μ₀ := by
    rw [← integral_sub hInt.pos_part hInt.neg_part]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (max_zero_sub_max_neg_zero_eq_self (M z)).symm)
  change ∫ ω', M (Y ω') ∂P' ≤ ∫ ω, M (X ω) ∂P
  rw [← integral_map hY.aemeasurable hM_cont.aestronglyMeasurable,
    ← integral_map hX.aemeasurable hM_cont.aestronglyMeasurable,
    hsplit ν' hM_ν', hsplit ν hM_ν]
  linarith

end RandomVectorSlepian

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma gaussianReal_zero_one_Iic_zero :
    gaussianReal 0 1 (Set.Iic (0 : ℝ)) = 1 / 2 := by
  have hreal : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _), ← measureReal_def, hreal,
    ENNReal.ofReal_div_of_pos two_pos]
  simp

private lemma multivariateGaussian_one_orthant_zero {n : ℕ} :
    multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) {x | ∀ i, x i ≤ 0} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≤ 0} :=
    measurableSet_lowerOrthant fun _ ↦ 0
  have hpre : (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≤ 0} =
      Set.univ.pi fun _ : Fin n ↦ Set.Iic (0 : ℝ) := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Iic]
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp only [PiLp.zero_apply]
  rw [Measure.map_apply (by fun_prop) hK_meas, hpre, Measure.pi_pi]
  simp

private lemma posSemidef_allOnes_fin_two :
    (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
    ext i j; simp [L, Matrix.mul_apply]
  rw [← hJ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L

private lemma multivariateGaussian_allOnes_fin_two_orthant_zero :
    multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) {x | ∀ i, x i ≤ 0} = 1 / 2 := by
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = J₂ := by
    ext i j; simp [L, J₂, Matrix.mul_apply]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hJ] at hmap
  have hK_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ≤ 0} :=
    measurableSet_lowerOrthant fun _ ↦ 0
  have hL_meas :
      Measurable (L.toEuclideanLin : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hpre : (L.toEuclideanLin) ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ≤ 0} =
      {y : EuclideanSpace ℝ (Fin 1) | ∀ j, y j ≤ 0} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_one]
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2
  rw [← hmap, Measure.map_apply hL_meas hK_meas, hpre, multivariateGaussian_one_orthant_zero,
    pow_one]

/-- **Bivariate benchmark witness for Slepian's inequality**: on `Fin 2`, `1` and the rank-one
all-ones matrix `J₂ = Matrix.of fun _ _ ↦ 1` are positive semidefinite with matching diagonal
variances `1` and `1 i j ≤ J₂ i j` (`i ≠ j`), and satisfy
`multivariateGaussian 0 1 {x | ∀ i, x i ≤ 0} = 1 / 4 < 1 / 2 =`
`multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0}`. -/
private theorem slepian_fin_two_witness :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ J₂.PosSemidef ∧
      (∀ i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i i = J₂ i i) ∧
      (∀ i j : Fin 2, i ≠ j → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ J₂ i j) ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 4 ∧
      multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} := by
  intro J₂
  have h1 : multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 4 := by
    rw [multivariateGaussian_one_orthant_zero, sq, one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have h2 : multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} = 1 / 2 :=
    multivariateGaussian_allOnes_fin_two_orthant_zero
  have hlt : (1 / 4 : ℝ≥0∞) < 1 / 2 := by
    rw [one_div, one_div, ENNReal.inv_lt_inv]
    norm_num
  exact ⟨Matrix.PosSemidef.one, posSemidef_allOnes_fin_two, fun i ↦ by simp [J₂],
    fun i j hij ↦ by simp [J₂, Matrix.one_apply_ne hij], h1, h2, h1.symm ▸ h2.symm ▸ hlt⟩

/-- **Sharpness witness for the off-diagonal covariance hypothesis**: on `Fin 2`, `S = J₂` and
`S' = 1` are positive semidefinite with equal diagonal entries `S i i = S' i i = 1`, fail
`S i j ≤ S' i j` off the diagonal, and strictly violate the orthant inequality
(`1 / 2 > 1 / 4`). -/
private theorem slepian_offDiag_sharpness_witness :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    J₂.PosSemidef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (∀ i : Fin 2, J₂ i i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i i) ∧
      ¬ (∀ i j : Fin 2, i ≠ j → J₂ i j ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 J₂ {x | ∀ i, x i ≤ 0} := by
  intro J₂
  obtain ⟨hI_psd, hJ_psd, hdiag, _, _, _, hlt⟩ := slepian_fin_two_witness
  refine ⟨hJ_psd, hI_psd, fun i ↦ (hdiag i).symm, ?_, hlt⟩
  intro hoff
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have h01 := hoff 0 1 hne
  simp only [J₂, Matrix.of_apply, Matrix.one_apply_ne hne] at h01
  linarith

/-- **Sharpness witness for the equal-diagonal-variance hypothesis**: on `Fin 1`, `S = 0` and
`S' = 1` are positive semidefinite and vacuously satisfy `S i j ≤ S' i j` for `i ≠ j` (and even
`S ≤ S'` entrywise and in the Loewner order), yet unequal diagonal variances reverse the orthant
inequality at `t = 0` (`1 > 1 / 2`). -/
private theorem slepian_diag_sharpness_witness :
    (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
      (∀ i j : Fin 1, i ≠ j →
        (0 : Matrix (Fin 1) (Fin 1) ℝ) i j ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) ∧
      ¬ (∀ i : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) i i = (1 : Matrix (Fin 1) (Fin 1) ℝ) i i) ∧
      multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 2 ∧
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} <
        multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} := by
  have h0_orth :
      multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right,
      Measure.dirac_apply' 0 (measurableSet_lowerOrthant fun _ ↦ 0)]
    exact Set.indicator_of_mem (fun _ ↦ le_rfl) 1
  have h1_orth :
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) {x | ∀ i, x i ≤ 0} = 1 / 2 := by
    rw [multivariateGaussian_one_orthant_zero, pow_one]
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [one_div, ENNReal.inv_lt_one]
    norm_num
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun h ↦ by simpa using h 0, h0_orth, h1_orth, h1_orth.symm ▸ h0_orth.symm ▸ hlt⟩

end Witnesses

end ProbabilityTheory
