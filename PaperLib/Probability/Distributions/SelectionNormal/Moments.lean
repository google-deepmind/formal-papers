module

public import PaperLib.Probability.Distributions.SelectionNormal.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.PiLp
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Moments and Constructive Decomposition of Selection-Normal Distributions

This module develops the truncated multivariate Gaussian distribution, the constructive
independent-sum decomposition of selection-normal laws, their exact first and second moments, and
conjugate linear-Gaussian weighting closure:

1. **Truncated multivariate Gaussian (`ProbabilityTheory.truncatedGaussianMeasure`)**:
   conditioning `multivariateGaussian μ S` on a measurable set `A`, finite second moments
   (`MemLp id 2`), translation invariance under mean shifts, and positivity of Gaussian
   probabilities on sets of positive Lebesgue measure when $S \succ 0$.
2. **Schur-complement positive semidefiniteness
   (`ProbabilityTheory.posSemidef_schurComplement_of_jointGaussianCov`)**:
   if the joint block covariance $\Sigma$ is positive semidefinite and $S_z \succ 0$, then
   $S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta}$ is positive semidefinite (and positive
   definite if $\Sigma \succ 0$).
3. **Constructive Monte Carlo representation
   (`ProbabilityTheory.selectionNormalMeasure_eq_map_prod`,
   `ProbabilityTheory.hasLaw_selectionNormal_of_indepFun`)**:
   for $V_0^* \sim N_n(0, S_z)$ truncated to $\mathcal{C} - \mu_z$ and
   $V_1 \sim N_p(0, S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta})$ independent,
   $\mu_\theta + V_1 + S_{z\theta}^\top S_z^{-1} V_0^*$ has law
   $\mathrm{SLCT\text{-}N}_{n, p}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$.
4. **Selection-normal mean and covariance (`ProbabilityTheory.integral_id_selectionNormalMeasure`,
   `ProbabilityTheory.covMatrix_selectionNormalMeasure`)**:
   $$
     \mathbb{E}[\theta \mid z \in \mathcal{C}]
     = \mu_\theta + S_{z\theta}^\top S_z^{-1} \mathbb{E}[V_0^*],
   $$
   $$
     \mathrm{Var}(\theta \mid z \in \mathcal{C})
     = S_\theta - S_{z\theta}^\top S_z^{-1}
       \bigl(S_z - \mathrm{Var}(V_0^*)\bigr) S_z^{-1} S_{z\theta}.
   $$
5. **Conjugate linear-Gaussian weighting
   (`ProbabilityTheory.selectionNormalMeasure_weighted_gaussian`)**:
   reweighting a selection-normal prior $\mathrm{SLCT\text{-}N}_{n_0, p}$ by a linear-Gaussian
   selection probability $\bar\Phi_n(\mathcal{C}; A\theta + \mu_z, S_\epsilon)$ yields a
   selection-normal distribution $\mathrm{SLCT\text{-}N}_{n_0 + n, p}$.
6. **Non-degenerate witness & sign-sharpness counterexample**:
   a concrete `Fin 2` non-degenerate witness with $S_{z\theta} \neq 0$ and $\mathcal{C} \neq
   \mathbb{R}^2$, and a concrete `Fin 1` counterexample refuting the literal `+` sign in the
   covariance identity.

## Main declarations

- `ProbabilityTheory.truncatedGaussianMeasure`, `ProbabilityTheory.truncatedGaussianMeasure_def`,
  `ProbabilityTheory.truncatedGaussianMeasure_eq_selectionDistribution`,
  `ProbabilityTheory.truncatedGaussianMeasure_univ`,
  `ProbabilityTheory.truncatedGaussianMeasure_eq_zero_of_measure_zero`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedGaussianMeasure`,
  `ProbabilityTheory.memLp_id_truncatedGaussianMeasure`,
  `ProbabilityTheory.integrable_id_truncatedGaussianMeasure`,
  `ProbabilityTheory.memLp_id_selectionNormalMeasure`,
  `ProbabilityTheory.integrable_id_selectionNormalMeasure`,
  `ProbabilityTheory.preimage_add_right_eq_image_sub`,
  `ProbabilityTheory.multivariateGaussian_real_preimage_add_right`,
  `ProbabilityTheory.truncatedGaussianMeasure_map_add_right`,
  `ProbabilityTheory.multivariateGaussian_real_pos_of_volume_pos`.
- `ProbabilityTheory.posSemidef_schurComplement_of_jointGaussianCov`,
  `ProbabilityTheory.posDef_schurComplement_of_jointGaussianCov`.
- `ProbabilityTheory.selectionNormalMeasure_eq_map_prod`,
  `ProbabilityTheory.hasLaw_selectionNormal_of_indepFun`.
- `ProbabilityTheory.integral_id_selectionNormalMeasure`,
  `ProbabilityTheory.covMatrix_selectionNormalMeasure`.
- `ProbabilityTheory.selectionNormalMeasure_weighted_gaussian`.
- `ProbabilityTheory.exists_selectionNormal_moment_witness`,
  `ProbabilityTheory.exists_selectionNormal_plus_sign_counterexample`.

## References

* Daniel R. Kowal, Bohan Wu, *Semiparametric discrete data regression with Monte Carlo inference
  and prediction*, arXiv:2110.12316 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology

namespace ProbabilityTheory

private noncomputable abbrev jointFst' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.sumEquivProd x).1

private noncomputable abbrev jointSnd' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ :=
  (EuclideanSpace.sumEquivProd x).2

@[fun_prop]
private lemma measurable_jointFst' {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (jointFst' (ι := ι) (κ := κ)) :=
  EuclideanSpace.sumEquivProd.continuous.measurable.fst

@[fun_prop]
private lemma measurable_jointSnd' {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (jointSnd' (ι := ι) (κ := κ)) :=
  EuclideanSpace.sumEquivProd.continuous.measurable.snd

/-! ### 1. Truncated multivariate Gaussian distribution -/

section TruncatedGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **truncated multivariate Gaussian distribution**: `multivariateGaussian μ S` conditioned
on a measurable constraint region $A \subseteq \mathbb{R}^\iota$. -/
noncomputable def truncatedGaussianMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (A : Set (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.cond (multivariateGaussian μ S) A

/-- Definitional equation for `ProbabilityTheory.truncatedGaussianMeasure`. -/
theorem truncatedGaussianMeasure_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (A : Set (EuclideanSpace ℝ ι)) :
    truncatedGaussianMeasure μ S A = ProbabilityTheory.cond (multivariateGaussian μ S) A := rfl

/-- `truncatedGaussianMeasure` is the identity-map selection distribution of a multivariate
Gaussian. -/
theorem truncatedGaussianMeasure_eq_selectionDistribution (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (A : Set (EuclideanSpace ℝ ι)) :
    truncatedGaussianMeasure μ S A =
      selectionDistribution (multivariateGaussian μ S) id id A := by
  rw [truncatedGaussianMeasure_def, selectionDistribution_def, Set.preimage_id, Measure.map_id]

/-- Conditioning a multivariate Gaussian on `Set.univ` leaves it unchanged. -/
@[simp]
theorem truncatedGaussianMeasure_univ (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    truncatedGaussianMeasure μ S Set.univ = multivariateGaussian μ S := by
  rw [truncatedGaussianMeasure_def, ProbabilityTheory.cond_univ]

/-- Conditioning on a set of Gaussian measure zero yields the zero measure. -/
@[simp]
theorem truncatedGaussianMeasure_eq_zero_of_measure_zero {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {A : Set (EuclideanSpace ℝ ι)}
    (h0 : multivariateGaussian μ S A = 0) :
    truncatedGaussianMeasure μ S A = 0 := by
  rw [truncatedGaussianMeasure_def, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]

/-- `truncatedGaussianMeasure` is a probability measure whenever `A` has positive Gaussian
probability. -/
theorem isProbabilityMeasure_truncatedGaussianMeasure (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {A : Set (EuclideanSpace ℝ ι)}
    (hpos : 0 < (multivariateGaussian μ S).real A) :
    IsProbabilityMeasure (truncatedGaussianMeasure μ S A) :=
  ProbabilityTheory.cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hpos).1.ne'

/-- Every truncated multivariate Gaussian has finite second moment (`MemLp id 2`). -/
theorem memLp_id_truncatedGaussianMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (A : Set (EuclideanSpace ℝ ι)) :
    MemLp id 2 (truncatedGaussianMeasure μ S A) := by
  by_cases h0 : multivariateGaussian μ S A = 0
  · rw [truncatedGaussianMeasure_eq_zero_of_measure_zero h0]
    exact memLp_measure_zero
  · rw [truncatedGaussianMeasure_def, ProbabilityTheory.cond]
    exact ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).restrict A).smul_measure
      (ENNReal.inv_ne_top.mpr h0)

/-- Every truncated multivariate Gaussian is Bochner-integrable (`Integrable id`). -/
theorem integrable_id_truncatedGaussianMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (A : Set (EuclideanSpace ℝ ι)) :
    Integrable id (truncatedGaussianMeasure μ S A) := by
  by_cases h0 : multivariateGaussian μ S A = 0
  · rw [truncatedGaussianMeasure_eq_zero_of_measure_zero h0]
    exact integrable_zero_measure
  · let _ : IsProbabilityMeasure (truncatedGaussianMeasure μ S A) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    exact (memLp_id_truncatedGaussianMeasure μ S A).integrable one_le_two

/-- Every selection-normal distribution has finite second moment (`MemLp id 2`). -/
theorem memLp_id_selectionNormalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) :
    MemLp id 2 (selectionNormalMeasure μz μθ Sz Sθ Szθ C) := by
  let P := multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)
  by_cases h0 : P (jointFst' ⁻¹' C) = 0
  · rw [selectionNormalMeasure_def,
      selectionDistribution_eq_zero_of_measure_zero P jointSnd' jointFst' h0]
    exact memLp_measure_zero
  · have hcond : MemLp id 2 (ProbabilityTheory.cond P (jointFst' ⁻¹' C)) := by
      rw [ProbabilityTheory.cond]
      exact ((IsGaussian.memLp_two_id (μ := P)).restrict _).smul_measure
        (ENNReal.inv_ne_top.mpr h0)
    let L : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
        EuclideanSpace.sumEquivProd.toContinuousLinearMap
    have hΘ_mem : MemLp jointSnd' 2 (ProbabilityTheory.cond P (jointFst' ⁻¹' C)) :=
      hcond.continuousLinearMap_comp (𝕜 := ℝ) L
    have hid_meas : AEStronglyMeasurable (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
        ((ProbabilityTheory.cond P (jointFst' ⁻¹' C)).map jointSnd') :=
      aestronglyMeasurable_id
    rw [selectionNormalMeasure_def, selectionDistribution_def]
    exact (memLp_map_measure_iff hid_meas measurable_jointSnd'.aemeasurable).mpr hΘ_mem

/-- Every selection-normal distribution is Bochner-integrable (`Integrable id`). -/
theorem integrable_id_selectionNormalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) :
    Integrable id (selectionNormalMeasure μz μθ Sz Sθ Szθ C) := by
  let P := multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)
  by_cases h0 : P (jointFst' ⁻¹' C) = 0
  · rw [selectionNormalMeasure_def,
      selectionDistribution_eq_zero_of_measure_zero P jointSnd' jointFst' h0]
    exact integrable_zero_measure
  · let _ : IsProbabilityMeasure (selectionNormalMeasure μz μθ Sz Sθ Szθ C) :=
      isProbabilityMeasure_selectionDistribution P jointSnd' h0
    exact (memLp_id_selectionNormalMeasure μz μθ Sz Sθ Szθ C).integrable one_le_two

private lemma multivariateGaussian_map_add_right (μ₀ μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ₀ S).map (fun v ↦ v + μ) = multivariateGaussian (μ₀ + μ) S := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian μ₀ hS (1 : Matrix ι ι ℝ) μ
  have h1 : (fun x : EuclideanSpace ℝ ι ↦ (1 : Matrix ι ι ℝ).toEuclideanLin x + μ) =
      fun v ↦ v + μ := by
    funext v
    simp
  have hm : (1 : Matrix ι ι ℝ).toEuclideanLin μ₀ + μ = μ₀ + μ := by simp
  have hcov : (1 : Matrix ι ι ℝ) * S * (1 : Matrix ι ι ℝ)ᵀ = S := by simp
  rwa [h1, hm, hcov] at h

omit [Fintype ι] [DecidableEq ι] in
/-- Identification of `(fun v ↦ v + μ) ⁻¹' C` with the shifted region `{c - μ | c ∈ C}`. -/
theorem preimage_add_right_eq_image_sub (μ : EuclideanSpace ℝ ι)
    (C : Set (EuclideanSpace ℝ ι)) :
    (fun v : EuclideanSpace ℝ ι ↦ v + μ) ⁻¹' C = (fun c ↦ c - μ) '' C := by
  ext v
  simp [sub_eq_iff_eq_add]

/-- Translation invariance of Gaussian region probabilities:
$\bar\Phi_n(\mathcal{C} - \mu; 0, S) = \bar\Phi_n(\mathcal{C}; \mu, S)$. -/
theorem multivariateGaussian_real_preimage_add_right (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {C : Set (EuclideanSpace ℝ ι)}
    (hC : MeasurableSet C) :
    (multivariateGaussian 0 S).real ((fun v ↦ v + μ) ⁻¹' C) =
      (multivariateGaussian μ S).real C := by
  have h0 := multivariateGaussian_map_add_right (0 : EuclideanSpace ℝ ι) μ hS
  rw [zero_add] at h0
  rw [← h0, Measure.real_def, Measure.real_def, Measure.map_apply (by fun_prop) hC]

/-- Shifting a centered truncated Gaussian by $+\mu$ yields the truncated Gaussian with mean $\mu$
on the unshifted region. -/
theorem truncatedGaussianMeasure_map_add_right (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {C : Set (EuclideanSpace ℝ ι)}
    (hC : MeasurableSet C) :
    (truncatedGaussianMeasure 0 S ((fun v ↦ v + μ) ⁻¹' C)).map (fun v ↦ v + μ) =
      truncatedGaussianMeasure μ S C := by
  have hadd : Measurable (fun v : EuclideanSpace ℝ ι ↦ v + μ) := by fun_prop
  have h0 := multivariateGaussian_map_add_right (0 : EuclideanSpace ℝ ι) μ hS
  rw [zero_add] at h0
  ext B hB
  rw [truncatedGaussianMeasure_def, truncatedGaussianMeasure_def,
    Measure.map_apply hadd hB,
    ProbabilityTheory.cond_apply (hC.preimage hadd),
    ProbabilityTheory.cond_apply hC,
    ← h0,
    Measure.map_apply hadd hC,
    ← Set.preimage_inter,
    Measure.map_apply hadd (hC.inter hB)]

/-- When $S \succ 0$, every measurable set of positive Lebesgue measure has positive Gaussian
probability. -/
theorem multivariateGaussian_real_pos_of_volume_pos
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C) (hvol : 0 < volume C) :
    0 < (multivariateGaussian μ S).real C := by
  rw [Measure.real_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  rw [pos_iff_ne_zero]
  intro hzero
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    withDensity_apply _ hC,
    lintegral_eq_zero_iff (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)] at hzero
  have hae : ∀ᵐ x ∂(volume.restrict C), False := by
    filter_upwards [hzero] with x hx
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ x).ne' hx
  rw [ae_iff] at hae
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
  exact hvol.ne' hae

end TruncatedGaussian

/-! ### 2. Schur-complement positive semidefiniteness and definiteness -/

section SchurComplement

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
private lemma gaussianCondCov_sumComm_eq
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ) :
    ((jointGaussianCov Sz Sθ Szθ).submatrix (Equiv.sumComm κ ι)
        (Equiv.sumComm κ ι)).gaussianCondCov =
      Sθ - Szθᵀ * Sz.covariancePseudoInverse * Szθ := by
  rw [Matrix.gaussianCondCov_def]
  have h11 : ((jointGaussianCov Sz Sθ Szθ).submatrix (Equiv.sumComm κ ι)
      (Equiv.sumComm κ ι)).submatrix Sum.inl Sum.inl = Sθ := by ext i j; rfl
  have h12 : ((jointGaussianCov Sz Sθ Szθ).submatrix (Equiv.sumComm κ ι)
      (Equiv.sumComm κ ι)).submatrix Sum.inl Sum.inr = Szθᵀ := by ext i j; rfl
  have h21 : ((jointGaussianCov Sz Sθ Szθ).submatrix (Equiv.sumComm κ ι)
      (Equiv.sumComm κ ι)).submatrix Sum.inr Sum.inl = Szθ := by ext i j; rfl
  have h22 : ((jointGaussianCov Sz Sθ Szθ).submatrix (Equiv.sumComm κ ι)
      (Equiv.sumComm κ ι)).submatrix Sum.inr Sum.inr = Sz := by ext i j; rfl
  rw [h11, h12, h21, h22]

omit [Fintype κ] [DecidableEq κ] in
/-- If the joint covariance $\Sigma$ is positive semidefinite and $S_z \succ 0$, then the Schur
complement $S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta}$ is positive semidefinite. -/
theorem posSemidef_schurComplement_of_jointGaussianCov
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSz : Sz.PosDef) :
    (Sθ - Szθᵀ * Sz⁻¹ * Szθ).PosSemidef := by
  have hM : ((jointGaussianCov Sz Sθ Szθ).submatrix
      (Equiv.sumComm κ ι) (Equiv.sumComm κ ι)).PosSemidef :=
    hS.submatrix (Equiv.sumComm κ ι)
  have hcond := hM.gaussianCondCov
  rwa [gaussianCondCov_sumComm_eq, Matrix.covariancePseudoInverse_of_posDef hSz] at hcond

omit [Fintype κ] [DecidableEq κ] in
/-- If the joint covariance $\Sigma$ is positive definite, then $S_z \succ 0$ and the Schur
complement $S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta}$ is positive definite. -/
theorem posDef_schurComplement_of_jointGaussianCov [Finite κ]
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosDef) :
    (Sθ - Szθᵀ * Sz⁻¹ * Szθ).PosDef := by
  let _ := Fintype.ofFinite κ
  have hSz : Sz.PosDef := hS.submatrix Sum.inl_injective
  have hM : ((jointGaussianCov Sz Sθ Szθ).submatrix
      (Equiv.sumComm κ ι) (Equiv.sumComm κ ι)).PosDef :=
    hS.submatrix (Equiv.sumComm κ ι).injective
  have hcond := hM.gaussianCondCov
  rwa [gaussianCondCov_sumComm_eq, Matrix.covariancePseudoInverse_of_posDef hSz] at hcond

end SchurComplement

/-! ### 3. Constructive Monte Carlo representation and moments -/

section ConstructiveMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  dsimp only [Matrix.toEuclideanLin]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma integrable_exp_inner_multivariateGaussian_zero
    (S : Matrix κ κ ℝ) (s : EuclideanSpace ℝ κ) :
    Integrable (fun v : EuclideanSpace ℝ κ ↦ Real.exp ⟪s, v⟫) (multivariateGaussian 0 S) := by
  have h := TauCeti.Probability.integrableExpSet_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) s S
  have hmem : (1 : ℝ) ∈ integrableExpSet (fun x ↦ ⟪s, x⟫) (multivariateGaussian 0 S) := by
    rw [h]
    exact Set.mem_univ 1
  simpa [integrableExpSet, Set.mem_ofPred_eq, one_mul] using hmem

private lemma integral_exp_inner_multivariateGaussian_zero
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (s : EuclideanSpace ℝ κ) :
    ∫ v : EuclideanSpace ℝ κ, Real.exp ⟪s, v⟫ ∂(multivariateGaussian 0 S) =
      Real.exp (⟪s, S.toEuclideanLin s⟫ / 2) := by
  have hS_joint : (jointGaussianCov (1 : Matrix (Fin 1) (Fin 1) ℝ) S 0).PosSemidef :=
    posSemidef_jointGaussianCov_zero Matrix.PosSemidef.one hS
  have hpos : 0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).real Set.univ := by simp
  have h := integral_exp_inner_selectionNormalMeasure (0 : EuclideanSpace ℝ (Fin 1)) 0
    hS_joint MeasurableSet.univ hpos s
  rw [selectionNormalMeasure_univ _ _ hS_joint] at h
  simpa using h

private lemma fromRows_one_mul_mul_transpose {α : Type*} [Fintype α] [DecidableEq α]
    (Sz : Matrix α α ℝ) (hSz : Szᵀ = Sz) :
    Matrix.fromRows (1 : Matrix α α ℝ) 1 * Sz * (Matrix.fromRows 1 1)ᵀ =
      jointGaussianCov Sz Sz Sz := by
  let M : Matrix (α ⊕ α) α ℝ := Matrix.fromRows 1 1
  change M * Sz * Mᵀ = jointGaussianCov Sz Sz Sz
  ext (i | i) (j | j)
  · simp [M, jointGaussianCov_def, Matrix.mul_apply, Matrix.one_apply]
  · simp [M, jointGaussianCov_def, Matrix.mul_apply, Matrix.one_apply]
  · have h : (M * Sz * Mᵀ) (Sum.inr i) (Sum.inl j) = Sz i j := by
      simp [M, Matrix.mul_apply, Matrix.one_apply]
    rw [h]
    simp only [jointGaussianCov_def, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
    exact congrFun (congrFun hSz j) i
  · simp [M, jointGaussianCov_def, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] in
private lemma posSemidef_jointGaussianCov_diag_same [Finite ι]
    {Sz : Matrix ι ι ℝ} (hSz : Sz.PosSemidef) :
    (jointGaussianCov Sz Sz Sz).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let M : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 1 1
  have hSz_symm : Szᵀ = Sz := hSz.isHermitian.isSymm
  have hM_cov : M * Sz * Mᵀ = jointGaussianCov Sz Sz Sz :=
    fromRows_one_mul_mul_transpose Sz hSz_symm
  rw [← hM_cov]
  have hconj : M * Sz * Mᴴ = M * Sz * Mᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hconj]
  exact hSz.mul_mul_conjTranspose_same M

private lemma truncatedGaussianMeasure_zero_eq_selectionNormal
    {Sz : Matrix ι ι ℝ} (hSz : Sz.PosSemidef) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    truncatedGaussianMeasure 0 Sz A = selectionNormalMeasure 0 0 Sz Sz Sz A := by
  rw [truncatedGaussianMeasure_eq_selectionDistribution]
  refine selectionNormalMeasure_eq_of_hasLaw measurable_id measurable_id hA ?_
  let M : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 1 1
  have hSz_symm : Szᵀ = Sz := hSz.isHermitian.isSymm
  have hM_apply : ∀ ω : EuclideanSpace ℝ ι,
      jointGaussianMean ω ω = M.toEuclideanLin ω + 0 := by
    intro ω
    rw [add_zero]
    ext (i | i) <;>
      simp [M, Matrix.toLpLin_apply]
  have hM_mean : M.toEuclideanLin (0 : EuclideanSpace ℝ ι) + 0 = jointGaussianMean 0 0 := by
    simpa using (hM_apply 0).symm
  have hM_cov : M * Sz * Mᵀ = jointGaussianCov Sz Sz Sz :=
    fromRows_one_mul_mul_transpose Sz hSz_symm
  have hM_meas : Measurable (fun ω : EuclideanSpace ℝ ι ↦ M.toEuclideanLin ω + 0) :=
    (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hid_eq : (fun ω : EuclideanSpace ℝ ι ↦ jointGaussianMean (id ω) (id ω)) =
      fun ω ↦ M.toEuclideanLin ω + 0 := funext hM_apply
  refine ⟨hid_eq ▸ hM_meas.aemeasurable, ?_⟩
  rw [hid_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hSz M 0, hM_mean, hM_cov]

private lemma integrable_exp_inner_truncatedGaussianMeasure_zero
    {Sz : Matrix ι ι ℝ} (hSz : Sz.PosSemidef) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) (u : EuclideanSpace ℝ ι) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ Real.exp ⟪u, v⟫)
      (truncatedGaussianMeasure 0 Sz A) := by
  rw [truncatedGaussianMeasure_zero_eq_selectionNormal hSz hA]
  exact integrable_exp_inner_selectionNormalMeasure 0 0 Sz Sz Sz A u

private lemma integral_exp_inner_truncatedGaussianMeasure_zero
    {Sz : Matrix ι ι ℝ} (hSz : Sz.PosSemidef) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) (hpos : 0 < (multivariateGaussian 0 Sz).real A)
    (u : EuclideanSpace ℝ ι) :
    ∫ v : EuclideanSpace ℝ ι, Real.exp ⟪u, v⟫ ∂(truncatedGaussianMeasure 0 Sz A) =
      Real.exp (⟪u, Sz.toEuclideanLin u⟫ / 2) *
        ((multivariateGaussian (Sz.toEuclideanLin u) Sz).real A /
          (multivariateGaussian 0 Sz).real A) := by
  rw [truncatedGaussianMeasure_zero_eq_selectionNormal hSz hA]
  have h := integral_exp_inner_selectionNormalMeasure 0 0
    (posSemidef_jointGaussianCov_diag_same hSz) hA hpos u
  simpa using h

/-- **Constructive Monte Carlo representation (measure level)**:
if $\Sigma \succeq 0$, $S_z \succ 0$, $\mathcal{C}$ is measurable, and
$\bar\Phi_n(\mathcal{C}; \mu_z, S_z) > 0$, then pushing forward
$\mathcal{N}_n^{\mathcal{C} - \mu_z}(0, S_z) \otimes
\mathcal{N}_p(0, S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta})$
along $(v_0, v_1) \mapsto \mu_\theta + v_1 + S_{z\theta}^\top S_z^{-1} v_0$ yields
$\mathrm{SLCT\text{-}N}_{n, p}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$. -/
theorem selectionNormalMeasure_eq_map_prod
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSz : Sz.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    ((truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)).prod
      (multivariateGaussian 0 (Sθ - Szθᵀ * Sz⁻¹ * Szθ))).map
        (fun p ↦ μθ + p.2 + (Szθᵀ * Sz⁻¹).toEuclideanLin p.1) =
      selectionNormalMeasure μz μθ Sz Sθ Szθ C := by
  let A : Matrix κ ι ℝ := Szθᵀ * Sz⁻¹
  let Scond : Matrix κ κ ℝ := Sθ - Szθᵀ * Sz⁻¹ * Szθ
  let C₀ : Set (EuclideanSpace ℝ ι) := (fun v ↦ v + μz) ⁻¹' C
  let μ₀ : Measure (EuclideanSpace ℝ ι) := truncatedGaussianMeasure 0 Sz C₀
  let μ₁ : Measure (EuclideanSpace ℝ κ) := multivariateGaussian 0 Scond
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
    fun p ↦ μθ + p.2 + A.toEuclideanLin p.1
  have hC₀ : MeasurableSet C₀ := hC.preimage (by fun_prop)
  have hpos₀ : 0 < (multivariateGaussian 0 Sz).real C₀ := by
    rwa [multivariateGaussian_real_preimage_add_right μz hSz.posSemidef hC]
  have hScond : Scond.PosSemidef := posSemidef_schurComplement_of_jointGaussianCov hS hSz
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_truncatedGaussianMeasure 0 Sz hpos₀
  let _ : IsProbabilityMeasure μ₁ := inferInstance
  let _ : IsProbabilityMeasure (selectionNormalMeasure μz μθ Sz Sθ Szθ C) :=
    isProbabilityMeasure_selectionNormalMeasure μz μθ hS hC hpos
  have hφ_meas : Measurable φ := by
    have hlin : Measurable (fun v₀ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin v₀) :=
      A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (measurable_const.add measurable_snd).add (hlin.comp measurable_fst)
  have hSz_symm : Szᵀ = Sz := hSz.isHermitian.isSymm
  have hSzinv_symm : Sz⁻¹ᵀ = Sz⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSz_symm]
  have hA_trans : Aᵀ = Sz⁻¹ * Szθ := by
    simp [A, Matrix.transpose_mul, hSzinv_symm]
  have h_inner_φ : ∀ (s : EuclideanSpace ℝ κ)
      (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
      ⟪s, φ p⟫ = ⟪s, μθ⟫ + ⟪(Sz⁻¹ * Szθ).toEuclideanLin s, p.1⟫ + ⟪s, p.2⟫ := by
    intro s p
    dsimp only [φ]
    rw [inner_add_right, inner_add_right]
    have hadj : ⟪s, A.toEuclideanLin p.1⟫ = ⟪(Sz⁻¹ * Szθ).toEuclideanLin s, p.1⟫ := by
      rw [← hA_trans, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj]
    ring
  have h_prod_int : ∀ s : EuclideanSpace ℝ κ,
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ Real.exp ⟪s, φ p⟫)
        (μ₀.prod μ₁) := by
    intro s
    let u := (Sz⁻¹ * Szθ).toEuclideanLin s
    have h0 := integrable_exp_inner_truncatedGaussianMeasure_zero hSz.posSemidef hC₀ u
    have h1 := integrable_exp_inner_multivariateGaussian_zero Scond s
    have hprod := (h0.mul_prod h1).const_mul (Real.exp ⟪s, μθ⟫)
    refine hprod.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [h_inner_φ s p, Real.exp_add, Real.exp_add, mul_assoc]
  refine Measure.ext_of_integral_exp_inner_eq (fun s ↦ ?_) (fun s ↦ ?_)
  · exact (integrable_map_measure (by fun_prop) hφ_meas.aemeasurable).mpr (h_prod_int s)
  · rw [integral_map hφ_meas.aemeasurable (by fun_prop),
      integral_exp_inner_selectionNormalMeasure μz μθ hS hC hpos s]
    let u := (Sz⁻¹ * Szθ).toEuclideanLin s
    have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ Real.exp ⟪s, φ p⟫) =
        fun p ↦ Real.exp ⟪s, μθ⟫ * (Real.exp ⟪u, p.1⟫ * Real.exp ⟪s, p.2⟫) := by
      funext p
      rw [h_inner_φ s p, Real.exp_add, Real.exp_add, mul_assoc]
    rw [hfun, integral_const_mul,
      integral_prod_mul (fun v₀ ↦ Real.exp ⟪u, v₀⟫) (fun v₁ ↦ Real.exp ⟪s, v₁⟫),
      integral_exp_inner_truncatedGaussianMeasure_zero hSz.posSemidef hC₀ hpos₀ u,
      integral_exp_inner_multivariateGaussian_zero hScond s]
    have hSzu : Sz.toEuclideanLin u = Szθ.toEuclideanLin s := by
      change (Matrix.toEuclideanLin Sz) ((Matrix.toEuclideanLin (Sz⁻¹ * Szθ)) s) = _
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hSz.det_pos.ne'.isUnit, Matrix.one_mul]
    have hquad_u : ⟪u, Sz.toEuclideanLin u⟫ = ⟪s, (Szθᵀ * Sz⁻¹ * Szθ).toEuclideanLin s⟫ := by
      rw [hSzu]
      dsimp only [u]
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, real_inner_comm]
    have hquad_cond : ⟪s, Scond.toEuclideanLin s⟫ =
        ⟪s, Sθ.toEuclideanLin s⟫ - ⟪s, (Szθᵀ * Sz⁻¹ * Szθ).toEuclideanLin s⟫ := by
      have hsub_lin : Scond.toEuclideanLin s =
          Sθ.toEuclideanLin s - (Szθᵀ * Sz⁻¹ * Szθ).toEuclideanLin s := by
        ext k
        simp [Scond, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hsub_lin, inner_sub_right]
    have hprob_shift : (multivariateGaussian (Szθ.toEuclideanLin s) Sz).real C₀ =
        (multivariateGaussian (μz + Szθ.toEuclideanLin s) Sz).real C := by
      have hmap := multivariateGaussian_map_add_right (Szθ.toEuclideanLin s) μz hSz.posSemidef
      rw [add_comm] at hmap
      rw [← hmap, Measure.real_def, Measure.real_def, Measure.map_apply (by fun_prop) hC]
    have hprob_zero : (multivariateGaussian 0 Sz).real C₀ = (multivariateGaussian μz Sz).real C :=
      multivariateGaussian_real_preimage_add_right μz hSz.posSemidef hC
    rw [hquad_u, hSzu, hprob_shift, hprob_zero, hquad_cond]
    have hexp_eq : Real.exp (⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2) =
        Real.exp ⟪s, μθ⟫ *
          Real.exp (⟪s, (Szθᵀ * Sz⁻¹ * Szθ).toEuclideanLin s⟫ / 2) *
          Real.exp ((⟪s, Sθ.toEuclideanLin s⟫ -
            ⟪s, (Szθᵀ * Sz⁻¹ * Szθ).toEuclideanLin s⟫) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    ring

/-- **Constructive Monte Carlo representation (random-variable level)**:
if $V_0 \sim N_n(0, S_z)$ truncated to $\mathcal{C} - \mu_z$ and
$V_1 \sim N_p(0, S_\theta - S_{z\theta}^\top S_z^{-1} S_{z\theta})$ are independent, then
$\mu_\theta + V_1 + S_{z\theta}^\top S_z^{-1} V_0$ has law
$\mathrm{SLCT\text{-}N}_{n, p}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$. -/
theorem hasLaw_selectionNormal_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V₀ : Ω → EuclideanSpace ℝ ι} {V₁ : Ω → EuclideanSpace ℝ κ}
    {μz : EuclideanSpace ℝ ι} {μθ : EuclideanSpace ℝ κ}
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    {C : Set (EuclideanSpace ℝ ι)}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSz : Sz.PosDef)
    (hC : MeasurableSet C) (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (hV₀ : HasLaw V₀ (truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)) P)
    (hV₁ : HasLaw V₁ (multivariateGaussian 0 (Sθ - Szθᵀ * Sz⁻¹ * Szθ)) P)
    (hind : IndepFun V₀ V₁ P) :
    HasLaw (fun ω ↦ μθ + V₁ ω + (Szθᵀ * Sz⁻¹).toEuclideanLin (V₀ ω))
      (selectionNormalMeasure μz μθ Sz Sθ Szθ C) P := by
  have hpos₀ : 0 < (multivariateGaussian 0 Sz).real ((fun v ↦ v + μz) ⁻¹' C) := by
    rwa [multivariateGaussian_real_preimage_add_right μz hSz.posSemidef hC]
  let _ : IsProbabilityMeasure (truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)) :=
    isProbabilityMeasure_truncatedGaussianMeasure 0 Sz hpos₀
  let _ : IsProbabilityMeasure P := hV₀.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (V₀ ω, V₁ ω))
      ((truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)).prod
        (multivariateGaussian 0 (Sθ - Szθᵀ * Sz⁻¹ * Szθ))) P := by
    refine ⟨hV₀.aemeasurable.prodMk hV₁.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV₀.aemeasurable hV₁.aemeasurable).mp hind,
      hV₀.map_eq, hV₁.map_eq]
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
    fun p ↦ μθ + p.2 + (Szθᵀ * Sz⁻¹).toEuclideanLin p.1
  have hφ_meas : Measurable φ := by
    have hlin : Measurable (fun v₀ : EuclideanSpace ℝ ι ↦ (Szθᵀ * Sz⁻¹).toEuclideanLin v₀) :=
      (Szθᵀ * Sz⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (measurable_const.add measurable_snd).add (hlin.comp measurable_fst)
  refine ⟨hφ_meas.aemeasurable.comp_aemeasurable hpair.aemeasurable, ?_⟩
  change P.map (φ ∘ fun ω ↦ (V₀ ω, V₁ ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hpair.aemeasurable,
    hpair.map_eq, selectionNormalMeasure_eq_map_prod μz μθ hS hSz hC hpos]

/-- **Mean of a selection-normal distribution**:
$$
  \mathbb{E}[\theta \mid z \in \mathcal{C}]
  = \mu_\theta + S_{z\theta}^\top S_z^{-1} \mathbb{E}[V_0^*],
$$
where $V_0^* \sim N_n(0, S_z)$ truncated to $\mathcal{C} - \mu_z$. -/
theorem integral_id_selectionNormalMeasure
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSz : Sz.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    ∫ θ, θ ∂(selectionNormalMeasure μz μθ Sz Sθ Szθ C) =
      μθ + (Szθᵀ * Sz⁻¹).toEuclideanLin
        (∫ v₀, v₀ ∂(truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C))) := by
  rw [← selectionNormalMeasure_eq_map_prod μz μθ hS hSz hC hpos]
  let μ₀ := truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)
  let μ₁ := multivariateGaussian 0 (Sθ - Szθᵀ * Sz⁻¹ * Szθ)
  let A : Matrix κ ι ℝ := Szθᵀ * Sz⁻¹
  have hpos₀ : 0 < (multivariateGaussian 0 Sz).real ((fun v ↦ v + μz) ⁻¹' C) := by
    rwa [multivariateGaussian_real_preimage_add_right μz hSz.posSemidef hC]
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_truncatedGaussianMeasure 0 Sz hpos₀
  let hL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  have hφ_meas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      μθ + p.2 + A.toEuclideanLin p.1) := by
    have hlin : Measurable (fun v₀ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin v₀) :=
      A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (measurable_const.add measurable_snd).add (hlin.comp measurable_fst)
  change ∫ θ, id θ ∂(μ₀.prod μ₁).map (fun p ↦ μθ + p.2 + A.toEuclideanLin p.1) = _
  rw [integral_map hφ_meas.aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (id : EuclideanSpace ℝ κ → _) _)]
  simp only [id_eq]
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ μθ)
      (μ₀.prod μ₁) := integrable_const μθ
  have hint_snd : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2)
      (μ₀.prod μ₁) :=
    (IsGaussian.integrable_id (μ := μ₁)).comp_snd μ₀
  have hint_fst : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      A.toEuclideanLin p.1) (μ₀.prod μ₁) := by
    have h0 : Integrable (fun v₀ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin v₀) μ₀ :=
      hL.integrable_comp (integrable_id_truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C))
    exact h0.comp_fst μ₁
  have hint_cs : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ μθ + p.2)
      (μ₀.prod μ₁) := hint_const.add hint_snd
  rw [integral_add hint_cs hint_fst,
    integral_add hint_const hint_snd,
    integral_const, probReal_univ, one_smul]
  have hsnd_eq : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, p.2 ∂(μ₀.prod μ₁) = 0 := by
    rw [integral_fun_snd (fun v₁ : EuclideanSpace ℝ κ ↦ v₁), probReal_univ, one_smul,
      integral_id_multivariateGaussian]
  have hfst_eq : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      A.toEuclideanLin p.1 ∂(μ₀.prod μ₁) =
        A.toEuclideanLin (∫ v₀, v₀ ∂μ₀) := by
    rw [integral_fun_fst (fun v₀ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin v₀),
      probReal_univ, one_smul]
    exact hL.integral_comp_comm
      (integrable_id_truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C))
  rw [hsnd_eq, add_zero, hfst_eq]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma memLp_coord_prod_fst {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {μ₁ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure μ₁]
    (hμ₀ : MemLp id 2 μ₀) (a : ι) :
    MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.1 a) 2 (μ₀.prod μ₁) := by
  have h0 : MemLp (fun v₀ : EuclideanSpace ℝ ι ↦ v₀ a) 2 μ₀ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ₀.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
  exact h0.comp_fst μ₁

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma memLp_coord_prod_snd {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {μ₁ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₁ : MemLp id 2 μ₁) (j : κ) :
    MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 j) 2 (μ₀.prod μ₁) := by
  have h1 : MemLp (fun v₁ : EuclideanSpace ℝ κ ↦ v₁ j) 2 μ₁ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ₁.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  exact h1.comp_snd μ₀

omit [Fintype κ] [DecidableEq κ] in
private lemma memLp_lin_coord_prod_fst {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {μ₁ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure μ₁]
    (hμ₀ : MemLp id 2 μ₀) (A : Matrix κ ι ℝ) (j : κ) :
    MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (A.toEuclideanLin p.1) j) 2
      (μ₀.prod μ₁) := by
  have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (A.toEuclideanLin p.1) j) =
      ∑ a : ι, fun p ↦ A j a * p.1 a := by
    funext p
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun a _ ↦ (memLp_coord_prod_fst hμ₀ a).const_mul (A j a)

/-- **Covariance matrix of a selection-normal distribution**:
$$
  \mathrm{Var}(\theta \mid z \in \mathcal{C})
  = S_\theta - S_{z\theta}^\top S_z^{-1} \bigl(S_z - \mathrm{Var}(V_0^*)\bigr) S_z^{-1} S_{z\theta},
$$
where $V_0^* \sim N_n(0, S_z)$ truncated to $\mathcal{C} - \mu_z$. -/
theorem covMatrix_selectionNormalMeasure
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSz : Sz.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    TauCeti.covMatrix (selectionNormalMeasure μz μθ Sz Sθ Szθ C) =
      Sθ - Szθᵀ * Sz⁻¹ *
        (Sz - TauCeti.covMatrix (truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C))) *
        Sz⁻¹ * Szθ := by
  rw [← selectionNormalMeasure_eq_map_prod μz μθ hS hSz hC hpos]
  let μ₀ := truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)
  let Scond : Matrix κ κ ℝ := Sθ - Szθᵀ * Sz⁻¹ * Szθ
  let μ₁ := multivariateGaussian 0 Scond
  let A : Matrix κ ι ℝ := Szθᵀ * Sz⁻¹
  have hpos₀ : 0 < (multivariateGaussian 0 Sz).real ((fun v ↦ v + μz) ⁻¹' C) := by
    rwa [multivariateGaussian_real_preimage_add_right μz hSz.posSemidef hC]
  have hScond : Scond.PosSemidef := posSemidef_schurComplement_of_jointGaussianCov hS hSz
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_truncatedGaussianMeasure 0 Sz hpos₀
  have hμ₀ : MemLp id 2 μ₀ := memLp_id_truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C)
  have hμ₁ : MemLp id 2 μ₁ := IsGaussian.memLp_two_id (μ := μ₁)
  let hL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
    fun p ↦ μθ + p.2 + A.toEuclideanLin p.1
  have hφ_meas : Measurable φ := by
    have hlin : Measurable (fun v₀ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin v₀) :=
      A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (measurable_const.add measurable_snd).add (hlin.comp measurable_fst)
  have hSz_symm : Szᵀ = Sz := hSz.isHermitian.isSymm
  have hSzinv_symm : Sz⁻¹ᵀ = Sz⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSz_symm]
  have hA_trans : Aᵀ = Sz⁻¹ * Szθ := by simp [A, Matrix.transpose_mul, hSzinv_symm]
  ext j k
  rw [TauCeti.covMatrix_apply]
  change cov[EuclideanSpace.proj (𝕜 := ℝ) j, EuclideanSpace.proj (𝕜 := ℝ) k;
    (μ₀.prod μ₁).map φ] = _
  rw [covariance_map_fun (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable hφ_meas.aemeasurable]
  let fj : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℝ :=
    (fun p ↦ p.2 j) + (fun p ↦ (A.toEuclideanLin p.1) j)
  let fk : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℝ :=
    (fun p ↦ p.2 k) + (fun p ↦ (A.toEuclideanLin p.1) k)
  have hshift : cov[fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (φ ω),
      fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (φ ω); μ₀.prod μ₁] =
      cov[fj, fk; μ₀.prod μ₁] := by
    have h1 : (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (φ ω)) =
        fun p ↦ μθ j + fj p := by
      funext p; dsimp only [φ, fj]; simp [add_assoc]
    have h2 : (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (φ ω)) =
        fun p ↦ μθ k + fk p := by
      funext p; dsimp only [φ, fk]; simp [add_assoc]
    rw [h1, h2,
      covariance_const_add_left
        (((memLp_coord_prod_snd hμ₁ j).add (memLp_lin_coord_prod_fst hμ₀ A j)).integrable
          one_le_two)
        (μθ j),
      covariance_const_add_right
        (((memLp_coord_prod_snd hμ₁ k).add (memLp_lin_coord_prod_fst hμ₀ A k)).integrable
          one_le_two)
        (μθ k)]
  rw [hshift]
  dsimp only [fj, fk]
  rw [covariance_add_left (memLp_coord_prod_snd hμ₁ j) (memLp_lin_coord_prod_fst hμ₀ A j)
      ((memLp_coord_prod_snd hμ₁ k).add (memLp_lin_coord_prod_fst hμ₀ A k)),
    covariance_add_right (memLp_coord_prod_snd hμ₁ j) (memLp_coord_prod_snd hμ₁ k)
      (memLp_lin_coord_prod_fst hμ₀ A k),
    covariance_add_right (memLp_lin_coord_prod_fst hμ₀ A j) (memLp_coord_prod_snd hμ₁ k)
      (memLp_lin_coord_prod_fst hμ₀ A k)]
  have hcross1 : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 j,
      fun p ↦ (A.toEuclideanLin p.1) k; μ₀.prod μ₁] = 0 := by
    rw [covariance_comm]
    have h0 : MemLp (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) k) 2 μ₀ := by
      have heq : (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) k) =
          fun v₀ ↦ (EuclideanSpace.proj k (hL v₀)) := by
        funext v₀; simp [hL]
      rw [heq]
      exact (hμ₀.continuousLinearMap_comp (𝕜 := ℝ) ((EuclideanSpace.proj k).comp hL))
    have h1 : MemLp (fun v₁ : EuclideanSpace ℝ κ ↦ v₁ j) 2 μ₁ := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hμ₁.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
    exact covariance_fst_snd_prod h0 h1
  have hcross2 : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (A.toEuclideanLin p.1) j,
      fun p ↦ p.2 k; μ₀.prod μ₁] = 0 := by
    have h0 : MemLp (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) j) 2 μ₀ := by
      have heq : (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) j) =
          fun v₀ ↦ (EuclideanSpace.proj j (hL v₀)) := by
        funext v₀; simp [hL]
      rw [heq]
      exact (hμ₀.continuousLinearMap_comp (𝕜 := ℝ) ((EuclideanSpace.proj j).comp hL))
    have h1 : MemLp (fun v₁ : EuclideanSpace ℝ κ ↦ v₁ k) 2 μ₁ := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hμ₁.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    exact covariance_fst_snd_prod h0 h1
  have hsnd_cov : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 j,
      fun p ↦ p.2 k; μ₀.prod μ₁] = Scond j k := by
    have hmap := covariance_map_fun (μ := μ₀.prod μ₁) (Z := Prod.snd)
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable measurable_snd.aemeasurable
    rw [Measure.map_snd_prod, measure_univ, one_smul] at hmap
    simp only [EuclideanSpace.coe_proj] at hmap
    rw [← hmap, ← TauCeti.covMatrix_apply,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hScond]
  have hfst_cov : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (A.toEuclideanLin p.1) j,
      fun p ↦ (A.toEuclideanLin p.1) k; μ₀.prod μ₁] = (A * TauCeti.covMatrix μ₀ * Aᵀ) j k := by
    have hmeasj : AEStronglyMeasurable (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) j)
        ((μ₀.prod μ₁).map Prod.fst) :=
      ((EuclideanSpace.proj j).comp hL).continuous.aestronglyMeasurable
    have hmeask : AEStronglyMeasurable (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) k)
        ((μ₀.prod μ₁).map Prod.fst) :=
      ((EuclideanSpace.proj k).comp hL).continuous.aestronglyMeasurable
    have hmap := covariance_map_fun (μ := μ₀.prod μ₁) (Z := Prod.fst)
      hmeasj hmeask measurable_fst.aemeasurable
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hmap
    rw [← hmap]
    have hsumj : (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) j) =
        fun v₀ ↦ ∑ a : ι, A j a * v₀ a := by
      funext v₀; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsumk : (fun v₀ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin v₀) k) =
        fun v₀ ↦ ∑ b : ι, A k b * v₀ b := by
      funext v₀; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcoord0 : ∀ a : ι, MemLp (fun v₀ : EuclideanSpace ℝ ι ↦ v₀ a) 2 μ₀ := by
      intro a
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hμ₀.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
    rw [hsumj, hsumk, covariance_fun_sum_fun_sum
      (fun a ↦ (hcoord0 a).const_mul (A j a)) (fun b ↦ (hcoord0 b).const_mul (A k b))]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply]
    ring
  rw [hcross1, hcross2, hsnd_cov, hfst_cov, add_zero, zero_add]
  have hmat : Scond + A * TauCeti.covMatrix μ₀ * Aᵀ =
      Sθ - Szθᵀ * Sz⁻¹ * (Sz - TauCeti.covMatrix μ₀) * Sz⁻¹ * Szθ := by
    dsimp only [Scond, A]
    rw [hA_trans]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hinv : Sz * (Sz⁻¹ * Szθ) = Szθ := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSz.det_pos.ne'.isUnit, Matrix.one_mul]
    rw [hinv]
    abel
  exact congrFun (congrFun hmat j) k

end ConstructiveMoments

/-! ### 4. Conjugate linear-Gaussian weighting closure -/

section WeightedClosure

variable {ι₀ ι κ : Type*} [Fintype ι₀] [Fintype ι] [Fintype κ]
  [DecidableEq ι₀] [DecidableEq ι] [DecidableEq κ]

private noncomputable def nestedJointMean
    (μz₀ : EuclideanSpace ℝ ι₀) (μθ : EuclideanSpace ℝ κ) (μz : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) :=
  jointGaussianMean (jointGaussianMean μz₀ μθ) μz

private noncomputable def nestedJointCov
    (Sz₀ : Matrix ι₀ ι₀ ℝ) (Sθ : Matrix κ κ ℝ) (Sz₀θ : Matrix ι₀ κ ℝ) (Sε : Matrix ι ι ℝ) :
    Matrix ((ι₀ ⊕ κ) ⊕ ι) ((ι₀ ⊕ κ) ⊕ ι) ℝ :=
  jointGaussianCov (jointGaussianCov Sz₀ Sθ Sz₀θ) Sε 0

private noncomputable def linearUpdateMatrix
    (A : Matrix ι κ ℝ) : Matrix ((ι₀ ⊕ ι) ⊕ κ) ((ι₀ ⊕ κ) ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 1 0 0 A)
    (Matrix.fromRows 0 1)
    (Matrix.fromCols 0 1)
    0

/-- Reweighting a selection-normal prior $\mathrm{SLCT\text{-}N}_{n_0, p}$ by a linear-Gaussian
selection probability $\bar\Phi_n(\mathcal{C}; A\theta + \mu_z, S_\epsilon)$ yields a
selection-normal law $\mathrm{SLCT\text{-}N}_{n_0 + n, p}$. -/
theorem selectionNormalMeasure_weighted_gaussian
    (μz₀ : EuclideanSpace ℝ ι₀) (μθ : EuclideanSpace ℝ κ) (μz : EuclideanSpace ℝ ι)
    {Sz₀ : Matrix ι₀ ι₀ ℝ} {Sθ : Matrix κ κ ℝ} {Sz₀θ : Matrix ι₀ κ ℝ}
    {Sε : Matrix ι ι ℝ} (A : Matrix ι κ ℝ)
    (hS₀ : (jointGaussianCov Sz₀ Sθ Sz₀θ).PosSemidef) (hSε : Sε.PosSemidef)
    {C₀ : Set (EuclideanSpace ℝ ι₀)} {C : Set (EuclideanSpace ℝ ι)}
    (hC₀ : MeasurableSet C₀) (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian
      (jointGaussianMean μz₀ (A.toEuclideanLin μθ + μz))
      (jointGaussianCov Sz₀ (A * Sθ * Aᵀ + Sε) (Sz₀θ * Aᵀ))).real
      (EuclideanSpace.sumEquivProd ⁻¹' (C₀ ×ˢ C))) :
    (selectionNormalMeasure μz₀ μθ Sz₀ Sθ Sz₀θ C₀).weighted
      (fun θ ↦ ((multivariateGaussian (A.toEuclideanLin θ + μz) Sε).real C).toNNReal) =
    selectionNormalMeasure
      (jointGaussianMean μz₀ (A.toEuclideanLin μθ + μz))
      μθ
      (jointGaussianCov Sz₀ (A * Sθ * Aᵀ + Sε) (Sz₀θ * Aᵀ))
      Sθ
      (Matrix.fromRows Sz₀θ (A * Sθ))
      (EuclideanSpace.sumEquivProd ⁻¹' (C₀ ×ˢ C)) := by
  let μz₁ := jointGaussianMean μz₀ (A.toEuclideanLin μθ + μz)
  let Sz₁ := jointGaussianCov Sz₀ (A * Sθ * Aᵀ + Sε) (Sz₀θ * Aᵀ)
  let Sz₁θ : Matrix (ι₀ ⊕ ι) κ ℝ := Matrix.fromRows Sz₀θ (A * Sθ)
  let C₁ : Set (EuclideanSpace ℝ (ι₀ ⊕ ι)) := EuclideanSpace.sumEquivProd ⁻¹' (C₀ ×ˢ C)
  let P₀ := multivariateGaussian (jointGaussianMean μz₀ μθ) (jointGaussianCov Sz₀ Sθ Sz₀θ)
  let Pε := multivariateGaussian μz Sε
  let Pbig := multivariateGaussian (nestedJointMean μz₀ μθ μz) (nestedJointCov Sz₀ Sθ Sz₀θ Sε)
  let M := linearUpdateMatrix (ι₀ := ι₀) (ι := ι) (κ := κ) A
  have hSbig : (nestedJointCov Sz₀ Sθ Sz₀θ Sε).PosSemidef :=
    posSemidef_jointGaussianCov_zero hS₀ hSε
  have hM_apply : ∀ x : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι),
      jointGaussianMean
        (jointGaussianMean (jointFst' (jointFst' x))
          (A.toEuclideanLin (jointSnd' (jointFst' x)) + jointSnd' x))
        (jointSnd' (jointFst' x)) =
      M.toEuclideanLin x + 0 := by
    intro x
    rw [add_zero]
    ext ((i₀ | i) | k)
    · simp [M, linearUpdateMatrix, jointFst', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.one_apply]
    · simp [M, linearUpdateMatrix, jointFst', jointSnd', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, add_comm]
    · simp [M, linearUpdateMatrix, jointFst', jointSnd', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply]
  have hM_mean : M.toEuclideanLin (nestedJointMean μz₀ μθ μz) + 0 =
      jointGaussianMean μz₁ μθ := by
    rw [← hM_apply (nestedJointMean μz₀ μθ μz)]
    ext ((i₀ | i) | k) <;>
      simp [nestedJointMean, μz₁, jointFst', jointSnd']
  have hM_cov : M * nestedJointCov Sz₀ Sθ Sz₀θ Sε * Mᵀ = jointGaussianCov Sz₁ Sθ Sz₁θ := by
    have hSθ_symm : Sθᵀ = Sθ := (hS₀.submatrix Sum.inr).isHermitian.isSymm
    have h9 : ∀ (k : κ) (j : ι), ∑ a : κ, Sθ k a * A j a = ∑ a : κ, A j a * Sθ a k := by
      intro k j
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_comm, ← congrFun (congrFun hSθ_symm a) k]
      rfl
    ext ((i₀ | i) | k) ((j₀ | j) | l) <;>
      simp [M, linearUpdateMatrix, nestedJointCov, Sz₁, Sz₁θ, jointGaussianCov_def,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, add_comm, h9]
  have hS₁ : (jointGaussianCov Sz₁ Sθ Sz₁θ).PosSemidef := by
    rw [← hM_cov]
    have hconj : M * nestedJointCov Sz₀ Sθ Sz₀θ Sε * Mᴴ =
        M * nestedJointCov Sz₀ Sθ Sz₀θ Sε * Mᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← hconj]
    exact hSbig.mul_mul_conjTranspose_same M
  have hC₁ : MeasurableSet C₁ :=
    (hC₀.prod hC).preimage EuclideanSpace.sumEquivProd.continuous.measurable
  let θ_big : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) → EuclideanSpace ℝ κ :=
    fun x ↦ jointSnd' (jointFst' x)
  let z_big : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) → EuclideanSpace ℝ (ι₀ ⊕ ι) :=
    fun x ↦ jointGaussianMean (jointFst' (jointFst' x))
      (A.toEuclideanLin (jointSnd' (jointFst' x)) + jointSnd' x)
  have hθ_big : Measurable θ_big := measurable_jointSnd'.comp measurable_jointFst'
  have hz_big : Measurable z_big := by
    have hlin : Measurable (fun x : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) ↦
        A.toEuclideanLin (jointSnd' (jointFst' x))) :=
      A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        (measurable_jointSnd'.comp measurable_jointFst')
    have hmean_meas : Measurable (fun p : EuclideanSpace ℝ ι₀ × EuclideanSpace ℝ ι ↦
        jointGaussianMean p.1 p.2) :=
      (EuclideanSpace.sumEquivProd (ι := ι₀) (κ := ι)).symm.continuous.measurable
    exact hmean_meas.comp ((measurable_jointFst'.comp measurable_jointFst').prodMk
      (hlin.add measurable_jointSnd'))
  have hlaw_big : HasLaw (fun x ↦ jointGaussianMean (z_big x) (θ_big x))
      (multivariateGaussian (jointGaussianMean μz₁ μθ) (jointGaussianCov Sz₁ Sθ Sz₁θ)) Pbig := by
    have hM_meas : Measurable (fun x : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) ↦
        M.toEuclideanLin x + 0) :=
      (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
    have hcomp_eq : (fun x ↦ jointGaussianMean (z_big x) (θ_big x)) =
        fun x ↦ M.toEuclideanLin x + 0 := funext hM_apply
    refine ⟨hcomp_eq ▸ hM_meas.aemeasurable, ?_⟩
    rw [hcomp_eq, TauCeti.Probability.map_affine_multivariateGaussian _ hSbig M 0,
      hM_mean, hM_cov]
  have hsel_eq : selectionDistribution Pbig θ_big z_big C₁ =
      selectionNormalMeasure μz₁ μθ Sz₁ Sθ Sz₁θ C₁ :=
    selectionNormalMeasure_eq_of_hasLaw hθ_big hz_big hC₁ hlaw_big
  have hPbig_prod : Pbig.map EuclideanSpace.sumEquivProd = P₀.prod Pε := by
    have hind : IndepFun (jointFst' (ι := ι₀ ⊕ κ) (κ := ι))
        (jointSnd' (ι := ι₀ ⊕ κ) (κ := ι)) Pbig :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
        (nestedJointMean μz₀ μθ μz) hSbig).mpr rfl
    have h1 : Pbig.map (jointFst' (ι := ι₀ ⊕ κ) (κ := ι)) = P₀ := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian
        (nestedJointMean μz₀ μθ μz) hSbig (Sum.inl : ι₀ ⊕ κ → (ι₀ ⊕ κ) ⊕ ι)
      have hf : (fun x : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) ↦
          WithLp.toLp 2 fun j ↦ x (Sum.inl j)) = jointFst' := by ext x j; rfl
      have hmean : (WithLp.toLp 2 fun j ↦ nestedJointMean μz₀ μθ μz (Sum.inl j)) =
          jointGaussianMean μz₀ μθ := by ext j; rfl
      rwa [hf, hmean] at hm
    have h2 : Pbig.map (jointSnd' (ι := ι₀ ⊕ κ) (κ := ι)) = Pε := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian
        (nestedJointMean μz₀ μθ μz) hSbig (Sum.inr : ι → (ι₀ ⊕ κ) ⊕ ι)
      have hf : (fun x : EuclideanSpace ℝ ((ι₀ ⊕ κ) ⊕ ι) ↦
          WithLp.toLp 2 fun j ↦ x (Sum.inr j)) = jointSnd' := by ext x j; rfl
      have hmean : (WithLp.toLp 2 fun j ↦ nestedJointMean μz₀ μθ μz (Sum.inr j)) = μz := by
        ext j; rfl
      rwa [hf, hmean] at hm
    rw [← h1, ← h2]
    exact (indepFun_iff_map_prod_eq_prod_map_map measurable_jointFst'.aemeasurable
      measurable_jointSnd'.aemeasurable).mp hind
  let w : EuclideanSpace ℝ κ → ℝ≥0 :=
    fun θ ↦ ((multivariateGaussian (A.toEuclideanLin θ + μz) Sε).real C).toNNReal
  have hw_coe : ∀ θ : EuclideanSpace ℝ κ,
      (w θ : ℝ≥0∞) = multivariateGaussian (A.toEuclideanLin θ + μz) Sε C := fun _ ↦
    ofReal_measureReal
  have hw_meas : Measurable (fun θ : EuclideanSpace ℝ κ ↦ (w θ : ℝ≥0∞)) := by
    simp_rw [hw_coe]
    have hparam : Measurable (fun θ : EuclideanSpace ℝ κ ↦
        (A.toEuclideanLin θ + μz, Sε)) :=
      (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add
        measurable_const).prodMk measurable_const
    exact (Measure.measurable_coe hC).comp (measurable_multivariateGaussian.comp hparam)
  have hsection : ∀ x₀ : EuclideanSpace ℝ (ι₀ ⊕ κ),
      Pε ((fun e : EuclideanSpace ℝ ι ↦ A.toEuclideanLin (jointSnd' x₀) + e) ⁻¹' C) =
        (w (jointSnd' x₀) : ℝ≥0∞) := by
    intro x₀
    have hmap : Pε.map (fun e : EuclideanSpace ℝ ι ↦ A.toEuclideanLin (jointSnd' x₀) + e) =
        multivariateGaussian (A.toEuclideanLin (jointSnd' x₀) + μz) Sε := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian μz hSε
        (1 : Matrix ι ι ℝ) (A.toEuclideanLin (jointSnd' x₀))
      have hf : (fun e : EuclideanSpace ℝ ι ↦
          (1 : Matrix ι ι ℝ).toEuclideanLin e + A.toEuclideanLin (jointSnd' x₀)) =
          fun e ↦ A.toEuclideanLin (jointSnd' x₀) + e := by
        funext e; simp [add_comm]
      have hm : (1 : Matrix ι ι ℝ).toEuclideanLin μz + A.toEuclideanLin (jointSnd' x₀) =
          A.toEuclideanLin (jointSnd' x₀) + μz := by simp [add_comm]
      have hcov : (1 : Matrix ι ι ℝ) * Sε * (1 : Matrix ι ι ℝ)ᵀ = Sε := by simp
      rwa [hf, hm, hcov] at h
    rw [hw_coe, ← hmap, Measure.map_apply (by fun_prop) hC]
  have hprod_eval : ∀ (B : Set (EuclideanSpace ℝ κ)), MeasurableSet B →
      Pbig (z_big ⁻¹' C₁ ∩ θ_big ⁻¹' B) =
        ∫⁻ x₀ in jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B, (w (jointSnd' x₀) : ℝ≥0∞) ∂P₀ := by
    intro B hB
    let E : Set (EuclideanSpace ℝ (ι₀ ⊕ κ) × EuclideanSpace ℝ ι) :=
      {p | jointFst' p.1 ∈ C₀ ∧ A.toEuclideanLin (jointSnd' p.1) + p.2 ∈ C ∧ jointSnd' p.1 ∈ B}
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet {p : EuclideanSpace ℝ (ι₀ ⊕ κ) × EuclideanSpace ℝ ι |
          jointFst' p.1 ∈ C₀} :=
        hC₀.preimage (measurable_jointFst'.comp measurable_fst)
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (ι₀ ⊕ κ) × EuclideanSpace ℝ ι |
          A.toEuclideanLin (jointSnd' p.1) + p.2 ∈ C} := by
        have hlin : Measurable (fun p : EuclideanSpace ℝ (ι₀ ⊕ κ) × EuclideanSpace ℝ ι ↦
            A.toEuclideanLin (jointSnd' p.1)) :=
          A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
            (measurable_jointSnd'.comp measurable_fst)
        exact hC.preimage (hlin.add measurable_snd)
      have h3 : MeasurableSet {p : EuclideanSpace ℝ (ι₀ ⊕ κ) × EuclideanSpace ℝ ι |
          jointSnd' p.1 ∈ B} :=
        hB.preimage (measurable_jointSnd'.comp measurable_fst)
      exact h1.inter (h2.inter h3)
    have hpre_E : z_big ⁻¹' C₁ ∩ θ_big ⁻¹' B = EuclideanSpace.sumEquivProd ⁻¹' E := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, C₁, z_big, θ_big, E, Set.mem_prod,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [hpre_E, ← Measure.map_apply EuclideanSpace.sumEquivProd.continuous.measurable hE_meas,
      hPbig_prod, Measure.prod_apply hE_meas]
    have hinner : ∀ x₀ : EuclideanSpace ℝ (ι₀ ⊕ κ),
        Pε (Prod.mk x₀ ⁻¹' E) =
          (jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B).indicator
            (fun x₀ ↦ (w (jointSnd' x₀) : ℝ≥0∞)) x₀ := by
      intro x₀
      by_cases hx₀ : x₀ ∈ jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B
      · rw [Set.indicator_of_mem hx₀, ← hsection x₀]
        congr 1
        ext e
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hx₀.1, h, hx₀.2⟩⟩
      · rw [Set.indicator_of_notMem hx₀]
        have hemp : Prod.mk x₀ ⁻¹' E = ∅ := by
          ext e
          simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, _, h3⟩
          exact hx₀ ⟨h1, h3⟩
        rw [hemp, measure_empty]
    simp_rw [hinner]
    rw [lintegral_indicator ((hC₀.preimage measurable_jointFst').inter
      (hB.preimage measurable_jointSnd'))]
  have hlaw_z : Pbig.map z_big = multivariateGaussian μz₁ Sz₁ := by
    have hm := TauCeti.Probability.map_comp_multivariateGaussian
      (jointGaussianMean μz₁ μθ) hS₁ (Sum.inl : ι₀ ⊕ ι → (ι₀ ⊕ ι) ⊕ κ)
    have hf : (fun x : EuclideanSpace ℝ ((ι₀ ⊕ ι) ⊕ κ) ↦
        WithLp.toLp 2 fun j ↦ x (Sum.inl j)) = jointFst' := by ext x j; rfl
    have hmean : (WithLp.toLp 2 fun j ↦ jointGaussianMean μz₁ μθ (Sum.inl j)) = μz₁ := by
      ext j; rfl
    have hcov : (jointGaussianCov Sz₁ Sθ Sz₁θ).submatrix Sum.inl Sum.inl = Sz₁ := rfl
    rw [hf, hmean, hcov] at hm
    have hcomp_z : z_big = jointFst' ∘ fun x ↦ jointGaussianMean (z_big x) (θ_big x) := by
      funext x; ext j; simp [jointFst', jointGaussianMean_def]
    have hmean_meas : Measurable (fun p : EuclideanSpace ℝ (ι₀ ⊕ ι) × EuclideanSpace ℝ κ ↦
        jointGaussianMean p.1 p.2) :=
      (EuclideanSpace.sumEquivProd (ι := ι₀ ⊕ ι) (κ := κ)).symm.continuous.measurable
    have hmap_comp : Pbig.map (jointFst' ∘ fun x ↦ jointGaussianMean (z_big x) (θ_big x)) =
        (Pbig.map (fun x ↦ jointGaussianMean (z_big x) (θ_big x))).map jointFst' :=
      (Measure.map_map measurable_jointFst' (hmean_meas.comp (hz_big.prodMk hθ_big))).symm
    rw [hcomp_z, hmap_comp, hlaw_big.map_eq, hm]
  have hZ₁_ne : Pbig (z_big ⁻¹' C₁) ≠ 0 := by
    rw [← Measure.map_apply hz_big hC₁, hlaw_z]
    exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hZ₁_top : Pbig (z_big ⁻¹' C₁) ≠ ⊤ := measure_ne_top Pbig _
  have hc₀_ne : P₀ (jointFst' ⁻¹' C₀) ≠ 0 := by
    intro h0
    apply hZ₁_ne
    have h := hprod_eval Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ] at h
    rw [h, setLIntegral_measure_zero _ _ h0]
  have hc₀_top : P₀ (jointFst' ⁻¹' C₀) ≠ ⊤ := measure_ne_top P₀ _
  have hπ₀_int : ∀ B : Set (EuclideanSpace ℝ κ), MeasurableSet B →
      ∫⁻ θ in B, (w θ : ℝ≥0∞) ∂(selectionNormalMeasure μz₀ μθ Sz₀ Sθ Sz₀θ C₀) =
        (P₀ (jointFst' ⁻¹' C₀))⁻¹ *
          ∫⁻ x₀ in jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B, (w (jointSnd' x₀) : ℝ≥0∞) ∂P₀ := by
    intro B hB
    have hfst_eq : (fun x : EuclideanSpace ℝ (ι₀ ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1) =
        jointFst' := rfl
    have hsnd_eq : (fun x : EuclideanSpace ℝ (ι₀ ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2) =
        jointSnd' := rfl
    rw [selectionNormalMeasure_def, selectionDistribution_def, hfst_eq, hsnd_eq,
      show multivariateGaussian (jointGaussianMean μz₀ μθ) (jointGaussianCov Sz₀ Sθ Sz₀θ) = P₀
        from rfl,
      setLIntegral_map hB hw_meas measurable_jointSnd',
      ProbabilityTheory.cond, setLIntegral_smul_measure,
      Measure.restrict_restrict (hB.preimage measurable_jointSnd'),
      Set.inter_comm]
    rfl
  have htot : ∫⁻ θ, (w θ : ℝ≥0∞) ∂(selectionNormalMeasure μz₀ μθ Sz₀ Sθ Sz₀θ C₀) =
      (P₀ (jointFst' ⁻¹' C₀))⁻¹ * Pbig (z_big ⁻¹' C₁) := by
    rw [← setLIntegral_univ, hπ₀_int Set.univ MeasurableSet.univ]
    simp only [Set.preimage_univ, Set.inter_univ]
    have h := hprod_eval Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ] at h
    rw [h]
  ext B hB
  rw [← hsel_eq, selectionDistribution_apply Pbig hθ_big hz_big hC₁ hB,
    Measure.weighted_apply _ w hB, htot, hπ₀_int B hB, hprod_eval B hB,
    ENNReal.mul_inv (Or.inr hZ₁_top) (Or.inr hZ₁_ne), inv_inv]
  calc (P₀ (jointFst' ⁻¹' C₀) * (Pbig (z_big ⁻¹' C₁))⁻¹) *
        ((P₀ (jointFst' ⁻¹' C₀))⁻¹ *
          ∫⁻ x₀ in jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B, (w (jointSnd' x₀) : ℝ≥0∞) ∂P₀)
      = (Pbig (z_big ⁻¹' C₁))⁻¹ *
          (P₀ (jointFst' ⁻¹' C₀) * (P₀ (jointFst' ⁻¹' C₀))⁻¹) *
          ∫⁻ x₀ in jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B, (w (jointSnd' x₀) : ℝ≥0∞) ∂P₀ := by
        ac_rfl
    _ = (Pbig (z_big ⁻¹' C₁))⁻¹ *
          ∫⁻ x₀ in jointFst' ⁻¹' C₀ ∩ jointSnd' ⁻¹' B, (w (jointSnd' x₀) : ℝ≥0∞) ∂P₀ := by
        rw [ENNReal.mul_inv_cancel hc₀_ne hc₀_top, mul_one]

end WeightedClosure

/-! ### 5. Non-degenerate witness and sign-sharpness counterexample -/

section Witnesses

/-- Concrete non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with nonzero
cross-covariance ($S_{z\theta} \neq 0$) and proper constraint region ($\mathcal{C} \neq
\mathbb{R}^2$), showing that all hypotheses of `integral_id_selectionNormalMeasure` and
`covMatrix_selectionNormalMeasure` are jointly satisfied. -/
theorem exists_selectionNormal_moment_witness :
    ∃ (μz μθ : EuclideanSpace ℝ (Fin 2)) (Sz Sθ Szθ : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      (jointGaussianCov Sz Sθ Szθ).PosDef ∧
      Sz.PosDef ∧
      MeasurableSet C ∧
      C ≠ Set.univ ∧
      0 < (multivariateGaussian μz Sz).real C ∧
      Szθ ≠ 0 ∧
      IsProbabilityMeasure (selectionNormalMeasure μz μθ Sz Sθ Szθ C) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  let Sθ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Szθ : Matrix (Fin 2) (Fin 2) ℝ := A * Sθ
  let Sz : Matrix (Fin 2) (Fin 2) ℝ := A * Sθ * Aᵀ + 1
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hS : (jointGaussianCov Sz Sθ Szθ).PosDef :=
    posDef_jointGaussianCov_linear Matrix.PosDef.one Matrix.PosDef.one A
  have hSz : Sz.PosDef := hS.submatrix Sum.inl_injective
  have hC : MeasurableSet C :=
    ((isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).measurableSet
  let one₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  have hC_ne : C ≠ Set.univ := by
    intro h
    have hmem : (-one₂) ∈ C := h.symm ▸ Set.mem_univ _
    have hneg : (0 : ℝ) ≤ (-one₂) 0 := hmem.1
    simp only [one₂, PiLp.neg_apply, Matrix.cons_val_zero] at hneg
    linarith
  have hvol : 0 < volume C := by
    have hsub : Metric.ball one₂ (1 / 2) ⊆ C := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hb : ∀ i : Fin 2, 0 ≤ x i := fun i ↦ by
        have hi : |x i - one₂ i| ≤ ‖x - one₂‖ := by
          simpa [EuclideanSpace.norm_eq] using PiLp.norm_apply_le (x - one₂) i
        have h1 : one₂ i = 1 := by fin_cases i <;> rfl
        rw [h1] at hi
        linarith [(abs_lt.mp (hi.trans_lt hx)).1]
      exact ⟨hb 0, hb 1⟩
    exact (Metric.measure_ball_pos volume one₂
      (by norm_num)).trans_le (measure_mono hsub)
  have hpos : 0 < (multivariateGaussian 0 Sz).real C :=
    multivariateGaussian_real_pos_of_volume_pos 0 hSz hC hvol
  have hSzθ : Szθ ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [Szθ, A, Sθ] at h0
  exact ⟨0, 0, Sz, Sθ, Szθ, C, hS, hSz, hC, hC_ne, hpos, hSzθ,
    isProbabilityMeasure_selectionNormalMeasure 0 0 hS.posSemidef hC hpos⟩

private lemma gaussianReal_zero_one_real_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hcdf : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real]
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by
    ext x
    simp
  rw [← hneg, Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic,
    hpre, ← Measure.real_def] at hcdf
  exact hcdf

private lemma variance_cond_gaussianReal_Ici_zero_lt_one :
    variance id (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici 0)) < 1 := by
  let γ := gaussianReal 0 1
  let ν₀ := ProbabilityTheory.cond γ (Set.Ici 0)
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let _ : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hγ_half : γ.real (Set.Ici 0) = 1 / 2 := gaussianReal_zero_one_real_Ici_zero
  have hγ_pos : γ (Set.Ici 0) ≠ 0 := by
    have hpos : 0 < γ.real (Set.Ici 0) := by rw [hγ_half]; norm_num
    rw [Measure.real_def, ENNReal.toReal_pos_iff] at hpos
    exact hpos.1.ne'
  let _ : IsProbabilityMeasure ν₀ := ProbabilityTheory.cond_isProbabilityMeasure hγ_pos
  have hmem2_γ : MemLp id 2 γ := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
  have hmem2 : MemLp id 2 ν₀ := by
    rw [show ν₀ = ProbabilityTheory.cond γ (Set.Ici 0) from rfl, ProbabilityTheory.cond]
    exact (hmem2_γ.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hγ_pos)
  have hsq_half : ∫ x in Set.Ici (0 : ℝ), x ^ 2 ∂γ = 1 / 2 := by
    have hneg : γ.map (fun x : ℝ ↦ -x) = γ := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hsym : ∫ x in Set.Iic (0 : ℝ), x ^ 2 ∂γ = ∫ x in Set.Ici (0 : ℝ), x ^ 2 ∂γ := by
      conv_lhs => rw [← hneg]
      rw [setIntegral_map measurableSet_Iic (by fun_prop) measurable_neg.aemeasurable]
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
      rw [hpre]
      refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
      ring
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    have hsum := setIntegral_union (μ := γ) (Set.Iic_disjoint_Ioi (le_refl (0 : ℝ)))
      measurableSet_Ioi hmem2_γ.integrable_sq.integrableOn hmem2_γ.integrable_sq.integrableOn
    simp only [id_eq] at hsum
    rw [hunion, setIntegral_univ, TauCeti.Probability.integral_sq_gaussianReal 0 1,
      ← integral_Ici_eq_integral_Ioi' (measure_singleton (μ := gaussianReal 0 1) 0), hsym] at hsum
    simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero] at hsum
    linarith
  have hsq_ν₀ : ∫ x, x ^ 2 ∂ν₀ = 1 := by
    rw [show ν₀ = ProbabilityTheory.cond γ (Set.Ici 0) from rfl, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real_def,
      hγ_half, hsq_half]
    norm_num
  have hmean_pos : 0 < ∫ x, x ∂ν₀ := by
    rw [show ν₀ = ProbabilityTheory.cond γ (Set.Ici 0) from rfl, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real_def, hγ_half]
    refine mul_pos (by norm_num) ?_
    have hint1 : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici 0) γ :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl).integrableOn
    have hpos_int : 0 < ∫ x in Set.Ioi (0 : ℝ), x ∂γ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x : ℝ ↦ x)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ le_of_lt hx)
        (hint1.mono_set Set.Ioi_subset_Ici_self)).mpr ?_
      have hIoi : γ (Set.Ioi 0) = γ (Set.Ici 0) := by
        rw [← Set.insert_Ioi, Set.insert_eq,
          measure_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
            measurableSet_Ioi,
          measure_singleton (μ := gaussianReal 0 1) 0, zero_add]
      have hsupp : (Function.support (fun x : ℝ ↦ x) ∩ Set.Ioi (0 : ℝ)) = Set.Ioi 0 := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
          and_iff_right_iff_imp]
        exact fun hx ↦ hx.ne'
      change 0 < γ ((Function.support (fun x : ℝ ↦ x)) ∩ Set.Ioi (0 : ℝ))
      rw [hsupp, hIoi]
      exact pos_iff_ne_zero.mpr hγ_pos
    exact hpos_int.trans_le (setIntegral_mono_set hint1
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ hx ↦ hx)
      (Filter.Eventually.of_forall Set.Ioi_subset_Ici_self))
  rw [variance_eq_sub hmem2]
  simp only [id_eq, Pi.pow_apply, hsq_ν₀]
  nlinarith

/-- Concrete `Fin 1` counterexample showing that the covariance matrix of a selection-normal
distribution strictly differs from the plus-sign variant
$S_\theta + S_{z\theta}^\top S_z^{-1} (S_z - \mathrm{Var}(V_0^*)) S_z^{-1} S_{z\theta}$. -/
theorem exists_selectionNormal_plus_sign_counterexample :
    ∃ (μz μθ : EuclideanSpace ℝ (Fin 1)) (Sz Sθ Szθ : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 1))),
      (jointGaussianCov Sz Sθ Szθ).PosDef ∧
      Sz.PosDef ∧
      MeasurableSet C ∧
      0 < (multivariateGaussian μz Sz).real C ∧
      TauCeti.covMatrix (selectionNormalMeasure μz μθ Sz Sθ Szθ C) ≠
        Sθ + Szθᵀ * Sz⁻¹ *
          (Sz - TauCeti.covMatrix (truncatedGaussianMeasure 0 Sz ((fun v ↦ v + μz) ⁻¹' C))) *
          Sz⁻¹ * Szθ := by
  let Sz : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Sθ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let Szθ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  have hS : (jointGaussianCov Sz Sθ Szθ).PosDef := by
    let P_perm := Equiv.sumComm (Fin 1) (Fin 1)
    have hperm_eq : (jointGaussianCov Sz Sθ Szθ).submatrix P_perm P_perm =
        jointGaussianCov ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 * 1ᵀ + 1) 1 (1 * 1) := by
      (ext (i | i) (j | j) <;>
        (fin_cases i; fin_cases j;
         simp [P_perm, Sz, Sθ, Szθ, jointGaussianCov_def]))
      norm_num
    have hpos_perm := posDef_jointGaussianCov_linear Matrix.PosDef.one Matrix.PosDef.one
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [← hperm_eq] at hpos_perm
    have hback := hpos_perm.submatrix P_perm.symm.injective
    have hback_eq : ((jointGaussianCov Sz Sθ Szθ).submatrix P_perm P_perm).submatrix
        P_perm.symm P_perm.symm = jointGaussianCov Sz Sθ Szθ := by
      ext i j; simp
    rwa [hback_eq] at hback
  have hSz : Sz.PosDef := Matrix.PosDef.one
  have hC : MeasurableSet C :=
    (isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).measurableSet
  have hsingle_pre : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) ⁻¹' C =
      Set.Ici 0 := by
    ext x
    simp [C]
  have hlaw_single : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) Sz =
      (gaussianReal 0 1).map (EuclideanSpace.single 0) := by
    have hinst : @multivariateGaussian (Fin 1) (Fin.fintype 1) inferInstance 0 1 =
        @multivariateGaussian (Fin 1) Unique.fintype inferInstance 0 1 :=
      congr_arg (fun inst : Fintype (Fin 1) ↦
        @multivariateGaussian (Fin 1) inst inferInstance 0 1) (Subsingleton.elim _ _)
    dsimp only [Sz]
    rw [hinst, EuclideanSpace.multivariateGaussian_eq_map_single]
    simp
  have hpos : 0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) Sz).real C := by
    rw [hlaw_single, Measure.real_def,
      Measure.map_apply (PiLp.measurable_single 0) hC, hsingle_pre,
      ← Measure.real_def, gaussianReal_zero_one_real_Ici_zero]
    norm_num
  refine ⟨0, 0, Sz, Sθ, Szθ, C, hS, hSz, hC, hpos, ?_⟩
  let μ₀ := truncatedGaussianMeasure 0 Sz ((fun v ↦ v + 0) ⁻¹' C)
  have hμ₀_eq : μ₀ = (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici 0)).map
      (EuclideanSpace.single 0) := by
    have hpre0 : (fun v : EuclideanSpace ℝ (Fin 1) ↦ v + 0) ⁻¹' C = C := by ext v; simp
    dsimp only [μ₀]
    rw [hpre0]
    ext B hB
    rw [truncatedGaussianMeasure_def,
      Measure.map_apply (PiLp.measurable_single 0) hB,
      ProbabilityTheory.cond_apply hC,
      ProbabilityTheory.cond_apply measurableSet_Ici,
      hlaw_single,
      Measure.map_apply (PiLp.measurable_single 0) hC,
      Measure.map_apply (PiLp.measurable_single 0) (hC.inter hB),
      hsingle_pre, Set.preimage_inter, hsingle_pre]
  have hcov_lt : TauCeti.covMatrix μ₀ 0 0 < 1 := by
    rw [hμ₀_eq, TauCeti.covMatrix_apply]
    change cov[EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1),
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1);
      (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici 0)).map
        (EuclideanSpace.single 0)] < 1
    rw [covariance_map_fun
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.aestronglyMeasurable
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.aestronglyMeasurable
        (PiLp.measurable_single 0).aemeasurable]
    have hid : (fun ω : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (EuclideanSpace.single 0 ω)) = id := by
      ext x; simp
    rw [hid, covariance_self aemeasurable_id]
    exact variance_cond_gaussianReal_Ici_zero_lt_one
  intro heq
  rw [covMatrix_selectionNormalMeasure 0 0 hS.posSemidef hSz hC hpos] at heq
  have hentry := congrFun (congrFun heq 0) 0
  simp only [Sz, Sθ, Szθ, Matrix.transpose_one, inv_one, Matrix.one_mul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one] at hentry
  change (2 : ℝ) * 1 - (1 - TauCeti.covMatrix μ₀ 0 0) =
    (2 : ℝ) * 1 + (1 - TauCeti.covMatrix μ₀ 0 0) at hentry
  linarith

end Witnesses

end ProbabilityTheory
