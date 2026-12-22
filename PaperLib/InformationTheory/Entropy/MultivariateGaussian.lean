module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Differential Entropy and Conditional Mutual Information

This module develops multivariate Gaussian differential entropy on `EuclideanSpace ℝ ι` and
Gaussian conditional mutual information (causation entropy) for jointly Gaussian blocks:

1. **Multivariate Lebesgue differential entropy**: `InformationTheory.multivariateDiffEntropy`
   defined as `relDiffEntropy volume μ`, its zero/Dirac values, closed-form evaluation on
   nondegenerate multivariate Gaussians (`S.PosDef`) in both additive and combined determinant
   forms, and divergence to `⊥` for every non-positive-definite covariance parameter.
2. **Multivariate Gaussian maximum-entropy optimality and Pythagorean bridge**: the Gibbs-tilted
   Boltzmann–KL identity `klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add`, the
   exact Pythagorean decomposition
   `multivariateDiffEntropy_eq_gaussian_sub_klDiv`, and the maximum-entropy inequality and unique
   Gaussian attainment characterization
   `multivariateDiffEntropy_le_multivariateGaussian_covMatrix` /
   `multivariateDiffEntropy_eq_multivariateGaussian_covMatrix_iff`.
3. **Logarithm base conversion**: `logb_eq_logb_mul_logb`.
4. **Gaussian conditional mutual information (causation entropy)**: principal block projections
   `covBlockY`, `covBlockYX`, `covBlockYZ` on `Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ`,
   natural-base and base-`b` Gaussian conditional mutual information
   `gaussianCondMutualInfo` / `gaussianCondMutualInfoBase`, exact differential-entropy chain-rule
   realization `gaussianCondMutualInfo_eq_multivariateDiffEntropy_comb`, nonnegativity via
   Koteljanskii's inequality (`gaussianCondMutualInfo_nonneg`), symmetry under swapping `X` and
   `Z` (`gaussianCondMutualInfo_symm`), Schur-complement representation
   (`gaussianCondMutualInfo_eq_schur`), conditional-uncorrelatedness vanishing characterization
   (`gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero`), and explicit positive-definite
   confounded-correlation and direct-causation witnesses on `Fin 1 ⊕ (Fin 1 ⊕ Fin 1)`.

## Main declarations

- `InformationTheory.multivariateDiffEntropy`, `InformationTheory.multivariateDiffEntropy_def`,
  `InformationTheory.multivariateDiffEntropy_zero`,
  `InformationTheory.multivariateDiffEntropy_dirac`,
  `InformationTheory.multivariateDiffEntropy_multivariateGaussian`,
  `InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log`,
  `InformationTheory.multivariateDiffEntropy_multivariateGaussian_of_not_posDef`.
- `InformationTheory.klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add`,
  `InformationTheory.multivariateDiffEntropy_ne_top_of_memLp_two`,
  `InformationTheory.multivariateDiffEntropy_eq_gaussian_sub_klDiv`,
  `InformationTheory.multivariateDiffEntropy_le_multivariateGaussian_covMatrix`,
  `InformationTheory.multivariateDiffEntropy_eq_multivariateGaussian_covMatrix_iff`.
- `InformationTheory.logb_eq_logb_mul_logb`.
- `InformationTheory.covBlockY`, `InformationTheory.covBlockYX`, `InformationTheory.covBlockYZ`,
  `InformationTheory.gaussianCondMutualInfo`, `InformationTheory.gaussianCondMutualInfoBase`,
  `InformationTheory.gaussianCondMutualInfo_eq_multivariateDiffEntropy_comb`,
  `InformationTheory.gaussianCondMutualInfo_nonneg`,
  `InformationTheory.gaussianCondMutualInfo_symm`,
  `InformationTheory.gaussianCondMutualInfo_eq_schur`,
  `InformationTheory.gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero`,
  `InformationTheory.confoundedCovMatrix`, `InformationTheory.directCausationCovMatrix`.

## References

* Nan Chen, Honghu Liu, *Minimum Reduced-Order Models via Causal Inference*, arXiv:2407.00271
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Multivariate Lebesgue differential entropy and Gaussian closed form -/

section MultivariateDiffEntropy

variable {ι : Type*} [Fintype ι]

/-- The *Lebesgue differential entropy* `h(μ) = relDiffEntropy volume μ ∈ [-∞, +∞]` on
`EuclideanSpace ℝ ι`. -/
noncomputable def multivariateDiffEntropy (μ : Measure (EuclideanSpace ℝ ι)) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `multivariateDiffEntropy` as `relDiffEntropy volume μ`. -/
theorem multivariateDiffEntropy_def (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateDiffEntropy μ = relDiffEntropy volume μ := rfl

/-- Multivariate Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem multivariateDiffEntropy_zero :
    multivariateDiffEntropy (0 : Measure (EuclideanSpace ℝ ι)) = 0 := by
  simp [multivariateDiffEntropy_def]

/-- Every Dirac point mass on a nonempty finite-dimensional Euclidean space has Lebesgue
differential entropy `⊥`. -/
@[simp, grind =]
theorem multivariateDiffEntropy_dirac [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (Measure.dirac x) = ⊥ := by
  classical
  have hnotac : ¬ Measure.dirac x ≪ (volume : Measure (EuclideanSpace ℝ ι)) := fun h ↦ by
    have h1 : Measure.dirac x ({x} : Set (EuclideanSpace ℝ ι)) = 1 := by simp
    have h0 : (volume : Measure (EuclideanSpace ℝ ι)) {x} = 0 := by
      have : Nontrivial (EuclideanSpace ℝ ι) := by
        obtain ⟨i⟩ := ‹Nonempty ι›
        exact ⟨⟨0, EuclideanSpace.single i 1, fun h0 ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0
          simp at this⟩⟩
      exact measure_singleton x
    exact one_ne_zero (h1.symm.trans (h h0))
  rw [multivariateDiffEntropy_def, relDiffEntropy_of_not_absolutelyContinuous hnotac]

/-- Every square-integrable probability measure on `EuclideanSpace ℝ ι` has
`multivariateDiffEntropy P ≠ ⊤`. -/
theorem multivariateDiffEntropy_ne_top_of_memLp_two {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    multivariateDiffEntropy P ≠ ⊤ := by
  classical
  have hS : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hpdf_int : Integrable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) 1) volume := by
    refine (Measure.integrable_toReal_rnDeriv
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) (ν := volume)).congr ?_
    filter_upwards [rnDeriv_multivariateGaussian hS 0] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  set Z : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
  have hZ_pos : 0 < Z := by positivity
  have hZinv : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = Z⁻¹ := by
    dsimp only [Z]
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    ring
  have hexp_eq :
      (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-⟪x - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - 0)⟫ / 2)) =
        fun x ↦ Z * multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) 1 x := funext fun x ↦ by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [Matrix.det_one, Real.one_rpow, mul_one, hZinv, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne',
      one_mul]
  have hf_exp : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (-⟪x - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - 0)⟫ / 2)) volume :=
    hexp_eq ▸ hpdf_int.const_mul Z
  have hne := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hf_exp
    ((integrable_inner_toEuclideanLin_sub_of_memLp_two hP (1 : Matrix ι ι ℝ)⁻¹ 0).neg.div_const 2)
  rw [multivariateDiffEntropy_def, relDiffEntropy_def]
  exact fun htop ↦ hne (EReal.neg_eq_top_iff.mp htop)

variable [DecidableEq ι]

private lemma tilted_volume_eq_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) volume ∧
      (∫ x : EuclideanSpace ℝ ι,
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) =
          (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted
        (fun x ↦ -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) = multivariateGaussian m S := by
  have hdet : 0 < S.det := hS.det_pos
  set Z : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
  have hZ_pos : 0 < Z := by positivity
  have hpdf_int : Integrable (multivariateGaussianPDFReal m S) volume := by
    have h1 : Integrable (fun x ↦ ((multivariateGaussian m S).rnDeriv volume x).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    refine h1.congr ?_
    filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  have hpdf_int_eq : ∫ x, multivariateGaussianPDFReal m S x = 1 := by
    have h1 : ∫ x, ((multivariateGaussian m S).rnDeriv volume x).toReal =
        (multivariateGaussian m S).real Set.univ :=
      Measure.integral_toReal_rnDeriv (multivariateGaussian_absolutelyContinuous_volume m hS)
    rw [probReal_univ] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  have hZinv :
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) = Z⁻¹ := by
    dsimp only [Z]
    rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hdet.le]
    congr 1 <;> congr 1 <;> ring
  have hexp_eq :
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) =
        fun x ↦ Z * multivariateGaussianPDFReal m S x := funext fun x ↦ by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [hZinv, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
  have hZ_eq : ∫ x : EuclideanSpace ℝ ι,
      Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) = Z := by
    rw [hexp_eq, integral_const_mul, hpdf_int_eq, mul_one]
  refine ⟨hexp_eq ▸ hpdf_int.const_mul Z, hZ_eq, ?_⟩
  rw [Measure.tilted, hZ_eq, multivariateGaussian_eq_withDensity hS]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [hZinv, div_eq_inv_mul]

/-- **Tilted multivariate Gaussian Boltzmann–KL bridge**: for any Borel probability measure `P` on
`EuclideanSpace ℝ ι` with `MemLp id 2 P`, mean `m_P = ∫ y, y ∂P`, and positive-definite `S`,
`(klDiv P (multivariateGaussian m S) : EReal)` equals `-multivariateDiffEntropy P` plus the
explicit trace, Mahalanobis, and log-determinant normalization term. -/
theorem klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv P (multivariateGaussian m S) : EReal) =
      -multivariateDiffEntropy P +
        (((2⁻¹ * ((S⁻¹ * TauCeti.covMatrix P).trace +
            ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫) +
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
          2⁻¹ * Real.log S.det) : ℝ) : EReal) := by
  have hdet : 0 < S.det := hS.det_pos
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_eq_multivariateGaussian m hS
  have hfP : Integrable (fun x : EuclideanSpace ℝ ι ↦
      -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) P :=
    (integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m).neg.div_const 2
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := P) hf_exp hfP
  have hint_eq : ∫ x, -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 ∂P =
      -(2⁻¹ * ((S⁻¹ * TauCeti.covMatrix P).trace +
        ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫)) := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) =
        fun x ↦ -(2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) from funext fun _ ↦ by ring,
      integral_neg, integral_const_mul,
      integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m]
  have hlogZ : Real.log ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) =
      (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log S.det := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet]
    ring
  rw [htilt, hZ, hlogZ, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right,
    sub_eq_add_neg, ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [multivariateDiffEntropy_def, relDiffEntropy_def, neg_neg, hbridge]
  congr 1
  norm_cast
  ring

private lemma multivariateGaussian_entropy_const (d detS : ℝ) :
    2⁻¹ * d + d / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log detS =
      d / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log detS := by
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma multivariateGaussian_entropy_combined_eq (n : ℕ) {detS : ℝ} (hdet : 0 < detS) :
    (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log detS =
      2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ n * detS) := by
  rw [Real.log_mul (pow_ne_zero n (by positivity)) hdet.ne', Real.log_pow]
  ring

/-- **Closed-form multivariate Gaussian differential entropy**: for positive-definite covariance
`S : Matrix ι ι ℝ`,
`multivariateDiffEntropy (multivariateGaussian m S) = (d / 2) * log (2πe) + 2⁻¹ * log (det S)`. -/
theorem multivariateDiffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateDiffEntropy (multivariateGaussian m S) =
      (((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.log S.det : ℝ) : EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add
    (P := multivariateGaussian m S) IsGaussian.memLp_two_id m hS
  have hinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [klDiv_self, EReal.coe_ennreal_zero, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian m hS.posSemidef, hinv, Matrix.trace_one, sub_self, map_zero,
    inner_zero_right, add_zero, multivariateGaussian_entropy_const] at hbridge
  simpa [EReal.neg_sub_coe] using
    (congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)).symm

/-- **Combined determinant form of multivariate Gaussian differential entropy**: for
positive-definite `S : Matrix ι ι ℝ`,
`multivariateDiffEntropy (multivariateGaussian m S) = 2⁻¹ * log ((2πe)^d * det S)`. -/
theorem multivariateDiffEntropy_multivariateGaussian_eq_half_log (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateDiffEntropy (multivariateGaussian m S) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) : ℝ) : EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian m hS,
    multivariateGaussian_entropy_combined_eq (Fintype.card ι) hS.det_pos]

/-- **Degenerate multivariate Gaussian differential entropy**: whenever `S` is not positive
definite, `multivariateGaussian m S` is singular with respect to Lebesgue measure and has
differential entropy `⊥`. -/
theorem multivariateDiffEntropy_multivariateGaussian_of_not_posDef (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    multivariateDiffEntropy (multivariateGaussian m S) = ⊥ := by
  have hsing := mutuallySingular_multivariateGaussian_volume hS m
  have hnotac : ¬ multivariateGaussian m S ≪ (volume : Measure (EuclideanSpace ℝ ι)) := fun hac ↦ by
    have h0 : multivariateGaussian m S = 0 :=
      Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing
    exact (IsProbabilityMeasure.ne_zero (multivariateGaussian m S)) h0
  rw [multivariateDiffEntropy_def]
  let _ := Measure.haveLebesgueDecomposition_of_sigmaFinite
    (multivariateGaussian m S) (volume : Measure (EuclideanSpace ℝ ι))
  exact relDiffEntropy_of_not_absolutelyContinuous
    (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := multivariateGaussian m S) hnotac

/-! ### 2. Multivariate Gaussian maximum-entropy optimality and Pythagorean bridge -/

/-- **Multivariate Gaussian Pythagorean differential-entropy identity**: for any square-integrable
probability measure `P` on `EuclideanSpace ℝ ι` with positive-definite covariance matrix
`S = TauCeti.covMatrix P`, `h(P) = h(N(m, S)) - klDiv P (N(m, S))`. -/
theorem multivariateDiffEntropy_eq_gaussian_sub_klDiv {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef) :
    multivariateDiffEntropy P =
      multivariateDiffEntropy (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) -
        (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) : EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hP (∫ y, y ∂P) hS
  have hinv : (TauCeti.covMatrix P)⁻¹ * TauCeti.covMatrix P = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero,
    multivariateGaussian_entropy_const] at hbridge
  rw [multivariateDiffEntropy_multivariateGaussian (∫ y, y ∂P) hS]
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rwa [EReal.neg_sub_coe, neg_neg, eq_comm] at hneg

/-- **Multivariate Gaussian maximum-entropy inequality**: among all square-integrable probability
measures `P` on `EuclideanSpace ℝ ι` with positive-definite covariance matrix `TauCeti.covMatrix P`,
the moment-matched Gaussian maximizes Lebesgue differential entropy. -/
theorem multivariateDiffEntropy_le_multivariateGaussian_covMatrix
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS : (TauCeti.covMatrix P).PosDef) :
    multivariateDiffEntropy P ≤
      multivariateDiffEntropy (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) := by
  rw [multivariateDiffEntropy_eq_gaussian_sub_klDiv hP hS]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Multivariate Gaussian maximum-entropy equality characterization**: for a square-integrable
probability measure `P` on `EuclideanSpace ℝ ι` with positive-definite covariance matrix
`TauCeti.covMatrix P`, `h(P) = h(N(∫ y, y ∂P, covMatrix P))` if and only if
`P = multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)`. -/
theorem multivariateDiffEntropy_eq_multivariateGaussian_covMatrix_iff
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS : (TauCeti.covMatrix P).PosDef) :
    multivariateDiffEntropy P =
        multivariateDiffEntropy (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ↔
      P = multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P) := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ ?_⟩
  · rw [multivariateDiffEntropy_eq_gaussian_sub_klDiv hP hS,
      multivariateDiffEntropy_multivariateGaussian (∫ y, y ∂P) hS] at heq
    set c : ℝ := (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
      2⁻¹ * Real.log (TauCeti.covMatrix P).det
    set D : ℝ≥0∞ := klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
    have hD_ne : D ≠ ∞ := fun htop ↦ by
      rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at heq
      exact (EReal.bot_lt_coe c).ne heq
    rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    have hD_zero : D = 0 := by
      rw [← ENNReal.ofReal_toReal hD_ne, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]
    exact klDiv_eq_zero_iff.mp hD_zero
  · conv_lhs => rw [hEq]

end MultivariateDiffEntropy

/-! ### 3. Logarithm base conversion -/

/-- **Change-of-base identity for `Real.logb`**: for `0 < a` with `a ≠ 1` and any `b, x : ℝ`,
`Real.logb b x = Real.logb b a * Real.logb a x`. -/
theorem logb_eq_logb_mul_logb {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1) (b x : ℝ) :
    Real.logb b x = Real.logb b a * Real.logb a x :=
  (Real.mul_logb ha_pos.ne' ha_ne (by linarith)).symm

/-! ### 4. Gaussian conditional mutual information (causation entropy) -/

section GaussianCondMutualInfo

variable {ιY ιX ιZ : Type*}

/-- Principal `(Y, Y)` covariance block extracted from a joint `(Y, (X, Z))` covariance matrix. -/
def covBlockY (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) : Matrix ιY ιY ℝ :=
  R.submatrix Sum.inl Sum.inl

/-- Definitional unfolding of `covBlockY`. -/
theorem covBlockY_def (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    covBlockY R = R.submatrix Sum.inl Sum.inl := rfl

/-- Entrywise evaluation of `covBlockY`. -/
@[simp, grind =]
theorem covBlockY_apply (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) (i j : ιY) :
    covBlockY R i j = R (Sum.inl i) (Sum.inl j) := rfl

/-- Principal `(Y, X)` covariance block extracted from a joint `(Y, (X, Z))` covariance matrix. -/
def covBlockYX (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    Matrix (ιY ⊕ ιX) (ιY ⊕ ιX) ℝ :=
  R.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)

/-- Definitional unfolding of `covBlockYX`. -/
theorem covBlockYX_def (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    covBlockYX R = R.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl) := rfl

/-- Entrywise evaluation of `covBlockYX`. -/
@[simp, grind =]
theorem covBlockYX_apply (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) (i j : ιY ⊕ ιX) :
    covBlockYX R i j = R (Sum.map id Sum.inl i) (Sum.map id Sum.inl j) := rfl

/-- Principal `(Y, Z)` covariance block extracted from a joint `(Y, (X, Z))` covariance matrix. -/
def covBlockYZ (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    Matrix (ιY ⊕ ιZ) (ιY ⊕ ιZ) ℝ :=
  R.submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr)

/-- Definitional unfolding of `covBlockYZ`. -/
theorem covBlockYZ_def (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    covBlockYZ R = R.submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr) := rfl

/-- Entrywise evaluation of `covBlockYZ`. -/
@[simp, grind =]
theorem covBlockYZ_apply (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) (i j : ιY ⊕ ιZ) :
    covBlockYZ R i j = R (Sum.map id Sum.inr i) (Sum.map id Sum.inr j) := rfl

/-- Positive definiteness of a joint covariance matrix passes to `covBlockY`, `covBlockYX`, and
`covBlockYZ`. -/
theorem posDef_covBlocks {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef) :
    (covBlockY R).PosDef ∧ (covBlockYX R).PosDef ∧ (covBlockYZ R).PosDef :=
  ⟨hR.submatrix Sum.inl_injective,
    hR.submatrix (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩),
    hR.submatrix (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩)⟩

variable [Fintype ιY] [DecidableEq ιY] [Fintype ιX] [DecidableEq ιX] [Fintype ιZ] [DecidableEq ιZ]

/-- **Gaussian conditional mutual information** (causation entropy `I(X; Z | Y)` in nats) for a
joint covariance matrix `R` on `ιY ⊕ (ιX ⊕ ιZ)`:
`2⁻¹ * (log det R_{YX} - log det R_Y - log det R + log det R_{YZ})`. -/
noncomputable def gaussianCondMutualInfo
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) : ℝ :=
  2⁻¹ * (Real.log (covBlockYX R).det - Real.log (covBlockY R).det -
    Real.log R.det + Real.log (covBlockYZ R).det)

/-- Definitional unfolding of `gaussianCondMutualInfo`. -/
theorem gaussianCondMutualInfo_def (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    gaussianCondMutualInfo R =
      2⁻¹ * (Real.log (covBlockYX R).det - Real.log (covBlockY R).det -
        Real.log R.det + Real.log (covBlockYZ R).det) := rfl

/-- **Base-`b` Gaussian conditional mutual information**: `gaussianCondMutualInfo R / log b`. -/
noncomputable def gaussianCondMutualInfoBase (b : ℝ)
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) : ℝ :=
  gaussianCondMutualInfo R / Real.log b

/-- Definitional unfolding of `gaussianCondMutualInfoBase`. -/
theorem gaussianCondMutualInfoBase_def (b : ℝ)
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    gaussianCondMutualInfoBase b R = gaussianCondMutualInfo R / Real.log b := rfl

/-- Base-`b` Gaussian conditional mutual information written directly in terms of `Real.logb b`. -/
theorem gaussianCondMutualInfoBase_eq_logb (b : ℝ)
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    gaussianCondMutualInfoBase b R =
      2⁻¹ * (Real.logb b (covBlockYX R).det - Real.logb b (covBlockY R).det -
        Real.logb b R.det + Real.logb b (covBlockYZ R).det) := by
  rw [gaussianCondMutualInfoBase_def, gaussianCondMutualInfo_def]
  simp only [Real.logb]
  ring

/-- Base-conversion identity for `gaussianCondMutualInfoBase`. -/
theorem gaussianCondMutualInfoBase_eq_mul_logb {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1) (b : ℝ)
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    gaussianCondMutualInfoBase b R = Real.logb b a * gaussianCondMutualInfoBase a R := by
  rw [gaussianCondMutualInfoBase_eq_logb b R, gaussianCondMutualInfoBase_eq_logb a R,
    logb_eq_logb_mul_logb ha_pos ha_ne b (covBlockYX R).det,
    logb_eq_logb_mul_logb ha_pos ha_ne b (covBlockY R).det,
    logb_eq_logb_mul_logb ha_pos ha_ne b R.det,
    logb_eq_logb_mul_logb ha_pos ha_ne b (covBlockYZ R).det]
  ring

/-- **Differential-entropy chain-rule bridge for Gaussian conditional mutual information**:
for any positive-definite joint covariance `R` and arbitrary means on each marginal block, the
differential entropy combination `(h(Y, X) - h(Y)) - (h(Y, X, Z) - h(Y, Z))` equals
`(gaussianCondMutualInfo R : EReal)`, with all `2πe` dimensional terms canceling identically. -/
theorem gaussianCondMutualInfo_eq_multivariateDiffEntropy_comb
    {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef)
    (mY : EuclideanSpace ℝ ιY) (mYX : EuclideanSpace ℝ (ιY ⊕ ιX))
    (mYZ : EuclideanSpace ℝ (ιY ⊕ ιZ)) (m : EuclideanSpace ℝ (ιY ⊕ (ιX ⊕ ιZ))) :
    (multivariateDiffEntropy (multivariateGaussian mYX (covBlockYX R)) -
        multivariateDiffEntropy (multivariateGaussian mY (covBlockY R))) -
      (multivariateDiffEntropy (multivariateGaussian m R) -
        multivariateDiffEntropy (multivariateGaussian mYZ (covBlockYZ R))) =
      (gaussianCondMutualInfo R : EReal) := by
  obtain ⟨hY, hYX, hYZ⟩ := posDef_covBlocks hR
  rw [multivariateDiffEntropy_multivariateGaussian mYX hYX,
    multivariateDiffEntropy_multivariateGaussian mY hY,
    multivariateDiffEntropy_multivariateGaussian m hR,
    multivariateDiffEntropy_multivariateGaussian mYZ hYZ,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    gaussianCondMutualInfo_def]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

end GaussianCondMutualInfo

section BlockStructureHelpers

private lemma fromBlocks_three_eq {ιY ιX ιZ : Type*}
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) (hHerm : R.IsHermitian) :
    let A := covBlockY R
    let B : Matrix ιY ιX ℝ := R.submatrix Sum.inl (Sum.inr ∘ Sum.inl)
    let C : Matrix ιY ιZ ℝ := R.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
    let D : Matrix ιX ιX ℝ := R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    let E : Matrix ιX ιZ ℝ := R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    let F : Matrix ιZ ιZ ℝ := R.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
    R = Matrix.fromBlocks A (Matrix.fromCols B C) (Matrix.fromCols B C)ᴴ
          (Matrix.fromBlocks D E Eᴴ F) ∧
      covBlockYX R = Matrix.fromBlocks A B Bᴴ D ∧
      covBlockYZ R = Matrix.fromBlocks A C Cᴴ F := by
  have hsym : ∀ a b, R a b = R b a := fun a b ↦ by simpa using (hHerm.apply a b).symm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i | i) (j | j | j) <;>
      dsimp only [covBlockY_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Function.comp_apply, star_trivial]
    all_goals exact hsym _ _
  · ext (i | i) (j | j) <;>
      dsimp only [covBlockYX_apply, Sum.map_inl, Sum.map_inr, id_eq, covBlockY_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Function.comp_apply, star_trivial]
    exact hsym _ _
  · ext (i | i) (j | j) <;>
      dsimp only [covBlockYZ_apply, Sum.map_inl, Sum.map_inr, id_eq, covBlockY_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Function.comp_apply, star_trivial]
    exact hsym _ _

private lemma schur_covBlockY_blocks {ιY ιX ιZ : Type*} [Fintype ιY] [DecidableEq ιY]
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) (hHerm : R.IsHermitian) :
    let A := covBlockY R
    let B : Matrix ιY ιX ℝ := R.submatrix Sum.inl (Sum.inr ∘ Sum.inl)
    let C : Matrix ιY ιZ ℝ := R.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
    let D : Matrix ιX ιX ℝ := R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    let E : Matrix ιX ιZ ℝ := R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    let F : Matrix ιZ ιZ ℝ := R.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
    let S : Matrix (ιX ⊕ ιZ) (ιX ⊕ ιZ) ℝ :=
      R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂
    S = Matrix.fromBlocks (D - Bᴴ * A⁻¹ * B) (E - Bᴴ * A⁻¹ * C)
          (E - Bᴴ * A⁻¹ * C)ᴴ (F - Cᴴ * A⁻¹ * C) := by
  have hsym : ∀ a b, R a b = R b a := fun a b ↦ by simpa using (hHerm.apply a b).symm
  dsimp only
  have hinv_sym : (covBlockY R)⁻¹.IsHermitian := (hHerm.submatrix Sum.inl).inv
  have h12 : R.toBlocks₁₂ = Matrix.fromCols (R.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
      (R.submatrix Sum.inl (Sum.inr ∘ Sum.inr)) := by
    ext i (j | j) <;> rfl
  have h21 : R.toBlocks₂₁ = (Matrix.fromCols (R.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
      (R.submatrix Sum.inl (Sum.inr ∘ Sum.inr)))ᴴ := by
    ext (i | i) j <;>
      dsimp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.conjTranspose_apply,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.submatrix_apply,
        Function.comp_apply, star_trivial] <;>
      exact hsym _ _
  have h22 : R.toBlocks₂₂ = Matrix.fromBlocks
      (R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
      (R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
      (R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))ᴴ
      (R.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)) := by
    ext (i | i) (j | j) <;>
      dsimp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.conjTranspose_apply, Matrix.submatrix_apply, Function.comp_apply, star_trivial]
    exact hsym _ _
  rw [h22, h21, h12]
  simp only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hinv_sym.eq]
  ext (i | i) (j | j) <;> simp [Matrix.mul_assoc]

private lemma posDef_schur_covBlockY {ιY ιX ιZ : Type*} [Fintype ιY] [DecidableEq ιY]
    [Finite ιX] [Finite ιZ] {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ}
    (hR : R.PosDef) :
    (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).PosDef := by
  classical
  let _ : Fintype ιX := Fintype.ofFinite ιX
  let _ : Fintype ιZ := Fintype.ofFinite ιZ
  have hsym : ∀ a b, R a b = R b a := fun a b ↦ by simpa using (hR.isHermitian.apply a b).symm
  obtain ⟨hY, _, _⟩ := posDef_covBlocks hR
  let _ : Invertible (covBlockY R) := hY.isUnit.invertible
  have hR_from : R = Matrix.fromBlocks (covBlockY R) R.toBlocks₁₂ R.toBlocks₁₂ᴴ R.toBlocks₂₂ := by
    ext (i | i) (j | j) <;>
      dsimp only [covBlockY_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
        star_trivial]
    exact hsym _ _
  have hpsd : (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).PosSemidef := by
    have h21 : R.toBlocks₂₁ = R.toBlocks₁₂ᴴ := by
      ext i j
      dsimp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply,
        Matrix.conjTranspose_apply, star_trivial]
      exact hsym _ _
    rw [h21]
    have hR' := hR.posSemidef
    rw [hR_from] at hR'
    exact hR'.schur_complement₁₁ hY.inv.isHermitian (by simp)
  have hdet_eq : R.det =
      (covBlockY R).det * (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).det := by
    have hR_blk : R = Matrix.fromBlocks (covBlockY R) R.toBlocks₁₂ R.toBlocks₂₁ R.toBlocks₂₂ := by
      ext (i | i) (j | j) <;> rfl
    conv_lhs => rw [hR_blk]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hdet_ne : (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hR.det_pos.ne' hdet_eq
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

end BlockStructureHelpers

section GaussianCondMutualInfoProps

variable {ιY ιX ιZ : Type*} [Fintype ιY] [DecidableEq ιY] [Fintype ιX] [DecidableEq ιX]
  [Fintype ιZ] [DecidableEq ιZ]

/-- **Nonnegativity of Gaussian conditional mutual information**: for every positive-definite joint
covariance matrix `R`, `0 ≤ gaussianCondMutualInfo R` (via Koteljanskii's overlapping-block
determinant inequality). -/
theorem gaussianCondMutualInfo_nonneg
    {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef) :
    0 ≤ gaussianCondMutualInfo R := by
  obtain ⟨hY, hYX, hYZ⟩ := posDef_covBlocks hR
  obtain ⟨hR_blk, hYX_blk, hYZ_blk⟩ := fromBlocks_three_eq R hR.isHermitian
  have hkot : (covBlockY R).det * R.det ≤ (covBlockYX R).det * (covBlockYZ R).det := by
    have hpsd := hR.posSemidef
    rw [hR_blk] at hpsd
    simpa only [← hR_blk, ← hYX_blk, ← hYZ_blk] using hpsd.det_mul_det_fromBlocks_le
  have hlog := Real.log_le_log (mul_pos hY.det_pos hR.det_pos) hkot
  rw [Real.log_mul hY.det_pos.ne' hR.det_pos.ne',
    Real.log_mul hYX.det_pos.ne' hYZ.det_pos.ne'] at hlog
  rw [gaussianCondMutualInfo_def]
  linarith

/-- **Symmetry of Gaussian conditional mutual information** (`I(Z; X | Y) = I(X; Z | Y)`):
swapping the `ιX` and `ιZ` coordinate blocks preserves `gaussianCondMutualInfo`. -/
theorem gaussianCondMutualInfo_symm
    (R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ) :
    gaussianCondMutualInfo
        (R.submatrix (Equiv.sumCongr (Equiv.refl ιY) (Equiv.sumComm ιZ ιX))
          (Equiv.sumCongr (Equiv.refl ιY) (Equiv.sumComm ιZ ιX))) =
      gaussianCondMutualInfo R := by
  set e : (ιY ⊕ (ιZ ⊕ ιX)) ≃ (ιY ⊕ (ιX ⊕ ιZ)) :=
    Equiv.sumCongr (Equiv.refl ιY) (Equiv.sumComm ιZ ιX)
  have hY : covBlockY (R.submatrix e e) = covBlockY R := by
    ext i j; rfl
  have hYX : covBlockYX (R.submatrix e e) = covBlockYZ R := by
    ext (i | i) (j | j) <;> rfl
  have hYZ : covBlockYZ (R.submatrix e e) = covBlockYX R := by
    ext (i | i) (j | j) <;> rfl
  have hdet : (R.submatrix e e).det = R.det := Matrix.det_submatrix_equiv_self e R
  rw [gaussianCondMutualInfo_def, gaussianCondMutualInfo_def, hY, hYX, hYZ, hdet]
  ring

/-- **Schur-complement formula for Gaussian conditional mutual information**: for positive-definite
`R`, letting `S = R₂₂ - R₂₁ R₁₁⁻¹ R₁₂` be the conditional covariance of `(X, Z)` given `Y`,
`gaussianCondMutualInfo R = 2⁻¹ * (log det S₁₁ + log det S₂₂ - log det S)`. -/
theorem gaussianCondMutualInfo_eq_schur
    {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef) :
    let S : Matrix (ιX ⊕ ιZ) (ιX ⊕ ιZ) ℝ :=
      R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂
    gaussianCondMutualInfo R =
      2⁻¹ * (Real.log S.toBlocks₁₁.det + Real.log S.toBlocks₂₂.det - Real.log S.det) := by
  dsimp only
  set S : Matrix (ιX ⊕ ιZ) (ιX ⊕ ιZ) ℝ :=
    R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂
  obtain ⟨hY, _, _⟩ := posDef_covBlocks hR
  obtain ⟨_, hYX_blk, hYZ_blk⟩ := fromBlocks_three_eq R hR.isHermitian
  have hS_blk := schur_covBlockY_blocks R hR.isHermitian
  have hS_pd : S.PosDef := posDef_schur_covBlockY hR
  have hS11_pd : S.toBlocks₁₁.PosDef := by
    simpa only [Matrix.toBlocks₁₁_eq_submatrix] using hS_pd.submatrix Sum.inl_injective
  have hS22_pd : S.toBlocks₂₂.PosDef := by
    simpa only [Matrix.toBlocks₂₂_eq_submatrix] using hS_pd.submatrix Sum.inr_injective
  let _ : Invertible (covBlockY R) := hY.isUnit.invertible
  have hdet_R : R.det = (covBlockY R).det * S.det := by
    have hR_from : R = Matrix.fromBlocks (covBlockY R) R.toBlocks₁₂ R.toBlocks₂₁ R.toBlocks₂₂ := by
      ext (i | i) (j | j) <;> rfl
    conv_lhs => rw [hR_from]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hdet_YX : (covBlockYX R).det = (covBlockY R).det * S.toBlocks₁₁.det := by
    have h11 : S.toBlocks₁₁ =
        R.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) -
          (R.submatrix Sum.inl (Sum.inr ∘ Sum.inl))ᴴ * (covBlockY R)⁻¹ *
            R.submatrix Sum.inl (Sum.inr ∘ Sum.inl) := by
      dsimp only [S]
      rw [hS_blk, Matrix.toBlocks_fromBlocks₁₁]
    rw [hYX_blk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, h11]
  have hdet_YZ : (covBlockYZ R).det = (covBlockY R).det * S.toBlocks₂₂.det := by
    have h22 : S.toBlocks₂₂ =
        R.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) -
          (R.submatrix Sum.inl (Sum.inr ∘ Sum.inr))ᴴ * (covBlockY R)⁻¹ *
            R.submatrix Sum.inl (Sum.inr ∘ Sum.inr) := by
      dsimp only [S]
      rw [hS_blk, Matrix.toBlocks_fromBlocks₂₂]
    rw [hYZ_blk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, h22]
  rw [gaussianCondMutualInfo_def, hdet_YX, hdet_YZ, hdet_R,
    Real.log_mul hY.det_pos.ne' hS11_pd.det_pos.ne',
    Real.log_mul hY.det_pos.ne' hS22_pd.det_pos.ne',
    Real.log_mul hY.det_pos.ne' hS_pd.det_pos.ne']
  ring

end GaussianCondMutualInfoProps

private lemma posSemidef_eq_zero_of_det_add_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P E : Matrix α α ℝ} (hP : P.PosDef) (hE : E.PosSemidef) (hdet : (P + E).det = P.det) :
    E = 0 := by
  let N : Matrix α α ℝ := CFC.sqrt E * P⁻¹ * CFC.sqrt E
  have hroot : (CFC.sqrt E).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [N, hroot.eq] using hP.posSemidef.inv.mul_mul_conjTranspose_same (CFC.sqrt E)
  have hpencil : (1 + N).det = (1 + P⁻¹ * E).det := by
    simpa [N] using hE.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul P⁻¹ (-1)
  have hfactor : P + E = P * (1 + P⁻¹ * E) := by
    simp [mul_add, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  have hdet1 : (1 + N).det = 1 := by
    have hmul : P.det * (1 + N).det = P.det * 1 := by
      rw [hpencil, ← Matrix.det_mul, ← hfactor, hdet, mul_one]
    exact mul_left_cancel₀ hP.det_pos.ne' hmul
  have hprod : ∏ i : α, (1 + hN.isHermitian.eigenvalues i) = 1 := by
    have hp : (1 : Matrix α α ℝ) + N = 1 - (-1 : ℝ) • N := by simp
    rw [hp, hN.isHermitian.det_one_sub_smul] at hdet1
    simpa using hdet1
  have heig0 : ∀ i : α, hN.isHermitian.eigenvalues i = 0 := fun i ↦ by
    by_contra hne
    have hpos : 0 < hN.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hN.eigenvalues_nonneg i) (Ne.symm hne)
    have hge : ∀ j ∈ (Finset.univ : Finset α), (1 : ℝ) ≤ 1 + hN.isHermitian.eigenvalues j :=
      fun j _ ↦ le_add_of_nonneg_right (hN.eigenvalues_nonneg j)
    have hgt : (1 : ℝ) < 1 + hN.isHermitian.eigenvalues i := by linarith
    have hprod_gt : (1 : ℝ) <
        ∏ j ∈ (Finset.univ : Finset α), (1 + hN.isHermitian.eigenvalues j) := by
      have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + hN.isHermitian.eigenvalues j) :=
        Finset.prod_induction (fun j ↦ 1 + hN.isHermitian.eigenvalues j) (fun x : ℝ ↦ 1 ≤ x)
          (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          (fun j _ ↦ hge j (Finset.mem_univ j))
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      nlinarith
    linarith
  have hN0 : N = 0 := by
    have hspec := hN.isHermitian.spectral_theorem
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hN.isHermitian.eigenvalues) =
        (0 : Matrix α α ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig0]
    rw [hdiag, map_zero] at hspec
    exact hspec
  have hsqrt0 : CFC.sqrt E = 0 := by
    ext i j
    have hcol : (CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ) = 0 := by
      have hquad : star ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ
          P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ)) = 0 := by
        calc star ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ
              P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ))
            = (star (Pi.single j (1 : ℝ)) ᵥ* (CFC.sqrt E)ᴴ) ⬝ᵥ
                P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ)) := by
              rw [Matrix.star_mulVec]
          _ = (star (Pi.single j (1 : ℝ)) ᵥ* ((CFC.sqrt E)ᴴ * P⁻¹)) ⬝ᵥ
                ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          _ = star (Pi.single j (1 : ℝ)) ⬝ᵥ
                (((CFC.sqrt E)ᴴ * P⁻¹) *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : ℝ))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = star (Pi.single j (1 : ℝ)) ⬝ᵥ N *ᵥ Pi.single j (1 : ℝ) := by
              rw [Matrix.mulVec_mulVec, hroot.eq]
          _ = 0 := by
              rw [hN0, Matrix.zero_mulVec, dotProduct_zero]
      by_contra hv
      have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hP.inv).2 hv
      exact hgt.ne' hquad
    simpa [Matrix.mulVec_single] using congrFun hcol i
  have hEeq := CFC.sqrt_mul_sqrt_self E hE.nonneg
  rw [hsqrt0, Matrix.zero_mul] at hEeq
  exact hEeq.symm

/-- **Conditional-uncorrelatedness vanishing characterization**: for positive-definite `R`,
`gaussianCondMutualInfo R = 0` if and only if the off-diagonal cross-covariance block
`(R₂₂ - R₂₁ R₁₁⁻¹ R₁₂).toBlocks₁₂` of the conditional covariance vanishes (equivalently, `X` and
`Z` are conditionally independent given `Y` under the joint Gaussian law). -/
theorem gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero
    {ιY ιX ιZ : Type*} [Fintype ιY] [DecidableEq ιY] [Fintype ιX] [DecidableEq ιX]
    [Fintype ιZ] [DecidableEq ιZ]
    {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef) :
    gaussianCondMutualInfo R = 0 ↔
      (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).toBlocks₁₂ = 0 := by
  set S : Matrix (ιX ⊕ ιZ) (ιX ⊕ ιZ) ℝ :=
    R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂
  have hS_pd : S.PosDef := posDef_schur_covBlockY hR
  have hsymS : ∀ a b, S a b = S b a := fun a b ↦ by simpa using (hS_pd.isHermitian.apply a b).symm
  set A : Matrix ιX ιX ℝ := S.toBlocks₁₁
  set B : Matrix ιX ιZ ℝ := S.toBlocks₁₂
  set D : Matrix ιZ ιZ ℝ := S.toBlocks₂₂
  have hA_pd : A.PosDef := by
    simpa only [A, Matrix.toBlocks₁₁_eq_submatrix] using hS_pd.submatrix Sum.inl_injective
  have hD_pd : D.PosDef := by
    simpa only [D, Matrix.toBlocks₂₂_eq_submatrix] using hS_pd.submatrix Sum.inr_injective
  have hS_from : S = Matrix.fromBlocks A B Bᴴ D := by
    ext (i | i) (j | j) <;>
      dsimp only [A, B, D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₁₁,
        Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.conjTranspose_apply,
        star_trivial]
    exact hsymS _ _
  let _ : Invertible A := hA_pd.isUnit.invertible
  have hdet_S : S.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
    conv_lhs => rw [hS_from]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hP_psd : (D - Bᴴ * A⁻¹ * B).PosSemidef := by
    have hS' := hS_pd.posSemidef
    rw [hS_from] at hS'
    exact hS'.schur_complement₁₁ hA_pd.inv.isHermitian (by simp)
  have hP_pd : (D - Bᴴ * A⁻¹ * B).PosDef := by
    refine hP_psd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, mul_zero] at hdet_S
    exact hS_pd.det_pos.ne' hdet_S
  have hE_psd : (Bᴴ * A⁻¹ * B).PosSemidef := hA_pd.posSemidef.inv.conjTranspose_mul_mul_same B
  have hCMI : gaussianCondMutualInfo R =
      2⁻¹ * (Real.log D.det - Real.log (D - Bᴴ * A⁻¹ * B).det) := by
    rw [gaussianCondMutualInfo_eq_schur hR]
    change 2⁻¹ * (Real.log A.det + Real.log D.det - Real.log S.det) = _
    rw [hdet_S, Real.log_mul hA_pd.det_pos.ne' hP_pd.det_pos.ne']
    ring
  rw [hCMI]
  constructor
  · intro h0
    have hlog_eq : Real.log D.det = Real.log (D - Bᴴ * A⁻¹ * B).det := by linarith
    have hdet_eq : (D - Bᴴ * A⁻¹ * B + Bᴴ * A⁻¹ * B).det = (D - Bᴴ * A⁻¹ * B).det := by
      rw [sub_add_cancel]
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hD_pd.det_pos)
        (Set.mem_Ioi.mpr hP_pd.det_pos) hlog_eq
    have hE0 : Bᴴ * A⁻¹ * B = 0 := posSemidef_eq_zero_of_det_add_eq hP_pd hE_psd hdet_eq
    ext i j
    have hcol : B *ᵥ Pi.single j (1 : ℝ) = 0 := by
      have hquad : star (B *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ
          A⁻¹ *ᵥ (B *ᵥ Pi.single j (1 : ℝ)) = 0 := by
        calc star (B *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ A⁻¹ *ᵥ (B *ᵥ Pi.single j (1 : ℝ))
            = (star (Pi.single j (1 : ℝ)) ᵥ* Bᴴ) ⬝ᵥ A⁻¹ *ᵥ (B *ᵥ Pi.single j (1 : ℝ)) := by
              rw [Matrix.star_mulVec]
          _ = (star (Pi.single j (1 : ℝ)) ᵥ* (Bᴴ * A⁻¹)) ⬝ᵥ (B *ᵥ Pi.single j (1 : ℝ)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          _ = star (Pi.single j (1 : ℝ)) ⬝ᵥ ((Bᴴ * A⁻¹) *ᵥ (B *ᵥ Pi.single j (1 : ℝ))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = star (Pi.single j (1 : ℝ)) ⬝ᵥ (Bᴴ * A⁻¹ * B) *ᵥ Pi.single j (1 : ℝ) := by
              rw [Matrix.mulVec_mulVec]
          _ = 0 := by
              rw [hE0, Matrix.zero_mulVec, dotProduct_zero]
      by_contra hv
      exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hA_pd.inv).2 hv).ne' hquad
    simpa [Matrix.mulVec_single] using congrFun hcol i
  · intro hB0
    have hB0' : B = 0 := hB0
    simp [hB0']

/-! ### 5. Correlation-versus-causation sharpness witnesses -/

section Witnesses

/-- Confounded-correlation covariance matrix on `Fin 1 ⊕ (Fin 1 ⊕ Fin 1)` modeling `X = Y + ε₁` and
`Z = Y + ε₂` with independent unit Gaussians `Y, ε₁, ε₂`: `Var(Y) = 1`, `Var(X) = Var(Z) = 2`,
and `Cov(Y, X) = Cov(Y, Z) = Cov(X, Z) = 1`. -/
def confoundedCovMatrix : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 2
    | _, _ => 1

/-- Definitional unfolding of `confoundedCovMatrix`. -/
theorem confoundedCovMatrix_def :
    confoundedCovMatrix =
      Matrix.of fun i j ↦ match i, j with
        | Sum.inl _, Sum.inl _ => 1
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 2
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 2
        | _, _ => 1 := rfl

/-- Direct-causation covariance matrix on `Fin 1 ⊕ (Fin 1 ⊕ Fin 1)` with `Var(Y) = 1`,
`Var(X) = Var(Z) = 2`, `Cov(Y, X) = Cov(Y, Z) = 1`, and direct residual coupling
`Cov(X, Z) = 3 / 2`. -/
noncomputable def directCausationCovMatrix :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 2
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 3 / 2
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 3 / 2
    | _, _ => 1

/-- Definitional unfolding of `directCausationCovMatrix`. -/
theorem directCausationCovMatrix_def :
    directCausationCovMatrix =
      Matrix.of fun i j ↦ match i, j with
        | Sum.inl _, Sum.inl _ => 1
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 2
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 2
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 3 / 2
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 3 / 2
        | _, _ => 1 := rfl

private lemma posDef_of_fin1_blocks {M : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))
    (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ} (hHerm : M.IsHermitian)
    (hpos : ∀ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      0 < x * (M (Sum.inl 0) (Sum.inl 0) * x + M (Sum.inl 0) (Sum.inr (Sum.inl 0)) * y +
            M (Sum.inl 0) (Sum.inr (Sum.inr 0)) * z) +
          y * (M (Sum.inr (Sum.inl 0)) (Sum.inl 0) * x +
            M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) * y +
            M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) * z) +
          z * (M (Sum.inr (Sum.inr 0)) (Sum.inl 0) * x +
            M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)) * y +
            M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) * z)) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv ↦ ?_⟩
  set x := v (Sum.inl 0)
  set y := v (Sum.inr (Sum.inl 0))
  set z := v (Sum.inr (Sum.inr 0))
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    ext (i | i | i) <;> fin_cases i <;> simp [x, y, z, h0]
  have hcalc : star v ⬝ᵥ M *ᵥ v =
      x * (M (Sum.inl 0) (Sum.inl 0) * x + M (Sum.inl 0) (Sum.inr (Sum.inl 0)) * y +
          M (Sum.inl 0) (Sum.inr (Sum.inr 0)) * z) +
        y * (M (Sum.inr (Sum.inl 0)) (Sum.inl 0) * x +
          M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) * y +
          M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) * z) +
        z * (M (Sum.inr (Sum.inr 0)) (Sum.inl 0) * x +
          M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)) * y +
          M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) * z) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_sum_type,
      Fin.sum_univ_one, x, y, z]
    ring
  rw [hcalc]
  exact hpos x y z hne

/-- `confoundedCovMatrix` is positive definite. -/
theorem posDef_confoundedCovMatrix : confoundedCovMatrix.PosDef := by
  refine posDef_of_fin1_blocks ?_ fun x y z hne ↦ ?_
  · ext (i | i | i) (j | j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [confoundedCovMatrix_def]
  · simp only [confoundedCovMatrix_def, Matrix.of_apply]
    have hsum :
        x * (1 * x + 1 * y + 1 * z) + y * (1 * x + 2 * y + 1 * z) +
          z * (1 * x + 1 * y + 2 * z) = (x + y + z) ^ 2 + y ^ 2 + z ^ 2 := by ring
    rw [hsum]
    rcases hne with hx | hy | hz
    · by_cases hy0 : y = 0
      · by_cases hz0 : z = 0
        · rw [hy0, hz0]; nlinarith [sq_pos_of_ne_zero hx]
        · nlinarith [sq_nonneg (x + y + z), sq_pos_of_ne_zero hz0]
      · nlinarith [sq_nonneg (x + y + z), sq_nonneg z, sq_pos_of_ne_zero hy0]
    · nlinarith [sq_nonneg (x + y + z), sq_nonneg z, sq_pos_of_ne_zero hy]
    · nlinarith [sq_nonneg (x + y + z), sq_nonneg y, sq_pos_of_ne_zero hz]

/-- Under `confoundedCovMatrix`, `X` and `Z` have strictly nonzero marginal covariance `1`. -/
theorem confoundedCovMatrix_XZ_ne_zero :
    confoundedCovMatrix (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) ≠ 0 := by
  simp [confoundedCovMatrix_def]

/-- **Confounded-correlation witness**: although `X` and `Z` are strongly correlated marginally
(`Cov(X, Z) = 1 ≠ 0`), their Gaussian conditional mutual information given the confounder `Y`
vanishes identically (`gaussianCondMutualInfo confoundedCovMatrix = 0`). -/
theorem gaussianCondMutualInfo_confoundedCovMatrix :
    gaussianCondMutualInfo confoundedCovMatrix = 0 := by
  rw [gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero posDef_confoundedCovMatrix]
  ext i j
  fin_cases i; fin_cases j
  have hinv : (covBlockY confoundedCovMatrix)⁻¹ = 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b
    simp [covBlockY_def, confoundedCovMatrix_def]
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply,
    confoundedCovMatrix_def]

/-- `directCausationCovMatrix` is positive definite. -/
theorem posDef_directCausationCovMatrix : directCausationCovMatrix.PosDef := by
  refine posDef_of_fin1_blocks ?_ fun x y z hne ↦ ?_
  · ext (i | i | i) (j | j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [directCausationCovMatrix_def]
  · simp only [directCausationCovMatrix_def, Matrix.of_apply]
    have hsum :
        x * (1 * x + 1 * y + 1 * z) + y * (1 * x + 2 * y + 3 / 2 * z) +
          z * (1 * x + 3 / 2 * y + 2 * z) =
            (x + y + z) ^ 2 + (y + z / 2) ^ 2 + (3 / 4) * z ^ 2 := by ring
    rw [hsum]
    rcases hne with hx | hy | hz
    · by_cases hz0 : z = 0
      · by_cases hy0 : y = 0
        · rw [hy0, hz0]; nlinarith [sq_pos_of_ne_zero hx]
        · rw [hz0]; nlinarith [sq_nonneg (x + y + 0), sq_pos_of_ne_zero hy0]
      · nlinarith [sq_nonneg (x + y + z), sq_nonneg (y + z / 2), sq_pos_of_ne_zero hz0]
    · by_cases hz0 : z = 0
      · rw [hz0]; nlinarith [sq_nonneg (x + y + 0), sq_pos_of_ne_zero hy]
      · nlinarith [sq_nonneg (x + y + z), sq_nonneg (y + z / 2), sq_pos_of_ne_zero hz0]
    · nlinarith [sq_nonneg (x + y + z), sq_nonneg (y + z / 2), sq_pos_of_ne_zero hz]

/-- **Exact value for the direct-causation witness**:
`gaussianCondMutualInfo directCausationCovMatrix = 2⁻¹ * Real.log (4 / 3)`. -/
theorem gaussianCondMutualInfo_directCausationCovMatrix :
    gaussianCondMutualInfo directCausationCovMatrix = 2⁻¹ * Real.log (4 / 3) := by
  rw [gaussianCondMutualInfo_eq_schur posDef_directCausationCovMatrix]
  set S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    directCausationCovMatrix.toBlocks₂₂ -
      directCausationCovMatrix.toBlocks₂₁ * (covBlockY directCausationCovMatrix)⁻¹ *
        directCausationCovMatrix.toBlocks₁₂
  have hinv : (covBlockY directCausationCovMatrix)⁻¹ = 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b
    simp [covBlockY_def, directCausationCovMatrix_def]
  have hS : S = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) (Matrix.of fun _ _ ↦ (1 / 2 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.mul_apply,
        directCausationCovMatrix_def] <;> norm_num
  have hdet11 : S.toBlocks₁₁.det = 1 := by
    rw [hS, Matrix.toBlocks_fromBlocks₁₁, Matrix.det_one]
  have hdet22 : S.toBlocks₂₂.det = 1 := by
    rw [hS, Matrix.toBlocks_fromBlocks₂₂, Matrix.det_one]
  have hdetS : S.det = 3 / 4 := by
    let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
    rw [hS, Matrix.det_fromBlocks₁₁]
    simp only [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one]
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply]
    norm_num
  rw [hdet11, hdet22, hdetS, Real.log_one]
  have hlog : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  linarith

/-- **Direct-causation strict positivity witness**:
`0 < gaussianCondMutualInfo directCausationCovMatrix`. -/
theorem gaussianCondMutualInfo_directCausationCovMatrix_pos :
    0 < gaussianCondMutualInfo directCausationCovMatrix := by
  rw [gaussianCondMutualInfo_directCausationCovMatrix]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end Witnesses

end InformationTheory
