module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Silverstein Companion Stieltjes Transform and Anisotropic Sample Covariances

Foundations (under standard Lean axioms) for anisotropic sample covariance matrices `Q_n = Σ^{1/2} X
Xᴴ Σ^{1/2}`,
data and population-covariance ensembles with Rademacher and two-scale witnesses, unconditional
existence and uniqueness of the Silverstein companion Stieltjes transform on `ℂ₊` and `(-∞, 0)`,
effective ridge regularization scale `κ_n(λ)`, deterministic resolvent surrogates, and exact
reduction to `TauCeti.Probability.marchenkoPastur` at `Σ = I`.

## Main declarations

* `Matrix.anisotropicSampleCov`, `Matrix.anisotropicSampleCov_def`,
  `Matrix.posSemidef_anisotropicSampleCov`, `Matrix.isHermitian_anisotropicSampleCov`,
  `Matrix.anisotropicSampleCov_one`, `Matrix.anisotropicSampleCov_zero`,
  `Matrix.PosSemidef.neg_ofReal_notMem_spectrum`, `Matrix.PosSemidef.isUnit_add_smul_one`,
  `Matrix.PosSemidef.inv_add_smul_one_eq_conj_diagonal`,
  `Matrix.PosSemidef.isHermitian_inv_add_smul_one`.
* `ProbabilityTheory.IsSampleCovarianceDataEnsemble`, `ProbabilityTheory.IsRealDataEnsemble`,
  `ProbabilityTheory.IsComplexDataEnsemble`, `ProbabilityTheory.IsAnisotropicCovEnsemble`,
  `ProbabilityTheory.not_isComplexDataEnsemble_of_isRealDataEnsemble`,
  `ProbabilityTheory.anisotropicTwoScalePopCov`,
  `ProbabilityTheory.posDef_anisotropicTwoScalePopCov`,
  `ProbabilityTheory.anisotropicTwoScalePopCov_ne_smul_one`,
  `ProbabilityTheory.eigenvalues₀_anisotropicTwoScalePopCov_mem_Icc`,
  `ProbabilityTheory.rademacherDataMeasure`, `ProbabilityTheory.rademacherDataMatrix`,
  `ProbabilityTheory.isRealDataEnsemble_rademacher`,
  `ProbabilityTheory.isSampleCovarianceDataEnsemble_rademacher`,
  `ProbabilityTheory.isAnisotropicCovEnsemble_rademacher_one`,
  `ProbabilityTheory.isAnisotropicCovEnsemble_rademacher_twoScale`.
* `ProbabilityTheory.IsSilversteinCompanionUHP`,
  `ProbabilityTheory.existsUnique_silversteinCompanion_uhp`,
  `ProbabilityTheory.existsUnique_silversteinCompanion_negReal`,
  `ProbabilityTheory.silversteinCompanionTransform`,
  `ProbabilityTheory.isSilversteinCompanionUHP_silversteinCompanionTransform`,
  `ProbabilityTheory.eq_silversteinCompanionTransform_of_uhp`,
  `ProbabilityTheory.anisotropicResolventSurrogate`, `ProbabilityTheory.silversteinRidgeScale`,
  `ProbabilityTheory.silversteinMasterResolvent`, `ProbabilityTheory.anisotropicRidgeSurrogate`,
  `ProbabilityTheory.silversteinRidgeScale_pos`,
  `ProbabilityTheory.trace_mul_silversteinMasterResolvent`,
  `ProbabilityTheory.silversteinRidgeScale_fixedPoint`,
  `ProbabilityTheory.anisotropicRidgeSurrogate_eq`,
  `ProbabilityTheory.silversteinCompanionTransform_one_eq_marchenkoPastur`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix MatrixOrder NNReal

/-! ### Anisotropic sample covariance matrices -/

namespace Matrix

/-- Anisotropic sample covariance matrix `Σ^{1/2} X Xᴴ Σ^{1/2}` built via `CFC.sqrt`. -/
def anisotropicSampleCov {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  CFC.sqrt S * X * Xᴴ * CFC.sqrt S

/-- Definitional expansion of `Matrix.anisotropicSampleCov`. -/
theorem anisotropicSampleCov_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    S.anisotropicSampleCov X = CFC.sqrt S * X * Xᴴ * CFC.sqrt S := (rfl)

/-- `Matrix.anisotropicSampleCov S X` is positive semidefinite for every `S` and `X`. -/
theorem posSemidef_anisotropicSampleCov {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) : (S.anisotropicSampleCov X).PosSemidef := by
  have hh : (CFC.sqrt S).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1
  have hfac : S.anisotropicSampleCov X = (CFC.sqrt S * X) * (CFC.sqrt S * X)ᴴ := by
    rw [anisotropicSampleCov_def, Matrix.conjTranspose_mul, hh.eq, Matrix.mul_assoc,
      Matrix.mul_assoc]
  exact hfac ▸ Matrix.posSemidef_self_mul_conjTranspose (CFC.sqrt S * X)

/-- `Matrix.anisotropicSampleCov S X` is Hermitian for every `S` and `X`. -/
theorem isHermitian_anisotropicSampleCov {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) : (S.anisotropicSampleCov X).IsHermitian :=
  (posSemidef_anisotropicSampleCov S X).isHermitian

/-- At `Σ = I_p`, `Matrix.anisotropicSampleCov 1 X` reduces to `X Xᴴ`. -/
@[simp, grind =] theorem anisotropicSampleCov_one {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) :
    (1 : Matrix (Fin p) (Fin p) ℂ).anisotropicSampleCov X = X * Xᴴ := by
  simp [anisotropicSampleCov_def, CFC.sqrt_one]

/-- At `Σ = 0`, `Matrix.anisotropicSampleCov 0 X` vanishes. -/
@[simp, grind =] theorem anisotropicSampleCov_zero {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) :
    (0 : Matrix (Fin p) (Fin p) ℂ).anisotropicSampleCov X = 0 := by
  simp [anisotropicSampleCov_def, CFC.sqrt_zero]

/-- For `S.PosSemidef` and `κ > 0`, `-κ` does not lie in the complex spectrum of `S`. -/
theorem PosSemidef.neg_ofReal_notMem_spectrum {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) : -(κ : ℂ) ∉ spectrum ℂ S := by
  rw [hS.isHermitian.spectrum_eq_image_range]; rintro ⟨_, ⟨j, rfl⟩, hj⟩
  have hre := congrArg Complex.re hj
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.neg_re] at hre
  linarith [hS.eigenvalues_nonneg j]

/-- For `S.PosSemidef` and `κ > 0`, `S + κ I_p` is a unit. -/
theorem PosSemidef.isUnit_add_smul_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    IsUnit (S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) := by
  rw [show S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) = S - (-(κ : ℂ)) • 1 by
    rw [neg_smul, sub_neg_eq_add]]
  simpa [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.1 (hS.neg_ofReal_notMem_spectrum hκ)).neg

/-- Spectral diagonalization of `(S + κ I_p)⁻¹` for `S.PosSemidef` and `κ > 0`. -/
theorem PosSemidef.inv_add_smul_one_eq_conj_diagonal {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ =
      Unitary.conjStarAlgAut ℂ _ hS.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ((hS.isHermitian.eigenvalues j : ℂ) + κ)⁻¹) := by
  rw [show S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) = S - (-(κ : ℂ)) • 1 by
      rw [neg_smul, sub_neg_eq_add],
    hS.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hS.neg_ofReal_notMem_spectrum hκ)]
  simp [sub_neg_eq_add]

/-- For `S.PosSemidef` and real `κ`, `(S + κ I_p)⁻¹` is Hermitian. -/
theorem PosSemidef.isHermitian_inv_add_smul_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (κ : ℝ) : (S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹.IsHermitian := by
  rw [show S + (κ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) = S - (-(κ : ℂ)) • 1 by
      rw [neg_smul, sub_neg_eq_add],
    Matrix.IsHermitian, hS.isHermitian.conjTranspose_inv_sub_smul_one]; simp

end Matrix

namespace ProbabilityTheory

/-! ### Sample covariance data and anisotropic population-covariance ensembles -/

section EnsemblePredicates

/-- Sample covariance data ensemble with independent centered entries of variance `n⁻¹` and
uniform rescaled `q`-th moment bounds `μ q` for every `q ≥ 1`. -/
def IsSampleCovarianceDataEnsemble {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) (μ : ℕ → ℝ) : Prop :=
  ∀ n ≥ 1, 1 ≤ pDim n ∧ (∀ i j, AEMeasurable (fun ω ↦ X n ω i j) (P n)) ∧
    iIndepFun (fun idx : Fin (pDim n) × Fin n ↦ fun ω ↦ X n ω idx.1 idx.2) (P n) ∧
    (∀ i j, ∫ ω, X n ω i j ∂(P n) = 0) ∧
    (∀ i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂(P n) = (n : ℝ)⁻¹) ∧
    (∀ q ≥ 1, 0 < μ q ∧ ∀ i j,
      MemLp (fun ω ↦ ((Real.sqrt n : ℝ) : ℂ) * X n ω i j) q (P n) ∧
      ∫ ω, ‖((Real.sqrt n : ℝ) : ℂ) * X n ω i j‖ ^ q ∂(P n) ≤ μ q)

/-- Definitional expansion of `ProbabilityTheory.IsSampleCovarianceDataEnsemble`. -/
theorem isSampleCovarianceDataEnsemble_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) (μ : ℕ → ℝ) :
    IsSampleCovarianceDataEnsemble P pDim X μ ↔
      ∀ n ≥ 1, 1 ≤ pDim n ∧ (∀ i j, AEMeasurable (fun ω ↦ X n ω i j) (P n)) ∧
        iIndepFun (fun idx : Fin (pDim n) × Fin n ↦ fun ω ↦ X n ω idx.1 idx.2) (P n) ∧
        (∀ i j, ∫ ω, X n ω i j ∂(P n) = 0) ∧
        (∀ i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂(P n) = (n : ℝ)⁻¹) ∧
        (∀ q ≥ 1, 0 < μ q ∧ ∀ i j,
          MemLp (fun ω ↦ ((Real.sqrt n : ℝ) : ℂ) * X n ω i j) q (P n) ∧
          ∫ ω, ‖((Real.sqrt n : ℝ) : ℂ) * X n ω i j‖ ^ q ∂(P n) ≤ μ q) := Iff.rfl

/-- Real (`β = 1`) sample covariance data ensemble: every entry has vanishing imaginary part. -/
def IsRealDataEnsemble {Ω : ℕ → Type*} (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) : Prop :=
  ∀ n ≥ 1, ∀ (ω : Ω n) (i : Fin (pDim n)) (j : Fin n), (X n ω i j).im = 0

/-- Definitional expansion of `ProbabilityTheory.IsRealDataEnsemble`. -/
theorem isRealDataEnsemble_def {Ω : ℕ → Type*} (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) :
    IsRealDataEnsemble pDim X ↔
      ∀ n ≥ 1, ∀ (ω : Ω n) (i : Fin (pDim n)) (j : Fin n), (X n ω i j).im = 0 := Iff.rfl

/-- Complex (`β = 2`) sample covariance data ensemble: entry real and imaginary parts are
independent with equal second moments. -/
def IsComplexDataEnsemble {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) : Prop :=
  ∀ n ≥ 1, ∀ (i : Fin (pDim n)) (j : Fin n),
    IndepFun (fun ω ↦ (X n ω i j).re) (fun ω ↦ (X n ω i j).im) (P n) ∧
    ∫ ω, (X n ω i j).re ^ 2 ∂(P n) = ∫ ω, (X n ω i j).im ^ 2 ∂(P n)

/-- Definitional expansion of `ProbabilityTheory.IsComplexDataEnsemble`. -/
theorem isComplexDataEnsemble_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ) :
    IsComplexDataEnsemble P pDim X ↔
      ∀ n ≥ 1, ∀ (i : Fin (pDim n)) (j : Fin n),
        IndepFun (fun ω ↦ (X n ω i j).re) (fun ω ↦ (X n ω i j).im) (P n) ∧
        ∫ ω, (X n ω i j).re ^ 2 ∂(P n) = ∫ ω, (X n ω i j).im ^ 2 ∂(P n) := Iff.rfl

/-- Anisotropic sample covariance ensemble with aspect-ratio bounds `[γMin, γMax]`, uniform
positive-definite population covariance spectral bounds `[σMin, σMax]`, and data ensemble `X`. -/
def IsAnisotropicCovEnsemble {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ)
    (γMin γMax σMin σMax : ℝ) (μ : ℕ → ℝ) : Prop :=
  0 < γMin ∧ γMin ≤ γMax ∧ 0 < σMin ∧ σMin ≤ σMax ∧ IsSampleCovarianceDataEnsemble P pDim X μ ∧
  ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax ∧
    ∃ hS : (popCovSeq n).PosDef, ∀ i,
      σMin ≤ hS.isHermitian.eigenvalues₀ i ∧ hS.isHermitian.eigenvalues₀ i ≤ σMax

/-- Definitional expansion of `ProbabilityTheory.IsAnisotropicCovEnsemble`. -/
theorem isAnisotropicCovEnsemble_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (pDim : ℕ → ℕ)
    (popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ)
    (γMin γMax σMin σMax : ℝ) (μ : ℕ → ℝ) :
    IsAnisotropicCovEnsemble P pDim popCovSeq X γMin γMax σMin σMax μ ↔
      0 < γMin ∧ γMin ≤ γMax ∧ 0 < σMin ∧ σMin ≤ σMax ∧ IsSampleCovarianceDataEnsemble P pDim X μ ∧
      ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax ∧
        ∃ hS : (popCovSeq n).PosDef, ∀ i,
          σMin ≤ hS.isHermitian.eigenvalues₀ i ∧ hS.isHermitian.eigenvalues₀ i ≤ σMax := Iff.rfl

/-- Symmetry-class separation: a real sample covariance data ensemble cannot be complex. -/
theorem not_isComplexDataEnsemble_of_isRealDataEnsemble {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {pDim : ℕ → ℕ}
    {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hreal : IsRealDataEnsemble pDim X) : ¬ IsComplexDataEnsemble P pDim X := by
  intro hcplx
  obtain ⟨hp1, -, -, -, hvar, -⟩ := hdata 1 le_rfl
  let i0 : Fin (pDim 1) := ⟨0, hp1⟩; let j0 : Fin 1 := ⟨0, zero_lt_one⟩
  have hre : ∫ ω, (X 1 ω i0 j0).re ^ 2 ∂(P 1) = 1 := by
    simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq,
      hreal 1 le_rfl _ i0 j0] using hvar i0 j0
  have him : ∫ ω, (X 1 ω i0 j0).im ^ 2 ∂(P 1) = 0 := by simp [hreal 1 le_rfl _ i0 j0]
  linarith [(hcplx 1 le_rfl i0 j0).2]

/-- Two-scale diagonal population covariance `diag(1, 2, …, 2)` on `Fin n`. -/
def anisotropicTwoScalePopCov (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then (1 : ℂ) else (2 : ℂ)

/-- Definitional expansion of `ProbabilityTheory.anisotropicTwoScalePopCov`. -/
theorem anisotropicTwoScalePopCov_def (n : ℕ) : anisotropicTwoScalePopCov n =
    Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then (1 : ℂ) else (2 : ℂ) := (rfl)

/-- `ProbabilityTheory.anisotropicTwoScalePopCov n` is positive definite for every `n`. -/
theorem posDef_anisotropicTwoScalePopCov (n : ℕ) : (anisotropicTwoScalePopCov n).PosDef := by
  rw [anisotropicTwoScalePopCov_def, Matrix.posDef_diagonal_iff]; intro i; split_ifs <;> norm_num

/-- For `2 ≤ n`, `anisotropicTwoScalePopCov n` is not a scalar multiple of the identity matrix. -/
theorem anisotropicTwoScalePopCov_ne_smul_one {n : ℕ} (hn : 2 ≤ n) (c : ℂ) :
    anisotropicTwoScalePopCov n ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h
  have h0 := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congr_fun (congr_fun h ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [anisotropicTwoScalePopCov_def] at h0 h1; norm_num [← h0] at h1

private lemma sum_eigenvalues₀_eq_sum_eigenvalues {p : ℕ} {α : Type*} [AddCommMonoid α]
    {S : Matrix (Fin p) (Fin p) ℂ} (hH : S.IsHermitian) (f : ℝ → α) :
    ∑ i, f (hH.eigenvalues₀ i) = ∑ j : Fin p, f (hH.eigenvalues j) :=
  (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i ↦ f (hH.eigenvalues₀ i))).symm

private lemma eigenvalues₀_diagonal_mem_Icc {p : ℕ} {d : Fin p → ℝ} {a b : ℝ}
    (hd : ∀ j : Fin p, a ≤ d j ∧ d j ≤ b)
    (hH : (Matrix.diagonal fun j : Fin p ↦ (d j : ℂ)).IsHermitian)
    (i : Fin (Fintype.card (Fin p))) : a ≤ hH.eigenvalues₀ i ∧ hH.eigenvalues₀ i ≤ b := by
  let k := Fintype.equivOfCardEq (Fintype.card_fin _) i
  have hne : hH.eigenvectorBasis k ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero k
  have hex : ∃ j : Fin p, (hH.eigenvectorBasis k).ofLp j ≠ 0 := by
    by_contra h; push Not at h; exact hne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  have hmul := congr_fun (hH.mulVec_eigenvectorBasis k) j
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply] at hmul
  have hdj : d j = hH.eigenvalues k := Complex.ofReal_injective (mul_right_cancel₀ hj hmul)
  rw [← hH.eigenvalues_apply_equivOfCardEq i, ← hdj]
  exact hd j

private lemma eigenvalues₀_one_eq_one {p : ℕ} (i : Fin (Fintype.card (Fin p))) :
    (Matrix.PosDef.one (n := Fin p) (R := ℂ)).isHermitian.eigenvalues₀ i = 1 := by
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ) = Matrix.diagonal fun _ : Fin p ↦ ((1 : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hH' : (Matrix.diagonal fun _ : Fin p ↦ ((1 : ℝ) : ℂ)).IsHermitian :=
    h1 ▸ (Matrix.PosDef.one (n := Fin p) (R := ℂ)).isHermitian
  have hm := eigenvalues₀_diagonal_mem_Icc (a := 1) (b := 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩) hH' i
  have heq : (Matrix.PosDef.one (n := Fin p) (R := ℂ)).isHermitian.eigenvalues₀ i =
      hH'.eigenvalues₀ i := by congr 1
  linarith [heq ▸ hm.1, heq ▸ hm.2]

/-- Every eigenvalue of `anisotropicTwoScalePopCov n` lies in `[1, 2]`. -/
theorem eigenvalues₀_anisotropicTwoScalePopCov_mem_Icc (n : ℕ) (i : Fin (Fintype.card (Fin n))) :
    (posDef_anisotropicTwoScalePopCov n).isHermitian.eigenvalues₀ i ∈ Set.Icc (1 : ℝ) 2 := by
  have hd : anisotropicTwoScalePopCov n =
      Matrix.diagonal fun j : Fin n ↦ ((if j.val = 0 then (1 : ℝ) else 2 : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [anisotropicTwoScalePopCov_def, hab]; split_ifs <;> simp
  have hH' : (Matrix.diagonal fun j : Fin n ↦
      ((if j.val = 0 then (1 : ℝ) else 2 : ℝ) : ℂ)).IsHermitian :=
    hd ▸ (posDef_anisotropicTwoScalePopCov n).isHermitian
  have hm := eigenvalues₀_diagonal_mem_Icc (a := 1) (b := 2)
    (fun j ↦ by split_ifs <;> norm_num) hH' i
  have heq : (posDef_anisotropicTwoScalePopCov n).isHermitian.eigenvalues₀ i =
      hH'.eigenvalues₀ i := by congr 1
  exact heq ▸ hm

private lemma integral_comp_of_measurePreserving_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MeasurePreserving f μ TauCeti.Probability.rademacherMeasure)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}
    (hg : Continuous g) : ∫ ω, g (f ω) ∂μ = (1 / 2 : ℝ) • g (-1) + (1 / 2 : ℝ) • g 1 := by
  rw [← TauCeti.Probability.integral_rademacherMeasure g, ← hf.map_eq,
    integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Product Rademacher probability measure on `Fin n × Fin n → ℝ`. -/
def rademacherDataMeasure (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ : Fin n × Fin n ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional expansion of `ProbabilityTheory.rademacherDataMeasure`. -/
theorem rademacherDataMeasure_def (n : ℕ) : rademacherDataMeasure n =
    Measure.pi fun _ : Fin n × Fin n ↦ TauCeti.Probability.rademacherMeasure := (rfl)

/-- `rademacherDataMeasure n` is a probability measure. -/
instance isProbabilityMeasure_rademacherDataMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherDataMeasure n) := by
  rw [rademacherDataMeasure_def]; infer_instance

/-- Scaled `n × n` Rademacher sample covariance data matrix `X_{ij} = n⁻¹/² ω_{ij}`. -/
def rademacherDataMatrix (n : ℕ) (ω : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (((Real.sqrt n)⁻¹ * ω (i, j) : ℝ) : ℂ)

/-- Entrywise evaluation of `ProbabilityTheory.rademacherDataMatrix`. -/
@[simp, grind =] theorem rademacherDataMatrix_apply (n : ℕ) (ω : Fin n × Fin n → ℝ) (i j : Fin n) :
    rademacherDataMatrix n ω i j = (((Real.sqrt n)⁻¹ * ω (i, j) : ℝ) : ℂ) := (rfl)

/-- `rademacherDataMatrix` is a real (`β = 1`) sample covariance data ensemble. -/
theorem isRealDataEnsemble_rademacher : IsRealDataEnsemble (fun n ↦ n) rademacherDataMatrix :=
  fun _ _ _ _ _ ↦ by simp

/-- Negative witness: multiplying `rademacherDataMatrix` by `I` fails `IsRealDataEnsemble`. -/
theorem not_isRealDataEnsemble_I_smul_rademacher :
    ¬ IsRealDataEnsemble (fun n ↦ n) (fun n ω ↦ Complex.I • rademacherDataMatrix n ω) := by
  intro h
  have h0 := h 1 le_rfl (fun _ ↦ 1) ⟨0, zero_lt_one⟩ ⟨0, zero_lt_one⟩
  simp at h0

/-- `rademacherDataMatrix` under `rademacherDataMeasure` satisfies
`IsSampleCovarianceDataEnsemble` with uniform moment bound `μ q = 1`. -/
theorem isSampleCovarianceDataEnsemble_rademacher :
    IsSampleCovarianceDataEnsemble rademacherDataMeasure (fun n ↦ n)
      rademacherDataMatrix (fun _ ↦ 1) := by
  intro n hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hmp (idx : Fin n × Fin n) : MeasurePreserving (fun ω : Fin n × Fin n → ℝ ↦ ω idx)
      (rademacherDataMeasure n) TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval _ idx
  refine ⟨hn, fun i j ↦ (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_pi_apply (i, j)))).aemeasurable, ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, fun q _ ↦ ⟨zero_lt_one, fun i j ↦ ?_⟩⟩
  · rw [rademacherDataMeasure_def]
    simpa only [rademacherDataMatrix_apply] using
      (iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ (x : ℝ) ↦ (((Real.sqrt n)⁻¹ * x : ℝ) : ℂ))
        (fun _ ↦ (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id)).aemeasurable))
  · simp_rw [rademacherDataMatrix_apply]
    rw [integral_comp_of_measurePreserving_rademacher (hmp (i, j))
      (g := fun x : ℝ ↦ (((Real.sqrt n)⁻¹ * x : ℝ) : ℂ)) (by fun_prop)]
    simp [Complex.real_smul]
  · simp_rw [rademacherDataMatrix_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_comp_of_measurePreserving_rademacher (hmp (i, j))
      (g := fun x : ℝ ↦ ((Real.sqrt n)⁻¹ * x) ^ 2) (by fun_prop)]
    simp [smul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · have hresc (ω : Fin n × Fin n → ℝ) :
        ((Real.sqrt n : ℝ) : ℂ) * rademacherDataMatrix n ω i j = (ω (i, j) : ℂ) := by
      rw [rademacherDataMatrix_apply, ← Complex.ofReal_mul, ← mul_assoc,
        mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    simp_rw [hresc]
    have hae : ∀ᵐ ω ∂(rademacherDataMeasure n), ‖(ω (i, j) : ℂ)‖ ≤ 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hmp (i, j)).map_eq] with ω hω
      rcases hω with h1 | h1 <;> simp [h1]
    refine ⟨MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (i, j))).aestronglyMeasurable
      1 hae, ?_⟩
    simp_rw [Complex.norm_real, Real.norm_eq_abs]
    rw [integral_comp_of_measurePreserving_rademacher (hmp (i, j))
      (g := fun x : ℝ ↦ |x| ^ q) (by fun_prop)]; simp [smul_eq_mul]; norm_num

/-- Negative witness: the zero data matrix fails `IsSampleCovarianceDataEnsemble` for every `μ`. -/
theorem not_isSampleCovarianceDataEnsemble_zero (μ : ℕ → ℝ) :
    ¬ IsSampleCovarianceDataEnsemble rademacherDataMeasure (fun n ↦ n)
      (fun n (_ : Fin n × Fin n → ℝ) ↦ (0 : Matrix (Fin n) (Fin n) ℂ)) μ := by
  intro h
  obtain ⟨-, -, -, -, hvar, -⟩ := h 1 le_rfl
  have h0 := hvar ⟨0, zero_lt_one⟩ ⟨0, zero_lt_one⟩
  simp at h0

/-- Positive witness: an independent complex Rademacher ensemble satisfies `IsComplexDataEnsemble`
(with equal positive real and imaginary second moments `(2n)⁻¹`). -/
theorem isComplexDataEnsemble_complexRademacher :
    IsComplexDataEnsemble
      (fun n ↦ Measure.pi fun _ : (Fin n × Fin n) × Bool ↦ TauCeti.Probability.rademacherMeasure)
      (fun n ↦ n)
      (fun n ω ↦ Matrix.of fun i j ↦
        (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) : ℝ) : ℂ) +
          (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) : ℝ) : ℂ) * Complex.I) := by
  intro n _ i j
  let P : Measure (((Fin n × Fin n) × Bool) → ℝ) :=
    Measure.pi fun _ : (Fin n × Fin n) × Bool ↦ TauCeti.Probability.rademacherMeasure
  have hpi : iIndepFun (fun idx : (Fin n × Fin n) × Bool ↦
      fun ω : ((Fin n × Fin n) × Bool) → ℝ ↦ (Real.sqrt (2 * n))⁻¹ * ω idx) P :=
    iIndepFun_pi (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ (Real.sqrt (2 * n))⁻¹ * x)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
  have hre_fn : (fun ω : ((Fin n × Fin n) × Bool) → ℝ ↦
      ((((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) : ℝ) : ℂ) +
        (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) : ℝ) : ℂ) * Complex.I).re) =
      fun ω ↦ (Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) :=
    funext fun _ ↦ by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
  have him_fn : (fun ω : ((Fin n × Fin n) × Bool) → ℝ ↦
      ((((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) : ℝ) : ℂ) +
        (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) : ℝ) : ℂ) * Complex.I).im) =
      fun ω ↦ (Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) :=
    funext fun _ ↦ by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re]; ring
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.of_apply, hre_fn, him_fn] using
      hpi.indepFun (i := ((i, j), false)) (j := ((i, j), true)) (by simp)
  · simp only [Matrix.of_apply]
    have hre_sq : (fun ω : ((Fin n × Fin n) × Bool) → ℝ ↦
          ((((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) : ℝ) : ℂ) +
            (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) : ℝ) : ℂ) * Complex.I).re ^ 2) =
          fun ω ↦ ((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false)) ^ 2 :=
      funext fun ω ↦ congrArg (· ^ 2) (congrFun hre_fn ω)
    have him_sq : (fun ω : ((Fin n × Fin n) × Bool) → ℝ ↦
          ((((Real.sqrt (2 * n))⁻¹ * ω ((i, j), false) : ℝ) : ℂ) +
            (((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true) : ℝ) : ℂ) * Complex.I).im ^ 2) =
          fun ω ↦ ((Real.sqrt (2 * n))⁻¹ * ω ((i, j), true)) ^ 2 :=
      funext fun ω ↦ congrArg (· ^ 2) (congrFun him_fn ω)
    rw [hre_sq, him_sq,
      integral_comp_of_measurePreserving_rademacher (measurePreserving_eval _ ((i, j), false))
        (g := fun x : ℝ ↦ ((Real.sqrt (2 * n))⁻¹ * x) ^ 2) (by fun_prop),
      integral_comp_of_measurePreserving_rademacher (measurePreserving_eval _ ((i, j), true))
        (g := fun x : ℝ ↦ ((Real.sqrt (2 * n))⁻¹ * x) ^ 2) (by fun_prop)]

/-- Isotropic witness: `rademacherDataMatrix` with `Σ_n = I_n` satisfies
`IsAnisotropicCovEnsemble` with bounds `γ = σ = 1`. -/
theorem isAnisotropicCovEnsemble_rademacher_one :
    IsAnisotropicCovEnsemble rademacherDataMeasure (fun n ↦ n)
      (fun n ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) rademacherDataMatrix 1 1 1 1 (fun _ ↦ 1) :=
  ⟨zero_lt_one, le_rfl, zero_lt_one, le_rfl, isSampleCovarianceDataEnsemble_rademacher,
    fun n hn ↦ ⟨by simp [div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))],
      by simp [div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))], Matrix.PosDef.one,
      fun i ↦ by rw [eigenvalues₀_one_eq_one i]; exact ⟨le_rfl, le_rfl⟩⟩⟩

/-- Genuinely anisotropic witness: `rademacherDataMatrix` with `anisotropicTwoScalePopCov`
satisfies `IsAnisotropicCovEnsemble` with spectral bounds `[1, 2]`. -/
theorem isAnisotropicCovEnsemble_rademacher_twoScale :
    IsAnisotropicCovEnsemble rademacherDataMeasure (fun n ↦ n)
      anisotropicTwoScalePopCov rademacherDataMatrix 1 1 1 2 (fun _ ↦ 1) :=
  ⟨zero_lt_one, le_rfl, zero_lt_one, by norm_num, isSampleCovarianceDataEnsemble_rademacher,
    fun n hn ↦ ⟨by simp [div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))],
      by simp [div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))],
      posDef_anisotropicTwoScalePopCov n,
      fun i ↦ eigenvalues₀_anisotropicTwoScalePopCov_mem_Icc n i⟩⟩

/-- Negative witness: the zero data matrix fails `IsAnisotropicCovEnsemble` for every population
covariance sequence and parameter tuple. -/
theorem not_isAnisotropicCovEnsemble_zero_data
    (popCovSeq : ∀ n, Matrix (Fin n) (Fin n) ℂ) (γMin γMax σMin σMax : ℝ) (μ : ℕ → ℝ) :
    ¬ IsAnisotropicCovEnsemble rademacherDataMeasure (fun n ↦ n) popCovSeq
      (fun n (_ : Fin n × Fin n → ℝ) ↦ (0 : Matrix (Fin n) (Fin n) ℂ))
      γMin γMax σMin σMax μ :=
  fun h ↦ not_isSampleCovarianceDataEnsemble_zero μ h.2.2.2.2.1

end EnsemblePredicates

/-! ### Silverstein companion Stieltjes transform on `ℂ₊` and `(-∞, 0)` -/

section SilversteinCompanion

/-- Upper-half-plane Silverstein companion fixed-point predicate: `m ∈ ℂ₊` solving
`-m⁻¹ = z - n⁻¹ ∑_i t_i / (1 + t_i m)` for the eigenvalues `t_i` of `S`. -/
def IsSilversteinCompanionUHP {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z m : ℂ) : Prop :=
  0 < m.im ∧ -m⁻¹ = z - ((n : ℂ)⁻¹) * ∑ i,
    ((hS.isHermitian.eigenvalues₀ i : ℂ) / (1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * m))

/-- Definitional expansion of `ProbabilityTheory.IsSilversteinCompanionUHP`. -/
theorem isSilversteinCompanionUHP_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z m : ℂ) :
    IsSilversteinCompanionUHP n hS z m ↔ 0 < m.im ∧ -m⁻¹ = z - ((n : ℂ)⁻¹) * ∑ i,
      ((hS.isHermitian.eigenvalues₀ i : ℂ) / (1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * m)) :=
  Iff.rfl

/-- Negative witness: no point `m` with `m.im ≤ 0` satisfies `IsSilversteinCompanionUHP`. -/
theorem not_isSilversteinCompanionUHP_of_im_nonpos {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z : ℂ) {m : ℂ} (hm : m.im ≤ 0) :
    ¬ IsSilversteinCompanionUHP n hS z m :=
  fun h ↦ not_lt_of_ge hm h.1

private def hypRatio (u v : ℂ) : ℝ := ‖u - v‖ / Real.sqrt (u.im * v.im)

private lemma im_neg_inv_eq (u : ℂ) : (-u⁻¹).im = u.im / ‖u‖ ^ 2 := by
  rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring

private lemma im_neg_inv_pos {u : ℂ} (hu : 0 < u.im) : 0 < (-u⁻¹).im := by
  rw [im_neg_inv_eq]
  exact div_pos hu (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hu))

private lemma hypRatio_neg_inv {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    hypRatio (-u⁻¹) (-v⁻¹) = hypRatio u v := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  rw [hypRatio, hypRatio, show (-u⁻¹) - (-v⁻¹) = (u - v) / (u * v) by field_simp [hu0, hv0]; ring,
    norm_div, norm_mul, im_neg_inv_eq, im_neg_inv_eq, div_mul_div_comm, ← mul_pow,
    Real.sqrt_div (mul_nonneg hu.le hv.le), Real.sqrt_sq (by positivity)]
  have hnu : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0)
  field_simp [hnu]

private lemma hypRatio_mul_ofReal {u v : ℂ} {c : ℝ} (hc : 0 < c) :
    hypRatio ((c : ℂ) * u) ((c : ℂ) * v) = hypRatio u v := by
  rw [hypRatio, hypRatio, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    zero_mul, add_zero, show c * u.im * (c * v.im) = c ^ 2 * (u.im * v.im) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]; field_simp [hc.ne']

private lemma hypRatio_add_le {u₁ v₁ u₂ v₂ : ℂ}
    (hu₁ : 0 < u₁.im) (hv₁ : 0 < v₁.im) (hu₂ : 0 < u₂.im) (hv₂ : 0 < v₂.im) :
    hypRatio (u₁ + u₂) (v₁ + v₂) ≤ max (hypRatio u₁ v₁) (hypRatio u₂ v₂) := by
  set M := max (hypRatio u₁ v₁) (hypRatio u₂ v₂)
  have hM : 0 ≤ M := (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  have h1 : ‖u₁ - v₁‖ ≤ M * Real.sqrt (u₁.im * v₁.im) :=
    (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hu₁ hv₁))).mp (le_max_left _ _)
  have h2 : ‖u₂ - v₂‖ ≤ M * Real.sqrt (u₂.im * v₂.im) :=
    (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hu₂ hv₂))).mp (le_max_right _ _)
  have hcs : Real.sqrt (u₁.im * v₁.im) + Real.sqrt (u₂.im * v₂.im) ≤
      Real.sqrt ((u₁.im + u₂.im) * (v₁.im + v₂.im)) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hmul : Real.sqrt (u₁.im * v₁.im) * Real.sqrt (u₂.im * v₂.im) =
        Real.sqrt (u₁.im * v₂.im) * Real.sqrt (u₂.im * v₁.im) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    nlinarith [sq_nonneg (Real.sqrt (u₁.im * v₂.im) - Real.sqrt (u₂.im * v₁.im)),
      Real.sq_sqrt (mul_nonneg hu₁.le hv₂.le), Real.sq_sqrt (mul_nonneg hu₂.le hv₁.le)]
  rw [hypRatio, Complex.add_im, Complex.add_im,
    div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos (add_pos hu₁ hu₂) (add_pos hv₁ hv₂)))]
  calc ‖(u₁ + u₂) - (v₁ + v₂)‖ = ‖(u₁ - v₁) + (u₂ - v₂)‖ := by congr 1; ring
    _ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := norm_add_le _ _
    _ ≤ M * (Real.sqrt (u₁.im * v₁.im) + Real.sqrt (u₂.im * v₂.im)) := by linarith
    _ ≤ M * Real.sqrt ((u₁.im + u₂.im) * (v₁.im + v₂.im)) := mul_le_mul_of_nonneg_left hcs hM

private lemma hypRatio_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℂ) {B : ℝ}
    (hf : ∀ i ∈ s, 0 < (f i).im) (hg : ∀ i ∈ s, 0 < (g i).im)
    (hle : ∀ i ∈ s, hypRatio (f i) (g i) ≤ B) : hypRatio (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hle a (Finset.mem_singleton_self a)
    · have htf : 0 < (∑ i ∈ t, f i).im :=
        Complex.im_sum t f ▸ Finset.sum_pos (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ht
      have htg : 0 < (∑ i ∈ t, g i).im :=
        Complex.im_sum t g ▸ Finset.sum_pos (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) ht
      exact (hypRatio_add_le (hf a (Finset.mem_insert_self a t))
        (hg a (Finset.mem_insert_self a t)) htf htg).trans
        (max_le (hle a (Finset.mem_insert_self a t))
          (ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))))

private lemma hypRatio_add_const_le {z w₁ w₂ : ℂ} {M : ℝ} (hz : 0 < z.im)
    (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) (hM₁ : w₁.im ≤ M) (hM₂ : w₂.im ≤ M) :
    hypRatio (z + w₁) (z + w₂) ≤ (M / (z.im + M)) * hypRatio w₁ w₂ := by
  have hM : 0 < M := hw₁.trans_le hM₁
  have hfac₁ : w₁.im / (z.im + w₁.im) ≤ M / (z.im + M) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hfac₂ : w₂.im / (z.im + w₂.im) ≤ M / (z.im + M) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hsq : Real.sqrt ((w₁.im / (z.im + w₁.im)) * (w₂.im / (z.im + w₂.im))) ≤ M / (z.im + M) :=
    (Real.sqrt_le_sqrt (mul_le_mul hfac₁ hfac₂ (by positivity) (by positivity))).trans
      (by rw [← sq, Real.sqrt_sq (by positivity)])
  have heq : hypRatio (z + w₁) (z + w₂) =
      Real.sqrt ((w₁.im / (z.im + w₁.im)) * (w₂.im / (z.im + w₂.im))) * hypRatio w₁ w₂ := by
    rw [hypRatio, hypRatio, show (z + w₁) - (z + w₂) = w₁ - w₂ by ring,
      Complex.add_im, Complex.add_im, div_mul_div_comm, Real.sqrt_div (mul_nonneg hw₁.le hw₂.le)]
    have hsw : Real.sqrt (w₁.im * w₂.im) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hw₁ hw₂)).ne'
    have hsz : Real.sqrt ((z.im + w₁.im) * (z.im + w₂.im)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))).ne'
    field_simp [hsw, hsz]
  exact heq ▸ mul_le_mul_of_nonneg_right hsq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

private lemma norm_div_one_add_mul_le {t : ℝ} (ht : 0 ≤ t) {z m : ℂ} (hz : 0 < z.im)
    (hm : z.im * ‖m‖ ^ 2 ≤ m.im) : ‖(t : ℂ) / (1 + (t : ℂ) * m)‖ ≤ 2 * t + 4 * t ^ 2 / z.im := by
  by_cases htm : t * ‖m‖ ≤ 1 / 2
  · have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * m‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(t : ℂ) * m)
      simp only [norm_one, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at htri
      rw [show (1 : ℂ) - -(t : ℂ) * m = 1 + (t : ℂ) * m by ring] at htri; linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (div_le_div_of_nonneg_left ht (by norm_num) hden).trans
      (by linarith [show (0 : ℝ) ≤ 4 * t ^ 2 / z.im by positivity])
  · push Not at htm
    have hm_pos : 0 < ‖m‖ := by nlinarith
    have ht_pos : 0 < t := by nlinarith
    have him_pos : 0 < m.im := lt_of_lt_of_le (by positivity) hm
    have hden_ge : t * m.im ≤ ‖1 + (t : ℂ) * m‖ := by
      have habs := Complex.abs_im_le_norm (1 + (t : ℂ) * m)
      rwa [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, abs_of_pos (mul_pos ht_pos him_pos)] at habs
    have hmul_den : z.im / 4 ≤ t * ‖1 + (t : ℂ) * m‖ := by
      have hsq : (1 / 4 : ℝ) < (t * ‖m‖) ^ 2 := by nlinarith
      have h1 : z.im * (t * ‖m‖) ^ 2 ≤ t * (t * m.im) := by
        linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
      nlinarith [mul_le_mul_of_nonneg_left hden_ge ht_pos.le]
    have hden_pos : 0 < ‖1 + (t : ℂ) * m‖ := lt_of_lt_of_le (mul_pos ht_pos him_pos) hden_ge
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht]
    calc t / ‖1 + (t : ℂ) * m‖ = t ^ 2 / (t * ‖1 + (t : ℂ) * m‖) := by
          field_simp [ht_pos.ne', hden_pos.ne']
      _ ≤ t ^ 2 / (z.im / 4) := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hmul_den
      _ = 4 * t ^ 2 / z.im := by ring
      _ ≤ 2 * t + 4 * t ^ 2 / z.im := by linarith

private lemma im_neg_div_one_add_mul_eq {t : ℝ} (ht : 0 ≤ t) (m : ℂ) :
    (-((t : ℂ) / (1 + (t : ℂ) * m))).im = t ^ 2 * m.im / ‖1 + (t : ℂ) * m‖ ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have h1 : -((t : ℂ) / (1 + (t : ℂ) * m)) = -((t : ℂ)⁻¹ + m)⁻¹ := by
      rw [show (t : ℂ)⁻¹ + m = (t : ℂ)⁻¹ * (1 + (t : ℂ) * m) by field_simp [htC],
        mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rw [h1, im_neg_inv_eq, show (t : ℂ)⁻¹ + m = (1 + (t : ℂ) * m) / (t : ℂ) by field_simp [htC],
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, div_pow, Complex.div_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.add_im, Complex.one_im,
      zero_add, Complex.mul_im, zero_mul, add_zero, Complex.normSq_ofReal]
    field_simp [ht_pos.ne']; ring

/-- **Existence and uniqueness of the Silverstein companion Stieltjes transform on `ℂ₊`.**
Proved under standard Lean axioms via hyperbolic-ratio contraction on an invariant compact subset
of `ℂ₊`. -/
theorem existsUnique_silversteinCompanion_uhp {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    ∃! m : ℂ, IsSilversteinCompanionUHP n hS z m := by
  classical
  let t := hS.isHermitian.eigenvalues₀
  have ht : ∀ i, 0 ≤ t i := hS.eigenvalues₀_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : ℂ → ℂ := fun m ↦ -(((n : ℂ)⁻¹) * ∑ i, (t i : ℂ) / (1 + (t i : ℂ) * m))
  let T : ℂ → ℂ := fun m ↦ -(z + w m)⁻¹
  let spos := Finset.univ.filter fun i ↦ 0 < t i
  have hw_eq_pos (m : ℂ) : w m = (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ i ∈ spos, -(((t i : ℝ)⁻¹ : ℂ) + m)⁻¹ := by
    dsimp only [w]
    rw [← mul_neg, ← Finset.sum_neg_distrib, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    congr 1; rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < t i) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have htiC : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2.ne'
      rw [show (t i : ℂ)⁻¹ + m = (t i : ℂ)⁻¹ * (1 + (t i : ℂ) * m) by field_simp [htiC],
        mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    · intro i _ hni; simp [le_antisymm (not_lt.mp (by simpa [spos] using hni)) (ht i)]
  have hw_im_nonneg {m : ℂ} (hm : 0 < m.im) : 0 ≤ (w m).im := by
    dsimp only [w]
    rw [← mul_neg, ← Finset.sum_neg_distrib, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ by rw [im_neg_div_one_add_mul_eq (ht i) m]; positivity)
  have hS_im_ge {m : ℂ} (hm : 0 < m.im) : z.im ≤ (z + w m).im := by
    rw [Complex.add_im]; linarith [hw_im_nonneg hm]
  have hT_im_pos {m : ℂ} (hm : 0 < m.im) : 0 < (T m).im :=
    im_neg_inv_pos (hz.trans_le (hS_im_ge hm))
  have hT_disk {m : ℂ} (hm : 0 < m.im) : z.im * ‖T m‖ ^ 2 ≤ (T m).im := by
    dsimp only [T]; rw [im_neg_inv_eq, norm_neg, norm_inv, inv_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hS_im_ge hm) (by positivity)
  have hT_norm {m : ℂ} (hm : 0 < m.im) : ‖T m‖ ≤ z.im⁻¹ := by
    dsimp only [T]; rw [norm_neg, norm_inv]
    exact inv_anti₀ hz ((hS_im_ge hm).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  have hiff (m : ℂ) : IsSilversteinCompanionUHP n hS z m ↔ 0 < m.im ∧ T m = m := by
    rw [isSilversteinCompanionUHP_def]
    refine ⟨fun ⟨hm, heq⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hfix⟩ ↦ ⟨hm, ?_⟩⟩
    · dsimp only [T, w]
      rw [show z + -((n : ℂ)⁻¹ * ∑ i, (t i : ℂ) / (1 + (t i : ℂ) * m)) = -m⁻¹ by
        simpa [sub_eq_add_neg] using heq.symm, inv_neg, neg_neg, inv_inv]
    · have hinv := congrArg (fun u : ℂ ↦ -u⁻¹) hfix
      dsimp only [T, w] at hinv; simpa [sub_eq_add_neg, inv_neg, neg_neg, inv_inv] using hinv.symm
  have hq_step {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) {M : ℝ}
      (hMu : (w u).im ≤ M) (hMv : (w v).im ≤ M) (hM : 0 ≤ M) :
      hypRatio (T u) (T v) ≤ (M / (z.im + M)) * hypRatio u v := by
    dsimp only [T]; rw [hypRatio_neg_inv (hz.trans_le (hS_im_ge hu)) (hz.trans_le (hS_im_ge hv))]
    rcases spos.eq_empty_or_nonempty with hemp | hne
    · rw [hw_eq_pos, hw_eq_pos, hemp]
      simp only [Finset.sum_empty, mul_zero, add_zero, hypRatio, sub_self, norm_zero, zero_div]
      positivity
    · have hterm_im (i : Fin (Fintype.card (Fin p))) (_ : i ∈ spos) (x : ℂ) (hx : 0 < x.im) :
          0 < (-(((t i : ℝ)⁻¹ : ℂ) + x)⁻¹).im := im_neg_inv_pos (by simpa using hx)
      have hw_pos (x : ℂ) (hx : 0 < x.im) : 0 < (w x).im := by
        rw [hw_eq_pos, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum]
        exact mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun i hi ↦ hterm_im i hi x hx) hne)
      refine (hypRatio_add_const_le hz (hw_pos u hu) (hw_pos v hv) hMu hMv).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hw_eq_pos u, hw_eq_pos v, hypRatio_mul_ofReal (inv_pos.mpr hn_pos)]
      refine hypRatio_sum_le spos hne _ _ (fun i hi ↦ hterm_im i hi u hu)
        (fun i hi ↦ hterm_im i hi v hv) fun i _ ↦ ?_
      rw [hypRatio_neg_inv (by simpa using hu) (by simpa using hv)]; simp [hypRatio]
  let M : ℝ := (n : ℝ)⁻¹ * ∑ i, (2 * t i + 4 * t i ^ 2 / z.im)
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ by have := ht i; positivity)
  have hw_norm_le {m : ℂ} (hm : z.im * ‖m‖ ^ 2 ≤ m.im) : ‖w m‖ ≤ M := by
    dsimp only [w, M]; rw [norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ norm_div_one_add_mul_le (ht i) hz hm)) (by positivity)
  let a : ℝ := z.im / (‖z‖ + M) ^ 2
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hz
  have ha_pos : 0 < a := div_pos hz (sq_pos_of_pos (by linarith))
  let K : Set ℂ := {m : ℂ | z.im * ‖m‖ ^ 2 ≤ m.im ∧ a ≤ m.im ∧ ‖m‖ ≤ z.im⁻¹}
  have hT_maps {m : ℂ} (hm : 0 < m.im) (hdisk : z.im * ‖m‖ ^ 2 ≤ m.im) : T m ∈ K := by
    have hS_norm : ‖z + w m‖ ≤ ‖z‖ + M := by linarith [norm_add_le z (w m), hw_norm_le hdisk]
    have hS_pos : 0 < ‖z + w m‖ :=
      (hz.trans_le (hS_im_ge hm)).trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    refine ⟨hT_disk hm, ?_, hT_norm hm⟩
    dsimp only [T, a]; rw [im_neg_inv_eq]
    exact (div_le_div_of_nonneg_left hz.le (sq_pos_of_pos hS_pos)
      (pow_le_pow_left₀ hS_pos.le hS_norm 2)).trans
      (div_le_div_of_nonneg_right (hS_im_ge hm) (sq_nonneg _))
  let seq : ℕ → ℂ := fun k ↦ T^[k] (T (T Complex.I))
  have hseq_mem (k : ℕ) : seq k ∈ K := by
    induction k with
    | zero => exact hT_maps (hT_im_pos (by simp)) (hT_disk (by simp))
    | succ k ih =>
      simpa only [seq, Function.iterate_succ_apply'] using hT_maps (ha_pos.trans_le ih.2.1) ih.1
  let θ : ℝ := M / (z.im + M)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_iter (k : ℕ) : hypRatio (seq (k + 1)) (seq k) ≤ θ ^ k * hypRatio (seq 1) (seq 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hseq_mem (k + 1); have h0 := hseq_mem k
      calc hypRatio (seq (k + 2)) (seq (k + 1))
          = hypRatio (T (seq (k + 1))) (T (seq k)) := by
            simp only [seq, Function.iterate_succ_apply']
        _ ≤ θ * hypRatio (seq (k + 1)) (seq k) := hq_step (ha_pos.trans_le h1.2.1)
              (ha_pos.trans_le h0.2.1) ((Complex.im_le_norm _).trans (hw_norm_le h1.1))
              ((Complex.im_le_norm _).trans (hw_norm_le h0.1)) hM_nn
        _ ≤ θ * (θ ^ k * hypRatio (seq 1) (seq 0)) := mul_le_mul_of_nonneg_left ih hθ_nn
        _ = θ ^ (k + 1) * hypRatio (seq 1) (seq 0) := by ring
  have hdist (k : ℕ) :
      dist (seq k) (seq (k + 1)) ≤ (z.im⁻¹ * hypRatio (seq 1) (seq 0)) * θ ^ k := by
    rw [dist_comm, dist_eq_norm]
    have h1 := hseq_mem (k + 1); have h0 := hseq_mem k
    have hprod_le : Real.sqrt ((seq (k + 1)).im * (seq k).im) ≤ z.im⁻¹ :=
      (Real.sqrt_le_sqrt (mul_le_mul ((Complex.im_le_norm _).trans h1.2.2)
        ((Complex.im_le_norm _).trans h0.2.2) (ha_pos.trans_le h0.2.1).le (by positivity))).trans
        (by rw [← sq, Real.sqrt_sq (by positivity)])
    have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr
      (mul_pos (ha_pos.trans_le h1.2.1) (ha_pos.trans_le h0.2.1)))).mp (hq_iter k)
    calc ‖seq (k + 1) - seq k‖
        ≤ θ ^ k * hypRatio (seq 1) (seq 0) * Real.sqrt ((seq (k + 1)).im * (seq k).im) := hmul
      _ ≤ θ ^ k * hypRatio (seq 1) (seq 0) * z.im⁻¹ := mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg (pow_nonneg hθ_nn k) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
      _ = (z.im⁻¹ * hypRatio (seq 1) (seq 0)) * θ ^ k := by ring
  obtain ⟨m, hm_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ _ hθ_lt hdist)
  have hK_closed : IsClosed K := (isClosed_le (by fun_prop) Complex.continuous_im).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const))
  have hm_pos : 0 < m.im :=
    ha_pos.trans_le (hK_closed.mem_of_tendsto hm_lim (Eventually.of_forall hseq_mem)).2.1
  have hT_cont : ContinuousAt T m := by
    have hw_cont : ContinuousAt w m :=
      (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          fun h0 ↦ by
            dsimp at h0; rcases (ht i).eq_or_lt with hti0 | hti_pos
            · rw [← hti0] at h0; simp at h0
            · have him := congrArg Complex.im h0
              simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
              nlinarith)).neg
    have hS_ne : z + w m ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp only [Complex.zero_im] at him
      linarith [hS_im_ge hm_pos]
    exact ((continuousAt_const.add hw_cont).inv₀ hS_ne).neg
  have hT_fix : T m = m := tendsto_nhds_unique (hT_cont.tendsto.comp hm_lim)
    (by simpa only [Function.comp_def, seq, Function.iterate_succ_apply'] using
      (tendsto_add_atTop_iff_nat 1).mpr hm_lim)
  refine ⟨m, (hiff m).mpr ⟨hm_pos, hT_fix⟩, fun m' hm' ↦ ?_⟩
  obtain ⟨hm'_pos, hm'_fix⟩ := (hiff m').mp hm'
  set M' := max (w m').im (w m).im
  have hM'_nn : 0 ≤ M' := (hw_im_nonneg hm'_pos).trans (le_max_left _ _)
  have hcontr := hq_step hm'_pos hm_pos (le_max_left _ _) (le_max_right _ _) hM'_nn
  rw [hm'_fix, hT_fix] at hcontr
  have hlt : M' / (z.im + M') < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_nn : 0 ≤ hypRatio m' m :=
    div_nonneg (norm_nonneg (m' - m)) (Real.sqrt_nonneg (m'.im * m.im))
  have hq0 : hypRatio m' m = 0 := by nlinarith
  rw [hypRatio, div_eq_zero_iff] at hq0
  exact hq0.elim (fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp h))
    (fun h ↦ absurd h (Real.sqrt_pos.mpr (mul_pos hm'_pos hm_pos)).ne')

/-- **Existence and uniqueness of the positive real Silverstein companion transform at `z = -λ`
(`λ > 0`).** Proved under standard Lean axioms via the intermediate value theorem and strict
monotonicity. -/
theorem existsUnique_silversteinCompanion_negReal {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∃! m : ℝ, 0 < m ∧ m⁻¹ = lam + (n : ℝ)⁻¹ * ∑ i,
      hS.isHermitian.eigenvalues₀ i / (1 + hS.isHermitian.eigenvalues₀ i * m) := by
  let t := hS.isHermitian.eigenvalues₀
  have ht : ∀ i, 0 ≤ t i := hS.eigenvalues₀_nonneg
  let g : ℝ → ℝ := fun x ↦ lam * x + (n : ℝ)⁻¹ * ∑ i, (t i * x) / (1 + t i * x)
  have hbal (x : ℝ) (hx : 0 < x) :
      (x⁻¹ = lam + (n : ℝ)⁻¹ * ∑ i, t i / (1 + t i * x) ↔ g x = 1) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := congrArg (· * x) h
      rw [inv_mul_cancel₀ hx.ne', add_mul, mul_assoc, Finset.sum_mul] at hm
      simpa only [g, div_mul_eq_mul_div] using hm.symm
    · have hm := congrArg (· * x⁻¹) h
      rw [one_mul, add_mul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one, mul_assoc,
        Finset.sum_mul] at hm
      have hsum : ∑ i, t i * x / (1 + t i * x) * x⁻¹ = ∑ i, t i / (1 + t i * x) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hd : 0 < 1 + t i * x := by have := ht i; positivity
          field_simp [hx.ne', hd.ne']
      exact (hsum ▸ hm).symm
  have hg_cont : ContinuousOn g (Icc 0 lam⁻¹) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ ↦ (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx ↦ by linarith [mul_nonneg (ht i) hx.1]))
  have hg1 : 1 ≤ g lam⁻¹ := by
    dsimp only [g]; rw [mul_inv_cancel₀ hlam.ne']
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ by have := ht i; positivity))
  obtain ⟨m, hm_Icc, hgm⟩ :=
    intermediate_value_Icc (inv_nonneg.mpr hlam.le) hg_cont ⟨by simp [g], hg1⟩
  have hm_pos : 0 < m :=
    lt_of_le_of_ne hm_Icc.1 fun h0 ↦ by rw [← h0] at hgm; simp [g] at hgm
  have hg_strict : StrictMonoOn g (Ioi 0) := fun a ha b hb hab ↦ by
    have hsum_le : ∑ i, (t i * a) / (1 + t i * a) ≤ ∑ i, (t i * b) / (1 + t i * b) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hti := ht i; have ha0 : 0 < a := ha; have hb0 : 0 < b := hb
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (n : ℝ)⁻¹)
    dsimp only [g]; nlinarith
  exact ⟨m, ⟨hm_pos, (hbal m hm_pos).mpr hgm⟩, fun m' ⟨hm'_pos, hm'_eq⟩ ↦
    hg_strict.injOn hm'_pos hm_pos (((hbal m' hm'_pos).mp hm'_eq).trans hgm.symm)⟩

/-- Totalized Silverstein companion Stieltjes transform `m_{fc,n}(z)`. -/
def silversteinCompanionTransform {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z : ℂ) : ℂ := by
  classical exact
    if hz : 0 < z.im then
      if h : ∃ m : ℂ, IsSilversteinCompanionUHP n hS z m then Classical.choose h else 0
    else if hz_neg : z.im = 0 ∧ z.re < 0 then
      if h' : ∃ m : ℝ, 0 < m ∧ m⁻¹ = -z.re + (n : ℝ)⁻¹ * ∑ i,
          hS.isHermitian.eigenvalues₀ i / (1 + hS.isHermitian.eigenvalues₀ i * m) then
        ((Classical.choose h' : ℝ) : ℂ)
      else 0
    else 0

/-- At `z = 0`, `silversteinCompanionTransform` evaluates to `0`. -/
@[simp, grind =] theorem silversteinCompanionTransform_zero {p : ℕ} (n : ℕ)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) :
    silversteinCompanionTransform n hS 0 = 0 := by simp [silversteinCompanionTransform]

/-- On `ℂ₊`, `silversteinCompanionTransform` satisfies `IsSilversteinCompanionUHP`. -/
theorem isSilversteinCompanionUHP_silversteinCompanionTransform {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    IsSilversteinCompanionUHP n hS z (silversteinCompanionTransform n hS z) := by
  obtain ⟨m, hm, -⟩ := existsUnique_silversteinCompanion_uhp hn hS hz
  have hex : ∃ m : ℂ, IsSilversteinCompanionUHP n hS z m := ⟨m, hm⟩
  rw [show silversteinCompanionTransform n hS z = Classical.choose hex by
    simp only [silversteinCompanionTransform, hz, hex, ↓reduceDIte]]
  exact Classical.choose_spec hex

/-- Uniqueness of `silversteinCompanionTransform` on `ℂ₊`. -/
theorem eq_silversteinCompanionTransform_of_uhp {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z m : ℂ} (hz : 0 < z.im)
    (hm : IsSilversteinCompanionUHP n hS z m) : m = silversteinCompanionTransform n hS z := by
  obtain ⟨_, -, huniq⟩ := existsUnique_silversteinCompanion_uhp hn hS hz
  exact (huniq m hm).trans
    (huniq _ (isSilversteinCompanionUHP_silversteinCompanionTransform hn hS hz)).symm

/-- Deterministic anisotropic resolvent surrogate `Π_n(z) = -z⁻¹ (I_p + m_{fc,n}(z) Σ)⁻¹`. -/
def anisotropicResolventSurrogate {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (-z⁻¹) • (1 + silversteinCompanionTransform n hS z • S)⁻¹

/-- Definitional expansion of `ProbabilityTheory.anisotropicResolventSurrogate`. -/
theorem anisotropicResolventSurrogate_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (z : ℂ) : anisotropicResolventSurrogate n hS z =
      (-z⁻¹) • (1 + silversteinCompanionTransform n hS z • S)⁻¹ := (rfl)

/-- Effective Silverstein ridge regularization scale `κ_n(λ) = m_{fc,n}(-λ)⁻¹`. -/
def silversteinRidgeScale {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) : ℝ :=
  (silversteinCompanionTransform n hS (-(lam : ℂ))).re⁻¹

/-- Definitional expansion of `ProbabilityTheory.silversteinRidgeScale`. -/
theorem silversteinRidgeScale_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) :
    silversteinRidgeScale n hS lam = (silversteinCompanionTransform n hS (-(lam : ℂ))).re⁻¹ :=
  (rfl)

/-- At `λ = 0`, `silversteinRidgeScale` vanishes. -/
@[simp, grind =] theorem silversteinRidgeScale_zero {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) : silversteinRidgeScale n hS 0 = 0 := by simp [silversteinRidgeScale_def]

/-- Deterministic Silverstein master resolvent `M_n(λ) = (Σ + κ_n(λ) I_p)⁻¹`. -/
def silversteinMasterResolvent {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  (S + (silversteinRidgeScale n hS lam : ℂ) • 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.silversteinMasterResolvent`. -/
theorem silversteinMasterResolvent_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) :
    silversteinMasterResolvent n hS lam = (S + (silversteinRidgeScale n hS lam : ℂ) • 1)⁻¹ := (rfl)

/-- Deterministic ridge resolvent surrogate `R̄_n(λ) = (κ_n(λ) / λ) M_n(λ)`. -/
def anisotropicRidgeSurrogate {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  ((silversteinRidgeScale n hS lam / lam : ℝ) : ℂ) • silversteinMasterResolvent n hS lam

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeSurrogate`. -/
theorem anisotropicRidgeSurrogate_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) : anisotropicRidgeSurrogate n hS lam =
      ((silversteinRidgeScale n hS lam / lam : ℝ) : ℂ) • silversteinMasterResolvent n hS lam :=
  (rfl)

/-- At `λ = 0`, `anisotropicRidgeSurrogate` vanishes. -/
@[simp, grind =] theorem anisotropicRidgeSurrogate_zero {p : ℕ} (n : ℕ)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) :
    anisotropicRidgeSurrogate n hS 0 = 0 := by simp [anisotropicRidgeSurrogate_def]

private lemma trace_mul_inv_add_smul_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (S * (S + (κ : ℂ) • 1)⁻¹).trace =
      ((∑ i, hS.isHermitian.eigenvalues₀ i / (hS.isHermitian.eigenvalues₀ i + κ) : ℝ) : ℂ) := by
  set U := hS.isHermitian.eigenvectorUnitary; set d := hS.isHermitian.eigenvalues
  have hspec : S = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ d)) :=
    hS.isHermitian.spectral_theorem
  rw [hS.inv_add_smul_one_eq_conj_diagonal hκ]
  conv_lhs => arg 1; arg 1; rw [hspec]
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem U.property, Matrix.one_mul,
      Matrix.trace_diagonal]
  simp_rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← div_eq_mul_inv]
  rw [← sum_eigenvalues₀_eq_sum_eigenvalues hS.isHermitian (fun x ↦ (x : ℂ) / ((x : ℂ) + κ))]
  push_cast; rfl

private lemma silversteinCompanionTransform_negReal_spec {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∃ m : ℝ, 0 < m ∧ silversteinCompanionTransform n hS (-(lam : ℂ)) = (m : ℂ) ∧
      silversteinRidgeScale n hS lam = m⁻¹ ∧ m⁻¹ = lam + (n : ℝ)⁻¹ * ∑ i,
        hS.isHermitian.eigenvalues₀ i / (1 + hS.isHermitian.eigenvalues₀ i * m) := by
  obtain ⟨m₀, hm₀, -⟩ := existsUnique_silversteinCompanion_negReal hn hS hlam
  have hex : ∃ m : ℝ, 0 < m ∧ m⁻¹ = lam + (n : ℝ)⁻¹ * ∑ i,
      hS.isHermitian.eigenvalues₀ i / (1 + hS.isHermitian.eigenvalues₀ i * m) := ⟨m₀, hm₀⟩
  have hval : silversteinCompanionTransform n hS (-(lam : ℂ)) =
      ((Classical.choose hex : ℝ) : ℂ) := by
    simp only [silversteinCompanionTransform, Complex.neg_im, Complex.ofReal_im, neg_zero,
      lt_self_iff_false, Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff, hlam, neg_neg,
      hex, and_self, ↓reduceDIte]
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, hval,
    by simp [silversteinRidgeScale_def, hval], (Classical.choose_spec hex).2⟩

/-- For `n ≥ 1`, `S.PosSemidef`, and `λ > 0`, the Silverstein ridge scale `κ_n(λ)` is positive. -/
theorem silversteinRidgeScale_pos {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) : 0 < silversteinRidgeScale n hS lam := by
  obtain ⟨m, hm, -, hκ, -⟩ := silversteinCompanionTransform_negReal_spec hn hS hlam
  exact hκ ▸ inv_pos.mpr hm

/-- Spectral trace formula `Tr(Σ M_n(λ)) = ∑_i t_i / (t_i + κ_n(λ))`. -/
theorem trace_mul_silversteinMasterResolvent {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (S * silversteinMasterResolvent n hS lam).trace =
      ((∑ i, hS.isHermitian.eigenvalues₀ i /
        (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam) : ℝ) : ℂ) := by
  rw [silversteinMasterResolvent_def]
  exact trace_mul_inv_add_smul_one hS (silversteinRidgeScale_pos hn hS hlam)

/-- Self-consistent fixed-point trace identity for the effective ridge scale:
`κ_n(λ) = λ + (κ_n(λ) / n) Re Tr(Σ M_n(λ))`. -/
theorem silversteinRidgeScale_fixedPoint {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    silversteinRidgeScale n hS lam = lam + (silversteinRidgeScale n hS lam / n) *
        (S * silversteinMasterResolvent n hS lam).trace.re := by
  obtain ⟨m, hm, -, hκ_eq, heq_m⟩ := silversteinCompanionTransform_negReal_spec hn hS hlam
  set κ := silversteinRidgeScale n hS lam
  have hκ_pos : 0 < κ := hκ_eq ▸ inv_pos.mpr hm
  have hm_inv : m = κ⁻¹ := by rw [hκ_eq, inv_inv]
  have htr : (S * silversteinMasterResolvent n hS lam).trace.re =
      ∑ i, hS.isHermitian.eigenvalues₀ i / (hS.isHermitian.eigenvalues₀ i + κ) := by
    rw [trace_mul_silversteinMasterResolvent hn hS hlam, Complex.ofReal_re]
  rw [htr, div_eq_mul_inv, mul_comm κ, mul_assoc, Finset.mul_sum]
  conv_lhs => rw [hκ_eq, heq_m]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hti := hS.eigenvalues₀_nonneg i
  have hd1 : 0 < 1 + hS.isHermitian.eigenvalues₀ i * m := by positivity
  have hd2 : 0 < hS.isHermitian.eigenvalues₀ i + κ := by positivity
  rw [hm_inv]; field_simp [hκ_pos.ne', hd1.ne', hd2.ne']; ring

/-- Evaluation identity: for `n ≥ 1` and `λ > 0`, `anisotropicRidgeSurrogate n hS λ` coincides
with `anisotropicResolventSurrogate n hS (-λ)`. -/
theorem anisotropicRidgeSurrogate_eq {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    anisotropicRidgeSurrogate n hS lam = anisotropicResolventSurrogate n hS (-(lam : ℂ)) := by
  obtain ⟨m, hm, hval, hκ_eq, -⟩ := silversteinCompanionTransform_negReal_spec hn hS hlam
  set κ := silversteinRidgeScale n hS lam
  have hκ_pos : 0 < κ := hκ_eq ▸ inv_pos.mpr hm
  have hm_c : (m : ℂ) = (κ : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, hκ_eq, inv_inv]
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hinv_smul : ((1 : Matrix (Fin p) (Fin p) ℂ) + (κ : ℂ)⁻¹ • S)⁻¹ =
      (κ : ℂ) • (S + (κ : ℂ) • 1)⁻¹ := by
    rw [show (1 : Matrix (Fin p) (Fin p) ℂ) + (κ : ℂ)⁻¹ • S = (κ : ℂ)⁻¹ • (S + (κ : ℂ) • 1) by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hκC, one_smul, add_comm]]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hκC, one_smul]
    exact Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hS.isUnit_add_smul_one hκ_pos))
  rw [anisotropicResolventSurrogate_def, anisotropicRidgeSurrogate_def,
    silversteinMasterResolvent_def, hval, hm_c, hinv_smul, smul_smul]
  dsimp only [κ]; congr 1; push_cast; field_simp [hlamC]

/-- **Isotropic `Σ = I_p` Marchenko–Pastur check.** For `Σ = 1` and `z ∈ ℂ₊`, the Silverstein
companion transform equals `γ m_{MP_γ}(z) - (1 - γ) z⁻¹` with `γ = p / n`. -/
theorem silversteinCompanionTransform_one_eq_marchenkoPastur {p n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : 0 < z.im) :
    silversteinCompanionTransform n (Matrix.PosSemidef.one (n := Fin p) (R := ℂ)) z =
      ((p : ℂ) / n) *
        resolventTransform (TauCeti.Probability.marchenkoPastur ⟨(p : ℝ) / n, by positivity⟩) z -
      (1 - (p : ℂ) / n) * z⁻¹ := by
  let y : ℝ≥0 := ⟨(p : ℝ) / n, by positivity⟩
  set m := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
  have hyC : ((y : ℝ) : ℂ) = (p : ℂ) / n := by
    rw [show (y : ℝ) = (p : ℝ) / n from rfl]; push_cast; rfl
  have hz_not : z ∉ ((↑) : ℝ → ℂ) '' (TauCeti.Probability.marchenkoPastur y).support := by
    rintro ⟨x, -, rfl⟩; simp at hz
  have hq : (y : ℂ) * z * m ^ 2 + (z + (y : ℂ) - 1) * m + 1 = 0 := by
    simpa [sq] using TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero hz_not
  have hzm_im : 0 < (z * m).im :=
    TauCeti.Probability.im_mul_resolventTransform_marchenkoPastur_pos (y := y) hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0] at hzm_im; simp at hzm_im
  set mfc : ℂ := ((p : ℂ) / n) * m - (1 - (p : ℂ) / n) * z⁻¹
  have h1_add : 1 + mfc = -(z * m)⁻¹ := by
    dsimp only [mfc]; rw [← hyC]; field_simp [hz_ne, hm_ne]; linear_combination hq
  have hmfc_im : 0 < mfc.im := by
    have h := im_neg_inv_pos hzm_im
    rwa [← h1_add, Complex.add_im, Complex.one_im, zero_add] at h
  have hmfc_ne : mfc ≠ 0 := fun h0 ↦ by simp [h0] at hmfc_im
  refine (eq_silversteinCompanionTransform_of_uhp hn Matrix.PosSemidef.one hz ⟨hmfc_im, ?_⟩).symm
  simp_rw [show ∀ i, (Matrix.PosSemidef.one (n := Fin p) (R := ℂ)).isHermitian.eigenvalues₀ i = 1
      from eigenvalues₀_one_eq_one,
    Complex.ofReal_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : ℂ)⁻¹ * ((p : ℂ) * (1 / (1 + mfc))) = (y : ℂ) / (1 + mfc) by rw [hyC]; ring,
    h1_add, div_neg, div_inv_eq_mul, sub_neg_eq_add]
  apply mul_left_cancel₀ hmfc_ne
  rw [mul_neg, mul_inv_cancel₀ hmfc_ne, show mfc = -(z * m)⁻¹ - 1 by linear_combination h1_add]
  field_simp [hz_ne, hm_ne]; linear_combination hq

end SilversteinCompanion

end ProbabilityTheory
