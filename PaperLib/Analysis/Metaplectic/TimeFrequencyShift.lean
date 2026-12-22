/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Metaplectic.SchwartzKernel
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Phase-Space Geometry and Symmetric Time-Frequency Shifts

Phase-space coordinates on `EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`,
the standard symplectic form and its equivalence with `Matrix.symplecticGroup`, and symmetric
time-frequency shift operators `ρ(x, ω) = T_{x/2} M_ω T_{x/2}` acting compatibly on Schwartz
spaces `𝓢(E, ℂ)`, Lebesgue spaces `Lp ℂ p volume` (`1 ≤ p ≤ ∞`), and tempered distributions
`𝓢'(E, ℂ)`.

## Main declarations

- Phase space & symplectic form (`Metaplectic`): `phaseSpaceEquiv`, `phaseSpacePos`,
  `phaseSpaceFreq`, `phaseSpaceMk`, `stdSymplecticMatrix`, `symplecticForm`,
  `symplecticForm_eq_inner_stdSymplecticMatrix`,
  `mem_symplecticGroup_iff_transpose_mul_stdSymplecticMatrix`,
  `mem_symplecticGroup_iff_symplecticForm`.
- Shift operators (`Metaplectic`): `modulateChar`, `hasTemperateGrowth_modulateChar`,
  `translateSchwartz`, `modulateSchwartz`, `symmTFShiftSchwartz`, `tfShiftSchwartz`,
  `conjSchwartz`, `translateLp`, `modulateLp`, `symmTFShiftLp`, `tfShiftLp`, `translateTempered`,
  `modulateTempered`, `symmTFShiftTempered`, `tfShiftTempered`.
- Projective laws, embeddings, continuity, faithfulness (`Metaplectic`): `tfShiftSchwartz_add`,
  `tfShiftSchwartz_comm`, `tfShiftSchwartz_nsmul`, `tfShiftSchwartz_zsmul`, `tfShiftLp_add`,
  `tfShiftLp_comm`, `tfShiftLp_nsmul`, `tfShiftLp_zsmul`, `tfShiftTempered_add`,
  `tfShiftTempered_comm`, `tfShiftTempered_nsmul`, `tfShiftTempered_zsmul`, `toLp_tfShiftSchwartz`,
  `toTemperedDistribution_tfShiftSchwartz`, `toTemperedDistribution_tfShiftLp`,
  `fourier_modulateSchwartz`, `fourier_translateSchwartz`, `continuous_translateSchwartz`,
  `continuous_modulateSchwartz`, `continuous_symmTFShiftSchwartz`, `continuous_tfShiftSchwartz`,
  `continuous_tfShiftTempered`, `eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul`.
- Tensor factorization & witness (`Metaplectic`): `phaseSpaceTensorPerm`,
  `measurable_phaseSpaceTensorPerm`, `symplecticForm_phaseSpaceTensorPerm`,
  `tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor`, `exists_noncommuting_tfShiftSchwartz`.

## References

* Karlheinz Gröchenig, Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
  Representations*, arXiv:2505.03218 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace Metaplectic

/-! ### Phase space, standard symplectic form, and symplectic matrices -/

/-- Canonical continuous linear equivalence splitting phase space `EuclideanSpace ℝ (ι ⊕ ι)` into
position and frequency components `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
def phaseSpaceEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  EuclideanSpace.sumEquivProd
theorem phaseSpaceEquiv_def (ι : Type*) [Fintype ι] :
    phaseSpaceEquiv ι = EuclideanSpace.sumEquivProd := by rfl

/-- The standard symplectic matrix `𝒥_ι = -Matrix.J ι ℝ = Matrix.fromBlocks 0 1 (-1) 0`. -/
def stdSymplecticMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := -Matrix.J ι ℝ
theorem stdSymplecticMatrix_def (ι : Type*) [DecidableEq ι] :
    stdSymplecticMatrix ι = -Matrix.J ι ℝ := by rfl
/-- Block form of `stdSymplecticMatrix ι`. -/
theorem stdSymplecticMatrix_eq_fromBlocks (ι : Type*) [DecidableEq ι] :
    stdSymplecticMatrix ι = Matrix.fromBlocks 0 1 (-1) 0 := by
  simp [stdSymplecticMatrix, Matrix.J, Matrix.fromBlocks_neg]
@[simp, grind =] theorem stdSymplecticMatrix_transpose (ι : Type*) [DecidableEq ι] :
    (stdSymplecticMatrix ι)ᵀ = -stdSymplecticMatrix ι := by simp [stdSymplecticMatrix]
@[simp, grind =] theorem stdSymplecticMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdSymplecticMatrix ι * stdSymplecticMatrix ι = -1 := by
  simp [stdSymplecticMatrix, Matrix.J_squared]

section PhaseSpace

variable {ι : Type*} [Fintype ι]

/-- Continuous linear projection extracting the position coordinate from `EuclideanSpace ℝ (ι ⊕ ι)`.
-/
def phaseSpacePos : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
    (phaseSpaceEquiv ι).toContinuousLinearMap
theorem phaseSpacePos_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseSpacePos z = (phaseSpaceEquiv ι z).1 := by rfl

/-- Continuous linear projection extracting the frequency coordinate from
`EuclideanSpace ℝ (ι ⊕ ι)`. -/
def phaseSpaceFreq : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
    (phaseSpaceEquiv ι).toContinuousLinearMap
theorem phaseSpaceFreq_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseSpaceFreq z = (phaseSpaceEquiv ι z).2 := by rfl

/-- Construct a phase-space vector in `EuclideanSpace ℝ (ι ⊕ ι)` from position `x` and frequency
`ω`. -/
def phaseSpaceMk (x ω : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (phaseSpaceEquiv ι).symm (x, ω)
theorem phaseSpaceMk_def (x ω : EuclideanSpace ℝ ι) :
    phaseSpaceMk x ω = (phaseSpaceEquiv ι).symm (x, ω) := by rfl

@[simp, grind =] theorem phaseSpaceEquiv_apply (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseSpaceEquiv ι z = (phaseSpacePos z, phaseSpaceFreq z) := by rfl
@[simp, grind =] theorem phaseSpaceEquiv_symm_apply (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (phaseSpaceEquiv ι).symm p = phaseSpaceMk p.1 p.2 := by rfl
@[simp, grind =] theorem phaseSpacePos_apply (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    phaseSpacePos z i = z (.inl i) := by rfl
@[simp, grind =] theorem phaseSpaceFreq_apply (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    phaseSpaceFreq z i = z (.inr i) := by rfl
@[simp, grind =] theorem phaseSpaceMk_apply_inl (x ω : EuclideanSpace ℝ ι) (i : ι) :
    phaseSpaceMk x ω (.inl i) = x i := by rfl
@[simp, grind =] theorem phaseSpaceMk_apply_inr (x ω : EuclideanSpace ℝ ι) (i : ι) :
    phaseSpaceMk x ω (.inr i) = ω i := by rfl
@[simp, grind =] theorem phaseSpacePos_phaseSpaceMk (x ω : EuclideanSpace ℝ ι) :
    phaseSpacePos (phaseSpaceMk x ω) = x := by ext i; rfl
@[simp, grind =] theorem phaseSpaceFreq_phaseSpaceMk (x ω : EuclideanSpace ℝ ι) :
    phaseSpaceFreq (phaseSpaceMk x ω) = ω := by ext i; rfl
@[simp, grind =] theorem phaseSpaceMk_pos_freq (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseSpaceMk (phaseSpacePos z) (phaseSpaceFreq z) = z := by ext k; cases k <;> rfl
@[simp, grind =] theorem phaseSpaceMk_zero : phaseSpaceMk (0 : EuclideanSpace ℝ ι) 0 = 0 := by
  ext k; cases k <;> rfl
@[simp, grind =] theorem phaseSpaceMk_add (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ ι) :
    phaseSpaceMk x₁ ω₁ + phaseSpaceMk x₂ ω₂ = phaseSpaceMk (x₁ + x₂) (ω₁ + ω₂) := by
  ext k; cases k <;> rfl
@[simp, grind =] theorem phaseSpaceMk_neg (x ω : EuclideanSpace ℝ ι) :
    -phaseSpaceMk x ω = phaseSpaceMk (-x) (-ω) := by ext k; cases k <;> rfl
@[simp, grind =] theorem phaseSpaceMk_smul (c : ℝ) (x ω : EuclideanSpace ℝ ι) :
    c • phaseSpaceMk x ω = phaseSpaceMk (c • x) (c • ω) := by ext k; cases k <;> rfl
/-- Joint continuity of `phaseSpaceMk` on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_phaseSpaceMk :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ phaseSpaceMk p.1 p.2) :=
  (phaseSpaceEquiv ι).symm.continuous

/-- Action of `stdSymplecticMatrix ι` sends `(x, ω)` to `(ω, -x)`. -/
@[simp, grind =] theorem toEuclideanLin_stdSymplecticMatrix [DecidableEq ι]
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (stdSymplecticMatrix ι) z =
      phaseSpaceMk (phaseSpaceFreq z) (-phaseSpacePos z) := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    stdSymplecticMatrix_eq_fromBlocks]
  cases k <;>
    simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

/-- The standard symplectic bilinear form `[z₁, z₂] = ⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫` on phase space. -/
def symplecticForm (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) : ℝ :=
  ⟪phaseSpacePos z₁, phaseSpaceFreq z₂⟫ - ⟪phaseSpaceFreq z₁, phaseSpacePos z₂⟫
theorem symplecticForm_def (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z₁ z₂ =
      ⟪phaseSpacePos z₁, phaseSpaceFreq z₂⟫ - ⟪phaseSpaceFreq z₁, phaseSpacePos z₂⟫ := by rfl
@[simp, grind =] theorem symplecticForm_phaseSpaceMk (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ ι) :
    symplecticForm (phaseSpaceMk x₁ ω₁) (phaseSpaceMk x₂ ω₂) = ⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫ := by
  simp [symplecticForm]
/-- Skew-symmetry of the standard symplectic form. -/
theorem symplecticForm_skew (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z₁ z₂ = -symplecticForm z₂ z₁ := by simp [symplecticForm, real_inner_comm]
@[simp, grind =] theorem symplecticForm_self (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z z = 0 := by simp [symplecticForm, real_inner_comm]
/-- Left additivity of the standard symplectic form. -/
theorem symplecticForm_add_left (z₁ z₂ w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm (z₁ + z₂) w = symplecticForm z₁ w + symplecticForm z₂ w := by
  simp only [symplecticForm, map_add, inner_add_left]; ring
/-- Right additivity of the standard symplectic form. -/
theorem symplecticForm_add_right (z w₁ w₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z (w₁ + w₂) = symplecticForm z w₁ + symplecticForm z w₂ := by
  simp only [symplecticForm, map_add, inner_add_right]; ring
/-- Left real homogeneity of the standard symplectic form. -/
theorem symplecticForm_smul_left (c : ℝ) (z w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm (c • z) w = c * symplecticForm z w := by
  simp only [symplecticForm, map_smul, real_inner_smul_left]; ring
/-- Right real homogeneity of the standard symplectic form. -/
theorem symplecticForm_smul_right (c : ℝ) (z w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z (c • w) = c * symplecticForm z w := by
  simp only [symplecticForm, map_smul, real_inner_smul_right]; ring
@[simp, grind =] theorem symplecticForm_neg_left (z w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm (-z) w = -symplecticForm z w := by
  simp only [symplecticForm, map_neg, inner_neg_left]; ring
@[simp, grind =] theorem symplecticForm_neg_right (z w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z (-w) = -symplecticForm z w := by
  simp only [symplecticForm, map_neg, inner_neg_right]; ring
@[simp, grind =] theorem symplecticForm_zero_left (w : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm 0 w = 0 := by simp [symplecticForm]
@[simp, grind =] theorem symplecticForm_zero_right (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z 0 = 0 := by simp [symplecticForm]

/-- The standard symplectic form is jointly continuous on phase space. -/
theorem continuous_symplecticForm :
    Continuous (fun p : EuclideanSpace ℝ (ι ⊕ ι) × EuclideanSpace ℝ (ι ⊕ ι) ↦
      symplecticForm p.1 p.2) := by
  simp only [symplecticForm_def]
  exact ((phaseSpacePos.continuous.comp continuous_fst).inner
      (phaseSpaceFreq.continuous.comp continuous_snd)).sub
    ((phaseSpaceFreq.continuous.comp continuous_fst).inner
      (phaseSpacePos.continuous.comp continuous_snd))

/-- Representation `symplecticForm z₁ z₂ = ⟪z₁, stdSymplecticMatrix ι * z₂⟫`. -/
theorem symplecticForm_eq_inner_stdSymplecticMatrix [DecidableEq ι]
    (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    symplecticForm z₁ z₂ = ⟪z₁, Matrix.toEuclideanLin (stdSymplecticMatrix ι) z₂⟫ := by
  rw [toEuclideanLin_stdSymplecticMatrix, PiLp.inner_apply, Fintype.sum_sum_type, symplecticForm,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [phaseSpaceMk_apply_inl, phaseSpaceMk_apply_inr, PiLp.neg_apply,
    phaseSpacePos_apply, phaseSpaceFreq_apply, RCLike.inner_apply, conj_trivial, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- Membership in `Matrix.symplecticGroup ι ℝ` in terms of `stdSymplecticMatrix ι`. -/
theorem mem_symplecticGroup_iff_transpose_mul_stdSymplecticMatrix [DecidableEq ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    A ∈ Matrix.symplecticGroup ι ℝ ↔ Aᵀ * stdSymplecticMatrix ι * A = stdSymplecticMatrix ι := by
  rw [SymplecticGroup.mem_iff', stdSymplecticMatrix_def, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- A real `(ι ⊕ ι) × (ι ⊕ ι)` matrix is symplectic iff its Euclidean linear map preserves the
standard symplectic form. -/
theorem mem_symplecticGroup_iff_symplecticForm [DecidableEq ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    A ∈ Matrix.symplecticGroup ι ℝ ↔
      ∀ z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι),
        symplecticForm (Matrix.toEuclideanLin A z₁) (Matrix.toEuclideanLin A z₂) =
          symplecticForm z₁ z₂ := by
  rw [mem_symplecticGroup_iff_transpose_mul_stdSymplecticMatrix]
  have hinner : ∀ z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι),
      symplecticForm (Matrix.toEuclideanLin A z₁) (Matrix.toEuclideanLin A z₂) =
        ⟪z₁, Matrix.toEuclideanLin (Aᵀ * stdSymplecticMatrix ι * A) z₂⟫ := fun z₁ z₂ ↦ by
    rw [symplecticForm_eq_inner_stdSymplecticMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply]
    change ⟪Matrix.toEuclideanLin A z₁,
      Matrix.toEuclideanLin (stdSymplecticMatrix ι) (Matrix.toEuclideanLin A z₂)⟫ =
      ⟪z₁, Matrix.toEuclideanLin Aᵀ
        (Matrix.toEuclideanLin (stdSymplecticMatrix ι) (Matrix.toEuclideanLin A z₂))⟫
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine ⟨fun hA z₁ z₂ ↦ by rw [hinner, hA, ← symplecticForm_eq_inner_stdSymplecticMatrix],
    fun h ↦ Matrix.toEuclideanLin.injective <| LinearMap.ext fun z₂ ↦ ext_inner_left ℝ fun z₁ ↦ ?_⟩
  rw [← hinner, h z₁ z₂, symplecticForm_eq_inner_stdSymplecticMatrix]

end PhaseSpace

/-! ### Pointwise modulation character and shared projective helpers -/

section ModulateChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unimodular complex character `t ↦ exp (2π i ⟪ω, t⟫)` associated with frequency `ω : E`. -/
def modulateChar (ω t : E) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫ : ℂ))
theorem modulateChar_def (ω t : E) :
    modulateChar ω t = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫ : ℂ)) := by rfl
@[simp, grind =] theorem norm_modulateChar (ω t : E) : ‖modulateChar ω t‖ = 1 := by
  rw [modulateChar, show 2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫ : ℂ) =
    ((2 * Real.pi * ⟪ω, t⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
@[simp, grind =] theorem modulateChar_zero_left (t : E) : modulateChar (0 : E) t = 1 := by
  simp [modulateChar]
@[simp, grind =] theorem modulateChar_zero_right (ω : E) : modulateChar ω 0 = 1 := by
  simp [modulateChar]
/-- Multiplicativity of `modulateChar` in the frequency variable. -/
theorem modulateChar_add_left (ω₁ ω₂ t : E) :
    modulateChar (ω₁ + ω₂) t = modulateChar ω₁ t * modulateChar ω₂ t := by
  rw [modulateChar, modulateChar, modulateChar, ← Complex.exp_add, inner_add_left]
  congr 1; push_cast; ring
/-- Multiplicativity of `modulateChar` in the spatial variable. -/
theorem modulateChar_add_right (ω t₁ t₂ : E) :
    modulateChar ω (t₁ + t₂) = modulateChar ω t₁ * modulateChar ω t₂ := by
  rw [modulateChar, modulateChar, modulateChar, ← Complex.exp_add, inner_add_right]
  congr 1; push_cast; ring
/-- Negating the frequency inverts `modulateChar`. -/
theorem modulateChar_neg_left (ω t : E) : modulateChar (-ω) t = (modulateChar ω t)⁻¹ := by
  rw [modulateChar, modulateChar, ← Complex.exp_neg, inner_neg_left]; congr 1; push_cast; ring
/-- Subtraction formula for `modulateChar` in the spatial variable. -/
theorem modulateChar_sub_right (ω t₁ t₂ : E) :
    modulateChar ω (t₁ - t₂) = modulateChar ω t₁ * (modulateChar ω t₂)⁻¹ := by
  rw [modulateChar, modulateChar, modulateChar, ← Complex.exp_neg, ← Complex.exp_add,
    inner_sub_right]; congr 1; push_cast; ring
@[simp, grind =] theorem star_modulateChar (ω t : E) :
    starRingEnd ℂ (modulateChar ω t) = modulateChar (-ω) t := by
  rw [modulateChar, modulateChar, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, inner_neg_left,
    Complex.ofReal_neg]; ring
/-- The modulation character agrees with `Real.fourierChar ⟪t, ω⟫`. -/
theorem modulateChar_eq_fourierChar (ω t : E) :
    modulateChar ω t = (Real.fourierChar ⟪t, ω⟫ : ℂ) := by
  rw [modulateChar, Real.fourierChar_apply, real_inner_comm]; congr 1; push_cast; ring
/-- For every `ω : E`, the modulation character `t ↦ modulateChar ω t` has temperate growth. -/
theorem hasTemperateGrowth_modulateChar (ω : E) : (modulateChar ω).HasTemperateGrowth := by
  have hlin : (fun t : E ↦ 2 * Real.pi * ⟪ω, t⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul (innerSL ℝ ω).hasTemperateGrowth
  have heq : modulateChar ω =
      (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘ (fun t : E ↦ 2 * Real.pi * ⟪ω, t⟫) := by
    ext t; simp only [Function.comp_apply, modulateChar]; congr 1; push_cast; ring
  rw [heq]; exact Complex.hasTemperateGrowth_exp_mul_I.comp hlin

end ModulateChar

section ProjectiveHelpers

variable {ι : Type*} [Fintype ι] {X : Type*} [AddCommGroup X] [Module ℂ X]

private lemma projective_comm (ρ : EuclideanSpace ℝ (ι ⊕ ι) → X → X)
    (hadd : ∀ z₁ z₂ f, ρ (z₁ + z₂) f =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) • ρ z₁ (ρ z₂ f))
    (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) (f : X) :
    ρ z₁ (ρ z₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) • ρ z₂ (ρ z₁ f) := by
  have h21 := hadd z₂ z₁ f
  rw [add_comm, symplecticForm_skew z₂ z₁] at h21
  have hmul := congrArg (fun v ↦
    Complex.exp (-Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) • v)
    ((hadd z₁ z₂ f).symm.trans h21)
  simp only [smul_smul, ← Complex.exp_add] at hmul
  rw [show -Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ) +
      Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ) = 0 by ring,
    Complex.exp_zero, one_smul] at hmul
  refine hmul.trans ?_; congr 2; push_cast; ring

private lemma projective_nsmul (ρ : EuclideanSpace ℝ (ι ⊕ ι) → Equiv.Perm X)
    (h0 : ∀ f, ρ 0 f = f)
    (hadd : ∀ z₁ z₂ f, ρ (z₁ + z₂) f =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) • ρ z₁ (ρ z₂ f))
    (n : ℕ) (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : X) :
    ρ (n • z) f = (ρ z)^[n] f := by
  induction n generalizing f with
  | zero => simp [h0]
  | succ n ih =>
    rw [succ_nsmul, hadd, show n • z = (n : ℝ) • z from (Nat.cast_smul_eq_nsmul ℝ n z).symm,
      symplecticForm_smul_left, symplecticForm_self, mul_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul, Nat.cast_smul_eq_nsmul, ih (ρ z f), Function.iterate_succ_apply]

private lemma projective_zsmul (ρ : EuclideanSpace ℝ (ι ⊕ ι) → Equiv.Perm X)
    (h0 : ∀ f, ρ 0 f = f)
    (hadd : ∀ z₁ z₂ f, ρ (z₁ + z₂) f =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) • ρ z₁ (ρ z₂ f))
    (hsymm : ∀ z, (ρ z).symm = ρ (-z)) (k : ℤ) (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : X) :
    ρ (k • z) f = (ρ z ^ k) f := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, Equiv.Perm.coe_pow]
    exact projective_nsmul ρ h0 hadd n z f
  | negSucc n =>
    rw [negSucc_zsmul, ← smul_neg, zpow_negSucc, ← inv_pow, show (ρ z)⁻¹ = ρ (-z) from hsymm z,
      Equiv.Perm.coe_pow]
    exact projective_nsmul ρ h0 hadd (n + 1) (-z) f

end ProjectiveHelpers

/-! ### Translations, modulations, and symmetric time-frequency shifts on `𝓢(E, ℂ)` -/

section SchwartzOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation operator `T_x : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ)` sending `f` to `t ↦ f (t - x)`. -/
def translateSchwartz (x : E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toLinearEquiv :=
    { toFun := SchwartzMap.compSubConstCLM ℂ x
      invFun := SchwartzMap.compSubConstCLM ℂ (-x)
      left_inv := fun f ↦ by ext t; simp
      right_inv := fun f ↦ by ext t; simp
      map_add' := (SchwartzMap.compSubConstCLM ℂ x).map_add
      map_smul' := (SchwartzMap.compSubConstCLM ℂ x).map_smul }
  continuous_toFun := (SchwartzMap.compSubConstCLM ℂ x).continuous
  continuous_invFun := (SchwartzMap.compSubConstCLM ℂ (-x)).continuous
theorem translateSchwartz_def (x : E) (f : 𝓢(E, ℂ)) :
    translateSchwartz x f = SchwartzMap.compSubConstCLM ℂ x f := by rfl
@[simp, grind =] theorem translateSchwartz_apply (x : E) (f : 𝓢(E, ℂ)) (t : E) :
    translateSchwartz x f t = f (t - x) := by rfl
@[simp, grind =] theorem translateSchwartz_zero (f : 𝓢(E, ℂ)) :
    translateSchwartz (0 : E) f = f := by ext t; simp
/-- Composition law `T_{x + y} = T_x ∘ T_y` on `𝓢(E, ℂ)`. -/
theorem translateSchwartz_add (x y : E) (f : 𝓢(E, ℂ)) :
    translateSchwartz (x + y) f = translateSchwartz x (translateSchwartz y f) := by
  ext t; simp [sub_add_eq_sub_sub]
@[simp, grind =] theorem translateSchwartz_symm (x : E) :
    (translateSchwartz x).symm = translateSchwartz (-x) := by ext f t; rfl

/-- Pointwise complex conjugation as a real-linear continuous automorphism of `𝓢(E, ℂ)`. -/
def conjSchwartz : 𝓢(E, ℂ) ≃L[ℝ] 𝓢(E, ℂ) where
  toLinearEquiv :=
    { toFun := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      invFun := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      left_inv := fun f ↦ by ext t; simp
      right_inv := fun f ↦ by ext t; simp
      map_add' := (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).map_add
      map_smul' := (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).map_smul }
  continuous_toFun := (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous
  continuous_invFun := (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous
theorem conjSchwartz_def (f : 𝓢(E, ℂ)) :
    conjSchwartz f = SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f := by rfl
@[simp, grind =] theorem conjSchwartz_apply (f : 𝓢(E, ℂ)) (t : E) :
    conjSchwartz f t = starRingEnd ℂ (f t) := by rfl
@[simp, grind =] theorem conjSchwartz_conjSchwartz (f : 𝓢(E, ℂ)) :
    conjSchwartz (conjSchwartz f) = f := by ext t; simp
@[simp, grind =] theorem conjSchwartz_symm : (conjSchwartz (E := E)).symm = conjSchwartz := by rfl

end SchwartzOps

section SchwartzInnerOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma smulLeftCLM_modulateChar_cancel {ω₁ ω₂ : E} (h : ω₁ + ω₂ = 0) (f : 𝓢(E, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (modulateChar ω₁)
      (SchwartzMap.smulLeftCLM ℂ (modulateChar ω₂) f) = f := by
  ext t
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulateChar ω₁),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulateChar ω₂), smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← modulateChar_add_left, h, modulateChar_zero_left, one_mul]

/-- Modulation operator `M_ω : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ)` sending `f` to `t ↦ modulateChar ω t * f t`.
-/
def modulateSchwartz (ω : E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toLinearEquiv :=
    { toFun := SchwartzMap.smulLeftCLM ℂ (modulateChar ω)
      invFun := SchwartzMap.smulLeftCLM ℂ (modulateChar (-ω))
      left_inv := smulLeftCLM_modulateChar_cancel (neg_add_cancel ω)
      right_inv := smulLeftCLM_modulateChar_cancel (add_neg_cancel ω)
      map_add' := (SchwartzMap.smulLeftCLM ℂ (modulateChar ω)).map_add
      map_smul' := (SchwartzMap.smulLeftCLM ℂ (modulateChar ω)).map_smul }
  continuous_toFun := (SchwartzMap.smulLeftCLM ℂ (modulateChar ω)).continuous
  continuous_invFun := (SchwartzMap.smulLeftCLM ℂ (modulateChar (-ω))).continuous
theorem modulateSchwartz_def (ω : E) (f : 𝓢(E, ℂ)) :
    modulateSchwartz ω f = SchwartzMap.smulLeftCLM ℂ (modulateChar ω) f := by rfl
@[simp, grind =] theorem modulateSchwartz_apply (ω : E) (f : 𝓢(E, ℂ)) (t : E) :
    modulateSchwartz ω f t = modulateChar ω t * f t := by
  change SchwartzMap.smulLeftCLM ℂ (modulateChar ω) f t = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulateChar ω), smul_eq_mul]
@[simp, grind =] theorem modulateSchwartz_zero (f : 𝓢(E, ℂ)) :
    modulateSchwartz (0 : E) f = f := by ext t; simp
/-- Composition law `M_{ω₁ + ω₂} = M_{ω₁} ∘ M_{ω₂}` on `𝓢(E, ℂ)`. -/
theorem modulateSchwartz_add (ω₁ ω₂ : E) (f : 𝓢(E, ℂ)) :
    modulateSchwartz (ω₁ + ω₂) f = modulateSchwartz ω₁ (modulateSchwartz ω₂ f) := by
  ext t; simp [modulateChar_add_left, mul_assoc]
@[simp, grind =] theorem modulateSchwartz_symm (ω : E) :
    (modulateSchwartz ω).symm = modulateSchwartz (-ω) := by ext f t; rfl

/-- Symmetric time-frequency shift `T_{x/2} M_ω T_{x/2}` as a continuous `ℂ`-linear automorphism
of `𝓢(E, ℂ)`. -/
def symmTFShiftSchwartz (x ω : E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  (translateSchwartz ((2 : ℝ)⁻¹ • x)).trans
    ((modulateSchwartz ω).trans (translateSchwartz ((2 : ℝ)⁻¹ • x)))
theorem symmTFShiftSchwartz_def (x ω : E) :
    symmTFShiftSchwartz x ω = (translateSchwartz ((2 : ℝ)⁻¹ • x)).trans
      ((modulateSchwartz ω).trans (translateSchwartz ((2 : ℝ)⁻¹ • x))) := by rfl
/-- Factorization of `symmTFShiftSchwartz x ω` as `T_{x/2} ∘ M_ω ∘ T_{x/2}`. -/
theorem symmTFShiftSchwartz_eq_comp (x ω : E) (f : 𝓢(E, ℂ)) :
    symmTFShiftSchwartz x ω f =
      translateSchwartz ((2 : ℝ)⁻¹ • x)
        (modulateSchwartz ω (translateSchwartz ((2 : ℝ)⁻¹ • x) f)) := by rfl

private lemma half_sub_half (t x : E) : t - (2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • x = t - x := by
  rw [sub_sub, ← add_smul]; norm_num
private lemma modulateChar_sub_half (ω t x : E) :
    modulateChar ω (t - (2 : ℝ)⁻¹ • x) =
      Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t := by
  rw [modulateChar, modulateChar, ← Complex.exp_add, inner_sub_right, real_inner_smul_right]
  congr 1; push_cast; ring

@[simp, grind =] theorem symmTFShiftSchwartz_apply (x ω : E) (f : 𝓢(E, ℂ)) (t : E) :
    symmTFShiftSchwartz x ω f t =
      Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t * f (t - x) := by
  simp only [symmTFShiftSchwartz_eq_comp, translateSchwartz_apply, modulateSchwartz_apply,
    half_sub_half, modulateChar_sub_half]

/-- Relation `ρ(x, ω) = e^{π i ⟪ω, x⟫} T_x M_ω` on `𝓢(E, ℂ)`. -/
theorem symmTFShiftSchwartz_eq_smul_translate_modulate (x ω : E) (f : 𝓢(E, ℂ)) :
    symmTFShiftSchwartz x ω f =
      Complex.exp (Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) •
        translateSchwartz x (modulateSchwartz ω f) := by
  ext t
  simp only [symmTFShiftSchwartz_apply, smul_apply, smul_eq_mul,
    translateSchwartz_apply, modulateSchwartz_apply, modulateChar]
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add, inner_sub_right]
  congr 2; push_cast; ring

@[simp, grind =] theorem symmTFShiftSchwartz_zero (f : 𝓢(E, ℂ)) :
    symmTFShiftSchwartz (0 : E) 0 f = f := by ext t; simp

/-- Projective composition law for `symmTFShiftSchwartz`. -/
theorem symmTFShiftSchwartz_add (x₁ ω₁ x₂ ω₂ : E) (f : 𝓢(E, ℂ)) :
    symmTFShiftSchwartz (x₁ + x₂) (ω₁ + ω₂) f =
      Complex.exp (Real.pi * Complex.I * ((⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫ : ℝ) : ℂ)) •
        symmTFShiftSchwartz x₁ ω₁ (symmTFShiftSchwartz x₂ ω₂ f) := by
  ext t
  simp only [symmTFShiftSchwartz_apply, smul_apply, smul_eq_mul, modulateChar, sub_sub,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, inner_add_right, inner_add_right, inner_add_left, inner_sub_right,
    real_inner_comm x₁ ω₂]; push_cast; ring

@[simp, grind =] theorem symmTFShiftSchwartz_symm (x ω : E) :
    (symmTFShiftSchwartz x ω).symm = symmTFShiftSchwartz (-x) (-ω) := by
  ext f t; simp [symmTFShiftSchwartz, smul_neg]

/-- Complex conjugation intertwines `symmTFShiftSchwartz x ω` with `symmTFShiftSchwartz x (-ω)`. -/
theorem conjSchwartz_symmTFShiftSchwartz (x ω : E) (f : 𝓢(E, ℂ)) :
    conjSchwartz (symmTFShiftSchwartz x ω f) =
      symmTFShiftSchwartz x (-ω) (conjSchwartz f) := by
  ext t
  simp only [conjSchwartz_apply, symmTFShiftSchwartz_apply, map_mul, ← Complex.exp_conj,
    star_modulateChar]
  congr 3
  simp only [map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_left, Complex.ofReal_neg]; ring

/-- Faithfulness of `symmTFShiftSchwartz` on `𝓢(E, ℂ)`: only `(0, 0)` acts as a scalar multiple
of the identity, with scalar `1`. -/
theorem eq_zero_and_eq_one_of_forall_symmTFShiftSchwartz_eq_smul {x ω : E} {c : ℂ}
    (h : ∀ f : 𝓢(E, ℂ), symmTFShiftSchwartz x ω f = c • f) :
    (x = 0 ∧ ω = 0) ∧ c = 1 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := 1) (by norm_num)
  have hg := h g
  have hnorm : ∀ t : E, Real.exp (-‖t - x‖ ^ 2) = ‖c‖ * Real.exp (-‖t‖ ^ 2) := fun t ↦ by
    have ht := congrArg (fun φ : 𝓢(E, ℂ) ↦ ‖φ t‖) hg
    simp only [symmTFShiftSchwartz_apply, smul_apply, norm_mul, norm_smul, norm_modulateChar,
      mul_one, g, SchwartzMap.gaussian_apply, neg_mul, one_mul] at ht
    have hphase : ‖Complex.exp (-(↑Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)))‖ = 1 := by
      rw [show -(↑Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) =
        ((-Real.pi * ⟪ω, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hphase, one_mul, Complex.norm_exp, Complex.norm_exp] at ht
    simpa [← Complex.ofReal_pow] using ht
  have hx : x = 0 := by
    have h0 := hnorm 0
    simp only [zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Real.exp_zero, mul_one] at h0
    have hx' := hnorm x
    rw [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero, ← h0,
      ← Real.exp_add] at hx'
    have hsq : -(‖x‖ ^ 2) + -(‖x‖ ^ 2) = 0 :=
      Real.exp_injective (by rw [Real.exp_zero]; exact hx'.symm)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  subst hx
  have hchar : ∀ t : E, modulateChar ω t = c := fun t ↦ by
    have ht := congrArg (fun φ : 𝓢(E, ℂ) ↦ φ t) hg
    simp only [symmTFShiftSchwartz_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, sub_zero, smul_apply, smul_eq_mul, g,
      SchwartzMap.gaussian_apply] at ht
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) ht
  have hc : c = 1 := by simpa using (hchar 0).symm
  subst hc
  have hω : ω = 0 := by
    by_contra hω
    have hpos : 0 < ‖ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω)
    have ht := hchar ((2 * ‖ω‖ ^ 2)⁻¹ • ω)
    rw [modulateChar, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show 2 * (Real.pi : ℂ) * Complex.I * (((2 * ‖ω‖ ^ 2)⁻¹ * ‖ω‖ ^ 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by
          have : (2 * ‖ω‖ ^ 2)⁻¹ * ‖ω‖ ^ 2 = (2 : ℝ)⁻¹ := by field_simp [hpos.ne']
          rw [this]; push_cast; ring, Complex.exp_pi_mul_I] at ht
    norm_num at ht
  exact ⟨⟨rfl, hω⟩, rfl⟩

end SchwartzInnerOps

section TFShiftSchwartz

variable {ι : Type*} [Fintype ι]

/-- Symmetric time-frequency shift `ρ(z)` on `𝓢(EuclideanSpace ℝ ι, ℂ)`. -/
def tfShiftSchwartz (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  symmTFShiftSchwartz (phaseSpacePos z) (phaseSpaceFreq z)
theorem tfShiftSchwartz_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    tfShiftSchwartz z = symmTFShiftSchwartz (phaseSpacePos z) (phaseSpaceFreq z) := by rfl
@[simp, grind =] theorem tfShiftSchwartz_apply (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (t : EuclideanSpace ℝ ι) :
    tfShiftSchwartz z f t =
      Complex.exp (-Real.pi * Complex.I * (⟪phaseSpaceFreq z, phaseSpacePos z⟫ : ℂ)) *
        modulateChar (phaseSpaceFreq z) t * f (t - phaseSpacePos z) :=
  symmTFShiftSchwartz_apply _ _ f t
@[simp, grind =] theorem tfShiftSchwartz_phaseSpaceMk (x ω : EuclideanSpace ℝ ι) :
    tfShiftSchwartz (phaseSpaceMk x ω) = symmTFShiftSchwartz x ω := by simp [tfShiftSchwartz]
@[simp, grind =] theorem tfShiftSchwartz_zero (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftSchwartz (0 : EuclideanSpace ℝ (ι ⊕ ι)) f = f := by simp [tfShiftSchwartz]

/-- Projective composition law `ρ(z₁ + z₂) = exp (π i [z₁, z₂]) • ρ(z₁) (ρ(z₂) ·)` on `𝓢`. -/
theorem tfShiftSchwartz_add (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftSchwartz (z₁ + z₂) f =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftSchwartz z₁ (tfShiftSchwartz z₂ f) := by
  simpa only [tfShiftSchwartz, map_add, symplecticForm] using
    symmTFShiftSchwartz_add (phaseSpacePos z₁) (phaseSpaceFreq z₁)
      (phaseSpacePos z₂) (phaseSpaceFreq z₂) f

/-- Projective commutation law `ρ(z₁) (ρ(z₂) ·) = exp (-2π i [z₁, z₂]) • ρ(z₂) (ρ(z₁) ·)` on `𝓢`.
-/
theorem tfShiftSchwartz_comm (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftSchwartz z₁ (tfShiftSchwartz z₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftSchwartz z₂ (tfShiftSchwartz z₁ f) :=
  projective_comm (fun w ↦ tfShiftSchwartz w) tfShiftSchwartz_add z₁ z₂ f

@[simp, grind =] theorem tfShiftSchwartz_symm (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (tfShiftSchwartz z).symm = tfShiftSchwartz (-z) := by simp [tfShiftSchwartz]

/-- Natural-number powers of `tfShiftSchwartz`: `ρ(n • z) = ρ(z)^[n]`. -/
theorem tfShiftSchwartz_nsmul (n : ℕ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftSchwartz (n • z) f = (tfShiftSchwartz z)^[n] f :=
  projective_nsmul (fun w ↦ (tfShiftSchwartz w).toEquiv) tfShiftSchwartz_zero
    tfShiftSchwartz_add n z f

/-- Integer powers of `tfShiftSchwartz`: `ρ(k • z) = ρ(z)^k`. -/
theorem tfShiftSchwartz_zsmul (k : ℤ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftSchwartz (k • z) f = ((tfShiftSchwartz z).toEquiv ^ k) f :=
  projective_zsmul (fun w ↦ (tfShiftSchwartz w).toEquiv) tfShiftSchwartz_zero
    tfShiftSchwartz_add (fun w ↦ Equiv.ext fun g ↦ by
      change (tfShiftSchwartz w).symm g = tfShiftSchwartz (-w) g; rw [tfShiftSchwartz_symm]) k z f

/-- Complex conjugation of `tfShiftSchwartz` negates the frequency coordinate:
`conj (ρ(x, ω) f) = ρ(x, -ω) (conj f)`. -/
theorem conjSchwartz_tfShiftSchwartz (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    conjSchwartz (tfShiftSchwartz z f) =
      tfShiftSchwartz (phaseSpaceMk (phaseSpacePos z) (-phaseSpaceFreq z)) (conjSchwartz f) := by
  simpa only [tfShiftSchwartz, phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk] using
    conjSchwartz_symmTFShiftSchwartz (phaseSpacePos z) (phaseSpaceFreq z) f

/-- Faithfulness of `tfShiftSchwartz`: if `tfShiftSchwartz z f = c • f` for all Schwartz `f`,
then `z = 0` and `c = 1`. -/
theorem eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul {z : EuclideanSpace ℝ (ι ⊕ ι)} {c : ℂ}
    (h : ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), tfShiftSchwartz z f = c • f) :
    z = 0 ∧ c = 1 := by
  obtain ⟨⟨hx, hω⟩, hc⟩ := eq_zero_and_eq_one_of_forall_symmTFShiftSchwartz_eq_smul h
  exact ⟨by rw [← phaseSpaceMk_pos_freq z, hx, hω, phaseSpaceMk_zero], hc⟩

end TFShiftSchwartz

/-! ### Translations, modulations, and symmetric time-frequency shifts on `Lp ℂ p volume` -/

section LpOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Essential boundedness (`MemLp · ⊤ volume`) of `modulateChar ω`. -/
theorem memLp_top_modulateChar (ω : E) : MemLp (modulateChar ω) ⊤ (volume : Measure E) :=
  memLp_top_of_bound (hasTemperateGrowth_modulateChar ω).1.continuous.aestronglyMeasurable 1
    (.of_forall fun t ↦ (norm_modulateChar ω t).le)
private def modSymbol (ω : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_modulateChar ω).toLp (modulateChar ω)
private def modOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p (modSymbol ω)
private lemma coeFn_modOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) (f : Lp ℂ p (volume : Measure E)) :
    (⇑(modOp p ω f) : E → ℂ) =ᵐ[volume] fun t ↦ modulateChar ω t * f t := by
  have hs : (⇑(modSymbol ω) : E → ℂ) =ᵐ[volume] modulateChar ω :=
    (memLp_top_modulateChar ω).coeFn_toLp
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p)
    (modSymbol ω) f, hs] with t h1 h2
  simpa only [modOp, holderL_apply_apply, lsmul_apply, smul_eq_mul, h2] using h1
private lemma norm_modOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) (f : Lp ℂ p (volume : Measure E)) :
    ‖modOp p ω f‖ = ‖f‖ := by
  have hae : ∀ᵐ t ∂(volume : Measure E), ‖modOp p ω f t‖ = ‖f t‖ :=
    (coeFn_modOp p ω f).mono fun t ht ↦ by rw [ht, norm_mul, norm_modulateChar, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))
private lemma modOp_comp_cancel (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω₁ ω₂ : E) (h : ω₁ + ω₂ = 0) :
    (modOp p ω₁).toLinearMap.comp (modOp p ω₂).toLinearMap = LinearMap.id :=
  LinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [coeFn_modOp p ω₁ (modOp p ω₂ f), coeFn_modOp p ω₂ f] with t h1 h2
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply] at h1 ⊢
    rw [h1, h2, ← mul_assoc, ← modulateChar_add_left, h, modulateChar_zero_left, one_mul]

/-- Isometric translation `T_x : Lp ℂ p volume ≃ₗᵢ[ℂ] Lp ℂ p volume` acting a.e. by
`f ↦ f (· - x)`. -/
def translateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E) :
    Lp ℂ p (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume x)
    (measurePreserving_sub_right volume (-x)) (.of_eq (funext fun t ↦ by simp))
theorem translateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E) :
    translateLp p x = Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume x)
      (measurePreserving_sub_right volume (-x)) (.of_eq (funext fun t ↦ by simp)) := by rfl
/-- Almost-everywhere evaluation formula for `translateLp`. -/
theorem coeFn_translateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E) (f : Lp ℂ p (volume : Measure E)) :
    (⇑(translateLp p x f) : E → ℂ) =ᵐ[volume] fun t ↦ f (t - x) := by
  simpa only [translateLp, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume x)
      (measurePreserving_sub_right volume (-x)) (.of_eq (funext fun t ↦ by simp)) f
@[simp, grind =] theorem translateLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E)) : translateLp p (0 : E) f = f :=
  Lp.ext ((coeFn_translateLp p 0 f).mono fun _ hx ↦ by simpa using hx)
/-- Composition law `T_{x + y} = T_x ∘ T_y` on `Lp ℂ p volume`. -/
theorem translateLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : E) (f : Lp ℂ p (volume : Measure E)) :
    translateLp p (x + y) f = translateLp p x (translateLp p y f) :=
  Lp.ext <| by
    filter_upwards [coeFn_translateLp p (x + y) f, coeFn_translateLp p x (translateLp p y f),
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
        (coeFn_translateLp p y f)] with t hxy hx hy
    simp only [Function.comp_apply] at hy; rw [hxy, hx, hy, sub_add_eq_sub_sub]
@[simp, grind =] theorem translateLp_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E) :
    (translateLp p x).symm = translateLp p (-x) :=
  LinearIsometryEquiv.ext fun f ↦ (translateLp p x).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← translateLp_add, add_neg_cancel, translateLp_zero])

/-- Isometric modulation `M_ω : Lp ℂ p volume ≃ₗᵢ[ℂ] Lp ℂ p volume` acting a.e. by
`f ↦ fun t ↦ modulateChar ω t * f t`. -/
def modulateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) :
    Lp ℂ p (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure E) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (modOp p ω).toLinearMap
      norm_map' := norm_modOp p ω }
    (modOp p (-ω)).toLinearMap
    (modOp_comp_cancel p ω (-ω) (add_neg_cancel ω))
    (modOp_comp_cancel p (-ω) ω (neg_add_cancel ω))
theorem modulateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E)
    (f : Lp ℂ p (volume : Measure E)) :
    modulateLp p ω f =
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p
        ((memLp_top_modulateChar ω).toLp (modulateChar ω)) f := by rfl
/-- Almost-everywhere evaluation formula for `modulateLp`. -/
theorem coeFn_modulateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) (f : Lp ℂ p (volume : Measure E)) :
    (⇑(modulateLp p ω f) : E → ℂ) =ᵐ[volume] fun t ↦ modulateChar ω t * f t :=
  coeFn_modOp p ω f
@[simp, grind =] theorem modulateLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E)) : modulateLp p (0 : E) f = f :=
  Lp.ext ((coeFn_modulateLp p 0 f).mono fun _ hx ↦ by simpa using hx)
/-- Composition law `M_{ω₁ + ω₂} = M_{ω₁} ∘ M_{ω₂}` on `Lp ℂ p volume`. -/
theorem modulateLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω₁ ω₂ : E) (f : Lp ℂ p (volume : Measure E)) :
    modulateLp p (ω₁ + ω₂) f = modulateLp p ω₁ (modulateLp p ω₂ f) :=
  Lp.ext <| by
    filter_upwards [coeFn_modulateLp p (ω₁ + ω₂) f, coeFn_modulateLp p ω₁ (modulateLp p ω₂ f),
      coeFn_modulateLp p ω₂ f] with t h12 h1 h2
    rw [h12, h1, h2, ← mul_assoc, ← modulateChar_add_left]
@[simp, grind =] theorem modulateLp_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) :
    (modulateLp p ω).symm = modulateLp p (-ω) :=
  LinearIsometryEquiv.ext fun f ↦ (modulateLp p ω).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← modulateLp_add, add_neg_cancel, modulateLp_zero])

/-- Symmetric time-frequency shift `T_{x/2} M_ω T_{x/2}` as an isometric automorphism of
`Lp ℂ p volume`. -/
def symmTFShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E) :
    Lp ℂ p (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure E) :=
  (translateLp p ((2 : ℝ)⁻¹ • x)).trans
    ((modulateLp p ω).trans (translateLp p ((2 : ℝ)⁻¹ • x)))
theorem symmTFShiftLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E) :
    symmTFShiftLp p x ω = (translateLp p ((2 : ℝ)⁻¹ • x)).trans
      ((modulateLp p ω).trans (translateLp p ((2 : ℝ)⁻¹ • x))) := by rfl
/-- Almost-everywhere evaluation formula for `symmTFShiftLp`. -/
theorem coeFn_symmTFShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E)
    (f : Lp ℂ p (volume : Measure E)) :
    (⇑(symmTFShiftLp p x ω f) : E → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) *
        modulateChar ω t * f (t - x) := by
  let hx : E := (2 : ℝ)⁻¹ • x
  filter_upwards [coeFn_translateLp p hx (modulateLp p ω (translateLp p hx f)),
    (measurePreserving_sub_right volume hx).quasiMeasurePreserving.ae_eq_comp
      (coeFn_modulateLp p ω (translateLp p hx f)),
    (measurePreserving_sub_right volume hx).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp p hx f)] with t ht1 ht2 ht3
  simp only [symmTFShiftLp, LinearIsometryEquiv.trans_apply] at ht1 ⊢
  simp only [Function.comp_apply] at ht2 ht3
  rw [ht1, ht2, ht3, half_sub_half, modulateChar_sub_half]
@[simp, grind =] theorem symmTFShiftLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E)) : symmTFShiftLp p (0 : E) 0 f = f := by
  simp [symmTFShiftLp]
/-- Projective composition law for `symmTFShiftLp` on `Lp ℂ p volume`. -/
theorem symmTFShiftLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (x₁ ω₁ x₂ ω₂ : E)
    (f : Lp ℂ p (volume : Measure E)) :
    symmTFShiftLp p (x₁ + x₂) (ω₁ + ω₂) f =
      Complex.exp (Real.pi * Complex.I * ((⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫ : ℝ) : ℂ)) •
        symmTFShiftLp p x₁ ω₁ (symmTFShiftLp p x₂ ω₂ f) :=
  Lp.ext <| by
    filter_upwards [coeFn_symmTFShiftLp p (x₁ + x₂) (ω₁ + ω₂) f,
      Lp.coeFn_smul (Complex.exp (Real.pi * Complex.I * ((⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫ : ℝ) : ℂ)))
        (symmTFShiftLp p x₁ ω₁ (symmTFShiftLp p x₂ ω₂ f)),
      coeFn_symmTFShiftLp p x₁ ω₁ (symmTFShiftLp p x₂ ω₂ f),
      (measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae_eq_comp
        (coeFn_symmTFShiftLp p x₂ ω₂ f)] with t ht1 ht2 ht3 ht4
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at ht2 ht4
    rw [ht1, ht2, ht3, ht4, sub_sub]
    simp only [modulateChar, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_add_left, inner_add_right, inner_add_right, inner_add_left, inner_sub_right,
      real_inner_comm x₁ ω₂]; push_cast; ring
@[simp, grind =] theorem symmTFShiftLp_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E) :
    (symmTFShiftLp p x ω).symm = symmTFShiftLp p (-x) (-ω) := by
  rw [symmTFShiftLp, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    ← LinearIsometryEquiv.trans_assoc]
  simp [symmTFShiftLp, smul_neg]

end LpOps

section TFShiftLp

variable {ι : Type*} [Fintype ι]

/-- Symmetric time-frequency shift `ρ(z)` on `Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))`. -/
def tfShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι)) :=
  symmTFShiftLp p (phaseSpacePos z) (phaseSpaceFreq z)
theorem tfShiftLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    tfShiftLp p z = symmTFShiftLp p (phaseSpacePos z) (phaseSpaceFreq z) := by rfl
/-- Almost-everywhere evaluation formula for `tfShiftLp`. -/
theorem coeFn_tfShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    (⇑(tfShiftLp p z f) : EuclideanSpace ℝ ι → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (-Real.pi * Complex.I * (⟪phaseSpaceFreq z, phaseSpacePos z⟫ : ℂ)) *
        modulateChar (phaseSpaceFreq z) t * f (t - phaseSpacePos z) :=
  coeFn_symmTFShiftLp p (phaseSpacePos z) (phaseSpaceFreq z) f
@[simp, grind =] theorem tfShiftLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p (0 : EuclideanSpace ℝ (ι ⊕ ι)) f = f := by simp [tfShiftLp]
/-- Projective composition law `ρ(z₁ + z₂) = exp (π i [z₁, z₂]) • ρ(z₁) (ρ(z₂) ·)` on `Lp`. -/
theorem tfShiftLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p (z₁ + z₂) f =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftLp p z₁ (tfShiftLp p z₂ f) := by
  simpa only [tfShiftLp, map_add, symplecticForm] using
    symmTFShiftLp_add p (phaseSpacePos z₁) (phaseSpaceFreq z₁)
      (phaseSpacePos z₂) (phaseSpaceFreq z₂) f
/-- Projective commutation law on `Lp`. -/
theorem tfShiftLp_comm (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p z₁ (tfShiftLp p z₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftLp p z₂ (tfShiftLp p z₁ f) :=
  projective_comm (fun w ↦ tfShiftLp p w) (tfShiftLp_add p) z₁ z₂ f
@[simp, grind =] theorem tfShiftLp_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (tfShiftLp p z).symm = tfShiftLp p (-z) := by simp [tfShiftLp]
/-- Natural-number powers of `tfShiftLp`: `ρ(n • z) = ρ(z)^[n]`. -/
theorem tfShiftLp_nsmul (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p (n • z) f = (tfShiftLp p z)^[n] f :=
  projective_nsmul (fun w ↦ (tfShiftLp p w).toEquiv) (tfShiftLp_zero p) (tfShiftLp_add p) n z f
/-- Integer powers of `tfShiftLp`: `ρ(k • z) = ρ(z)^k`. -/
theorem tfShiftLp_zsmul (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p (k • z) f = ((tfShiftLp p z).toEquiv ^ k) f :=
  projective_zsmul (fun w ↦ (tfShiftLp p w).toEquiv) (tfShiftLp_zero p) (tfShiftLp_add p)
    (fun w ↦ Equiv.ext fun g ↦ by
      change (tfShiftLp p w).symm g = tfShiftLp p (-w) g; rw [tfShiftLp_symm]) k z f

end TFShiftLp

/-! ### Translations, modulations, and symmetric time-frequency shifts on `𝓢'(E, ℂ)` -/

section TemperedOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def precompTemperedCLE (T : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ)) : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) where
  toLinearEquiv :=
    { toFun := PointwiseConvergenceCLM.precomp ℂ T.toContinuousLinearMap
      invFun := PointwiseConvergenceCLM.precomp ℂ T.symm.toContinuousLinearMap
      left_inv := fun u ↦ ContinuousLinearMap.ext fun φ ↦ by
        change u (T (T.symm φ)) = u φ; rw [T.apply_symm_apply]
      right_inv := fun u ↦ ContinuousLinearMap.ext fun φ ↦ by
        change u (T.symm (T φ)) = u φ; rw [T.symm_apply_apply]
      map_add' := (PointwiseConvergenceCLM.precomp ℂ T.toContinuousLinearMap).map_add
      map_smul' := (PointwiseConvergenceCLM.precomp ℂ T.toContinuousLinearMap).map_smul }
  continuous_toFun := (PointwiseConvergenceCLM.precomp ℂ T.toContinuousLinearMap).continuous
  continuous_invFun := (PointwiseConvergenceCLM.precomp ℂ T.symm.toContinuousLinearMap).continuous

/-- Translation `T_x : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ)` defined by `⟨T_x u, φ⟩ = ⟨u, T_{-x} φ⟩`. -/
def translateTempered (x : E) : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
  precompTemperedCLE (translateSchwartz (-x))
theorem translateTempered_def (x : E) (u : 𝓢'(E, ℂ)) :
    translateTempered x u =
      PointwiseConvergenceCLM.precomp ℂ (translateSchwartz (-x)).toContinuousLinearMap u := by rfl
@[simp, grind =] theorem translateTempered_apply (x : E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    translateTempered x u φ = u (translateSchwartz (-x) φ) := by rfl
@[simp, grind =] theorem translateTempered_zero (u : 𝓢'(E, ℂ)) :
    translateTempered (0 : E) u = u := by ext φ; simp
/-- Composition law `T_{x + y} = T_x ∘ T_y` on `𝓢'(E, ℂ)`. -/
theorem translateTempered_add (x y : E) (u : 𝓢'(E, ℂ)) :
    translateTempered (x + y) u = translateTempered x (translateTempered y u) := by
  ext φ; simp only [translateTempered_apply]
  rw [show -(x + y) = (-y) + (-x) by abel, translateSchwartz_add]
@[simp, grind =] theorem translateTempered_symm (x : E) :
    (translateTempered x).symm = translateTempered (-x) := by
  ext u φ
  change u ((translateSchwartz (-x)).symm φ) = u (translateSchwartz (-(-x)) φ)
  rw [translateSchwartz_symm]

end TemperedOps

section TemperedInnerOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modulation `M_ω : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ)` defined by `⟨M_ω u, φ⟩ = ⟨u, M_ω φ⟩`. -/
def modulateTempered (ω : E) : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
  precompTemperedCLE (modulateSchwartz ω)
theorem modulateTempered_def (ω : E) (u : 𝓢'(E, ℂ)) :
    modulateTempered ω u =
      PointwiseConvergenceCLM.precomp ℂ (modulateSchwartz ω).toContinuousLinearMap u := by rfl
@[simp, grind =] theorem modulateTempered_apply (ω : E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    modulateTempered ω u φ = u (modulateSchwartz ω φ) := by rfl
@[simp, grind =] theorem modulateTempered_zero (u : 𝓢'(E, ℂ)) :
    modulateTempered (0 : E) u = u := by ext φ; simp
/-- Composition law `M_{ω₁ + ω₂} = M_{ω₁} ∘ M_{ω₂}` on `𝓢'(E, ℂ)`. -/
theorem modulateTempered_add (ω₁ ω₂ : E) (u : 𝓢'(E, ℂ)) :
    modulateTempered (ω₁ + ω₂) u = modulateTempered ω₁ (modulateTempered ω₂ u) := by
  ext φ; simp only [modulateTempered_apply]; rw [add_comm ω₁ ω₂, modulateSchwartz_add]
@[simp, grind =] theorem modulateTempered_symm (ω : E) :
    (modulateTempered ω).symm = modulateTempered (-ω) := by
  ext u φ
  change u ((modulateSchwartz ω).symm φ) = u (modulateSchwartz (-ω) φ)
  rw [modulateSchwartz_symm]

/-- Symmetric time-frequency shift `ρ(x, ω)` on `𝓢'(E, ℂ)`, defined by
`⟨ρ(x, ω) u, φ⟩ = ⟨u, ρ(-x, ω) φ⟩`. -/
def symmTFShiftTempered (x ω : E) : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
  precompTemperedCLE (symmTFShiftSchwartz (-x) ω)
theorem symmTFShiftTempered_def (x ω : E) (u : 𝓢'(E, ℂ)) :
    symmTFShiftTempered x ω u =
      PointwiseConvergenceCLM.precomp ℂ (symmTFShiftSchwartz (-x) ω).toContinuousLinearMap u := by
  rfl
@[simp, grind =] theorem symmTFShiftTempered_apply (x ω : E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    symmTFShiftTempered x ω u φ = u (symmTFShiftSchwartz (-x) ω φ) := by rfl
/-- Factorization `symmTFShiftTempered x ω = T_{x/2} ∘ M_ω ∘ T_{x/2}` on `𝓢'(E, ℂ)`. -/
theorem symmTFShiftTempered_eq_comp (x ω : E) (u : 𝓢'(E, ℂ)) :
    symmTFShiftTempered x ω u =
      translateTempered ((2 : ℝ)⁻¹ • x)
        (modulateTempered ω (translateTempered ((2 : ℝ)⁻¹ • x) u)) := by
  ext φ; simp [symmTFShiftSchwartz_eq_comp, smul_neg]
@[simp, grind =] theorem symmTFShiftTempered_zero (u : 𝓢'(E, ℂ)) :
    symmTFShiftTempered (0 : E) 0 u = u := by ext φ; simp
/-- Projective composition law for `symmTFShiftTempered` on `𝓢'(E, ℂ)`. -/
theorem symmTFShiftTempered_add (x₁ ω₁ x₂ ω₂ : E) (u : 𝓢'(E, ℂ)) :
    symmTFShiftTempered (x₁ + x₂) (ω₁ + ω₂) u =
      Complex.exp (Real.pi * Complex.I * ((⟪x₁, ω₂⟫ - ⟪ω₁, x₂⟫ : ℝ) : ℂ)) •
        symmTFShiftTempered x₁ ω₁ (symmTFShiftTempered x₂ ω₂ u) := by
  ext φ
  simp only [symmTFShiftTempered_apply, smul_apply, smul_eq_mul]
  rw [show -(x₁ + x₂) = (-x₂) + (-x₁) by abel, show ω₁ + ω₂ = ω₂ + ω₁ by abel,
    symmTFShiftSchwartz_add (-x₂) ω₂ (-x₁) ω₁ φ, map_smul, smul_eq_mul]
  congr 3
  rw [inner_neg_left, inner_neg_right, real_inner_comm x₂ ω₁, real_inner_comm ω₂ x₁]
  push_cast; ring
@[simp, grind =] theorem symmTFShiftTempered_symm (x ω : E) :
    (symmTFShiftTempered x ω).symm = symmTFShiftTempered (-x) (-ω) := by
  ext u φ
  change u ((symmTFShiftSchwartz (-x) ω).symm φ) = u (symmTFShiftSchwartz (-(-x)) (-ω) φ)
  rw [symmTFShiftSchwartz_symm]

end TemperedInnerOps

section TFShiftTempered

variable {ι : Type*} [Fintype ι]

/-- Symmetric time-frequency shift `ρ(z)` on `𝓢'(EuclideanSpace ℝ ι, ℂ)`. -/
def tfShiftTempered (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) :=
  symmTFShiftTempered (phaseSpacePos z) (phaseSpaceFreq z)
theorem tfShiftTempered_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    tfShiftTempered z = symmTFShiftTempered (phaseSpacePos z) (phaseSpaceFreq z) := by rfl
@[simp, grind =] theorem tfShiftTempered_apply (z : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered z u φ = u (symmTFShiftSchwartz (-phaseSpacePos z) (phaseSpaceFreq z) φ) := by
  rfl
@[simp, grind =] theorem tfShiftTempered_zero (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered (0 : EuclideanSpace ℝ (ι ⊕ ι)) u = u := by simp [tfShiftTempered]
/-- Projective composition law `ρ(z₁ + z₂) = exp (π i [z₁, z₂]) • ρ(z₁) (ρ(z₂) ·)` on `𝓢'`. -/
theorem tfShiftTempered_add (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered (z₁ + z₂) u =
      Complex.exp (Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftTempered z₁ (tfShiftTempered z₂ u) := by
  simpa only [tfShiftTempered, map_add, symplecticForm] using
    symmTFShiftTempered_add (phaseSpacePos z₁) (phaseSpaceFreq z₁)
      (phaseSpacePos z₂) (phaseSpaceFreq z₂) u
/-- Projective commutation law on `𝓢'`. -/
theorem tfShiftTempered_comm (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered z₁ (tfShiftTempered z₂ u) =
      Complex.exp (-2 * Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftTempered z₂ (tfShiftTempered z₁ u) :=
  projective_comm (fun w ↦ tfShiftTempered w) tfShiftTempered_add z₁ z₂ u
@[simp, grind =] theorem tfShiftTempered_symm (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (tfShiftTempered z).symm = tfShiftTempered (-z) := by simp [tfShiftTempered]
/-- Natural-number powers of `tfShiftTempered`: `ρ(n • z) = ρ(z)^[n]`. -/
theorem tfShiftTempered_nsmul (n : ℕ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered (n • z) u = (tfShiftTempered z)^[n] u :=
  projective_nsmul (fun w ↦ (tfShiftTempered w).toEquiv) tfShiftTempered_zero
    tfShiftTempered_add n z u
/-- Integer powers of `tfShiftTempered`: `ρ(k • z) = ρ(z)^k`. -/
theorem tfShiftTempered_zsmul (k : ℤ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    tfShiftTempered (k • z) u = ((tfShiftTempered z).toEquiv ^ k) u :=
  projective_zsmul (fun w ↦ (tfShiftTempered w).toEquiv) tfShiftTempered_zero
    tfShiftTempered_add (fun w ↦ Equiv.ext fun v ↦ by
      change (tfShiftTempered w).symm v = tfShiftTempered (-w) v; rw [tfShiftTempered_symm]) k z u

end TFShiftTempered

/-! ### Embedding compatibility across `𝓢`, `Lp`, and `𝓢'` -/

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `SchwartzMap.toLp` intertwines `translateSchwartz` and `translateLp`. -/
theorem toLp_translateSchwartz (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E) (f : 𝓢(E, ℂ)) :
    (translateSchwartz x f).toLp p (volume : Measure E) =
      translateLp p x (f.toLp p (volume : Measure E)) :=
  Lp.ext <| by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    filter_upwards [(translateSchwartz x f).coeFn_toLp hp volume,
      coeFn_translateLp p x (f.toLp p volume),
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp hp volume)] with t h1 h2 h3
    simp only [Function.comp_apply] at h3; rw [h1, h2, h3, translateSchwartz_apply]

/-- `SchwartzMap.toLp` intertwines `modulateSchwartz` and `modulateLp`. -/
theorem toLp_modulateSchwartz (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E) (f : 𝓢(E, ℂ)) :
    (modulateSchwartz ω f).toLp p (volume : Measure E) =
      modulateLp p ω (f.toLp p (volume : Measure E)) :=
  Lp.ext <| by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    filter_upwards [(modulateSchwartz ω f).coeFn_toLp hp volume,
      coeFn_modulateLp p ω (f.toLp p volume), f.coeFn_toLp hp volume] with t h1 h2 h3
    rw [h1, h2, h3, modulateSchwartz_apply]

/-- `SchwartzMap.toLp` intertwines `symmTFShiftSchwartz` and `symmTFShiftLp`. -/
theorem toLp_symmTFShiftSchwartz (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E) (f : 𝓢(E, ℂ)) :
    (symmTFShiftSchwartz x ω f).toLp p (volume : Measure E) =
      symmTFShiftLp p x ω (f.toLp p (volume : Measure E)) := by
  simp only [symmTFShiftSchwartz_eq_comp, symmTFShiftLp, LinearIsometryEquiv.trans_apply,
    toLp_translateSchwartz, toLp_modulateSchwartz]

/-- `Lp.toTemperedDistribution` intertwines `translateLp` and `translateTempered`. -/
theorem toTemperedDistribution_translateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : E)
    (f : Lp ℂ p (volume : Measure E)) :
    Lp.toTemperedDistribution (translateLp p x f) =
      translateTempered x (Lp.toTemperedDistribution f) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply, translateTempered_apply, smul_eq_mul]
  calc ∫ t : E, φ t * translateLp p x f t
      = ∫ t : E, φ t * f (t - x) :=
        integral_congr_ae <| (coeFn_translateLp p x f).mono fun t ht ↦ by dsimp only; rw [ht]
    _ = ∫ s : E, φ (s + x) * f s := by
        simpa only [sub_add_cancel] using
          integral_sub_right_eq_self (μ := volume) (fun s : E ↦ φ (s + x) * f s) x
    _ = ∫ s : E, translateSchwartz (-x) φ s * f s := by simp

/-- `Lp.toTemperedDistribution` intertwines `modulateLp` and `modulateTempered`. -/
theorem toTemperedDistribution_modulateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : E)
    (f : Lp ℂ p (volume : Measure E)) :
    Lp.toTemperedDistribution (modulateLp p ω f) =
      modulateTempered ω (Lp.toTemperedDistribution f) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply, modulateTempered_apply, smul_eq_mul]
  refine integral_congr_ae <| (coeFn_modulateLp p ω f).mono fun t ht ↦ ?_
  dsimp only; rw [ht, modulateSchwartz_apply]; ring

/-- `Lp.toTemperedDistribution` intertwines `symmTFShiftLp` and `symmTFShiftTempered`. -/
theorem toTemperedDistribution_symmTFShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x ω : E)
    (f : Lp ℂ p (volume : Measure E)) :
    Lp.toTemperedDistribution (symmTFShiftLp p x ω f) =
      symmTFShiftTempered x ω (Lp.toTemperedDistribution f) := by
  rw [symmTFShiftLp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    symmTFShiftTempered_eq_comp, toTemperedDistribution_translateLp,
    toTemperedDistribution_modulateLp, toTemperedDistribution_translateLp]

/-- `SchwartzMap.toTemperedDistributionCLM` intertwines `translateSchwartz` and
`translateTempered`. -/
theorem toTemperedDistribution_translateSchwartz (x : E) (f : 𝓢(E, ℂ)) :
    SchwartzMap.toTemperedDistributionCLM E ℂ volume (translateSchwartz x f) =
      translateTempered x (SchwartzMap.toTemperedDistributionCLM E ℂ volume f) := by
  rw [← Lp.toTemperedDistribution_toLp_eq (p := 2), toLp_translateSchwartz,
    toTemperedDistribution_translateLp, Lp.toTemperedDistribution_toLp_eq]
/-- `SchwartzMap.toTemperedDistributionCLM` intertwines `modulateSchwartz` and `modulateTempered`.
-/
theorem toTemperedDistribution_modulateSchwartz (ω : E) (f : 𝓢(E, ℂ)) :
    SchwartzMap.toTemperedDistributionCLM E ℂ volume (modulateSchwartz ω f) =
      modulateTempered ω (SchwartzMap.toTemperedDistributionCLM E ℂ volume f) := by
  rw [← Lp.toTemperedDistribution_toLp_eq (p := 2), toLp_modulateSchwartz,
    toTemperedDistribution_modulateLp, Lp.toTemperedDistribution_toLp_eq]
/-- `SchwartzMap.toTemperedDistributionCLM` intertwines `symmTFShiftSchwartz` and
`symmTFShiftTempered`. -/
theorem toTemperedDistribution_symmTFShiftSchwartz (x ω : E) (f : 𝓢(E, ℂ)) :
    SchwartzMap.toTemperedDistributionCLM E ℂ volume (symmTFShiftSchwartz x ω f) =
      symmTFShiftTempered x ω (SchwartzMap.toTemperedDistributionCLM E ℂ volume f) := by
  rw [← Lp.toTemperedDistribution_toLp_eq (p := 2), toLp_symmTFShiftSchwartz,
    toTemperedDistribution_symmTFShiftLp, Lp.toTemperedDistribution_toLp_eq]

variable {ι : Type*} [Fintype ι]

/-- `SchwartzMap.toLp` intertwines `tfShiftSchwartz` and `tfShiftLp`. -/
theorem toLp_tfShiftSchwartz (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (tfShiftSchwartz z f).toLp p (volume : Measure (EuclideanSpace ℝ ι)) =
      tfShiftLp p z (f.toLp p (volume : Measure (EuclideanSpace ℝ ι))) :=
  toLp_symmTFShiftSchwartz p (phaseSpacePos z) (phaseSpaceFreq z) f

/-- `Lp.toTemperedDistribution` intertwines `tfShiftLp` and `tfShiftTempered`. -/
theorem toTemperedDistribution_tfShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    Lp.toTemperedDistribution (tfShiftLp p z f) =
      tfShiftTempered z (Lp.toTemperedDistribution f) :=
  toTemperedDistribution_symmTFShiftLp p (phaseSpacePos z) (phaseSpaceFreq z) f

/-- `SchwartzMap.toTemperedDistributionCLM` intertwines `tfShiftSchwartz` and `tfShiftTempered`. -/
theorem toTemperedDistribution_tfShiftSchwartz (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ ι) ℂ volume (tfShiftSchwartz z f) =
      tfShiftTempered z
        (SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ ι) ℂ volume f) :=
  toTemperedDistribution_symmTFShiftSchwartz (phaseSpacePos z) (phaseSpaceFreq z) f

end Embeddings

/-! ### Fourier intertwining and orbit continuity on `𝓢` and `𝓢'` -/

section TranslateContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma seminorm_translateSchwartz_le (k m : ℕ) {R : ℝ} (hR : 0 ≤ R) {x : E}
    (hx : ‖x‖ ≤ R) (g : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℂ k m (translateSchwartz x g) ≤
      (2 * (1 + R)) ^ k * ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun t ↦ ?_
  have ht : ‖t‖ ≤ (1 + R) * (1 + ‖t - x‖) := by
    have htri : ‖t‖ ≤ ‖t - x‖ + ‖x‖ := by simpa using norm_add_le (t - x) x
    nlinarith [norm_nonneg (t - x)]
  rw [show iteratedFDeriv ℝ m ⇑(translateSchwartz x g) t =
    iteratedFDeriv ℝ m ⇑g (t - x) from iteratedFDeriv_comp_sub m x t]
  have h1 := g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl le_rfl (t - x)
  calc ‖t‖ ^ k * ‖iteratedFDeriv ℝ m ⇑g (t - x)‖
      ≤ ((1 + R) * (1 + ‖t - x‖)) ^ k * ‖iteratedFDeriv ℝ m ⇑g (t - x)‖ := by gcongr
    _ = (1 + R) ^ k * ((1 + ‖t - x‖) ^ k * ‖iteratedFDeriv ℝ m ⇑g (t - x)‖) := by
        rw [mul_pow, mul_assoc]
    _ ≤ (1 + R) ^ k * (2 ^ k * ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * (1 + R)) ^ k * ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) g) := by
        rw [mul_pow]; ring

private lemma seminorm_translateSchwartz_sub_le (k m : ℕ) {x : E} (hx : ‖x‖ ≤ 1) (f : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℂ k m (translateSchwartz x f - f) ≤
      2 ^ k * ((Finset.Iic (k, m + 1)).sup (schwartzSeminormFamily ℂ E ℂ) f) * ‖x‖ := by
  set S : ℝ := (Finset.Iic (k, m + 1)).sup (schwartzSeminormFamily ℂ E ℂ) f
  have hS : 0 ≤ S := apply_nonneg _ f
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun t ↦ ?_
  have hfun : ⇑(translateSchwartz x f - f) = (fun s ↦ f (s - x)) - ⇑f := rfl
  have hftrans : ContDiff ℝ m (fun s : E ↦ f (s - x)) :=
    (f.smooth m).comp (contDiff_id.sub contDiff_const)
  rw [hfun, iteratedFDeriv_sub_apply hftrans.contDiffAt (f.smooth m).contDiffAt,
    iteratedFDeriv_comp_sub]
  set G := iteratedFDeriv ℝ m ⇑f
  have hGdiff : Differentiable ℝ G :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m)
  set M : ℝ := max 1 ‖t‖
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖t‖)
  have hbound : ∀ y ∈ segment ℝ (t - x) t, ‖fderiv ℝ G y‖ ≤ 2 ^ k * S / M ^ k := fun y hy ↦ by
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy
    have hty : ‖t - y‖ ≤ 1 := by
      have heq : t - y = a • x := by
        calc t - y = (a + b) • t - (a • (t - x) + b • t) := by rw [hab, one_smul, hy_eq]
          _ = a • x := by rw [add_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg ha]; nlinarith
    have hMy : M ≤ 1 + ‖y‖ := max_le (by linarith [norm_nonneg y]) <| by
      have htri : ‖t‖ ≤ ‖y‖ + ‖t - y‖ := by simpa [add_sub_cancel] using norm_add_le y (t - y)
      linarith
    rw [le_div_iff₀ (pow_pos hMpos k), mul_comm]
    calc M ^ k * ‖fderiv ℝ G y‖ = M ^ k * ‖iteratedFDeriv ℝ (m + 1) ⇑f y‖ := by
          rw [norm_fderiv_iteratedFDeriv]
      _ ≤ (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ (m + 1) ⇑f y‖ := by gcongr
      _ ≤ 2 ^ k * S := f.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m + 1)) le_rfl le_rfl y
  have hmv := (convex_segment (t - x) t).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hGdiff.differentiableAt) hbound (right_mem_segment ℝ (t - x) t)
    (left_mem_segment ℝ (t - x) t)
  rw [sub_sub_cancel_left, norm_neg] at hmv
  calc ‖t‖ ^ k * ‖G (t - x) - G t‖
      ≤ M ^ k * (2 ^ k * S / M ^ k * ‖x‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg t) (le_max_right 1 ‖t‖) k) hmv (norm_nonneg _)
          (pow_nonneg hMpos.le k)
    _ = 2 ^ k * S * ‖x‖ := by field_simp [(pow_pos hMpos k).ne']

/-- Orbit continuity of translation `x ↦ translateSchwartz x f` on `𝓢(E, ℂ)`. -/
theorem continuous_translateSchwartz (f : 𝓢(E, ℂ)) :
    Continuous (fun x : E ↦ translateSchwartz x f) := by
  have h0 : Tendsto (fun x : E ↦ translateSchwartz x f) (𝓝 0) (𝓝 f) := by
    rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f]
    intro ⟨k, m⟩ ε hε
    have hlim : Tendsto
        (fun x : E ↦ 2 ^ k * ((Finset.Iic (k, m + 1)).sup (schwartzSeminormFamily ℂ E ℂ) f) * ‖x‖)
        (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (continuous_norm.tendsto (0 : E)))
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one,
      hlim.eventually (Iio_mem_nhds hε)] with x hx hlt
    exact (seminorm_translateSchwartz_sub_le k m
      (by simpa [mem_closedBall_zero_iff] using hx) f).trans_lt hlt
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa [sub_self] using (by fun_prop : Continuous fun x : E ↦ x - x₀).tendsto x₀
  have hcomp := (translateSchwartz x₀).continuous.continuousAt.tendsto.comp (h0.comp hsub)
  exact hcomp.congr fun x ↦ by simp only [Function.comp_apply, ← translateSchwartz_add,
    add_sub_cancel]

/-- Joint continuity of the translation action `(x, g) ↦ translateSchwartz x g` on `E × 𝓢(E, ℂ)`.
-/
theorem continuous_translateSchwartz_uncurry :
    Continuous (fun p : E × 𝓢(E, ℂ) ↦ translateSchwartz p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, g₀⟩
  rw [ContinuousAt, (schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
  intro ⟨k, m⟩ ε hε
  set R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hterm1 : Tendsto
      (fun p : E × 𝓢(E, ℂ) ↦ (2 * (1 + R)) ^ k *
        ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) (p.2 - g₀)))
      (𝓝 (x₀, g₀)) (𝓝 0) := by
    have hsup : Continuous ⇑((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ)) :=
      (schwartz_withSeminorms ℂ E ℂ).continuous_finsetSup_seminorm (Finset.Iic (k, m))
    have hdiff : Tendsto (fun p : E × 𝓢(E, ℂ) ↦ p.2 - g₀) (𝓝 (x₀, g₀)) (𝓝 0) := by
      simpa [sub_self] using
        (by fun_prop : Continuous fun p : E × 𝓢(E, ℂ) ↦ p.2 - g₀).tendsto (x₀, g₀)
    have h0 : Tendsto (fun p : E × 𝓢(E, ℂ) ↦
        (Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) (p.2 - g₀)) (𝓝 (x₀, g₀)) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (hsup.tendsto 0).comp hdiff
    simpa using tendsto_const_nhds.mul h0
  have h2 : ∀ᶠ p : E × 𝓢(E, ℂ) in 𝓝 (x₀, g₀),
      SchwartzMap.seminorm ℂ k m (translateSchwartz p.1 g₀ - translateSchwartz x₀ g₀) < ε / 2 :=
    ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ (translateSchwartz x₀ g₀)).mp
      (((continuous_translateSchwartz g₀).comp continuous_fst).tendsto (x₀, g₀)) (k, m) (ε / 2)
      (half_pos hε)
  have hball : ∀ᶠ p : E × 𝓢(E, ℂ) in 𝓝 (x₀, g₀), p.1 ∈ Metric.closedBall x₀ 1 :=
    continuous_fst.tendsto (x₀, g₀) (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  filter_upwards [hball, hterm1.eventually (Iio_mem_nhds (half_pos hε)), h2] with ⟨x, g⟩ hx h1 h2'
  dsimp only at hx h1 h2'
  have hxR : ‖x‖ ≤ R := by
    have hdist : ‖x - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    linarith
  have hsplit : translateSchwartz x g - translateSchwartz x₀ g₀ =
      translateSchwartz x (g - g₀) + (translateSchwartz x g₀ - translateSchwartz x₀ g₀) := by
    rw [map_sub]; abel
  change SchwartzMap.seminorm ℂ k m (translateSchwartz x g - translateSchwartz x₀ g₀) < ε
  rw [hsplit]
  calc SchwartzMap.seminorm ℂ k m
        (translateSchwartz x (g - g₀) + (translateSchwartz x g₀ - translateSchwartz x₀ g₀))
      ≤ SchwartzMap.seminorm ℂ k m (translateSchwartz x (g - g₀)) +
          SchwartzMap.seminorm ℂ k m (translateSchwartz x g₀ - translateSchwartz x₀ g₀) :=
        map_add_le_add _ _ _
    _ ≤ (2 * (1 + R)) ^ k * ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E ℂ) (g - g₀)) +
          SchwartzMap.seminorm ℂ k m (translateSchwartz x g₀ - translateSchwartz x₀ g₀) := by
        gcongr
        exact seminorm_translateSchwartz_le k m hR hxR (g - g₀)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2'
    _ = ε := add_halves ε

/-- Weak* orbit continuity of `translateTempered` on `𝓢'(E, ℂ)`. -/
theorem continuous_translateTempered (u : 𝓢'(E, ℂ)) :
    Continuous (fun x : E ↦ translateTempered x u) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ by
    have heq : (fun x : E ↦ translateTempered x u φ) = fun x : E ↦ u (translateSchwartz (-x) φ) :=
      funext fun x ↦ translateTempered_apply x u φ
    rw [heq]; exact u.continuous.comp ((continuous_translateSchwartz φ).comp continuous_neg)

end TranslateContinuity

section FourierAndOrbitContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform turns modulation into translation: `𝓕 (M_ω f) = T_ω (𝓕 f)`. -/
theorem fourier_modulateSchwartz (ω : E) (f : 𝓢(E, ℂ)) :
    𝓕 (modulateSchwartz ω f) = translateSchwartz ω (𝓕 f) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, translateSchwartz_apply, SchwartzMap.fourier_coe]
  have hfun : (modulateSchwartz ω f : E → ℂ) = fun t ↦ Real.fourierChar ⟪t, ω⟫ • f t := by
    ext t; rw [modulateSchwartz_apply, modulateChar_eq_fourierChar, Circle.smul_def, smul_eq_mul]
  rw [hfun, TauCeti.fourier_fourierChar_smul]

/-- Fourier transform turns translation into modulation: `𝓕 (T_x f) = M_{-x} (𝓕 f)`. -/
theorem fourier_translateSchwartz (x : E) (f : 𝓢(E, ℂ)) :
    𝓕 (translateSchwartz x f) = modulateSchwartz (-x) (𝓕 f) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, modulateSchwartz_apply, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq]
  calc ∫ t : E, Real.fourierChar (-⟪t, ξ⟫) • translateSchwartz x f t
      = ∫ t : E, Real.fourierChar (-⟪t, ξ⟫) • f (t - x) := rfl
    _ = ∫ s : E, Real.fourierChar (-⟪s + x, ξ⟫) • f s := by
        simpa only [sub_add_cancel] using integral_sub_right_eq_self (μ := volume)
          (fun s : E ↦ Real.fourierChar (-⟪s + x, ξ⟫) • f s) x
    _ = ∫ s : E, modulateChar (-x) ξ * (Real.fourierChar (-⟪s, ξ⟫) • f s) := by
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        dsimp only
        rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, mul_smul, modulateChar_eq_fourierChar,
          show ⟪ξ, -x⟫ = -⟪x, ξ⟫ by rw [inner_neg_right, real_inner_comm]]
        simp only [Circle.smul_def, smul_eq_mul]; ring
    _ = modulateChar (-x) ξ * ∫ s : E, Real.fourierChar (-⟪s, ξ⟫) • f s := integral_const_mul _ _

/-- Orbit continuity of modulation `ω ↦ modulateSchwartz ω f` on `𝓢(E, ℂ)`. -/
theorem continuous_modulateSchwartz (f : 𝓢(E, ℂ)) :
    Continuous (fun ω : E ↦ modulateSchwartz ω f) := by
  have heq : (fun ω : E ↦ modulateSchwartz ω f) =
      fun ω : E ↦ 𝓕⁻ (translateSchwartz ω (𝓕 f)) := by
    ext ω t; rw [← fourier_modulateSchwartz, FourierTransform.fourierInv_fourier_eq]
  rw [heq]; exact FourierTransform.continuous_fourierInv.comp (continuous_translateSchwartz (𝓕 f))

/-- Joint orbit continuity `(x, ω) ↦ symmTFShiftSchwartz x ω f` on `𝓢(E, ℂ)`. -/
theorem continuous_symmTFShiftSchwartz (f : 𝓢(E, ℂ)) :
    Continuous (fun p : E × E ↦ symmTFShiftSchwartz p.1 p.2 f) := by
  have heq : (fun p : E × E ↦ symmTFShiftSchwartz p.1 p.2 f) =
      fun p : E × E ↦ Complex.exp (Real.pi * Complex.I * (⟪p.2, p.1⟫ : ℂ)) •
        translateSchwartz p.1 (modulateSchwartz p.2 f) :=
    funext fun ⟨x, ω⟩ ↦ symmTFShiftSchwartz_eq_smul_translate_modulate x ω f
  rw [heq]
  have hphase : Continuous (fun p : E × E ↦ Complex.exp (Real.pi * Complex.I * (⟪p.2, p.1⟫ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))
  exact hphase.smul (continuous_translateSchwartz_uncurry.comp
    (continuous_fst.prodMk ((continuous_modulateSchwartz f).comp continuous_snd)))
/-- Weak* orbit continuity of `modulateTempered` on `𝓢'(E, ℂ)`. -/
theorem continuous_modulateTempered (u : 𝓢'(E, ℂ)) :
    Continuous (fun ω : E ↦ modulateTempered ω u) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ by
    have heq : (fun ω : E ↦ modulateTempered ω u φ) = fun ω : E ↦ u (modulateSchwartz ω φ) :=
      funext fun ω ↦ modulateTempered_apply ω u φ
    rw [heq]; exact u.continuous.comp (continuous_modulateSchwartz φ)
/-- Weak* orbit continuity of `symmTFShiftTempered` on `𝓢'(E, ℂ)`. -/
theorem continuous_symmTFShiftTempered (u : 𝓢'(E, ℂ)) :
    Continuous (fun p : E × E ↦ symmTFShiftTempered p.1 p.2 u) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ by
    have heq : (fun p : E × E ↦ symmTFShiftTempered p.1 p.2 u φ) =
        (fun p : E × E ↦ u (symmTFShiftSchwartz p.1 p.2 φ)) ∘
          Prod.map (Neg.neg : E → E) (id : E → E) :=
      funext fun ⟨x, ω⟩ ↦ symmTFShiftTempered_apply x ω u φ
    rw [heq]
    exact (u.continuous.comp (continuous_symmTFShiftSchwartz φ)).comp
      (continuous_neg.prodMap continuous_id)

variable {ι : Type*} [Fintype ι]

/-- Strong orbit continuity `z ↦ tfShiftSchwartz z f` into `𝓢(EuclideanSpace ℝ ι, ℂ)`. -/
theorem continuous_tfShiftSchwartz (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ tfShiftSchwartz z f) :=
  (continuous_symmTFShiftSchwartz f).comp (phaseSpaceEquiv ι).continuous
/-- Weak* orbit continuity `z ↦ tfShiftTempered z u` into `𝓢'(EuclideanSpace ℝ ι, ℂ)`. -/
theorem continuous_tfShiftTempered (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ tfShiftTempered z u) :=
  (continuous_symmTFShiftTempered u).comp (phaseSpaceEquiv ι).continuous

end FourierAndOrbitContinuity

/-! ### Tensor-product factorization of symmetric time-frequency shifts -/

/-- Canonical linear isometric permutation of phase-space coordinates sending
`((x₁, ω₁), (x₂, ω₂))` to `((x₁, x₂), (ω₁, ω₂))`. -/
def phaseSpaceTensorPerm (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumSumSumComm ι₁ ι₁ ι₂ ι₂)
theorem phaseSpaceTensorPerm_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    phaseSpaceTensorPerm ι₁ ι₂ =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumSumSumComm ι₁ ι₁ ι₂ ι₂) := by rfl

section TensorFactorization

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

@[simp, grind =] theorem phaseSpaceTensorPerm_apply_inl_inl
    (z : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (i : ι₁) :
    phaseSpaceTensorPerm ι₁ ι₂ z (.inl (.inl i)) = z (.inl (.inl i)) := by rfl
@[simp, grind =] theorem phaseSpaceTensorPerm_apply_inl_inr
    (z : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (j : ι₂) :
    phaseSpaceTensorPerm ι₁ ι₂ z (.inl (.inr j)) = z (.inr (.inl j)) := by rfl
@[simp, grind =] theorem phaseSpaceTensorPerm_apply_inr_inl
    (z : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (i : ι₁) :
    phaseSpaceTensorPerm ι₁ ι₂ z (.inr (.inl i)) = z (.inl (.inr i)) := by rfl
@[simp, grind =] theorem phaseSpaceTensorPerm_apply_inr_inr
    (z : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (j : ι₂) :
    phaseSpaceTensorPerm ι₁ ι₂ z (.inr (.inr j)) = z (.inr (.inr j)) := by rfl

/-- `phaseSpaceTensorPerm` is Borel measurable. -/
theorem measurable_phaseSpaceTensorPerm : Measurable (phaseSpaceTensorPerm ι₁ ι₂) :=
  (phaseSpaceTensorPerm ι₁ ι₂).continuous.measurable

/-- `phaseSpaceTensorPerm` preserves the standard symplectic form by summing the symplectic forms
on the two factor phase spaces. -/
theorem symplecticForm_phaseSpaceTensorPerm (z w : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) :
    symplecticForm (phaseSpaceTensorPerm ι₁ ι₂ z) (phaseSpaceTensorPerm ι₁ ι₂ w) =
      symplecticForm (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd w).1 +
        symplecticForm (EuclideanSpace.sumEquivProd z).2 (EuclideanSpace.sumEquivProd w).2 := by
  simp only [symplecticForm, PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply,
    conj_trivial, phaseSpacePos_apply, phaseSpaceFreq_apply, phaseSpaceTensorPerm_apply_inl_inl,
    phaseSpaceTensorPerm_apply_inl_inr, phaseSpaceTensorPerm_apply_inr_inl,
    phaseSpaceTensorPerm_apply_inr_inr]
  have h1 : ∀ (v : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (k : ι₁ ⊕ ι₁),
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v).1 k = v (.inl k) := fun _ _ ↦ rfl
  have h2 : ∀ (v : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) (k : ι₂ ⊕ ι₂),
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v).2 k = v (.inr k) := fun _ _ ↦ rfl
  simp only [h1, h2]; ring

/-- Tensor-product factorization of symmetric time-frequency shifts:
`ρ(τ(z₁, z₂)) (f ⊗ g) = (ρ(z₁) f) ⊗ (ρ(z₂) g)`. -/
theorem tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor
    (z₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₁)) (z₂ : EuclideanSpace ℝ (ι₂ ⊕ ι₂))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    tfShiftSchwartz (phaseSpaceTensorPerm ι₁ ι₂ (EuclideanSpace.sumEquivProd.symm (z₁, z₂)))
        (sumTensor f g) =
      sumTensor (tfShiftSchwartz z₁ f) (tfShiftSchwartz z₂ g) := by
  ext s
  set z := phaseSpaceTensorPerm ι₁ ι₂ (EuclideanSpace.sumEquivProd.symm (z₁, z₂))
  have hpos1 : (EuclideanSpace.sumEquivProd (s - phaseSpacePos z)).1 =
      (EuclideanSpace.sumEquivProd s).1 - phaseSpacePos z₁ := by ext i; rfl
  have hpos2 : (EuclideanSpace.sumEquivProd (s - phaseSpacePos z)).2 =
      (EuclideanSpace.sumEquivProd s).2 - phaseSpacePos z₂ := by ext j; rfl
  have hinner_zx : ⟪phaseSpaceFreq z, phaseSpacePos z⟫ =
      ⟪phaseSpaceFreq z₁, phaseSpacePos z₁⟫ + ⟪phaseSpaceFreq z₂, phaseSpacePos z₂⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
      phaseSpaceFreq_apply, phaseSpacePos_apply, z, phaseSpaceTensorPerm_apply_inl_inl,
      phaseSpaceTensorPerm_apply_inl_inr, phaseSpaceTensorPerm_apply_inr_inl,
      phaseSpaceTensorPerm_apply_inr_inr]; rfl
  have hinner_zs : ⟪phaseSpaceFreq z, s⟫ =
      ⟪phaseSpaceFreq z₁, (EuclideanSpace.sumEquivProd s).1⟫ +
        ⟪phaseSpaceFreq z₂, (EuclideanSpace.sumEquivProd s).2⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
      phaseSpaceFreq_apply, z, phaseSpaceTensorPerm_apply_inr_inl,
      phaseSpaceTensorPerm_apply_inr_inr]; rfl
  simp only [tfShiftSchwartz_apply, sumTensor_apply_sumEquivProd, hpos1, hpos2, modulateChar,
    hinner_zx, hinner_zs]
  have hphase : ∀ a b c d : ℝ,
      Complex.exp (-Real.pi * Complex.I * ((a + b : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((c + d : ℝ) : ℂ)) =
        (Complex.exp (-Real.pi * Complex.I * (a : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))) *
        (Complex.exp (-Real.pi * Complex.I * (b : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ))) := fun a b c d ↦ by
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hphase]; ring

end TensorFactorization

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` -/

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: `stdSymplecticMatrix (Fin 1)` lies in the
symplectic group, the standard symplectic form is nondegenerate, and symmetric time-frequency
shifts are non-commuting on nonzero Schwartz functions. -/
theorem exists_noncommuting_tfShiftSchwartz :
    stdSymplecticMatrix (Fin 1) ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      ∃ (z₁ z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
        symplecticForm z₁ z₂ ≠ 0 ∧
          tfShiftSchwartz z₁ (tfShiftSchwartz z₂ f) ≠
            tfShiftSchwartz z₂ (tfShiftSchwartz z₁ f) := by
  refine ⟨SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin 1) ℝ), ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let z₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phaseSpaceMk e₀ 0
  let z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phaseSpaceMk 0 ((2 : ℝ)⁻¹ • e₀)
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
  have hsymp : symplecticForm z₁ z₂ = (2 : ℝ)⁻¹ := by simp [z₁, z₂, e₀, real_inner_smul_right]
  refine ⟨z₁, z₂, f, by rw [hsymp]; norm_num, fun hcomm ↦ ?_⟩
  have hrel := tfShiftSchwartz_comm z₁ z₂ f
  rw [hsymp, show -2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
      -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_smul, hcomm] at hrel
  have h2 : (2 : ℂ) • tfShiftSchwartz z₂ (tfShiftSchwartz z₁ f) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hrel
  have hzero : tfShiftSchwartz z₂ (tfShiftSchwartz z₁ f) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hf0 : f = 0 :=
    (tfShiftSchwartz z₁).injective <| (tfShiftSchwartz z₂).injective <| by simpa using hzero
  simpa [f] using congrArg (fun φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦ φ 0) hf0

end Witness

end Metaplectic

end
end
