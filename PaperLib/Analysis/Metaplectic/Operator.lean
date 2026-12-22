/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear
public import PaperLib.Analysis.Metaplectic.QuadraticChirp
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift

import PaperLib.Algebra.OptimalFactorizationsSymplectic.OptimalShear

/-!
# Metaplectic Operators via Five-Shear Symplectic Factorizations

This module constructs metaplectic operators `Â` on `𝓢(EuclideanSpace ℝ ι, ℂ)`,
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`, and `𝓢'(EuclideanSpace ℝ ι, ℂ)` for every
real symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, intertwining symmetric time-frequency
shifts with the natural linear symplectic action on phase space `EuclideanSpace ℝ (ι ⊕ ι)`:
`Â ρ(z) Â⁻¹ = ρ(A z)`.

The construction combines:
1. Exact intertwining identities for the three elementary generator families on all three spaces:
   quadratic chirps `ℭ_C` (lower symplectic shears `L_C`), the Euclidean Fourier transform `𝓕` and
   its inverse `𝓕⁻` (standard symplectic reflections `𝒥_ι` and `J_ι`), and Fourier-conjugated
   upper chirps `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` (upper symplectic shears `U_B`).
2. The universal five-shear factorization `SymplecticGroup.exists_five_shear_ululu`, decomposing
   every `A : Matrix.symplecticGroup ι ℝ` as `U_{B₁} L_{C₁} U_{B₂} L_{C₂} U_{B₃}` with symmetric
   blocks `B₁, C₁, B₂, C₂, B₃ : Matrix ι ι ℝ`, and defining `metaplecticSchwartz A`,
   `metaplecticLp A`, and `metaplecticTempered A` as the corresponding five-factor compositions.

## Main declarations

* Phase-space actions (`Metaplectic`): `stdSymplecticMatrix_mem_symplecticGroup`,
  `toEuclideanLin_J`, `toEuclideanLin_lowerSymplecticShear`,
  `toEuclideanLin_upperSymplecticShear`.
* Generator intertwining (`Metaplectic`): `chirpSchwartz_tfShiftSchwartz_conj`,
  `chirpLp_tfShiftLp_conj`, `chirpTempered_tfShiftTempered_conj`,
  `fourier_tfShiftSchwartz_conj`, `fourierInv_tfShiftSchwartz_conj`,
  `fourier_tfShiftLp_conj`, `fourierInv_tfShiftLp_conj`,
  `fourier_tfShiftTempered_conj`, `fourierInv_tfShiftTempered_conj`,
  `upperChirpSchwartz_tfShiftSchwartz_conj`, `upperChirpLp_tfShiftLp_conj`,
  `upperChirpTempered_tfShiftTempered_conj`.
* Five-shear metaplectic operators (`Metaplectic`): `metaplecticSchwartz`, `metaplecticLp`,
  `metaplecticTempered`, `metaplecticLp_norm_eq`, `metaplecticTempered_apply`,
  `metaplecticTempered_symm_apply`.
* Multi-space embedding compatibility (`Metaplectic`): `toLp_metaplecticSchwartz`,
  `toLp_metaplecticSchwartz_symm`, `toTemperedDistribution_metaplecticSchwartz`,
  `toTemperedDistribution_metaplecticSchwartz_symm`, `toTemperedDistribution_metaplecticLp`,
  `toTemperedDistribution_metaplecticLp_symm`.
* Stone–von Neumann intertwining and existence (`Metaplectic`):
  `metaplecticSchwartz_tfShiftSchwartz_conj`, `metaplecticSchwartz_tfShiftSchwartz`,
  `metaplecticSchwartz_symm_tfShiftSchwartz`, `metaplecticSchwartz_symm_tfShiftSchwartz_conj`,
  `metaplecticLp_tfShiftLp_conj`, `metaplecticLp_tfShiftLp`,
  `metaplecticLp_symm_tfShiftLp`, `metaplecticLp_symm_tfShiftLp_conj`,
  `metaplecticTempered_tfShiftTempered_conj`, `metaplecticTempered_tfShiftTempered`,
  `metaplecticTempered_symm_tfShiftTempered`, `metaplecticTempered_symm_tfShiftTempered_conj`,
  `exists_metaplectic_intertwiner`.
* Non-vacuity witnesses (`Metaplectic`): `metaplecticSchwartz_ne_refl_of_ne_one`,
  `metaplecticLp_ne_refl_of_ne_one`, `metaplecticTempered_ne_refl_of_ne_one`,
  `metaplecticSchwartz_fin_one_stdSymplecticMatrix_witness`.

## References

* Karlheinz Gröchenig, Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
  Representations*, arXiv:2505.03218 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace Matrix

namespace Metaplectic

/-! ### Phase-space linear actions and shared helpers -/

/-- The standard symplectic matrix `stdSymplecticMatrix ι` belongs to `Matrix.symplecticGroup ι ℝ`.
-/
theorem stdSymplecticMatrix_mem_symplecticGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdSymplecticMatrix ι ∈ Matrix.symplecticGroup ι ℝ := by
  rw [stdSymplecticMatrix_def]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem ι ℝ)

section PhaseSpaceActions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of `Matrix.J ι ℝ` sends `(x, ω)` to `(-ω, x)`. -/
@[simp, grind =]
theorem toEuclideanLin_J (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (Matrix.J ι ℝ) z =
      phaseSpaceMk (-phaseSpaceFreq z) (phaseSpacePos z) := by
  have hJ : Matrix.J ι ℝ = -stdSymplecticMatrix ι := by
    rw [stdSymplecticMatrix_def, neg_neg]
  rw [hJ, map_neg, LinearMap.neg_apply, toEuclideanLin_stdSymplecticMatrix, phaseSpaceMk_neg,
    neg_neg]

/-- Action of the lower symplectic shear `L_C` sends `(x, ω)` to `(x, ω + C x)`. -/
@[simp, grind =]
theorem toEuclideanLin_lowerSymplecticShear (C : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z =
      phaseSpaceMk (phaseSpacePos z)
        (phaseSpaceFreq z + Matrix.toEuclideanLin C (phaseSpacePos z)) := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.lowerSymplecticShear_def]
  cases k with
  | inl i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  | inr i =>
    simp only [phaseSpaceMk_apply_inr, PiLp.add_apply, phaseSpaceFreq_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← phaseSpacePos_apply]

/-- Action of the upper symplectic shear `U_B` sends `(x, ω)` to `(x + B ω, ω)`. -/
@[simp, grind =]
theorem toEuclideanLin_upperSymplecticShear (B : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z =
      phaseSpaceMk (phaseSpacePos z + Matrix.toEuclideanLin B (phaseSpaceFreq z))
        (phaseSpaceFreq z) := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.upperSymplecticShear_def]
  cases k with
  | inl i =>
    simp only [phaseSpaceMk_apply_inl, PiLp.add_apply, phaseSpacePos_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← phaseSpaceFreq_apply]
  | inr i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma toEuclideanLin_mul_apply (M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (M * N) z = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N z) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) z = z := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.one_mulVec]

private lemma stdSymplecticMatrix_mul_J :
    stdSymplecticMatrix ι * Matrix.J ι ℝ = 1 := by
  rw [stdSymplecticMatrix_def, Matrix.neg_mul, Matrix.J_squared, neg_neg]

private lemma stdSymplecticMatrix_mul_lowerSymplecticShear_mul_J (B : Matrix ι ι ℝ) :
    stdSymplecticMatrix ι * Matrix.lowerSymplecticShear (-B) * Matrix.J ι ℝ =
      Matrix.upperSymplecticShear B := by
  rw [stdSymplecticMatrix_def, Matrix.neg_J_mul_lowerSymplecticShear_mul_J, neg_neg]

end PhaseSpaceActions

section LpHelpers

variable {ι : Type*} [Fintype ι]

private lemma lp_eq_of_toLp
    {T S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hT : Continuous T) (hS : Continuous S)
    (h : ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), T (f.toLp 2) = S (f.toLp 2))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) : T f = S f :=
  DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    f (isClosed_eq hT hS) h

end LpHelpers

/-! ### Generator intertwining for chirps, Fourier transforms, and upper shears -/

section GeneratorIntertwining

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lower-shear generator intertwining on `𝓢`**: for every real symmetric matrix `C`, the
quadratic chirp automorphism `chirpSchwartz C` intertwines `tfShiftSchwartz z` with the lower
symplectic shear `Matrix.lowerSymplecticShear C`. -/
theorem chirpSchwartz_tfShiftSchwartz_conj {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    chirpSchwartz C (tfShiftSchwartz z ((chirpSchwartz C).symm f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z) f := by
  ext t
  set x := phaseSpacePos z
  set ω := phaseSpaceFreq z
  set Cx := Matrix.toEuclideanLin C x
  have hCx : Cx = WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)) :=
    Matrix.toLpLin_apply 2 2 C x
  have hquad := quadraticChirpFun_mul_neg_sub hC t x
  rw [← hCx] at hquad
  simp only [chirpSchwartz_apply, chirpSchwartz_symm, tfShiftSchwartz_apply,
    toEuclideanLin_lowerSymplecticShear, phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk]
  change quadraticChirpFun C t *
      (Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t *
        (quadraticChirpFun (-C) (t - x) * f (t - x))) =
    Complex.exp (-Real.pi * Complex.I * (⟪ω + Cx, x⟫ : ℂ)) *
      modulateChar (ω + Cx) t * f (t - x)
  have hrearr :
      quadraticChirpFun C t *
        (Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t *
          (quadraticChirpFun (-C) (t - x) * f (t - x))) =
      (quadraticChirpFun C t * quadraticChirpFun (-C) (t - x)) *
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t * f (t - x) := by
    ring
  rw [hrearr, hquad, ← modulateChar_def Cx t, modulateChar_add_left, inner_add_left,
    Complex.ofReal_add]
  have hexp :
      Complex.exp (-Real.pi * Complex.I * (⟪Cx, x⟫ : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * ((⟪ω, x⟫ : ℂ) + (⟪Cx, x⟫ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-Real.pi * Complex.I * (⟪Cx, x⟫ : ℂ)) * modulateChar Cx t *
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ)) * modulateChar ω t * f (t - x)
      = (Complex.exp (-Real.pi * Complex.I * (⟪Cx, x⟫ : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫ : ℂ))) *
          (modulateChar ω t * modulateChar Cx t) * f (t - x) := by ring
    _ = Complex.exp (-Real.pi * Complex.I * ((⟪ω, x⟫ : ℂ) + (⟪Cx, x⟫ : ℂ))) *
          (modulateChar ω t * modulateChar Cx t) * f (t - x) := by rw [hexp]

/-- **Lower-shear generator intertwining on `L²`**: for every real symmetric matrix `C`, the
isometry `chirpLp C` intertwines `tfShiftLp 2 z` with `Matrix.lowerSymplecticShear C`. -/
theorem chirpLp_tfShiftLp_conj {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    chirpLp C (tfShiftLp 2 z ((chirpLp C).symm f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z) f := by
  refine lp_eq_of_toLp
    ((chirpLp C).continuous.comp ((tfShiftLp 2 z).continuous.comp (chirpLp C).symm.continuous))
    (tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z)).continuous
    (fun g ↦ ?_) f
  simp only [Function.comp_apply]
  rw [chirpLp_symm, ← toLp_chirpSchwartz, ← toLp_tfShiftSchwartz, ← toLp_chirpSchwartz,
    ← chirpSchwartz_symm, chirpSchwartz_tfShiftSchwartz_conj hC, toLp_tfShiftSchwartz]

/-- **Lower-shear generator intertwining on `𝓢'`**: for every real symmetric matrix `C`, the
automorphism `chirpTempered C` intertwines `tfShiftTempered z` with
`Matrix.lowerSymplecticShear C`. -/
theorem chirpTempered_tfShiftTempered_conj {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    chirpTempered C (tfShiftTempered z ((chirpTempered C).symm u)) =
      tfShiftTempered (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z) u := by
  ext φ
  set z' := phaseSpaceMk (-phaseSpacePos z) (phaseSpaceFreq z)
  have hL :
      Matrix.toEuclideanLin (Matrix.lowerSymplecticShear (-C)) z' =
        phaseSpaceMk (-phaseSpacePos (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z))
          (phaseSpaceFreq (Matrix.toEuclideanLin (Matrix.lowerSymplecticShear C) z)) := by
    simp [z', map_neg]
  rw [chirpTempered_apply, tfShiftTempered_apply, chirpTempered_symm, chirpTempered_apply,
    tfShiftTempered_apply]
  congr 1
  have h1 :
      symmTFShiftSchwartz (-phaseSpacePos z) (phaseSpaceFreq z) (chirpSchwartz C φ) =
        tfShiftSchwartz z' ((chirpSchwartz (-C)).symm φ) := by
    simp [z']
  rw [h1, chirpSchwartz_tfShiftSchwartz_conj hC.neg, hL, tfShiftSchwartz_phaseSpaceMk]

/-- **Fourier generator intertwining on `𝓢`**: the Euclidean Fourier transform `𝓕` intertwines
`tfShiftSchwartz z` with `stdSymplecticMatrix ι` (`(x, ω) ↦ (ω, -x)`). -/
theorem fourier_tfShiftSchwartz_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓕 (tfShiftSchwartz z (𝓕⁻ f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z) f := by
  have hcomp :
      𝓕 (tfShiftSchwartz z (𝓕⁻ f)) =
        modulateSchwartz (-((2 : ℝ)⁻¹ • phaseSpacePos z))
          (translateSchwartz (phaseSpaceFreq z)
            (modulateSchwartz (-((2 : ℝ)⁻¹ • phaseSpacePos z)) f)) := by
    rw [tfShiftSchwartz_def, symmTFShiftSchwartz_eq_comp, fourier_translateSchwartz,
      fourier_modulateSchwartz, fourier_translateSchwartz, FourierTransform.fourier_fourierInv_eq]
  rw [hcomp]
  ext ξ
  simp only [modulateSchwartz_apply, translateSchwartz_apply, tfShiftSchwartz_apply,
    toEuclideanLin_stdSymplecticMatrix, phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk]
  rw [← mul_assoc, modulateChar_def, modulateChar_def, modulateChar_def, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  simp only [inner_neg_left, real_inner_smul_left, inner_sub_right]
  push_cast
  ring

/-- **Inverse Fourier generator intertwining on `𝓢`**: `𝓕⁻` intertwines `tfShiftSchwartz z` with
`Matrix.J ι ℝ` (`(x, ω) ↦ (-ω, x)`). -/
theorem fourierInv_tfShiftSchwartz_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓕⁻ (tfShiftSchwartz z (𝓕 f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) f := by
  have h := fourier_tfShiftSchwartz_conj (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) (𝓕 f)
  rw [FourierTransform.fourierInv_fourier_eq, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_J, toEuclideanLin_one_apply] at h
  rw [← h, FourierTransform.fourierInv_fourier_eq]

/-- **Fourier generator intertwining on `L²`**: the `L²` Fourier transform `𝓕` intertwines
`tfShiftLp 2 z` with `stdSymplecticMatrix ι`. -/
theorem fourier_tfShiftLp_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    𝓕 (tfShiftLp 2 z (𝓕⁻ f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z) f := by
  refine lp_eq_of_toLp
    (FourierTransform.continuous_fourier.comp
      ((tfShiftLp 2 z).continuous.comp FourierTransform.continuous_fourierInv))
    (tfShiftLp 2 (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z)).continuous
    (fun g ↦ ?_) f
  simp only [Function.comp_apply]
  rw [SchwartzMap.toLp_fourierInv_eq, ← toLp_tfShiftSchwartz, SchwartzMap.toLp_fourier_eq,
    fourier_tfShiftSchwartz_conj, toLp_tfShiftSchwartz]

/-- **Inverse Fourier generator intertwining on `L²`**: the `L²` inverse Fourier transform `𝓕⁻`
intertwines `tfShiftLp 2 z` with `Matrix.J ι ℝ`. -/
theorem fourierInv_tfShiftLp_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    𝓕⁻ (tfShiftLp 2 z (𝓕 f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) f := by
  have h := fourier_tfShiftLp_conj (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) (𝓕 f)
  rw [FourierTransform.fourierInv_fourier_eq, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_J, toEuclideanLin_one_apply] at h
  rw [← h, FourierTransform.fourierInv_fourier_eq]

/-- **Fourier generator intertwining on `𝓢'`**: the tempered Fourier transform `𝓕` intertwines
`tfShiftTempered z` with `stdSymplecticMatrix ι`. -/
theorem fourier_tfShiftTempered_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    𝓕 (tfShiftTempered z (𝓕⁻ u)) =
      tfShiftTempered (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z) u := by
  ext φ
  set z' := phaseSpaceMk (-phaseSpacePos z) (phaseSpaceFreq z)
  have hJ :
      Matrix.toEuclideanLin (Matrix.J ι ℝ) z' =
        phaseSpaceMk (-phaseSpacePos (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z))
          (phaseSpaceFreq (Matrix.toEuclideanLin (stdSymplecticMatrix ι) z)) := by
    simp [z']
  rw [TemperedDistribution.fourier_apply, tfShiftTempered_apply,
    TemperedDistribution.fourierInv_apply, tfShiftTempered_apply]
  congr 1
  have h1 :
      symmTFShiftSchwartz (-phaseSpacePos z) (phaseSpaceFreq z) (𝓕 φ) =
        tfShiftSchwartz z' (𝓕 φ) := by
    simp [z']
  rw [h1, fourierInv_tfShiftSchwartz_conj, hJ, tfShiftSchwartz_phaseSpaceMk]

/-- **Inverse Fourier generator intertwining on `𝓢'`**: the tempered inverse Fourier transform `𝓕⁻`
intertwines `tfShiftTempered z` with `Matrix.J ι ℝ`. -/
theorem fourierInv_tfShiftTempered_conj (z : EuclideanSpace ℝ (ι ⊕ ι))
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    𝓕⁻ (tfShiftTempered z (𝓕 u)) =
      tfShiftTempered (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) u := by
  have h := fourier_tfShiftTempered_conj (Matrix.toEuclideanLin (Matrix.J ι ℝ) z) (𝓕 u)
  rw [FourierTransform.fourierInv_fourier_eq, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_J, toEuclideanLin_one_apply] at h
  rw [← h, FourierTransform.fourierInv_fourier_eq]

/-- **Upper-shear generator intertwining on `𝓢`**: for every real symmetric matrix `B`, the
upper-shear generator `upperChirpSchwartz B` intertwines `tfShiftSchwartz z` with
`Matrix.upperSymplecticShear B`. -/
theorem upperChirpSchwartz_tfShiftSchwartz_conj {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpSchwartz B (tfShiftSchwartz z ((upperChirpSchwartz B).symm f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z) f := by
  rw [upperChirpSchwartz_apply, upperChirpSchwartz_symm, upperChirpSchwartz_apply,
    fourierInv_tfShiftSchwartz_conj, ← chirpSchwartz_symm (-B),
    chirpSchwartz_tfShiftSchwartz_conj hB.neg, fourier_tfShiftSchwartz_conj,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_lowerSymplecticShear_mul_J]

/-- **Upper-shear generator intertwining on `L²`**: for every real symmetric matrix `B`, the
upper-shear isometry `upperChirpLp B` intertwines `tfShiftLp 2 z` with
`Matrix.upperSymplecticShear B`. -/
theorem upperChirpLp_tfShiftLp_conj {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    upperChirpLp B (tfShiftLp 2 z ((upperChirpLp B).symm f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z) f := by
  rw [upperChirpLp_apply, upperChirpLp_symm, upperChirpLp_apply,
    fourierInv_tfShiftLp_conj, ← chirpLp_symm (-B),
    chirpLp_tfShiftLp_conj hB.neg, fourier_tfShiftLp_conj,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_lowerSymplecticShear_mul_J]

/-- **Upper-shear generator intertwining on `𝓢'`**: for every real symmetric matrix `B`, the
upper-shear automorphism `upperChirpTempered B` intertwines `tfShiftTempered z` with
`Matrix.upperSymplecticShear B`. -/
theorem upperChirpTempered_tfShiftTempered_conj {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpTempered B (tfShiftTempered z ((upperChirpTempered B).symm u)) =
      tfShiftTempered (Matrix.toEuclideanLin (Matrix.upperSymplecticShear B) z) u := by
  rw [upperChirpTempered_apply, upperChirpTempered_symm, upperChirpTempered_apply,
    fourierInv_tfShiftTempered_conj, ← chirpTempered_symm (-B),
    chirpTempered_tfShiftTempered_conj hB.neg, fourier_tfShiftTempered_conj,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    stdSymplecticMatrix_mul_lowerSymplecticShear_mul_J]

end GeneratorIntertwining

/-! ### Five-shear metaplectic operators on `𝓢`, `L²`, and `𝓢'` -/

section MetaplecticOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Existence of a five-shear `ululu` tuple `(B₁, C₁, B₂, C₂, B₃)` of symmetric real `ι × ι`
matrices factoring `A : Matrix.symplecticGroup ι ℝ`. -/
theorem exists_five_shear_tuple (A : Matrix.symplecticGroup ι ℝ) :
    ∃ t : Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ,
      t.1.IsSymm ∧ t.2.1.IsSymm ∧ t.2.2.1.IsSymm ∧ t.2.2.2.1.IsSymm ∧ t.2.2.2.2.IsSymm ∧
      A.val = Matrix.upperSymplecticShear t.1 * Matrix.lowerSymplecticShear t.2.1 *
        Matrix.upperSymplecticShear t.2.2.1 * Matrix.lowerSymplecticShear t.2.2.2.1 *
        Matrix.upperSymplecticShear t.2.2.2.2 := by
  obtain ⟨B₁, C₁, B₂, C₂, B₃, hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ :=
    SymplecticGroup.exists_five_shear_ululu A.property
  exact ⟨(B₁, C₁, B₂, C₂, B₃), hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩

/-- Canonical five-shear `ululu` tuple `(B₁, C₁, B₂, C₂, B₃)` of symmetric real `ι × ι` matrices
associated to `A : Matrix.symplecticGroup ι ℝ` such that
`A = U_{B₁} L_{C₁} U_{B₂} L_{C₂} U_{B₃}`. -/
def fiveShearTuple (A : Matrix.symplecticGroup ι ℝ) :
    Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℝ :=
  Classical.choose (exists_five_shear_tuple A)

theorem fiveShearTuple_def (A : Matrix.symplecticGroup ι ℝ) :
    fiveShearTuple A = Classical.choose (exists_five_shear_tuple A) := by
  rfl

/-- Symmetry and product specification of `Metaplectic.fiveShearTuple`. -/
theorem fiveShearTuple_spec (A : Matrix.symplecticGroup ι ℝ) :
    let t := fiveShearTuple A
    t.1.IsSymm ∧ t.2.1.IsSymm ∧ t.2.2.1.IsSymm ∧ t.2.2.2.1.IsSymm ∧ t.2.2.2.2.IsSymm ∧
      A.val = Matrix.upperSymplecticShear t.1 * Matrix.lowerSymplecticShear t.2.1 *
        Matrix.upperSymplecticShear t.2.2.1 * Matrix.lowerSymplecticShear t.2.2.2.1 *
        Matrix.upperSymplecticShear t.2.2.2.2 :=
  Classical.choose_spec (exists_five_shear_tuple A)

/-- Metaplectic operator `Â_𝓢 : 𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ)`
associated to a real symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, constructed via the
universal five-shear `ululu` factorization `A = U_{B₁} L_{C₁} U_{B₂} L_{C₂} U_{B₃}` as
`𝔘_{B₁} ∘ ℭ_{C₁} ∘ 𝔘_{B₂} ∘ ℭ_{C₂} ∘ 𝔘_{B₃}`. -/
def metaplecticSchwartz (A : Matrix.symplecticGroup ι ℝ) :
    𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  let t := fiveShearTuple A
  (upperChirpSchwartz t.2.2.2.2).trans
    ((chirpSchwartz t.2.2.2.1).trans
      ((upperChirpSchwartz t.2.2.1).trans
        ((chirpSchwartz t.2.1).trans (upperChirpSchwartz t.1))))

theorem metaplecticSchwartz_def (A : Matrix.symplecticGroup ι ℝ) :
    metaplecticSchwartz A =
      let t := fiveShearTuple A
      (upperChirpSchwartz t.2.2.2.2).trans
        ((chirpSchwartz t.2.2.2.1).trans
          ((upperChirpSchwartz t.2.2.1).trans
            ((chirpSchwartz t.2.1).trans (upperChirpSchwartz t.1)))) := by
  rfl

/-- Metaplectic operator `Â_{L²}` as a `ℂ`-linear isometric automorphism of
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`, associated to `A : Matrix.symplecticGroup ι ℝ`
via the five-shear composition of unitary chirps and Fourier-conjugated upper chirps. -/
def metaplecticLp (A : Matrix.symplecticGroup ι ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  let t := fiveShearTuple A
  (upperChirpLp t.2.2.2.2).trans
    ((chirpLp t.2.2.2.1).trans
      ((upperChirpLp t.2.2.1).trans
        ((chirpLp t.2.1).trans (upperChirpLp t.1))))

theorem metaplecticLp_def (A : Matrix.symplecticGroup ι ℝ) :
    metaplecticLp A =
      let t := fiveShearTuple A
      (upperChirpLp t.2.2.2.2).trans
        ((chirpLp t.2.2.2.1).trans
          ((upperChirpLp t.2.2.1).trans
            ((chirpLp t.2.1).trans (upperChirpLp t.1)))) := by
  rfl

/-- Metaplectic operator `Â_{𝓢'} : 𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ)`
associated to a real symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, constructed as the
compatible five-shear automorphism on tempered distributions. -/
def metaplecticTempered (A : Matrix.symplecticGroup ι ℝ) :
    𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) :=
  let t := fiveShearTuple A
  (upperChirpTempered t.2.2.2.2).trans
    ((chirpTempered t.2.2.2.1).trans
      ((upperChirpTempered t.2.2.1).trans
        ((chirpTempered t.2.1).trans (upperChirpTempered t.1))))

theorem metaplecticTempered_def (A : Matrix.symplecticGroup ι ℝ) :
    metaplecticTempered A =
      let t := fiveShearTuple A
      (upperChirpTempered t.2.2.2.2).trans
        ((chirpTempered t.2.2.2.1).trans
          ((upperChirpTempered t.2.2.1).trans
            ((chirpTempered t.2.1).trans (upperChirpTempered t.1)))) := by
  rfl

/-- The `L²` metaplectic operator preserves the `L²` norm. -/
theorem metaplecticLp_norm_eq (A : Matrix.symplecticGroup ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ‖metaplecticLp A f‖ = ‖f‖ :=
  (metaplecticLp A).norm_map f

end MetaplecticOperators

section ConjTransposeHelpers

variable {ι : Type*} [Fintype ι]

private lemma conjSchwartz_fourierInv_conjSchwartz (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    conjSchwartz (𝓕⁻ (conjSchwartz φ)) = 𝓕 φ := by
  ext ξ
  rw [conjSchwartz_apply, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq,
    Real.fourier_eq, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [conjSchwartz_apply, Circle.smul_def, smul_eq_mul, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, ← modulateChar_eq_fourierChar,
    star_modulateChar]
  rw [show -⟪t, ξ⟫ = ⟪t, -ξ⟫ by rw [inner_neg_right], ← modulateChar_eq_fourierChar]

private lemma conjSchwartz_fourier_conjSchwartz (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    conjSchwartz (𝓕 (conjSchwartz φ)) = 𝓕⁻ φ := by
  have h := conjSchwartz_fourierInv_conjSchwartz (conjSchwartz φ)
  rw [conjSchwartz_conjSchwartz] at h
  rw [← h, conjSchwartz_conjSchwartz]

private lemma conjSchwartz_chirpSchwartz_symm_conjSchwartz (C : Matrix ι ι ℝ)
    (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    conjSchwartz ((chirpSchwartz C).symm (conjSchwartz φ)) = chirpSchwartz C φ := by
  ext t
  simp [chirpSchwartz_apply, chirpSchwartz_symm, star_quadraticChirpFun]

private lemma conjSchwartz_upperChirpSchwartz_symm_conjSchwartz (B : Matrix ι ι ℝ)
    (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    conjSchwartz ((upperChirpSchwartz B).symm (conjSchwartz φ)) = upperChirpSchwartz B φ := by
  rw [upperChirpSchwartz_symm, upperChirpSchwartz_apply, upperChirpSchwartz_eq_fourierInv]
  calc
    conjSchwartz (𝓕 (chirpSchwartz (- -B) (𝓕⁻ (conjSchwartz φ))))
      = conjSchwartz (𝓕 (conjSchwartz (conjSchwartz (chirpSchwartz (- -B)
          (conjSchwartz (conjSchwartz (𝓕⁻ (conjSchwartz φ)))))))) := by simp
    _ = 𝓕⁻ (conjSchwartz (chirpSchwartz (- -B) (conjSchwartz (𝓕 φ)))) := by
          rw [conjSchwartz_fourier_conjSchwartz, conjSchwartz_fourierInv_conjSchwartz]
    _ = 𝓕⁻ (chirpSchwartz (-B) (𝓕 φ)) := by
          rw [← chirpSchwartz_symm (-B), conjSchwartz_chirpSchwartz_symm_conjSchwartz]

end ConjTransposeHelpers

section MetaplecticProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! #### Transpose evaluation formula on `𝓢'` -/

/-- Distributional evaluation formula for `metaplecticTempered A`: under the canonical bilinear
pairing, `metaplecticTempered A` is the transpose of `φ ↦ conj (Â_𝓢⁻¹ (conj φ))`. -/
theorem metaplecticTempered_apply (A : Matrix.symplecticGroup ι ℝ)
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    metaplecticTempered A u φ =
      u (conjSchwartz ((metaplecticSchwartz A).symm (conjSchwartz φ))) := by
  set t := fiveShearTuple A
  change upperChirpTempered t.1 (chirpTempered t.2.1 (upperChirpTempered t.2.2.1
      (chirpTempered t.2.2.2.1 (upperChirpTempered t.2.2.2.2 u)))) φ =
    u (conjSchwartz ((upperChirpSchwartz t.2.2.2.2).symm
      ((chirpSchwartz t.2.2.2.1).symm
        ((upperChirpSchwartz t.2.2.1).symm
          ((chirpSchwartz t.2.1).symm
            ((upperChirpSchwartz t.1).symm (conjSchwartz φ)))))))
  rw [upperChirpTempered_apply_apply, chirpTempered_apply, upperChirpTempered_apply_apply,
    chirpTempered_apply, upperChirpTempered_apply_apply]
  congr 1
  rw [← conjSchwartz_upperChirpSchwartz_symm_conjSchwartz t.2.2.2.2,
    ← conjSchwartz_chirpSchwartz_symm_conjSchwartz t.2.2.2.1,
    ← conjSchwartz_upperChirpSchwartz_symm_conjSchwartz t.2.2.1,
    ← conjSchwartz_chirpSchwartz_symm_conjSchwartz t.2.1,
    ← conjSchwartz_upperChirpSchwartz_symm_conjSchwartz t.1]
  simp only [conjSchwartz_conjSchwartz]

/-- Distributional evaluation formula for `(metaplecticTempered A).symm`: under the canonical
bilinear pairing, `(metaplecticTempered A).symm` is the transpose of
`φ ↦ conj (Â_𝓢 (conj φ))`. -/
theorem metaplecticTempered_symm_apply (A : Matrix.symplecticGroup ι ℝ)
    (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticTempered A).symm u φ =
      u (conjSchwartz (metaplecticSchwartz A (conjSchwartz φ))) := by
  have h := metaplecticTempered_apply A ((metaplecticTempered A).symm u)
    (conjSchwartz (metaplecticSchwartz A (conjSchwartz φ)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply, conjSchwartz_conjSchwartz,
    ContinuousLinearEquiv.symm_apply_apply] using h.symm

/-! #### Multi-space embedding compatibility -/

/-- Compatibility of `metaplecticSchwartz` and `metaplecticLp` under the canonical embedding
`𝓢 ↪ L²`. -/
theorem toLp_metaplecticSchwartz (A : Matrix.symplecticGroup ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticSchwartz A f).toLp 2 = metaplecticLp A (f.toLp 2) := by
  set t := fiveShearTuple A
  change (upperChirpSchwartz t.1 (chirpSchwartz t.2.1 (upperChirpSchwartz t.2.2.1
      (chirpSchwartz t.2.2.2.1 (upperChirpSchwartz t.2.2.2.2 f))))).toLp 2 =
    upperChirpLp t.1 (chirpLp t.2.1 (upperChirpLp t.2.2.1
      (chirpLp t.2.2.2.1 (upperChirpLp t.2.2.2.2 (f.toLp 2)))))
  rw [toLp_upperChirpSchwartz, toLp_chirpSchwartz, toLp_upperChirpSchwartz,
    toLp_chirpSchwartz, toLp_upperChirpSchwartz]

/-- Compatibility of `(metaplecticSchwartz A).symm` and `(metaplecticLp A).symm` under `𝓢 ↪ L²`.
-/
theorem toLp_metaplecticSchwartz_symm (A : Matrix.symplecticGroup ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ((metaplecticSchwartz A).symm f).toLp 2 = (metaplecticLp A).symm (f.toLp 2) :=
  (metaplecticLp A).injective <| by
    rw [← toLp_metaplecticSchwartz, ContinuousLinearEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]

/-- Compatibility of `metaplecticSchwartz` and `metaplecticTempered` under the canonical embedding
`𝓢 ↪ 𝓢'`. -/
theorem toTemperedDistribution_metaplecticSchwartz (A : Matrix.symplecticGroup ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticSchwartz A f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      metaplecticTempered A (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  set t := fiveShearTuple A
  change (upperChirpSchwartz t.1 (chirpSchwartz t.2.1 (upperChirpSchwartz t.2.2.1
      (chirpSchwartz t.2.2.2.1 (upperChirpSchwartz t.2.2.2.2 f)))) :
      𝓢'(EuclideanSpace ℝ ι, ℂ)) =
    upperChirpTempered t.1 (chirpTempered t.2.1 (upperChirpTempered t.2.2.1
      (chirpTempered t.2.2.2.1 (upperChirpTempered t.2.2.2.2
        (f : 𝓢'(EuclideanSpace ℝ ι, ℂ))))))
  rw [toTemperedDistribution_upperChirpSchwartz, toTemperedDistribution_chirpSchwartz,
    toTemperedDistribution_upperChirpSchwartz, toTemperedDistribution_chirpSchwartz,
    toTemperedDistribution_upperChirpSchwartz]

/-- Compatibility of `(metaplecticSchwartz A).symm` and `(metaplecticTempered A).symm` under
`𝓢 ↪ 𝓢'`. -/
theorem toTemperedDistribution_metaplecticSchwartz_symm (A : Matrix.symplecticGroup ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ((metaplecticSchwartz A).symm f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      (metaplecticTempered A).symm (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :=
  (metaplecticTempered A).injective <| by
    rw [← toTemperedDistribution_metaplecticSchwartz, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Compatibility of `metaplecticLp` and `metaplecticTempered` under the canonical embedding
`L² ↪ 𝓢'`. -/
theorem toTemperedDistribution_metaplecticLp (A : Matrix.symplecticGroup ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ((metaplecticLp A f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
        𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      metaplecticTempered A (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  set t := fiveShearTuple A
  change ((upperChirpLp t.1 (chirpLp t.2.1 (upperChirpLp t.2.2.1
      (chirpLp t.2.2.2.1 (upperChirpLp t.2.2.2.2 f)))) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
    upperChirpTempered t.1 (chirpTempered t.2.1 (upperChirpTempered t.2.2.1
      (chirpTempered t.2.2.2.1 (upperChirpTempered t.2.2.2.2
        (f : 𝓢'(EuclideanSpace ℝ ι, ℂ))))))
  rw [toTemperedDistribution_upperChirpLp, toTemperedDistribution_chirpLp,
    toTemperedDistribution_upperChirpLp, toTemperedDistribution_chirpLp,
    toTemperedDistribution_upperChirpLp]

/-- Compatibility of `(metaplecticLp A).symm` and `(metaplecticTempered A).symm` under `L² ↪ 𝓢'`.
-/
theorem toTemperedDistribution_metaplecticLp_symm (A : Matrix.symplecticGroup ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    (((metaplecticLp A).symm f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
        𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      (metaplecticTempered A).symm (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :=
  (metaplecticTempered A).injective <| by
    rw [← toTemperedDistribution_metaplecticLp, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]

/-! #### Stone–von Neumann intertwining on `𝓢`, `L²`, and `𝓢'` -/

/-- **Stone–von Neumann intertwining on `𝓢`**: `Â_𝓢 ρ(z) Â_𝓢⁻¹ = ρ(A z)`. -/
theorem metaplecticSchwartz_tfShiftSchwartz_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    metaplecticSchwartz A (tfShiftSchwartz z ((metaplecticSchwartz A).symm f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin A.val z) f := by
  obtain ⟨hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ := fiveShearTuple_spec A
  set t := fiveShearTuple A
  change upperChirpSchwartz t.1 (chirpSchwartz t.2.1 (upperChirpSchwartz t.2.2.1
      (chirpSchwartz t.2.2.2.1 (upperChirpSchwartz t.2.2.2.2
        (tfShiftSchwartz z ((upperChirpSchwartz t.2.2.2.2).symm
          ((chirpSchwartz t.2.2.2.1).symm
            ((upperChirpSchwartz t.2.2.1).symm
              ((chirpSchwartz t.2.1).symm ((upperChirpSchwartz t.1).symm f)))))))))) =
    tfShiftSchwartz (Matrix.toEuclideanLin A.val z) f
  rw [upperChirpSchwartz_tfShiftSchwartz_conj hB₃,
    chirpSchwartz_tfShiftSchwartz_conj hC₂,
    upperChirpSchwartz_tfShiftSchwartz_conj hB₂,
    chirpSchwartz_tfShiftSchwartz_conj hC₁,
    upperChirpSchwartz_tfShiftSchwartz_conj hB₁,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  rw [← hfac]

/-- Intertwining identity on `𝓢` in direct form: `Â_𝓢 (ρ(z) f) = ρ(A z) (Â_𝓢 f)`. -/
theorem metaplecticSchwartz_tfShiftSchwartz (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    metaplecticSchwartz A (tfShiftSchwartz z f) =
      tfShiftSchwartz (Matrix.toEuclideanLin A.val z) (metaplecticSchwartz A f) := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    metaplecticSchwartz_tfShiftSchwartz_conj A z (metaplecticSchwartz A f)

/-- Intertwining identity for `(metaplecticSchwartz A).symm`:
`Â_𝓢⁻¹ (ρ(A z) f) = ρ(z) (Â_𝓢⁻¹ f)`. -/
theorem metaplecticSchwartz_symm_tfShiftSchwartz (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticSchwartz A).symm (tfShiftSchwartz (Matrix.toEuclideanLin A.val z) f) =
      tfShiftSchwartz z ((metaplecticSchwartz A).symm f) := by
  rw [← metaplecticSchwartz_tfShiftSchwartz_conj A z f,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Inverse conjugation intertwining on `𝓢`: `Â_𝓢⁻¹ ρ(z) Â_𝓢 = ρ(A⁻¹ z)`. -/
theorem metaplecticSchwartz_symm_tfShiftSchwartz_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticSchwartz A).symm (tfShiftSchwartz z (metaplecticSchwartz A f)) =
      tfShiftSchwartz (Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z) f := by
  set w := Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z
  have hAw : Matrix.toEuclideanLin A.val w = z := by
    rw [← toEuclideanLin_mul_apply, show A.val * (A⁻¹ : Matrix.symplecticGroup ι ℝ).val = 1 from
      congrArg Subtype.val (mul_inv_cancel A), toEuclideanLin_one_apply]
  have h := metaplecticSchwartz_symm_tfShiftSchwartz A w (metaplecticSchwartz A f)
  simpa only [hAw, ContinuousLinearEquiv.symm_apply_apply] using h

/-- **Stone–von Neumann intertwining on `L²`**: `Â_{L²} ρ(z) Â_{L²}⁻¹ = ρ(A z)`. -/
theorem metaplecticLp_tfShiftLp_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    metaplecticLp A (tfShiftLp 2 z ((metaplecticLp A).symm f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin A.val z) f := by
  obtain ⟨hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ := fiveShearTuple_spec A
  set t := fiveShearTuple A
  change upperChirpLp t.1 (chirpLp t.2.1 (upperChirpLp t.2.2.1
      (chirpLp t.2.2.2.1 (upperChirpLp t.2.2.2.2
        (tfShiftLp 2 z ((upperChirpLp t.2.2.2.2).symm
          ((chirpLp t.2.2.2.1).symm
            ((upperChirpLp t.2.2.1).symm
              ((chirpLp t.2.1).symm ((upperChirpLp t.1).symm f)))))))))) =
    tfShiftLp 2 (Matrix.toEuclideanLin A.val z) f
  rw [upperChirpLp_tfShiftLp_conj hB₃,
    chirpLp_tfShiftLp_conj hC₂,
    upperChirpLp_tfShiftLp_conj hB₂,
    chirpLp_tfShiftLp_conj hC₁,
    upperChirpLp_tfShiftLp_conj hB₁,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  rw [← hfac]

/-- Intertwining identity on `L²` in direct form: `Â_{L²} (ρ(z) f) = ρ(A z) (Â_{L²} f)`. -/
theorem metaplecticLp_tfShiftLp (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    metaplecticLp A (tfShiftLp 2 z f) =
      tfShiftLp 2 (Matrix.toEuclideanLin A.val z) (metaplecticLp A f) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    metaplecticLp_tfShiftLp_conj A z (metaplecticLp A f)

/-- Intertwining identity for `(metaplecticLp A).symm`:
`Â_{L²}⁻¹ (ρ(A z) f) = ρ(z) (Â_{L²}⁻¹ f)`. -/
theorem metaplecticLp_symm_tfShiftLp (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    (metaplecticLp A).symm (tfShiftLp 2 (Matrix.toEuclideanLin A.val z) f) =
      tfShiftLp 2 z ((metaplecticLp A).symm f) := by
  rw [← metaplecticLp_tfShiftLp_conj A z f, LinearIsometryEquiv.symm_apply_apply]

/-- Inverse conjugation intertwining on `L²`: `Â_{L²}⁻¹ ρ(z) Â_{L²} = ρ(A⁻¹ z)`. -/
theorem metaplecticLp_symm_tfShiftLp_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    (metaplecticLp A).symm (tfShiftLp 2 z (metaplecticLp A f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z) f := by
  set w := Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z
  have hAw : Matrix.toEuclideanLin A.val w = z := by
    rw [← toEuclideanLin_mul_apply, show A.val * (A⁻¹ : Matrix.symplecticGroup ι ℝ).val = 1 from
      congrArg Subtype.val (mul_inv_cancel A), toEuclideanLin_one_apply]
  have h := metaplecticLp_symm_tfShiftLp A w (metaplecticLp A f)
  simpa only [hAw, LinearIsometryEquiv.symm_apply_apply] using h

/-- **Stone–von Neumann intertwining on `𝓢'`**: `Â_{𝓢'} ρ(z) Â_{𝓢'}⁻¹ = ρ(A z)`. -/
theorem metaplecticTempered_tfShiftTempered_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    metaplecticTempered A (tfShiftTempered z ((metaplecticTempered A).symm u)) =
      tfShiftTempered (Matrix.toEuclideanLin A.val z) u := by
  obtain ⟨hB₁, hC₁, hB₂, hC₂, hB₃, hfac⟩ := fiveShearTuple_spec A
  set t := fiveShearTuple A
  change upperChirpTempered t.1 (chirpTempered t.2.1 (upperChirpTempered t.2.2.1
      (chirpTempered t.2.2.2.1 (upperChirpTempered t.2.2.2.2
        (tfShiftTempered z ((upperChirpTempered t.2.2.2.2).symm
          ((chirpTempered t.2.2.2.1).symm
            ((upperChirpTempered t.2.2.1).symm
              ((chirpTempered t.2.1).symm ((upperChirpTempered t.1).symm u)))))))))) =
    tfShiftTempered (Matrix.toEuclideanLin A.val z) u
  rw [upperChirpTempered_tfShiftTempered_conj hB₃,
    chirpTempered_tfShiftTempered_conj hC₂,
    upperChirpTempered_tfShiftTempered_conj hB₂,
    chirpTempered_tfShiftTempered_conj hC₁,
    upperChirpTempered_tfShiftTempered_conj hB₁,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  rw [← hfac]

/-- Intertwining identity on `𝓢'` in direct form: `Â_{𝓢'} (ρ(z) u) = ρ(A z) (Â_{𝓢'} u)`. -/
theorem metaplecticTempered_tfShiftTempered (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    metaplecticTempered A (tfShiftTempered z u) =
      tfShiftTempered (Matrix.toEuclideanLin A.val z) (metaplecticTempered A u) := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    metaplecticTempered_tfShiftTempered_conj A z (metaplecticTempered A u)

/-- Intertwining identity for `(metaplecticTempered A).symm`:
`Â_{𝓢'}⁻¹ (ρ(A z) u) = ρ(z) (Â_{𝓢'}⁻¹ u)`. -/
theorem metaplecticTempered_symm_tfShiftTempered (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticTempered A).symm (tfShiftTempered (Matrix.toEuclideanLin A.val z) u) =
      tfShiftTempered z ((metaplecticTempered A).symm u) := by
  rw [← metaplecticTempered_tfShiftTempered_conj A z u,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Inverse conjugation intertwining on `𝓢'`: `Â_{𝓢'}⁻¹ ρ(z) Â_{𝓢'} = ρ(A⁻¹ z)`. -/
theorem metaplecticTempered_symm_tfShiftTempered_conj (A : Matrix.symplecticGroup ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    (metaplecticTempered A).symm (tfShiftTempered z (metaplecticTempered A u)) =
      tfShiftTempered (Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z) u := by
  set w := Matrix.toEuclideanLin (A⁻¹ : Matrix.symplecticGroup ι ℝ).val z
  have hAw : Matrix.toEuclideanLin A.val w = z := by
    rw [← toEuclideanLin_mul_apply, show A.val * (A⁻¹ : Matrix.symplecticGroup ι ℝ).val = 1 from
      congrArg Subtype.val (mul_inv_cancel A), toEuclideanLin_one_apply]
  have h := metaplecticTempered_symm_tfShiftTempered A w (metaplecticTempered A u)
  simpa only [hAw, ContinuousLinearEquiv.symm_apply_apply] using h

/-- **Existence and multi-space compatibility of metaplectic operators**: for every real symplectic
matrix `A ∈ Matrix.symplecticGroup ι ℝ`, there exist compatible automorphisms on
`𝓢(EuclideanSpace ℝ ι, ℂ)`, `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`, and
`𝓢'(EuclideanSpace ℝ ι, ℂ)` intertwining `ρ(z)` with `ρ(A z)` across all three spaces. -/
theorem exists_metaplectic_intertwiner {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hA : A ∈ Matrix.symplecticGroup ι ℝ) :
    ∃ (U_S : 𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ))
      (U_L2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
      (U_S' : 𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ)),
      (∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), (U_S f).toLp 2 = U_L2 (f.toLp 2)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
        (U_S f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) = U_S' (f : 𝓢'(EuclideanSpace ℝ ι, ℂ))) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        ((U_L2 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
          𝓢'(EuclideanSpace ℝ ι, ℂ)) = U_S' (f : 𝓢'(EuclideanSpace ℝ ι, ℂ))) ∧
      (∀ (z : EuclideanSpace ℝ (ι ⊕ ι)) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        U_S (tfShiftSchwartz z (U_S.symm f)) = tfShiftSchwartz (Matrix.toEuclideanLin A z) f) ∧
      (∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
        U_L2 (tfShiftLp 2 z (U_L2.symm f)) = tfShiftLp 2 (Matrix.toEuclideanLin A z) f) ∧
      (∀ (z : EuclideanSpace ℝ (ι ⊕ ι)) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)),
        U_S' (tfShiftTempered z (U_S'.symm u)) =
          tfShiftTempered (Matrix.toEuclideanLin A z) u) :=
  ⟨metaplecticSchwartz ⟨A, hA⟩, metaplecticLp ⟨A, hA⟩, metaplecticTempered ⟨A, hA⟩,
    toLp_metaplecticSchwartz ⟨A, hA⟩,
    toTemperedDistribution_metaplecticSchwartz ⟨A, hA⟩,
    toTemperedDistribution_metaplecticLp ⟨A, hA⟩,
    metaplecticSchwartz_tfShiftSchwartz_conj ⟨A, hA⟩,
    metaplecticLp_tfShiftLp_conj ⟨A, hA⟩,
    metaplecticTempered_tfShiftTempered_conj ⟨A, hA⟩⟩

end MetaplecticProperties

/-! ### Non-vacuity witnesses -/

section NonVacuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every non-identity symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, the Schwartz
metaplectic operator `metaplecticSchwartz A` is nontrivial (distinct from the identity
automorphism). -/
theorem metaplecticSchwartz_ne_refl_of_ne_one {A : Matrix.symplecticGroup ι ℝ} (hA : A.val ≠ 1) :
    metaplecticSchwartz A ≠ ContinuousLinearEquiv.refl ℂ _ := by
  intro h
  have hlin : Matrix.toEuclideanLin A.val ≠ Matrix.toEuclideanLin (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
    fun heq ↦ hA (Matrix.toEuclideanLin.injective heq)
  have hex : ∃ z : EuclideanSpace ℝ (ι ⊕ ι), Matrix.toEuclideanLin A.val z ≠ z := by
    by_contra hall
    push Not at hall
    exact hlin (LinearMap.ext fun z ↦ by rw [hall z, toEuclideanLin_one_apply])
  obtain ⟨z, hz⟩ := hex
  have hshift : ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
      tfShiftSchwartz (-z + Matrix.toEuclideanLin A.val z) f =
        Complex.exp
          (Real.pi * Complex.I * (symplecticForm (-z) (Matrix.toEuclideanLin A.val z) : ℂ)) • f :=
    fun f ↦ by
      have hconj := metaplecticSchwartz_tfShiftSchwartz_conj A z f
      rw [h, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.refl_apply] at hconj
      rw [tfShiftSchwartz_add, ← hconj, ← tfShiftSchwartz_symm,
        ContinuousLinearEquiv.symm_apply_apply]
  have h0 := (eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul hshift).1
  exact hz (neg_add_eq_zero.mp h0).symm

/-- For every non-identity symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, the `L²`
metaplectic operator `metaplecticLp A` is nontrivial. -/
theorem metaplecticLp_ne_refl_of_ne_one {A : Matrix.symplecticGroup ι ℝ} (hA : A.val ≠ 1) :
    metaplecticLp A ≠ LinearIsometryEquiv.refl ℂ _ := by
  intro h
  refine metaplecticSchwartz_ne_refl_of_ne_one hA ?_
  refine ContinuousLinearEquiv.ext <| funext fun f ↦ ?_
  apply SchwartzMap.injective_toLp (p := 2) two_ne_zero (μ := volume)
  dsimp only
  rw [toLp_metaplecticSchwartz, h]
  rfl

/-- For every non-identity symplectic matrix `A : Matrix.symplecticGroup ι ℝ`, the tempered
metaplectic operator `metaplecticTempered A` is nontrivial. -/
theorem metaplecticTempered_ne_refl_of_ne_one {A : Matrix.symplecticGroup ι ℝ} (hA : A.val ≠ 1) :
    metaplecticTempered A ≠ ContinuousLinearEquiv.refl ℂ _ := by
  intro h
  refine metaplecticSchwartz_ne_refl_of_ne_one hA ?_
  refine ContinuousLinearEquiv.ext <| funext fun f ↦ ?_
  have hconj : conjSchwartz (metaplecticSchwartz A f) = conjSchwartz f := by
    ext t
    have hev := congrArg
      (fun e : 𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) ↦
        e.symm (TemperedDistribution.delta t) (conjSchwartz f)) h
    simpa only [metaplecticTempered_symm_apply, TemperedDistribution.delta_apply,
      conjSchwartz_conjSchwartz, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] using hev
  simpa only [conjSchwartz_conjSchwartz, ContinuousLinearEquiv.refl_apply] using
    congrArg conjSchwartz hconj

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: for the standard symplectic matrix
`A = ⟨stdSymplecticMatrix (Fin 1), _⟩`, the metaplectic operator `metaplecticSchwartz A`
intertwines `ρ(x, ω)` with `ρ(ω, -x)` and is nontrivial on `𝓢`, `L²`, and `𝓢'`. -/
theorem metaplecticSchwartz_fin_one_stdSymplecticMatrix_witness :
    let A : Matrix.symplecticGroup (Fin 1) ℝ :=
      ⟨stdSymplecticMatrix (Fin 1), stdSymplecticMatrix_mem_symplecticGroup (Fin 1)⟩
    (∀ (x ω : EuclideanSpace ℝ (Fin 1)) (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      metaplecticSchwartz A
          (tfShiftSchwartz (phaseSpaceMk x ω) ((metaplecticSchwartz A).symm f)) =
        tfShiftSchwartz (phaseSpaceMk ω (-x)) f) ∧
      metaplecticSchwartz A ≠ ContinuousLinearEquiv.refl ℂ _ ∧
      metaplecticLp A ≠ LinearIsometryEquiv.refl ℂ _ ∧
      metaplecticTempered A ≠ ContinuousLinearEquiv.refl ℂ _ := by
  let A : Matrix.symplecticGroup (Fin 1) ℝ :=
    ⟨stdSymplecticMatrix (Fin 1), stdSymplecticMatrix_mem_symplecticGroup (Fin 1)⟩
  have hne : A.val ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inl 0)
    dsimp only [A] at h00
    rw [stdSymplecticMatrix_eq_fromBlocks] at h00
    simp at h00
  refine ⟨fun x ω f ↦ ?_,
    metaplecticSchwartz_ne_refl_of_ne_one hne,
    metaplecticLp_ne_refl_of_ne_one hne,
    metaplecticTempered_ne_refl_of_ne_one hne⟩
  simpa only [A, toEuclideanLin_stdSymplecticMatrix, phaseSpacePos_phaseSpaceMk,
    phaseSpaceFreq_phaseSpaceMk] using
    metaplecticSchwartz_tfShiftSchwartz_conj A (phaseSpaceMk x ω) f

end NonVacuity

end Metaplectic

end
end
