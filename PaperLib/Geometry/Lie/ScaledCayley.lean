/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.Geometry.Euclidean.CayleyTransform
public import PaperLib.Geometry.Lie.QuadraticGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scaled Matrix Cayley Retractions and Retraction Calculus

The scaled matrix Cayley retraction $\mathrm{cay}(\xi) = (1 - \xi/2)^{-1}(1 + \xi/2)$ with its
right trivialization $\mathrm{d\,cay}_\xi$ and inverse $\mathrm{d\,cay}_\xi^{-1}$, quadratic
group and Lie algebra preservation, Fréchet retraction identities, left/right-invariant discrete
variation formulas, and continuous similarity and trace-power invariants.

## Main declarations

* **Scaled Cayley transform & differentials**:
  `Matrix.scaledCayley`, `Matrix.scaledCayley_eq_mul_inv`, `Matrix.scaledCayley_eq_orthCayley`,
  `Matrix.isUnit_scaledCayley`, `Matrix.scaledCayley_neg`, `Matrix.scaledCayley_conjTranspose`,
  `Matrix.scaledCayley_mem_quadraticSubgroup`, `Matrix.dScaledCayley`,
  `Matrix.dScaledCayleyInv`, `Matrix.dScaledCayleyCLM`, `Matrix.dScaledCayleyInvCLM`,
  `Matrix.dScaledCayleyInv_dScaledCayley`, `Matrix.dScaledCayley_dScaledCayleyInv`,
  `Matrix.dScaledCayleyInv_mem_quadraticLieSubalgebra`,
  `Matrix.dScaledCayley_mem_quadraticLieSubalgebra`,
  `Matrix.frobeniusRealInner_dScaledCayleyInv_left`,
  `Matrix.frobeniusRealInner_dScaledCayley_left`, `Matrix.dScaledCayleyInv_conj_scaledCayley`.
* **Retraction calculus & variations**: `Matrix.hasFDerivAt_inv_frobenius`,
  `Matrix.hasFDerivAt_scaledCayley`, `Matrix.hasFDerivAt_scaledCayley_rightTriv`,
  `Matrix.hasFDerivAt_scaledCayley_zero`, `Matrix.hasDerivAt_inv_apply`,
  `Matrix.rightTriv_eq_conj_neg_of_hasFDerivAt`,
  `Matrix.rightTrivInv_conj_eq_neg_of_hasFDerivAt`,
  `Matrix.left_retraction_variation_eq`, `Matrix.right_retraction_variation_eq`,
  `Matrix.hasDerivAt_conj_eq_zero_of_hasDerivAt_bracket`,
  `Matrix.hasDerivAt_trace_pow_eq_zero_of_bracket`.

## References

* Clauson Carvalho da Silva, Christian Lessig, *Variational symplectic diagonally implicit
  Runge-Kutta methods for isospectral systems*, arXiv:2112.13721 (2022) (source licensed under
  CC BY 4.0).
-/

open Filter Topology
open scoped Matrix

@[expose] public section

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma conjTranspose_real_smul_scaled {n 𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (A : Matrix n n 𝕜) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply]
  exact star_smul r (A j i)

open scoped Matrix.Norms.Frobenius

/-! ### Scaled Cayley Retraction and Right Trivialization -/

section ScaledCayley

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Scaled Cayley transform `cay(ξ) = (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)`. -/
noncomputable def scaledCayley (ξ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)

/-- Definitional unfolding of `Matrix.scaledCayley`. -/
theorem scaledCayley_def (ξ : Matrix n n 𝕜) :
    scaledCayley ξ = (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ) := rfl

/-- `Matrix.scaledCayley 0 = 1`. -/
@[simp, grind =]
theorem scaledCayley_zero : scaledCayley (0 : Matrix n n 𝕜) = 1 := by simp [scaledCayley]

private lemma commute_one_sub_one_add_half (ξ : Matrix n n 𝕜) :
    Commute (1 - (1 / 2 : ℝ) • ξ) (1 + (1 / 2 : ℝ) • ξ) :=
  (Commute.one_left _).sub_left ((Commute.one_right _).add_right (Commute.refl _))

/-- The factors of `Matrix.scaledCayley` commute:
`(1 - ξ/2)⁻¹ * (1 + ξ/2) = (1 + ξ/2) * (1 - ξ/2)⁻¹`. -/
theorem scaledCayley_eq_mul_inv (ξ : Matrix n n 𝕜) :
    scaledCayley ξ = (1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by
  by_cases h : IsUnit (1 - (1 / 2 : ℝ) • ξ).det
  · calc scaledCayley ξ
        = (1 - (1 / 2 : ℝ) • ξ)⁻¹ *
            ((1 + (1 / 2 : ℝ) • ξ) * ((1 - (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹)) := by
          rw [mul_nonsing_inv _ h, Matrix.mul_one, scaledCayley]
      _ = ((1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 - (1 / 2 : ℝ) • ξ)) *
            ((1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹) := by
          rw [← Matrix.mul_assoc ((1 + _)), (commute_one_sub_one_add_half ξ).symm.eq]
          simp only [Matrix.mul_assoc]
      _ = (1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by
          rw [nonsing_inv_mul _ h, Matrix.one_mul]
  · rw [scaledCayley, nonsing_inv_apply_not_isUnit _ h, Matrix.zero_mul, Matrix.mul_zero]

/-- Bridge to `PaperLib.Geometry.Euclidean.CayleyTransform`: over `ℝ`,
`scaledCayley ξ = orthCayley (-((1 / 2 : ℝ) • ξ))`. -/
theorem scaledCayley_eq_orthCayley (ξ : Matrix n n ℝ) :
    scaledCayley ξ = orthCayley (-((1 / 2 : ℝ) • ξ)) := by
  rw [scaledCayley_eq_mul_inv, orthCayley_def, sub_neg_eq_add, sub_eq_add_neg]

/-- Conjugate transpose commutes with `Matrix.scaledCayley`: `(cay(ξ))ᴴ = cay(ξᴴ)`. -/
theorem scaledCayley_conjTranspose (ξ : Matrix n n 𝕜) :
    (scaledCayley ξ)ᴴ = scaledCayley (ξᴴ) := by
  have hsm : ((1 / 2 : ℝ) • ξ)ᴴ = (1 / 2 : ℝ) • ξᴴ := conjTranspose_real_smul_scaled (1 / 2) ξ
  rw [scaledCayley, conjTranspose_mul, conjTranspose_add, conjTranspose_one,
    conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_one, hsm,
    ← scaledCayley_eq_mul_inv]

/-- `scaledCayley ξ` is a unit whenever both `1 - ξ/2` and `1 + ξ/2` are units. -/
theorem isUnit_scaledCayley {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    IsUnit (scaledCayley ξ) := by
  have hinv : IsUnit (1 - (1 / 2 : ℝ) • ξ)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [det_nonsing_inv]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hsub).ringInverse)
  exact hinv.mul hadd

/-- `scaledCayley (-ξ) = (scaledCayley ξ)⁻¹` whenever both `1 - ξ/2` and `1 + ξ/2` are units. -/
theorem scaledCayley_neg {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    scaledCayley (-ξ) = (scaledCayley ξ)⁻¹ := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  refine (Matrix.inv_eq_right_inv (A := scaledCayley ξ) (B := scaledCayley (-ξ)) ?_).symm
  rw [scaledCayley_def ξ, scaledCayley_def (-ξ), smul_neg, sub_neg_eq_add, ← sub_eq_add_neg,
    Matrix.mul_assoc, ← Matrix.mul_assoc (1 + (1 / 2 : ℝ) • ξ), mul_nonsing_inv _ hdadd,
    Matrix.one_mul, nonsing_inv_mul _ hdsub]

/-- Under `hsub` and `hadd`, `scaledCayley (-ξ) * scaledCayley ξ = 1`. -/
theorem scaledCayley_neg_mul {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    scaledCayley (-ξ) * scaledCayley ξ = 1 := by
  have hu : IsUnit (scaledCayley ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_scaledCayley hsub hadd)
  rw [scaledCayley_neg hsub hadd, nonsing_inv_mul _ hu]

/-- Under `hsub` and `hadd`, `scaledCayley ξ * scaledCayley (-ξ) = 1`. -/
theorem scaledCayley_mul_neg {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    scaledCayley ξ * scaledCayley (-ξ) = 1 := by
  have hu : IsUnit (scaledCayley ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_scaledCayley hsub hadd)
  rw [scaledCayley_neg hsub hadd, mul_nonsing_inv _ hu]

private lemma mul_one_sub_half_of_mem_quadratic {J ξ : Matrix n n 𝕜}
    (hξ : ξ ∈ quadraticLieSubalgebra J) :
    J * (1 - (1 / 2 : ℝ) • ξ) = (1 + (1 / 2 : ℝ) • ξ)ᴴ * J := by
  have hsm : ((1 / 2 : ℝ) • ξ)ᴴ = (1 / 2 : ℝ) • ξᴴ := conjTranspose_real_smul_scaled (1 / 2) ξ
  have hξ' : J * ξ = -(ξᴴ * J) := eq_neg_of_add_eq_zero_left (mem_quadraticLieSubalgebra.mp hξ)
  rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_add, conjTranspose_one, hsm,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hξ', smul_neg, sub_neg_eq_add]

private lemma mul_one_add_half_of_mem_quadratic {J ξ : Matrix n n 𝕜}
    (hξ : ξ ∈ quadraticLieSubalgebra J) :
    J * (1 + (1 / 2 : ℝ) • ξ) = (1 - (1 / 2 : ℝ) • ξ)ᴴ * J := by
  have hsm : ((1 / 2 : ℝ) • ξ)ᴴ = (1 / 2 : ℝ) • ξᴴ := conjTranspose_real_smul_scaled (1 / 2) ξ
  have hξ' : J * ξ = -(ξᴴ * J) := eq_neg_of_add_eq_zero_left (mem_quadraticLieSubalgebra.mp hξ)
  rw [Matrix.mul_add, Matrix.mul_one, conjTranspose_sub, conjTranspose_one, hsm,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hξ', smul_neg, sub_eq_add_neg]

private lemma inv_conjTranspose_mul_J {A B J : Matrix n n 𝕜} (hAJ : Aᴴ * J = J * B)
    (hdA : IsUnit A.det) (hdB : IsUnit B.det) :
    (Aᴴ)⁻¹ * J = J * B⁻¹ := by
  have huA : IsUnit (Aᴴ).det := by rw [det_conjTranspose]; exact hdA.star
  calc (Aᴴ)⁻¹ * J = (Aᴴ)⁻¹ * (J * (B * B⁻¹)) := by rw [mul_nonsing_inv _ hdB, Matrix.mul_one]
    _ = ((Aᴴ)⁻¹ * (Aᴴ * J)) * B⁻¹ := by
        rw [← Matrix.mul_assoc J B, ← hAJ]; simp only [Matrix.mul_assoc]
    _ = J * B⁻¹ := by rw [← Matrix.mul_assoc (Aᴴ)⁻¹, nonsing_inv_mul _ huA, Matrix.one_mul]

/-- When `J` is invertible and `ξ ∈ g_J`, `1 + ξ/2` is a unit iff `1 - ξ/2` is a unit. -/
theorem isUnit_one_add_half_iff_isUnit_one_sub_half_of_mem_quadraticLieSubalgebra
    {J ξ : Matrix n n 𝕜} (hJ : IsUnit J) (hξ : ξ ∈ quadraticLieSubalgebra J) :
    IsUnit (1 + (1 / 2 : ℝ) • ξ) ↔ IsUnit (1 - (1 / 2 : ℝ) • ξ) := by
  have hdet : J.det * (1 - (1 / 2 : ℝ) • ξ).det = star (1 + (1 / 2 : ℝ) • ξ).det * J.det := by
    rw [← det_mul, mul_one_sub_half_of_mem_quadratic hξ, det_mul, det_conjTranspose]
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hdet_eq : (1 - (1 / 2 : ℝ) • ξ).det = star (1 + (1 / 2 : ℝ) • ξ).det :=
    hJd.mul_left_cancel (by simpa [mul_comm J.det] using hdet)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet_eq, isUnit_star]

/-- For `ξ ∈ g_J` with `1 ± ξ/2` invertible, `cay(ξ)` belongs to `G_J`. -/
theorem scaledCayley_mem_quadraticSubgroup {J ξ : Matrix n n 𝕜}
    (hξ : ξ ∈ quadraticLieSubalgebra J)
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    (isUnit_scaledCayley hsub hadd).unit ∈ quadraticSubgroup J := by
  rw [mem_quadraticSubgroup]
  change (scaledCayley ξ)ᴴ * J * scaledCayley ξ = J
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  have hJ1 := (mul_one_sub_half_of_mem_quadratic hξ).symm
  have hJ2 := (mul_one_add_half_of_mem_quadratic hξ).symm
  have hJinv := inv_conjTranspose_mul_J hJ2 hdsub hdadd
  rw [scaledCayley_eq_mul_inv, conjTranspose_mul, conjTranspose_nonsing_inv]
  calc ((1 - (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)ᴴ * J *
          ((1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹)
      = ((1 - (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * ((1 + (1 / 2 : ℝ) • ξ)ᴴ * J) *
          (1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (((1 - (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * J) * (1 - (1 / 2 : ℝ) • ξ) *
          (1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by
        rw [hJ1]; simp only [Matrix.mul_assoc]
    _ = J * ((1 + (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)) *
          ((1 - (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹) := by
        rw [hJinv]; simp only [Matrix.mul_assoc]; congr 2
        rw [← Matrix.mul_assoc (1 - _), (commute_one_sub_one_add_half ξ).eq, Matrix.mul_assoc]
    _ = J := by
        rw [nonsing_inv_mul _ hdadd, mul_nonsing_inv _ hdsub, Matrix.mul_one, Matrix.mul_one]

/-- Right-trivialized differential of `scaledCayley`:
`dcay_ξ(η) = (1 - ξ/2)⁻¹ * η * (1 + ξ/2)⁻¹`. -/
noncomputable def dScaledCayley (ξ η : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹

/-- Inverse right-trivialized differential of `scaledCayley`:
`dcay⁻¹_ξ(η) = (1 - ξ/2) * η * (1 + ξ/2)`. -/
noncomputable def dScaledCayleyInv (ξ η : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 - (1 / 2 : ℝ) • ξ) * η * (1 + (1 / 2 : ℝ) • ξ)

/-- Definitional unfolding of `Matrix.dScaledCayley`. -/
theorem dScaledCayley_def (ξ η : Matrix n n 𝕜) :
    dScaledCayley ξ η = (1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹ := rfl

/-- Definitional unfolding of `Matrix.dScaledCayleyInv`. -/
theorem dScaledCayleyInv_def (ξ η : Matrix n n 𝕜) :
    dScaledCayleyInv ξ η = (1 - (1 / 2 : ℝ) • ξ) * η * (1 + (1 / 2 : ℝ) • ξ) := rfl

/-- `Matrix.dScaledCayley 0 η = η`. -/
@[simp, grind =]
theorem dScaledCayley_zero (η : Matrix n n 𝕜) : dScaledCayley (0 : Matrix n n 𝕜) η = η := by
  simp [dScaledCayley]

/-- `Matrix.dScaledCayleyInv 0 η = η`. -/
@[simp, grind =]
theorem dScaledCayleyInv_zero (η : Matrix n n 𝕜) : dScaledCayleyInv (0 : Matrix n n 𝕜) η = η := by
  simp [dScaledCayleyInv]

section FrobeniusCLM

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Continuous `ℝ`-linear bundle of `Matrix.dScaledCayley ξ`. -/
noncomputable def dScaledCayleyCLM (ξ : Matrix n n 𝕜) : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜)
    (1 - (1 / 2 : ℝ) • ξ)⁻¹ (1 + (1 / 2 : ℝ) • ξ)⁻¹

/-- Continuous `ℝ`-linear bundle of `Matrix.dScaledCayleyInv ξ`. -/
noncomputable def dScaledCayleyInvCLM (ξ : Matrix n n 𝕜) : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜)
    (1 - (1 / 2 : ℝ) • ξ) (1 + (1 / 2 : ℝ) • ξ)

/-- Evaluation of `Matrix.dScaledCayleyCLM`. -/
@[simp]
theorem dScaledCayleyCLM_apply (ξ η : Matrix n n 𝕜) :
    dScaledCayleyCLM ξ η = dScaledCayley ξ η := rfl

/-- Evaluation of `Matrix.dScaledCayleyInvCLM`. -/
@[simp]
theorem dScaledCayleyInvCLM_apply (ξ η : Matrix n n 𝕜) :
    dScaledCayleyInvCLM ξ η = dScaledCayleyInv ξ η := rfl

end FrobeniusCLM

/-- `dScaledCayleyInv ξ (dScaledCayley ξ η) = η` when `1 ± ξ/2` are units. -/
theorem dScaledCayleyInv_dScaledCayley {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ))
    (η : Matrix n n 𝕜) :
    dScaledCayleyInv ξ (dScaledCayley ξ η) = η := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  rw [dScaledCayleyInv, dScaledCayley]
  calc (1 - (1 / 2 : ℝ) • ξ) * ((1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹) *
          (1 + (1 / 2 : ℝ) • ξ)
      = ((1 - (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹) * η *
          ((1 + (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)) := by simp only [Matrix.mul_assoc]
    _ = η := by
        rw [mul_nonsing_inv _ hdsub, nonsing_inv_mul _ hdadd, Matrix.one_mul, Matrix.mul_one]

/-- `dScaledCayley ξ (dScaledCayleyInv ξ η) = η` when `1 ± ξ/2` are units. -/
theorem dScaledCayley_dScaledCayleyInv {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ))
    (η : Matrix n n 𝕜) :
    dScaledCayley ξ (dScaledCayleyInv ξ η) = η := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  rw [dScaledCayley, dScaledCayleyInv]
  calc (1 - (1 / 2 : ℝ) • ξ)⁻¹ * ((1 - (1 / 2 : ℝ) • ξ) * η * (1 + (1 / 2 : ℝ) • ξ)) *
          (1 + (1 / 2 : ℝ) • ξ)⁻¹
      = ((1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 - (1 / 2 : ℝ) • ξ)) * η *
          ((1 + (1 / 2 : ℝ) • ξ) * (1 + (1 / 2 : ℝ) • ξ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = η := by
        rw [nonsing_inv_mul _ hdsub, mul_nonsing_inv _ hdadd, Matrix.one_mul, Matrix.mul_one]

/-- For every quadratic Lie subalgebra `g_J`, `dScaledCayleyInv ξ η` stays inside `g_J` whenever
`ξ, η ∈ g_J` (with no invertibility or `†`-closure needed). -/
theorem dScaledCayleyInv_mem_quadraticLieSubalgebra {J ξ η : Matrix n n 𝕜}
    (hξ : ξ ∈ quadraticLieSubalgebra J) (hη : η ∈ quadraticLieSubalgebra J) :
    dScaledCayleyInv ξ η ∈ quadraticLieSubalgebra J := by
  rw [mem_quadraticLieSubalgebra] at hη ⊢
  rw [dScaledCayleyInv, conjTranspose_mul, conjTranspose_mul]
  calc J * ((1 - (1 / 2 : ℝ) • ξ) * η * (1 + (1 / 2 : ℝ) • ξ)) +
          (1 + (1 / 2 : ℝ) • ξ)ᴴ * (ηᴴ * (1 - (1 / 2 : ℝ) • ξ)ᴴ) * J
      = (J * (1 - (1 / 2 : ℝ) • ξ)) * η * (1 + (1 / 2 : ℝ) • ξ) +
          (1 + (1 / 2 : ℝ) • ξ)ᴴ * ηᴴ * ((1 - (1 / 2 : ℝ) • ξ)ᴴ * J) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 + (1 / 2 : ℝ) • ξ)ᴴ * J) * η * (1 + (1 / 2 : ℝ) • ξ) +
          (1 + (1 / 2 : ℝ) • ξ)ᴴ * ηᴴ * (J * (1 + (1 / 2 : ℝ) • ξ)) := by
        rw [mul_one_sub_half_of_mem_quadratic hξ, mul_one_add_half_of_mem_quadratic hξ]
    _ = (1 + (1 / 2 : ℝ) • ξ)ᴴ * (J * η + ηᴴ * J) * (1 + (1 / 2 : ℝ) • ξ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    _ = 0 := by rw [hη, Matrix.mul_zero, Matrix.zero_mul]

/-- For every quadratic Lie subalgebra `g_J`, `dScaledCayley ξ η` stays inside `g_J` whenever
`ξ, η ∈ g_J` and `1 ± ξ/2` are units. -/
theorem dScaledCayley_mem_quadraticLieSubalgebra {J ξ η : Matrix n n 𝕜}
    (hξ : ξ ∈ quadraticLieSubalgebra J) (hη : η ∈ quadraticLieSubalgebra J)
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    dScaledCayley ξ η ∈ quadraticLieSubalgebra J := by
  rw [mem_quadraticLieSubalgebra] at hη ⊢
  rw [dScaledCayley]
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  have h1 := inv_conjTranspose_mul_J (mul_one_sub_half_of_mem_quadratic hξ).symm hdadd hdsub
  have h2 := (inv_conjTranspose_mul_J (mul_one_add_half_of_mem_quadratic hξ).symm hdsub hdadd).symm
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_nonsing_inv]
  calc J * ((1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹) +
          ((1 + (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * (ηᴴ * ((1 - (1 / 2 : ℝ) • ξ)ᴴ)⁻¹) * J
      = (J * (1 - (1 / 2 : ℝ) • ξ)⁻¹) * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹ +
          ((1 + (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * ηᴴ * (((1 - (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * J) := by
        simp only [Matrix.mul_assoc]
    _ = (((1 + (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * J) * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹ +
          ((1 + (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * ηᴴ * (J * (1 + (1 / 2 : ℝ) • ξ)⁻¹) := by rw [h1, h2]
    _ = ((1 + (1 / 2 : ℝ) • ξ)ᴴ)⁻¹ * (J * η + ηᴴ * J) * (1 + (1 / 2 : ℝ) • ξ)⁻¹ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hη, Matrix.mul_zero, Matrix.zero_mul]

/-- Real Frobenius adjoint of `dScaledCayleyInv`:
`⟪dcay⁻¹_ξ(η), μ⟫_ℝ = ⟪η, dcay⁻¹_{ξᴴ}(μ)⟫_ℝ`. -/
theorem frobeniusRealInner_dScaledCayleyInv_left (ξ η μ : Matrix n n 𝕜) :
    inner ℝ (dScaledCayleyInv ξ η) μ = inner ℝ η (dScaledCayleyInv (ξᴴ) μ) := by
  have hsm : ((1 / 2 : ℝ) • ξ)ᴴ = (1 / 2 : ℝ) • ξᴴ := conjTranspose_real_smul_scaled (1 / 2) ξ
  rw [dScaledCayleyInv, dScaledCayleyInv, frobeniusRealInner_mul_right,
    frobeniusRealInner_mul_left]
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hsm, Matrix.mul_assoc]

/-- Real Frobenius adjoint of `dScaledCayley`:
`⟪dcay_ξ(η), μ⟫_ℝ = ⟪η, dcay_{ξᴴ}(μ)⟫_ℝ`. -/
theorem frobeniusRealInner_dScaledCayley_left (ξ η μ : Matrix n n 𝕜) :
    inner ℝ (dScaledCayley ξ η) μ = inner ℝ η (dScaledCayley (ξᴴ) μ) := by
  have hsm : ((1 / 2 : ℝ) • ξ)ᴴ = (1 / 2 : ℝ) • ξᴴ := conjTranspose_real_smul_scaled (1 / 2) ξ
  rw [dScaledCayley, dScaledCayley, frobeniusRealInner_mul_right, frobeniusRealInner_mul_left]
  simp only [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
    hsm, Matrix.mul_assoc]

/-- Algebraic `dScaledCayleyInv`–adjoint intertwining identity:
`dcay⁻¹_ξ(cay(ξ) * η * cay(ξ)⁻¹) = dcay⁻¹_{-ξ}(η)` whenever `1 ± ξ/2` are units. -/
theorem dScaledCayleyInv_conj_scaledCayley {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ))
    (η : Matrix n n 𝕜) :
    dScaledCayleyInv ξ (scaledCayley ξ * η * (scaledCayley ξ)⁻¹) =
      dScaledCayleyInv (-ξ) η := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  rw [← scaledCayley_neg hsub hadd, dScaledCayleyInv, dScaledCayleyInv, scaledCayley,
    scaledCayley_eq_mul_inv (-ξ), smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  calc (1 - (1 / 2 : ℝ) • ξ) * (((1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)) * η *
          ((1 - (1 / 2 : ℝ) • ξ) * (1 + (1 / 2 : ℝ) • ξ)⁻¹)) * (1 + (1 / 2 : ℝ) • ξ)
      = ((1 - (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹) * (1 + (1 / 2 : ℝ) • ξ) * η *
          (1 - (1 / 2 : ℝ) • ξ) * ((1 + (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + (1 / 2 : ℝ) • ξ) * η * (1 - (1 / 2 : ℝ) • ξ) := by
        rw [mul_nonsing_inv _ hdsub, nonsing_inv_mul _ hdadd, Matrix.one_mul, Matrix.mul_one]

end ScaledCayley

/-! ### Calculus of Matrix Retractions, Variations, and Continuous Isospectrality -/

section RetractionCalculus

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Fréchet derivative of matrix inversion `X ↦ X⁻¹` at any unit `A : Matrix n n 𝕜`. -/
theorem hasFDerivAt_inv_frobenius {A : Matrix n n 𝕜} (hA : IsUnit A) :
    HasFDerivAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜) A⁻¹ A⁻¹) A := by
  have heq : (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  rw [heq]
  obtain ⟨u, rfl⟩ := hA
  have hring := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have huinv : ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = (u : Matrix n n 𝕜)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]; exact (Ring.inverse_unit u).symm
  simpa [huinv] using hring

/-- Exact Fréchet derivative of `scaledCayley` at any `ξ` where `1 - ξ/2` is invertible:
`D cay_ξ(η) = (1 - ξ/2)⁻¹ * η * (1 - ξ/2)⁻¹`. -/
theorem hasFDerivAt_scaledCayley {ξ : Matrix n n 𝕜} (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) :
    HasFDerivAt (scaledCayley : Matrix n n 𝕜 → Matrix n n 𝕜)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜)
        (1 - (1 / 2 : ℝ) • ξ)⁻¹ (1 - (1 / 2 : ℝ) • ξ)⁻¹) ξ := by
  let Lsub : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    -((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n 𝕜))
  let Ladd : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix n n 𝕜)
  have hLsub : HasFDerivAt (fun x : Matrix n n 𝕜 ↦ 1 - (1 / 2 : ℝ) • x) Lsub ξ :=
    ((hasFDerivAt_const (1 : Matrix n n 𝕜) ξ).sub
      ((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul (1 / 2 : ℝ))).congr_fderiv (zero_sub Ladd)
  have hLadd : HasFDerivAt (fun x : Matrix n n 𝕜 ↦ 1 + (1 / 2 : ℝ) • x) Ladd ξ :=
    ((hasFDerivAt_const (1 : Matrix n n 𝕜) ξ).add
      ((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul (1 / 2 : ℝ))).congr_fderiv (zero_add Ladd)
  have hinv := HasFDerivAt.comp (x := ξ)
    (g := (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜)) (f := fun x ↦ 1 - (1 / 2 : ℝ) • x)
    (hasFDerivAt_inv_frobenius hsub) hLsub
  have hmul := hinv.mul' hLadd
  have heq : ((Inv.inv ∘ fun x : Matrix n n 𝕜 ↦ 1 - (1 / 2 : ℝ) • x) *
      fun x ↦ 1 + (1 / 2 : ℝ) • x) = scaledCayley :=
    funext fun x ↦ (scaledCayley_def x).symm
  rw [heq] at hmul
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun η ↦ ?_)
  have hsum : (1 + (1 / 2 : ℝ) • ξ) + (1 - (1 / 2 : ℝ) • ξ) = (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    module
  have hd : IsUnit (1 - (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hη : η = η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 - (1 / 2 : ℝ) • ξ) := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  have hprod : η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ) + η =
      (2 : ℝ) • (η * (1 - (1 / 2 : ℝ) • ξ)⁻¹) := by
    calc η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ) + η
        = η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ) +
            η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 - (1 / 2 : ℝ) • ξ) := by
          nth_rw 2 [hη]
      _ = η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * ((1 + (1 / 2 : ℝ) • ξ) + (1 - (1 / 2 : ℝ) • ξ)) := by
          rw [← Matrix.mul_add]
      _ = (2 : ℝ) • (η * (1 - (1 / 2 : ℝ) • ξ)⁻¹) := by rw [hsum, Matrix.mul_smul, Matrix.mul_one]
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.mulLeftRight_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Lsub, Ladd]
  calc (1 - (1 / 2 : ℝ) • ξ)⁻¹ * ((1 / 2 : ℝ) • η) +
          (-((1 - (1 / 2 : ℝ) • ξ)⁻¹ * (-((1 / 2 : ℝ) • η)) * (1 - (1 / 2 : ℝ) • ξ)⁻¹)) *
            (1 + (1 / 2 : ℝ) • ξ)
      = (1 / 2 : ℝ) • ((1 - (1 / 2 : ℝ) • ξ)⁻¹ *
          (η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ) + η)) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_add, Matrix.mul_assoc, ← smul_add, add_comm]
    _ = (1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by
        rw [hprod, Matrix.mul_smul, smul_smul]; norm_num; simp only [Matrix.mul_assoc]

/-- Right-trivialized factorization of the Fréchet derivative of `scaledCayley` when both
`1 - ξ/2` and `1 + ξ/2` are invertible:
`D cay_ξ(η) = dcay_ξ(η) * cay(ξ) = T_1 R_{cay(ξ)}(dcay_ξ(η))`. -/
theorem hasFDerivAt_scaledCayley_rightTriv {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ)) :
    HasFDerivAt (scaledCayley : Matrix n n 𝕜 → Matrix n n 𝕜)
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (scaledCayley ξ) ∘L
        dScaledCayleyCLM ξ) ξ := by
  refine (hasFDerivAt_scaledCayley hsub).congr_fderiv (ContinuousLinearMap.ext fun η ↦ Eq.symm ?_)
  have hdadd : IsUnit (1 + (1 / 2 : ℝ) • ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  calc ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (scaledCayley ξ) ∘L
          dScaledCayleyCLM ξ) η
      = ((1 - (1 / 2 : ℝ) • ξ)⁻¹ * η * (1 + (1 / 2 : ℝ) • ξ)⁻¹) *
          ((1 + (1 / 2 : ℝ) • ξ) * (1 - (1 / 2 : ℝ) • ξ)⁻¹) := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', dScaledCayleyCLM_apply, dScaledCayley]
        rw [scaledCayley_eq_mul_inv]
    _ = (1 - (1 / 2 : ℝ) • ξ)⁻¹ * η *
          ((1 + (1 / 2 : ℝ) • ξ)⁻¹ * (1 + (1 / 2 : ℝ) • ξ)) * (1 - (1 / 2 : ℝ) • ξ)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜)
          (1 - (1 / 2 : ℝ) • ξ)⁻¹ (1 - (1 / 2 : ℝ) • ξ)⁻¹ η := by
        rw [nonsing_inv_mul _ hdadd, Matrix.mul_one]
        rfl

/-- At the origin, the differential of `scaledCayley` is the identity map. -/
theorem hasFDerivAt_scaledCayley_zero :
    HasFDerivAt (scaledCayley : Matrix n n 𝕜 → Matrix n n 𝕜)
      (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) 0 :=
  (hasFDerivAt_scaledCayley (by simp)).congr_fderiv
    (ContinuousLinearMap.ext fun η ↦ by
      simp only [ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.id_apply,
        smul_zero, sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one])

/-- Derivative along a parameter curve `ε ↦ (g ε)⁻¹` at `t`:
`d/dε|_{ε=t} (g ε)⁻¹ = -(g t)⁻¹ * δg * (g t)⁻¹`. -/
theorem hasDerivAt_inv_apply {g : ℝ → Matrix n n 𝕜} {δg : Matrix n n 𝕜} {t : ℝ}
    (hg : HasDerivAt g δg t) (hu : IsUnit (g t)) :
    HasDerivAt (fun s ↦ (g s)⁻¹) (-((g t)⁻¹ * δg * (g t)⁻¹)) t := by
  refine ((hasFDerivAt_inv_frobenius hu).comp_hasDerivAt t hg).congr_deriv ?_
  simp [Matrix.mul_assoc]

/-- **General Retraction Adjoint Identity**:
for any matrix retraction `τ` satisfying `τ(-ξ) * τ(ξ) = 1` on a Frobenius ball around `ξ` with
right trivializations `T_ξ τ = R_{τ(ξ)} ∘ dτ_pos` and `T_{-ξ} τ = R_{τ(-ξ)} ∘ dτ_neg`, one has
`dτ_ξ = Ad_{τ(ξ)} ∘ dτ_{-ξ}`. -/
theorem rightTriv_eq_conj_neg_of_hasFDerivAt {τ : Matrix n n 𝕜 → Matrix n n 𝕜} {ξ : Matrix n n 𝕜}
    {dτ_pos dτ_neg : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    (hprod : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Matrix n n 𝕜, ‖x - ξ‖ < δ → τ (-x) * τ x = 1)
    (hτ_pos : HasFDerivAt τ ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ ξ) ∘L dτ_pos) ξ)
    (hτ_neg : HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ (-ξ)) ∘L dτ_neg) (-ξ))
    (hu : IsUnit (τ ξ)) (η : Matrix n n 𝕜) :
    dτ_pos η = τ ξ * dτ_neg η * (τ ξ)⁻¹ := by
  let γ : ℝ → Matrix n n 𝕜 := fun ε ↦ ξ + ε • η
  have hγ : HasDerivAt γ η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).congr_deriv (one_smul ℝ η)).const_add ξ
  have hpos : HasDerivAt (fun ε ↦ τ (γ ε)) (dτ_pos η * τ ξ) (0 : ℝ) := by
    have h0 : γ (0 : ℝ) = ξ := by simp [γ]
    exact (hτ_pos.comp_hasDerivAt_of_eq (0 : ℝ) hγ h0.symm).congr_deriv rfl
  have hneg : HasDerivAt (fun ε ↦ τ (-γ ε)) (-(dτ_neg η * τ (-ξ))) (0 : ℝ) := by
    have h0 : -γ (0 : ℝ) = -ξ := by simp [γ]
    refine (hτ_neg.comp_hasDerivAt_of_eq (0 : ℝ) hγ.neg h0.symm).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', map_neg]
  have hmul : HasDerivAt (fun ε ↦ τ (-γ ε) * τ (γ ε))
      (-(dτ_neg η * τ (-ξ)) * τ ξ + τ (-ξ) * (dτ_pos η * τ ξ)) (0 : ℝ) := by
    refine (hneg.mul hpos).congr_deriv ?_
    simp only [γ, zero_smul, add_zero]
  obtain ⟨δ, hδ, hball⟩ := hprod
  have hnhds : ∀ᶠ x in 𝓝 ξ, τ (-x) * τ x = 1 :=
    Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ hball y (by simpa [dist_eq_norm] using hy)⟩
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 ξ) := by simpa [γ] using hγ.continuousAt.tendsto
  have hev : (fun ε ↦ τ (-γ ε) * τ (γ ε)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : Matrix n n 𝕜) :=
    htend.eventually hnhds
  have hzero : HasDerivAt (fun ε ↦ τ (-γ ε) * τ (γ ε)) 0 (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) (1 : Matrix n n 𝕜)).congr_of_eventuallyEq hev
  have h0eq := hmul.unique hzero
  have hinv_l : τ (-ξ) * τ ξ = 1 := hball ξ (by simpa using hδ)
  have hdτ : IsUnit (τ ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hτ_neg_eq : τ (-ξ) = (τ ξ)⁻¹ := (Matrix.inv_eq_left_inv hinv_l).symm
  rw [Matrix.neg_mul, Matrix.mul_assoc (dτ_neg η), hinv_l, Matrix.mul_one, neg_add_eq_zero] at h0eq
  calc dτ_pos η
      = (τ ξ * τ (-ξ)) * dτ_pos η * (τ ξ * (τ ξ)⁻¹) := by
        rw [hτ_neg_eq, mul_nonsing_inv _ hdτ, Matrix.one_mul, Matrix.mul_one]
    _ = τ ξ * (τ (-ξ) * (dτ_pos η * τ ξ)) * (τ ξ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = τ ξ * dτ_neg η * (τ ξ)⁻¹ := by rw [← h0eq]

/-- Inverse version of `rightTriv_eq_conj_neg_of_hasFDerivAt`:
`dτ⁻¹_ξ (τ(ξ) * η * τ(ξ)⁻¹) = dτ⁻¹_{-ξ}(η)`. -/
theorem rightTrivInv_conj_eq_neg_of_hasFDerivAt {τ : Matrix n n 𝕜 → Matrix n n 𝕜}
    {ξ : Matrix n n 𝕜} {dτ_pos dτ_neg dτInv_pos dτInv_neg : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    (hprod : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Matrix n n 𝕜, ‖x - ξ‖ < δ → τ (-x) * τ x = 1)
    (hτ_pos : HasFDerivAt τ ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ ξ) ∘L dτ_pos) ξ)
    (hτ_neg : HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ (-ξ)) ∘L dτ_neg) (-ξ))
    (hinv_pos : ∀ v, dτInv_pos (dτ_pos v) = v)
    (hinv_neg : ∀ v, dτ_neg (dτInv_neg v) = v)
    (hu : IsUnit (τ ξ)) (η : Matrix n n 𝕜) :
    dτInv_pos (τ ξ * η * (τ ξ)⁻¹) = dτInv_neg η := by
  have heq := (rightTriv_eq_conj_neg_of_hasFDerivAt hprod hτ_pos hτ_neg hu (dτInv_neg η)).symm
  rw [hinv_neg] at heq
  exact (congrArg dτInv_pos heq).trans (hinv_pos _)

/-- **Left-Invariant Discrete Variation Formula**:
if `g₁(ε) = g₀(ε) * τ(h • ξ(ε))` near `ε = 0` with `η_k = g_k(0)⁻¹ * δg_k` and `h ≠ 0`, then
`δξ = h⁻¹ • (-dτ⁻¹_{hξ}(η₀) + dτ⁻¹_{-hξ}(η₁))`. -/
theorem left_retraction_variation_eq {τ : Matrix n n 𝕜 → Matrix n n 𝕜}
    {g₀ g₁ ξc : ℝ → Matrix n n 𝕜} {δg₀ δg₁ δξ : Matrix n n 𝕜} {h : ℝ}
    {dτ_pos dτInv_pos dτInv_neg : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    (hh : h ≠ 0)
    (hg₀ : HasDerivAt g₀ δg₀ 0) (hg₁ : HasDerivAt g₁ δg₁ 0) (hξc : HasDerivAt ξc δξ 0)
    (hu₀ : IsUnit (g₀ 0)) (huτ : IsUnit (τ (h • ξc 0)))
    (hrel : ∀ᶠ ε in 𝓝 (0 : ℝ), g₁ ε = g₀ ε * τ (h • ξc ε))
    (hτ : HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ (h • ξc 0)) ∘L dτ_pos)
      (h • ξc 0))
    (hinv_pos : ∀ v, dτInv_pos (dτ_pos v) = v)
    (hconj : ∀ η, dτInv_pos (τ (h • ξc 0) * η * (τ (h • ξc 0))⁻¹) = dτInv_neg η) :
    δξ = h⁻¹ • (-(dτInv_pos ((g₀ 0)⁻¹ * δg₀)) + dτInv_neg ((g₁ 0)⁻¹ * δg₁)) := by
  have hd₀ : IsUnit (g₀ 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₀
  have hdτ : IsUnit (τ (h • ξc 0)).det := (Matrix.isUnit_iff_isUnit_det _).mp huτ
  have hrel0 : g₁ 0 = g₀ 0 * τ (h • ξc 0) := hrel.self_of_nhds
  have hd₁ : IsUnit (g₁ 0).det := by rw [hrel0, det_mul]; exact hd₀.mul hdτ
  have hτ_curve : HasDerivAt (fun ε ↦ τ (h • ξc ε)) (dτ_pos (h • δξ) * τ (h • ξc 0)) 0 :=
    (hτ.comp_hasDerivAt (0 : ℝ) (hξc.const_smul h)).congr_deriv rfl
  have hmul : HasDerivAt (fun ε ↦ g₀ ε * τ (h • ξc ε))
      (g₀ 0 * (dτ_pos (h • δξ) * τ (h • ξc 0)) + δg₀ * τ (h • ξc 0)) 0 :=
    (hg₀.mul hτ_curve).congr_deriv (add_comm _ _)
  have heq : δg₁ = g₀ 0 * (dτ_pos (h • δξ) * τ (h • ξc 0)) + δg₀ * τ (h • ξc 0) :=
    (hg₁.congr_of_eventuallyEq (hrel.mono fun _ h ↦ h.symm)).unique hmul
  have hg1inv : τ (h • ξc 0) * (g₁ 0)⁻¹ = (g₀ 0)⁻¹ := by
    calc τ (h • ξc 0) * (g₁ 0)⁻¹
        = (g₀ 0)⁻¹ * (g₀ 0 * τ (h • ξc 0)) * (g₁ 0)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd₀, Matrix.one_mul]
      _ = (g₀ 0)⁻¹ := by rw [← hrel0, Matrix.mul_assoc, mul_nonsing_inv _ hd₁, Matrix.mul_one]
  have h1 := congrArg (fun M ↦ (g₀ 0)⁻¹ * M * (τ (h • ξc 0))⁻¹) heq
  have hL : (g₀ 0)⁻¹ * δg₁ * (τ (h • ξc 0))⁻¹ =
      τ (h • ξc 0) * ((g₁ 0)⁻¹ * δg₁) * (τ (h • ξc 0))⁻¹ := by
    rw [← hg1inv]; simp only [Matrix.mul_assoc]
  have hR1 : (g₀ 0)⁻¹ * (g₀ 0 * (dτ_pos (h • δξ) * τ (h • ξc 0))) * (τ (h • ξc 0))⁻¹ =
      dτ_pos (h • δξ) := by
    calc (g₀ 0)⁻¹ * (g₀ 0 * (dτ_pos (h • δξ) * τ (h • ξc 0))) * (τ (h • ξc 0))⁻¹
        = ((g₀ 0)⁻¹ * g₀ 0) * dτ_pos (h • δξ) * (τ (h • ξc 0) * (τ (h • ξc 0))⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = dτ_pos (h • δξ) := by
          rw [nonsing_inv_mul _ hd₀, mul_nonsing_inv _ hdτ, Matrix.one_mul, Matrix.mul_one]
  have hR2 : (g₀ 0)⁻¹ * (δg₀ * τ (h • ξc 0)) * (τ (h • ξc 0))⁻¹ = (g₀ 0)⁻¹ * δg₀ := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hdτ, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, hL, hR1, hR2] at h1
  have hconj_eq : dτ_pos (h • δξ) =
      -((g₀ 0)⁻¹ * δg₀) + τ (h • ξc 0) * ((g₁ 0)⁻¹ * δg₁) * (τ (h • ξc 0))⁻¹ := by
    rw [h1]; abel
  have hinv_applied := congrArg dτInv_pos hconj_eq
  rw [hinv_pos, map_add, map_neg, hconj] at hinv_applied
  calc δξ = h⁻¹ • (h • δξ) := by rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
    _ = h⁻¹ • (-(dτInv_pos ((g₀ 0)⁻¹ * δg₀)) + dτInv_neg ((g₁ 0)⁻¹ * δg₁)) :=
        congrArg (h⁻¹ • ·) hinv_applied

/-- **Right-Invariant Discrete Variation Formula**:
if `g₁(ε) = τ(h • ξ(ε)) * g₀(ε)` near `ε = 0` with `η_k = δg_k * g_k(0)⁻¹` and `h ≠ 0`, then
`δξ = h⁻¹ • (dτ⁻¹_{hξ}(η₁) - dτ⁻¹_{-hξ}(η₀))`. -/
theorem right_retraction_variation_eq {τ : Matrix n n 𝕜 → Matrix n n 𝕜}
    {g₀ g₁ ξc : ℝ → Matrix n n 𝕜} {δg₀ δg₁ δξ : Matrix n n 𝕜} {h : ℝ}
    {dτ_pos dτInv_pos dτInv_neg : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    (hh : h ≠ 0)
    (hg₀ : HasDerivAt g₀ δg₀ 0) (hg₁ : HasDerivAt g₁ δg₁ 0) (hξc : HasDerivAt ξc δξ 0)
    (hu₀ : IsUnit (g₀ 0)) (huτ : IsUnit (τ (h • ξc 0)))
    (hrel : ∀ᶠ ε in 𝓝 (0 : ℝ), g₁ ε = τ (h • ξc ε) * g₀ ε)
    (hτ : HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ (h • ξc 0)) ∘L dτ_pos)
      (h • ξc 0))
    (hinv_pos : ∀ v, dτInv_pos (dτ_pos v) = v)
    (hconj : ∀ η, dτInv_pos (τ (h • ξc 0) * η * (τ (h • ξc 0))⁻¹) = dτInv_neg η) :
    δξ = h⁻¹ • (dτInv_pos (δg₁ * (g₁ 0)⁻¹) - dτInv_neg (δg₀ * (g₀ 0)⁻¹)) := by
  have hd₀ : IsUnit (g₀ 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₀
  have hdτ : IsUnit (τ (h • ξc 0)).det := (Matrix.isUnit_iff_isUnit_det _).mp huτ
  have hrel0 : g₁ 0 = τ (h • ξc 0) * g₀ 0 := hrel.self_of_nhds
  have hτ_curve : HasDerivAt (fun ε ↦ τ (h • ξc ε)) (dτ_pos (h • δξ) * τ (h • ξc 0)) 0 :=
    (hτ.comp_hasDerivAt (0 : ℝ) (hξc.const_smul h)).congr_deriv rfl
  have hmul : HasDerivAt (fun ε ↦ τ (h • ξc ε) * g₀ ε)
      (τ (h • ξc 0) * δg₀ + (dτ_pos (h • δξ) * τ (h • ξc 0)) * g₀ 0) 0 :=
    (hτ_curve.mul hg₀).congr_deriv (add_comm _ _)
  have heq : δg₁ = τ (h • ξc 0) * δg₀ + (dτ_pos (h • δξ) * τ (h • ξc 0)) * g₀ 0 :=
    (hg₁.congr_of_eventuallyEq (hrel.mono fun _ h ↦ h.symm)).unique hmul
  have h1 := congrArg (fun M ↦ M * (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹) heq
  have hL : δg₁ * (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹ = δg₁ * (g₁ 0)⁻¹ := by
    have hg1inv : (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹ = (g₁ 0)⁻¹ := by rw [hrel0, mul_inv_rev]
    rw [Matrix.mul_assoc, hg1inv]
  have hR1 : (τ (h • ξc 0) * δg₀) * (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹ =
      τ (h • ξc 0) * (δg₀ * (g₀ 0)⁻¹) * (τ (h • ξc 0))⁻¹ := by simp only [Matrix.mul_assoc]
  have hR2 : ((dτ_pos (h • δξ) * τ (h • ξc 0)) * g₀ 0) * (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹ =
      dτ_pos (h • δξ) := by
    calc ((dτ_pos (h • δξ) * τ (h • ξc 0)) * g₀ 0) * (g₀ 0)⁻¹ * (τ (h • ξc 0))⁻¹
        = dτ_pos (h • δξ) * (τ (h • ξc 0) * (g₀ 0 * (g₀ 0)⁻¹)) * (τ (h • ξc 0))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = dτ_pos (h • δξ) := by
          rw [mul_nonsing_inv _ hd₀, Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv _ hdτ,
            Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.add_mul, hL, hR1, hR2] at h1
  have hconj_eq : dτ_pos (h • δξ) =
      δg₁ * (g₁ 0)⁻¹ - τ (h • ξc 0) * (δg₀ * (g₀ 0)⁻¹) * (τ (h • ξc 0))⁻¹ :=
    eq_sub_of_add_eq' h1.symm
  have hinv_applied := congrArg dτInv_pos hconj_eq
  rw [hinv_pos, map_sub, hconj] at hinv_applied
  calc δξ = h⁻¹ • (h • δξ) := by rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
    _ = h⁻¹ • (dτInv_pos (δg₁ * (g₁ 0)⁻¹) - dτInv_neg (δg₀ * (g₀ 0)⁻¹)) :=
        congrArg (h⁻¹ • ·) hinv_applied

/-- Continuous similarity conservation:
if `g'(t) = g(t) * ξ` and `μ'(t) = -[ξ, μ(t)]` at `t` with `g(t)` invertible, then
`d/dt (g(t) * μ(t) * g(t)⁻¹) = 0`. -/
theorem hasDerivAt_conj_eq_zero_of_hasDerivAt_bracket {g μ : ℝ → Matrix n n 𝕜}
    {ξ : Matrix n n 𝕜} {t : ℝ} (hg : HasDerivAt g (g t * ξ) t)
    (hμ : HasDerivAt μ (-⁅ξ, μ t⁆) t) (hu : IsUnit (g t)) :
    HasDerivAt (fun s ↦ g s * μ s * (g s)⁻¹) 0 t := by
  have hd : IsUnit (g t).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hprod := (hg.mul hμ).mul (hasDerivAt_inv_apply hg hu)
  refine hprod.congr_deriv ?_
  have hbr : ⁅ξ, μ t⁆ = ξ * μ t - μ t * ξ := rfl
  rw [hbr]
  calc (g t * ξ * μ t + g t * -(ξ * μ t - μ t * ξ)) * (g t)⁻¹ +
          (g * μ) t * -((g t)⁻¹ * (g t * ξ) * (g t)⁻¹)
      = g t * μ t * ξ * (g t)⁻¹ - g t * μ t * ((g t)⁻¹ * g t) * ξ * (g t)⁻¹ := by
        change (g t * ξ * μ t + g t * -(ξ * μ t - μ t * ξ)) * (g t)⁻¹ +
            (g t * μ t) * -((g t)⁻¹ * (g t * ξ) * (g t)⁻¹) = _
        noncomm_ring
    _ = 0 := by rw [nonsing_inv_mul _ hd, Matrix.mul_one, sub_self]

private lemma hasDerivAt_pow_of_commutator {μ : ℝ → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t : ℝ}
    (hμ : HasDerivAt μ ⁅B, μ t⁆ t) :
    ∀ k : ℕ, HasDerivAt (fun s ↦ μ s ^ k) ⁅B, μ t ^ k⁆ t
  | 0 => by
      simp only [pow_zero]
      have h0 : ⁅B, (1 : Matrix n n 𝕜)⁆ = 0 := by
        change B * 1 - 1 * B = 0; simp
      exact (hasDerivAt_const t (1 : Matrix n n 𝕜)).congr_deriv h0.symm
  | k + 1 => by
      have ih := hasDerivAt_pow_of_commutator hμ k
      have hpow : (fun s ↦ μ s ^ (k + 1)) = fun s ↦ μ s ^ k * μ s := funext fun s ↦ pow_succ _ k
      rw [hpow]
      refine (ih.mul hμ).congr_deriv ?_
      have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
      rw [hbr, hbr, hbr, pow_succ]
      noncomm_ring

/-- Continuous Casimir conservation along any Lax / isospectral flow `μ'(t) = [B, μ(t)]`:
for every `k : ℕ`, `d/dt tr(μ(t)^k) = 0`. -/
theorem hasDerivAt_trace_pow_eq_zero_of_bracket {μ : ℝ → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t : ℝ}
    (hμ : HasDerivAt μ ⁅B, μ t⁆ t) (k : ℕ) :
    HasDerivAt (fun s ↦ (μ s ^ k).trace) 0 t := by
  let trCLM : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := Matrix.trace
         map_add' := Matrix.trace_add
         map_smul' := fun (r : ℝ) (A : Matrix n n 𝕜) ↦ by
           change (r • A).trace = r • A.trace
           simp [Matrix.trace, Finset.smul_sum] } : Matrix n n 𝕜 →ₗ[ℝ] 𝕜)
  have htr : HasDerivAt (fun s ↦ (μ s ^ k).trace) (⁅B, μ t ^ k⁆).trace t :=
    (trCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pow_of_commutator hμ k)).congr_deriv rfl
  have hbr0 : (⁅B, μ t ^ k⁆).trace = 0 := by
    change (B * μ t ^ k - μ t ^ k * B).trace = 0
    rw [trace_sub, trace_mul_comm B, sub_self]
  rwa [hbr0] at htr

end RetractionCalculus

end Matrix

end
