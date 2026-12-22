module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Matrix Cayley Transform Over Commutative and Involutive Rings

This module develops the matrix Cayley transform `Matrix.cayleyTransform Z z₀` defined as
`(Z + z₀ • 1)⁻¹ * (Z - z₀ • 1)` over arbitrary commutative unital rings `R`, together with its
resolvent recovery, factor commutativity, invertibility of `1 - Matrix.cayleyTransform Z z₀`,
transpose and conjugate-transpose equivariance, and orthogonality/unitarity for skew-adjoint `Z`
and self-adjoint parameter `z₀`.

## Main declarations

* `Matrix.cayleyTransform`, `Matrix.cayleyTransform_def`: definition of the matrix Cayley
  transform `(Z + z₀ • 1)⁻¹ * (Z - z₀ • 1)`.
* `Matrix.cayleyTransform_sub_one`, `Matrix.one_sub_cayleyTransform`,
  `Matrix.inv_add_smul_one_eq_ringInverse_cayleyTransform`,
  `Matrix.inv_add_smul_one_eq_cayleyTransform`: difference identities, ring-inverse resolvent
  recovery, and field resolvent recovery.
* `Matrix.cayleyTransform_eq_sub_mul_inv`, `Matrix.isUnit_one_sub_cayleyTransform`: factor
  commutativity and invertibility of `1 - Matrix.cayleyTransform Z z₀`.
* `Matrix.cayleyTransform_transpose`, `Matrix.cayleyTransform_conjTranspose`,
  `Matrix.cayleyTransform_conjTranspose_mul_self`,
  `Matrix.cayleyTransform_mul_conjTranspose_self`: transpose/adjoint equivariance and two-sided
  unitarity/orthogonality for skew-adjoint matrices.
* `Matrix.CayleyTransform.witness_cayley_orthogonal`,
  `Matrix.CayleyTransform.witness_cayley_sharp_zero`: concrete `2 × 2` skew-symmetric rational
  witnesses demonstrating exact orthogonalization and `z₀ = 0` sharpness.

## References

* Matteo Nerini, Gabriele Gradoni, Bruno Clerckx, *Physics-Compliant Modeling and Scaling Laws
  of Multi-RIS Aided Systems*, arXiv:2410.13089 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Matrix Cayley Transform and Algebraic Identities -/

section CayleyTransform

variable {n : Type*} {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The matrix Cayley transform `(Z + z₀ • 1)⁻¹ * (Z - z₀ • 1)` of `Z : Matrix n n R` at
parameter `z₀ : R`. -/
noncomputable def cayleyTransform (Z : Matrix n n R) (z₀ : R) : Matrix n n R :=
  (Z + z₀ • 1)⁻¹ * (Z - z₀ • 1)

/-- Definitional unfolding of `Matrix.cayleyTransform`. -/
theorem cayleyTransform_def (Z : Matrix n n R) (z₀ : R) :
    cayleyTransform Z z₀ = (Z + z₀ • 1)⁻¹ * (Z - z₀ • 1) := by
  rfl

/-- Difference identity `cayleyTransform Z z₀ - 1 = -(2 * z₀) • (Z + z₀ • 1)⁻¹` when
`Z + z₀ • 1` is a unit. -/
theorem cayleyTransform_sub_one (Z : Matrix n n R) (z₀ : R) (h : IsUnit (Z + z₀ • 1)) :
    cayleyTransform Z z₀ - 1 = -(2 * z₀) • (Z + z₀ • 1)⁻¹ := by
  have hdet : IsUnit (Z + z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hlinv : (Z + z₀ • 1)⁻¹ * (Z + z₀ • 1) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hdiff : (Z - z₀ • (1 : Matrix n n R)) - (Z + z₀ • (1 : Matrix n n R)) =
      -(2 * z₀) • (1 : Matrix n n R) := by
    rw [neg_smul, two_mul, add_smul]
    abel
  calc
    cayleyTransform Z z₀ - 1
        = (Z + z₀ • 1)⁻¹ * (Z - z₀ • 1) - (Z + z₀ • 1)⁻¹ * (Z + z₀ • 1) := by
          rw [cayleyTransform_def, hlinv]
    _ = (Z + z₀ • 1)⁻¹ * ((Z - z₀ • 1) - (Z + z₀ • 1)) := by
        rw [← Matrix.mul_sub]
    _ = (Z + z₀ • 1)⁻¹ * (-(2 * z₀) • (1 : Matrix n n R)) := by
        rw [hdiff]
    _ = -(2 * z₀) • (Z + z₀ • 1)⁻¹ := by
        rw [Matrix.mul_smul, Matrix.mul_one]

/-- Complementary identity `1 - cayleyTransform Z z₀ = (2 * z₀) • (Z + z₀ • 1)⁻¹` when
`Z + z₀ • 1` is a unit. -/
theorem one_sub_cayleyTransform (Z : Matrix n n R) (z₀ : R) (h : IsUnit (Z + z₀ • 1)) :
    1 - cayleyTransform Z z₀ = (2 * z₀) • (Z + z₀ • 1)⁻¹ := by
  have hsub := cayleyTransform_sub_one Z z₀ h
  calc
    1 - cayleyTransform Z z₀ = -(cayleyTransform Z z₀ - 1) := (neg_sub _ _).symm
    _ = -(-(2 * z₀) • (Z + z₀ • 1)⁻¹) := by rw [hsub]
    _ = (2 * z₀) • (Z + z₀ • 1)⁻¹ := by rw [← neg_smul, neg_neg]

/-- Resolvent recovery over any commutative ring via `Ring.inverse`:
`(Z + z₀ • 1)⁻¹ = -(Ring.inverse (2 * z₀)) • (cayleyTransform Z z₀ - 1)`. -/
theorem inv_add_smul_one_eq_ringInverse_cayleyTransform (Z : Matrix n n R) (z₀ : R)
    (h1 : IsUnit (Z + z₀ • 1)) (h2 : IsUnit (2 * z₀)) :
    (Z + z₀ • 1)⁻¹ = -(Ring.inverse (2 * z₀)) • (cayleyTransform Z z₀ - 1) := by
  rw [cayleyTransform_sub_one Z z₀ h1, smul_smul, neg_mul_neg,
    Ring.inverse_mul_cancel _ h2, one_smul]

/-- Resolvent recovery over a field:
`(Z + z₀ • 1)⁻¹ = -(2 * z₀)⁻¹ • (cayleyTransform Z z₀ - 1)`. -/
theorem inv_add_smul_one_eq_cayleyTransform {F : Type*} [Field F]
    (Z : Matrix n n F) (z₀ : F) (h1 : IsUnit (Z + z₀ • 1)) (h2 : IsUnit (2 * z₀)) :
    (Z + z₀ • 1)⁻¹ = -(2 * z₀)⁻¹ • (cayleyTransform Z z₀ - 1) := by
  simpa [Ring.inverse_eq_inv] using
    inv_add_smul_one_eq_ringInverse_cayleyTransform Z z₀ h1 h2

/-- Commutativity of the factors `(Z + z₀ • 1)⁻¹` and `(Z - z₀ • 1)` in the matrix Cayley
transform when `Z + z₀ • 1` is a unit. -/
theorem cayleyTransform_eq_sub_mul_inv (Z : Matrix n n R) (z₀ : R) (h : IsUnit (Z + z₀ • 1)) :
    cayleyTransform Z z₀ = (Z - z₀ • 1) * (Z + z₀ • 1)⁻¹ := by
  have hdet : IsUnit (Z + z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hcomm : (Z - z₀ • (1 : Matrix n n R)) * (Z + z₀ • 1) =
      (Z + z₀ • 1) * (Z - z₀ • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  calc
    cayleyTransform Z z₀
        = (Z + z₀ • 1)⁻¹ * (Z - z₀ • 1) := rfl
    _ = (Z + z₀ • 1)⁻¹ * (Z - z₀ • 1) * ((Z + z₀ • 1) * (Z + z₀ • 1)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (Z + z₀ • 1)⁻¹ * ((Z - z₀ • 1) * (Z + z₀ • 1)) * (Z + z₀ • 1)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = ((Z + z₀ • 1)⁻¹ * (Z + z₀ • 1)) * (Z - z₀ • 1) * (Z + z₀ • 1)⁻¹ := by
        rw [hcomm]
        simp only [Matrix.mul_assoc]
    _ = (Z - z₀ • 1) * (Z + z₀ • 1)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Invertibility of `1 - cayleyTransform Z z₀` when both `Z + z₀ • 1` and `2 * z₀` are units. -/
theorem isUnit_one_sub_cayleyTransform (Z : Matrix n n R) (z₀ : R)
    (h1 : IsUnit (Z + z₀ • 1)) (h2 : IsUnit (2 * z₀)) :
    IsUnit (1 - cayleyTransform Z z₀) := by
  rw [one_sub_cayleyTransform Z z₀ h1]
  have hdet : IsUnit (Z + z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  let c : R := (h2.unit⁻¹ : Rˣ)
  have hc1 : (2 * z₀) * c = 1 := h2.unit.mul_inv
  have hc2 : c * (2 * z₀) = 1 := h2.unit.inv_mul
  refine ⟨⟨(2 * z₀) • (Z + z₀ • 1)⁻¹, c • (Z + z₀ • 1), ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc1, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, one_smul,
      Matrix.mul_nonsing_inv _ hdet]

@[simp]
theorem cayleyTransform_transpose (Z : Matrix n n R) (z₀ : R) :
    (cayleyTransform Z z₀)ᵀ = cayleyTransform Zᵀ z₀ := by
  by_cases h : IsUnit (Z + z₀ • 1)
  · have hT : IsUnit (Zᵀ + z₀ • (1 : Matrix n n R)) := by
      rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
      have heq : Zᵀ + z₀ • (1 : Matrix n n R) = (Z + z₀ • 1)ᵀ := by
        simp [Matrix.transpose_add, Matrix.transpose_smul]
      rw [heq, Matrix.det_transpose]
      exact h
    rw [cayleyTransform_eq_sub_mul_inv Zᵀ z₀ hT, cayleyTransform_def, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul]
  · have hT : ¬ IsUnit (Zᵀ + z₀ • (1 : Matrix n n R)) := by
      intro hT
      apply h
      rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
      have heq : Zᵀ + z₀ • (1 : Matrix n n R) = (Z + z₀ • 1)ᵀ := by
        simp [Matrix.transpose_add, Matrix.transpose_smul]
      rw [heq, Matrix.det_transpose] at hT
      exact hT
    have hdet1 : ¬ IsUnit (Z + z₀ • 1).det := fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hdet2 : ¬ IsUnit (Zᵀ + z₀ • (1 : Matrix n n R)).det :=
      fun hd ↦ hT ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    rw [cayleyTransform_def, cayleyTransform_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet1,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet2]
    simp

@[simp]
theorem cayleyTransform_conjTranspose [StarRing R] (Z : Matrix n n R) (z₀ : R) :
    (cayleyTransform Z z₀)ᴴ = cayleyTransform Zᴴ (star z₀) := by
  by_cases h : IsUnit (Z + z₀ • 1)
  · have hH : IsUnit (Zᴴ + (star z₀) • (1 : Matrix n n R)) := by
      rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
      have heq : Zᴴ + (star z₀) • (1 : Matrix n n R) = (Z + z₀ • 1)ᴴ := by
        simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      rw [heq, Matrix.det_conjTranspose]
      exact h.star
    rw [cayleyTransform_eq_sub_mul_inv Zᴴ (star z₀) hH, cayleyTransform_def,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  · have hH : ¬ IsUnit (Zᴴ + (star z₀) • (1 : Matrix n n R)) := by
      intro hH
      apply h
      rw [Matrix.isUnit_iff_isUnit_det] at hH ⊢
      have heq : Zᴴ + (star z₀) • (1 : Matrix n n R) = (Z + z₀ • 1)ᴴ := by
        simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      rw [heq, Matrix.det_conjTranspose] at hH
      exact isUnit_star.mp hH
    have hdet1 : ¬ IsUnit (Z + z₀ • 1).det := fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hdet2 : ¬ IsUnit (Zᴴ + (star z₀) • (1 : Matrix n n R)).det :=
      fun hd ↦ hH ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    rw [cayleyTransform_def, cayleyTransform_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet1,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet2]
    simp

private theorem neg_nonsing_inv_of_isUnit {A : Matrix n n R} (h : IsUnit A) :
    (-A)⁻¹ = -A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hdetNeg : IsUnit (-A).det := (Matrix.isUnit_iff_isUnit_det _).mp h.neg
  calc
    (-A)⁻¹ = (-A)⁻¹ * ((-A) * (-A⁻¹)) := by
        rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hdetA, mul_one]
    _ = ((-A)⁻¹ * (-A)) * (-A⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = -A⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdetNeg, one_mul]

/-- Unitarity / orthogonality of the matrix Cayley transform: when `Z` is skew-adjoint
(`Zᴴ = -Z`), `z₀` is self-adjoint (`star z₀ = z₀`), and both `Z + z₀ • 1` and `Z - z₀ • 1`
are units, `(cayleyTransform Z z₀)ᴴ * cayleyTransform Z z₀ = 1`. -/
theorem cayleyTransform_conjTranspose_mul_self [StarRing R]
    (Z : Matrix n n R) (z₀ : R) (hZ : Zᴴ = -Z) (hz₀ : star z₀ = z₀)
    (hplus : IsUnit (Z + z₀ • 1)) (hminus : IsUnit (Z - z₀ • 1)) :
    (cayleyTransform Z z₀)ᴴ * cayleyTransform Z z₀ = 1 := by
  have hdetPlus : IsUnit (Z + z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hplus
  have hdetMinus : IsUnit (Z - z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hminus
  have hconj : (cayleyTransform Z z₀)ᴴ = (Z - z₀ • 1)⁻¹ * (Z + z₀ • 1) := by
    rw [cayleyTransform_conjTranspose, hZ, hz₀, cayleyTransform_def]
    have h1 : -Z + z₀ • (1 : Matrix n n R) = -(Z - z₀ • 1) := by abel
    have h2 : -Z - z₀ • (1 : Matrix n n R) = -(Z + z₀ • 1) := by abel
    rw [h1, h2, neg_nonsing_inv_of_isUnit hminus, neg_mul_neg]
  calc
    (cayleyTransform Z z₀)ᴴ * cayleyTransform Z z₀
        = ((Z - z₀ • 1)⁻¹ * (Z + z₀ • 1)) * ((Z + z₀ • 1)⁻¹ * (Z - z₀ • 1)) := by
          rw [hconj, cayleyTransform_def]
    _ = (Z - z₀ • 1)⁻¹ * ((Z + z₀ • 1) * (Z + z₀ • 1)⁻¹) * (Z - z₀ • 1) := by
        simp only [Matrix.mul_assoc]
    _ = (Z - z₀ • 1)⁻¹ * (Z - z₀ • 1) := by
        rw [Matrix.mul_nonsing_inv _ hdetPlus, Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul _ hdetMinus

/-- Right-unitarity / orthogonality of the matrix Cayley transform under the same hypotheses:
`cayleyTransform Z z₀ * (cayleyTransform Z z₀)ᴴ = 1`. -/
theorem cayleyTransform_mul_conjTranspose_self [StarRing R]
    (Z : Matrix n n R) (z₀ : R) (hZ : Zᴴ = -Z) (hz₀ : star z₀ = z₀)
    (hplus : IsUnit (Z + z₀ • 1)) (hminus : IsUnit (Z - z₀ • 1)) :
    cayleyTransform Z z₀ * (cayleyTransform Z z₀)ᴴ = 1 := by
  have hdetPlus : IsUnit (Z + z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hplus
  have hdetMinus : IsUnit (Z - z₀ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hminus
  have hconj : (cayleyTransform Z z₀)ᴴ = (Z + z₀ • 1) * (Z - z₀ • 1)⁻¹ := by
    rw [cayleyTransform_conjTranspose, hZ, hz₀]
    have hunit : IsUnit (-Z + z₀ • (1 : Matrix n n R)) := by
      have h1 : -Z + z₀ • (1 : Matrix n n R) = -(Z - z₀ • 1) := by abel
      rw [h1]
      exact hminus.neg
    rw [cayleyTransform_eq_sub_mul_inv (-Z) z₀ hunit]
    have h1 : -Z + z₀ • (1 : Matrix n n R) = -(Z - z₀ • 1) := by abel
    have h2 : -Z - z₀ • (1 : Matrix n n R) = -(Z + z₀ • 1) := by abel
    rw [h1, h2, neg_nonsing_inv_of_isUnit hminus, neg_mul_neg]
  calc
    cayleyTransform Z z₀ * (cayleyTransform Z z₀)ᴴ
        = ((Z - z₀ • 1) * (Z + z₀ • 1)⁻¹) * ((Z + z₀ • 1) * (Z - z₀ • 1)⁻¹) := by
          rw [hconj, cayleyTransform_eq_sub_mul_inv Z z₀ hplus]
    _ = (Z - z₀ • 1) * ((Z + z₀ • 1)⁻¹ * (Z + z₀ • 1)) * (Z - z₀ • 1)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Z - z₀ • 1) * (Z - z₀ • 1)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdetPlus, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hdetMinus

end CayleyTransform

/-! ### 2. Concrete Rational Orthogonality and Sharpness Witnesses -/

namespace CayleyTransform

private def mat2 (a b c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d

/-- Concrete `2 × 2` skew-symmetric matrix `[[0, 1], [-1, 0]]` over `ℚ` whose Cayley transform at
`z₀ = 2` is the rational orthogonal matrix `[[-3/5, 4/5], [-4/5, -3/5]]`. -/
theorem witness_cayley_orthogonal :
    let Z : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
    (cayleyTransform Z 2)ᴴ * cayleyTransform Z 2 = 1 ∧
      cayleyTransform Z 2 = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (-3 : ℚ) / 5 else 4 / 5)
        else (if j = 0 then -4 / 5 else -3 / 5) := by
  intro Z
  have hZ : Zᴴ = -Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hz₀ : star (2 : ℚ) = 2 := by simp
  have hplus : IsUnit (Z + (2 : ℚ) • 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Z + (2 : ℚ) • 1).det = 5 := by
      simp [Z, Matrix.det_fin_two]
      norm_num
    rw [hdet]
    norm_num
  have hminus : IsUnit (Z - (2 : ℚ) • 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Z - (2 : ℚ) • 1).det = 5 := by
      simp [Z, Matrix.det_fin_two]
      norm_num
    rw [hdet]
    norm_num
  refine ⟨cayleyTransform_conjTranspose_mul_self Z 2 hZ hz₀ hplus hminus, ?_⟩
  have hdetPlus : IsUnit (Z + (2 : ℚ) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hplus
  let invM : Matrix (Fin 2) (Fin 2) ℚ := mat2 (2 / 5) (-1 / 5) (1 / 5) (2 / 5)
  have hprod : (Z + (2 : ℚ) • 1) * invM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, invM, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : (Z + (2 : ℚ) • 1)⁻¹ = invM := by
    calc
      (Z + (2 : ℚ) • 1)⁻¹
          = (Z + (2 : ℚ) • 1)⁻¹ * ((Z + (2 : ℚ) • 1) * invM) := by
            rw [hprod, mul_one]
      _ = ((Z + (2 : ℚ) • 1)⁻¹ * (Z + (2 : ℚ) • 1)) * invM := by
          rw [Matrix.mul_assoc]
      _ = invM := by
          rw [Matrix.nonsing_inv_mul _ hdetPlus, one_mul]
  rw [cayleyTransform_def, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, invM, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Sharpness of `isUnit_one_sub_cayleyTransform` when `z₀ = 0`: for `Z = [[0, 1], [-1, 0]]` and
`z₀ = 0`, `Z + 0 • 1` is a unit, whereas `1 - cayleyTransform Z 0 = 0` is not a unit. -/
theorem witness_cayley_sharp_zero :
    let Z : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
    IsUnit (Z + (0 : ℚ) • 1) ∧ ¬ IsUnit (1 - cayleyTransform Z 0) := by
  intro Z
  have hplus : IsUnit (Z + (0 : ℚ) • 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Z + (0 : ℚ) • 1).det = 1 := by
      simp [Z, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  refine ⟨hplus, ?_⟩
  rw [one_sub_cayleyTransform Z 0 hplus]
  simp

end CayleyTransform

end Matrix
