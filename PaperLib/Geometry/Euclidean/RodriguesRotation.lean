module

public import PaperLib.Geometry.Euclidean.Rodrigues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rodrigues's Rotation Formula, Coordinate Rotations, and Spherical SAS Trigonometry

Three-dimensional rotation matrices on `Fin 3 → ℝ` and `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
factored onto `PaperLib.Geometry.Euclidean.Rodrigues` (`NormedSpace.exp` and
`Matrix.angleVectorRot`), together with coordinate-axis rotations, orthonormal frame reduction,
axis–angle uniqueness, and spherical triangle side-angle-side identities:

* **Rodrigues formula (`Matrix.rodrigues`)**: built on `TauCeti.crossProductMatrix ℝ n`, giving
  `rodrigues n θ = I₃ + sin θ • crossProductMatrix ℝ n + (1 - cos θ) • (crossProductMatrix ℝ n)^2`,
  identified with `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)` for unit `n` via
  `Matrix.rodrigues_eq_exp_of_unit`, with vector action, periodicity, antipodal invariance,
  group closure in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, and conjugation equivariance.
* **Coordinate rotations and orthonormal frame formula (`Matrix.rotX`, `Matrix.rotY`,
  `Matrix.rotZ`, `Matrix.rodrigues_eq_frame_mul_rotZ`)**: explicit matrices for coordinate-axis
  rotations and similarity reduction of `rodrigues n θ` to `rotZ θ` in any positively oriented
  orthonormal frame `[n₁, n₂, n]`.
* **Trace, fixed-axis characterization, and axis–angle uniqueness**: `trace (rodrigues n θ) =
  1 + 2 * cos θ`, identity criterion `cos θ = 1`, eigenvector line characterization, and exact
  uniqueness of `(n, θ)` modulo `(±n, ±θ + 2πk)`.
* **Angle-vector map (`Matrix.angleVectorRot`)**: re-exported from
  `PaperLib.Geometry.Euclidean.Rodrigues`, together with `Matrix.angleVectorRot_smul`.
* **Spherical triangle side-angle-side laws (`EuclideanGeometry.sphericalCosRule`,
  `EuclideanGeometry.sphericalSASThirdSide`, `EuclideanGeometry.sphericalSASAngle`)**: spherical
  laws of cosines and sines for side lengths `a, b ∈ (0, π)` and included angle `C ∈ (0, π)`,
  unique branch existence in `(0, π)`, and strict monotonicity of `A` in `a`.

## Main declarations

* `Matrix.rodrigues`, `Matrix.rodrigues_def`, `Matrix.rodrigues_eq_exp_of_unit`,
  `Matrix.rodrigues_mulVec`, `Matrix.rodrigues_mulVec_of_unit`, `Matrix.rodrigues_zero`,
  `Matrix.rodrigues_zero_axis`, `Matrix.rodrigues_neg_neg`, `Matrix.rodrigues_mulVec_self`,
  `Matrix.rodrigues_transpose`, `Matrix.rodrigues_add`, `Matrix.rodrigues_two_pi`,
  `Matrix.rodrigues_add_two_pi`, `Matrix.rodrigues_sub_two_pi`, `Matrix.rodrigues_neg_two_pi_sub`,
  `Matrix.rodrigues_mem_specialOrthogonalGroup`, `Matrix.rodrigues_conj`.
* `Matrix.rotX`, `Matrix.rotY`, `Matrix.rotZ`, `Matrix.rotX_eq`, `Matrix.rotY_eq`, `Matrix.rotZ_eq`,
  `Matrix.rotZ_conj_rotY`, `Matrix.rodrigues_eq_frame_mul_rotZ`,
  `Matrix.rotX_mem_specialOrthogonalGroup`, `Matrix.rotY_mem_specialOrthogonalGroup`,
  `Matrix.rotZ_mem_specialOrthogonalGroup`.
* `Matrix.trace_rodrigues`, `Matrix.rodrigues_eq_one_iff`,
  `Matrix.rodrigues_mulVec_eq_self_iff`, `Matrix.rodrigues_eq_rodrigues_iff`,
  `Matrix.angleVectorRot_smul`.
* `EuclideanGeometry.sphericalCosRule`, `EuclideanGeometry.sphericalCosRule_def`,
  `EuclideanGeometry.sphericalCosRule_lt_one`, `EuclideanGeometry.neg_one_lt_sphericalCosRule`,
  `EuclideanGeometry.sphericalSASThirdSide`, `EuclideanGeometry.cos_sphericalSASThirdSide`,
  `EuclideanGeometry.sphericalSASThirdSide_mem_Ioo`, `EuclideanGeometry.spherical_trig_pythagorean`,
  `EuclideanGeometry.sphericalSASAngle`, `EuclideanGeometry.cos_sphericalSASAngle`,
  `EuclideanGeometry.sin_sphericalSASAngle`, `EuclideanGeometry.sphericalSASAngle_mem_Ioo`,
  `EuclideanGeometry.spherical_law_of_sines`, `EuclideanGeometry.strictMonoOn_sphericalSASAngle`.

## References

* Atushi Tanaka, Taksu Cheon, *Which Adiabatic Cycles Alter an Action Variable?*,
  arXiv:2610.40671 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Rodrigues's rotation formula factored onto `Rodrigues` -/

/-- Rodrigues's rotation matrix
`R(n, θ) = I₃ + sin θ • crossProductMatrix ℝ n + (1 - cos θ) • (crossProductMatrix ℝ n)^2`
representing rotation by angle `θ` about axis `n` when `n` is a unit vector. -/
@[expose] noncomputable def rodrigues (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • TauCeti.crossProductMatrix ℝ n +
    (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n)

/-- Unfolding lemma for `Matrix.rodrigues`. -/
theorem rodrigues_def (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n θ =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ n +
        (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n) := by
  rfl

/-- Bridge to `PaperLib.Geometry.Euclidean.Rodrigues`: for a unit axis `n` (`n ⬝ᵥ n = 1`),
`rodrigues n θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)`. -/
theorem rodrigues_eq_exp_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) := by
  rw [rodrigues_def, ← pow_two, ← Matrix.exp_smul_crossProductMatrix_of_unit hn θ]

/-- Vector action of `rodrigues n θ` on `v : Fin 3 → ℝ`. -/
theorem rodrigues_mulVec (n : Fin 3 → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v =
      v + Real.sin θ • (n ⨯₃ v) + (1 - Real.cos θ) • ((n ⬝ᵥ v) • n - (n ⬝ᵥ n) • v) := by
  rw [rodrigues_def, ← pow_two, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    TauCeti.crossProductMatrix_mulVec, Matrix.crossProductMatrix_sq_mulVec]

/-- Simplified vector action of `rodrigues n θ` when `n` is a unit vector (`n ⬝ᵥ n = 1`). -/
theorem rodrigues_mulVec_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v =
      Real.cos θ • v + Real.sin θ • (n ⨯₃ v) + ((1 - Real.cos θ) * (n ⬝ᵥ v)) • n := by
  rw [rodrigues_eq_exp_of_unit hn, Matrix.exp_smul_crossProductMatrix_mulVec_of_unit hn θ v]

/-- Rotation by angle `0` is the identity matrix. -/
@[simp]
theorem rodrigues_zero (n : Fin 3 → ℝ) : rodrigues n 0 = 1 := by
  simp [rodrigues]

/-- Rotation about the zero vector is the identity matrix. -/
@[simp]
theorem rodrigues_zero_axis (θ : ℝ) : rodrigues 0 θ = 1 := by
  simp [rodrigues]

/-- Negating both axis and angle preserves the rotation matrix: `R(-n, -θ) = R(n, θ)`. -/
@[simp]
theorem rodrigues_neg_neg (n : Fin 3 → ℝ) (θ : ℝ) : rodrigues (-n) (-θ) = rodrigues n θ := by
  simp [rodrigues, Real.sin_neg, Real.cos_neg]

/-- A unit rotation axis `n` is fixed by `rodrigues n θ`. -/
theorem rodrigues_mulVec_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ *ᵥ n = n := by
  rw [rodrigues_eq_exp_of_unit hn, Matrix.exp_smul_crossProductMatrix_self hn θ]

/-- Transpose of `rodrigues n θ`: `(rodrigues n θ)ᵀ = rodrigues n (-θ)`. -/
theorem rodrigues_transpose (n : Fin 3 → ℝ) (θ : ℝ) :
    (rodrigues n θ)ᵀ = rodrigues n (-θ) := by
  rw [rodrigues, rodrigues, transpose_add, transpose_add, transpose_one, transpose_smul,
    transpose_smul, transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg,
    Real.sin_neg, Real.cos_neg, smul_neg, neg_smul]

/-- Angle addition law for rotations about the same unit axis `n`. -/
theorem rodrigues_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ₁ θ₂ : ℝ) :
    rodrigues n (θ₁ + θ₂) = rodrigues n θ₁ * rodrigues n θ₂ := by
  rw [rodrigues_eq_exp_of_unit hn, rodrigues_eq_exp_of_unit hn, rodrigues_eq_exp_of_unit hn,
    add_smul]
  open scoped Norms.Operator in
  exact Matrix.exp_add_of_commute (θ₁ • TauCeti.crossProductMatrix ℝ n)
    (θ₂ • TauCeti.crossProductMatrix ℝ n)
    (((Commute.refl (TauCeti.crossProductMatrix ℝ n)).smul_left θ₁).smul_right θ₂)

/-- `rodrigues n (2 * π) = 1`. -/
@[simp]
theorem rodrigues_two_pi (n : Fin 3 → ℝ) : rodrigues n (2 * Real.pi) = 1 := by
  simp [rodrigues, Real.sin_two_pi, Real.cos_two_pi]

/-- Adding `2 * π` to the rotation angle does not change `rodrigues n θ`. -/
theorem rodrigues_add_two_pi (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n (θ + 2 * Real.pi) = rodrigues n θ := by
  simp [rodrigues, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Subtracting `2 * π` from the rotation angle does not change `rodrigues n θ`. -/
theorem rodrigues_sub_two_pi (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n (θ - 2 * Real.pi) = rodrigues n θ := by
  have h := rodrigues_add_two_pi n (θ - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Identity `R(-n, 2 * π - θ) = R(n, θ)`. -/
theorem rodrigues_neg_two_pi_sub (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues (-n) (2 * Real.pi - θ) = rodrigues n θ := by
  have h : 2 * Real.pi - θ = (-θ) + 2 * Real.pi := by ring
  rw [h, rodrigues_add_two_pi, rodrigues_neg_neg]

/-- Conjugation equivariance: for `Q ∈ SO(3)`, `Q * rodrigues n θ * Qᵀ = rodrigues (Q *ᵥ n) θ`. -/
theorem rodrigues_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) (n : Fin 3 → ℝ) (θ : ℝ) :
    Q * rodrigues n θ * Qᵀ = rodrigues (Q *ᵥ n) θ := by
  have hQ_so3 := hQ
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hQ
  obtain ⟨hQT, _⟩ := hQ
  have hQ'T : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQT
  have hdot : ∀ u v : Fin 3 → ℝ, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := fun u v => by
    rw [dotProduct_mulVec, ← transpose_transpose Q, vecMul_transpose, transpose_transpose,
      mulVec_mulVec, hQ'T, one_mulVec]
  have hcross : ∀ u v : Fin 3 → ℝ, Q *ᵥ (u ⨯₃ v) = (Q *ᵥ u) ⨯₃ (Q *ᵥ v) := fun u v =>
    (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hQ_so3 u v).symm
  refine ext_iff_mulVec.mpr fun v => ?_
  have hw : Q *ᵥ (Qᵀ *ᵥ v) = v := by rw [mulVec_mulVec, hQT, one_mulVec]
  have h1 : n ⬝ᵥ (Qᵀ *ᵥ v) = (Q *ᵥ n) ⬝ᵥ v := by
    rw [← hdot n (Qᵀ *ᵥ v), hw]
  rw [← mulVec_mulVec, ← mulVec_mulVec, rodrigues_mulVec, rodrigues_mulVec, mulVec_add, mulVec_add,
    mulVec_smul, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, hQT, one_mulVec,
    hcross, hw, h1, hdot]

/-! ### 2. Coordinate axis rotations and orthonormal frame reduction -/

/-- Rotation by angle `θ` about the `x`-axis `![1, 0, 0]`. -/
@[expose] noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![1, 0, 0] θ

/-- Rotation by angle `θ` about the `y`-axis `![0, 1, 0]`. -/
@[expose] noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![0, 1, 0] θ

/-- Rotation by angle `θ` about the `z`-axis `![0, 0, 1]`. -/
@[expose] noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![0, 0, 1] θ

/-- Explicit `3 × 3` matrix form of `Matrix.rotX`. -/
theorem rotX_eq (θ : ℝ) :
    rotX θ =
      Matrix.of ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Explicit `3 × 3` matrix form of `Matrix.rotY`. -/
theorem rotY_eq (θ : ℝ) :
    rotY θ =
      Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Explicit `3 × 3` matrix form of `Matrix.rotZ`. -/
theorem rotZ_eq (θ : ℝ) :
    rotZ θ =
      Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Conjugation identity `(rotZ (π / 2))ᵀ * rotY β * rotZ (π / 2) = rotX β`. -/
theorem rotZ_conj_rotY (β : ℝ) :
    (rotZ (Real.pi / 2))ᵀ * rotY β * rotZ (Real.pi / 2) = rotX β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX_eq, rotY_eq, rotZ_eq, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Orthonormal frame similarity formula: for any positively oriented orthonormal basis
`(n₁, n₂, n)` of `ℝ³`,
`rodrigues n θ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n]`. -/
theorem rodrigues_eq_frame_mul_rotZ {n₁ n₂ n : Fin 3 → ℝ}
    (hn₁ : n₁ ⬝ᵥ n₁ = 1) (hn₂ : n₂ ⬝ᵥ n₂ = 1) (hn : n ⬝ᵥ n = 1)
    (h12 : n₁ ⬝ᵥ n₂ = 0) (h13 : n₁ ⬝ᵥ n = 0) (h23 : n₂ ⬝ᵥ n = 0)
    (hcross : n₁ ⨯₃ n₂ = n) (θ : ℝ) :
    rodrigues n θ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n] := by
  set Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n₁, n₂, n])ᵀ
  have hQT_mul : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, transpose_transpose, Matrix.mul_apply, transpose_apply, of_apply,
        Fin.sum_univ_three] <;>
      first
      | simpa [dotProduct, Fin.sum_univ_three] using hn₁
      | simpa [dotProduct, Fin.sum_univ_three] using hn₂
      | simpa [dotProduct, Fin.sum_univ_three] using hn
      | simpa [dotProduct, Fin.sum_univ_three] using h12
      | simpa [dotProduct, Fin.sum_univ_three] using h13
      | simpa [dotProduct, Fin.sum_univ_three] using h23
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h12
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h13
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h23
  have hQ_det : Q.det = 1 := by
    rw [det_transpose, det_fin_three]
    have hc0 : (n₁ ⨯₃ n₂) 0 = n 0 := congrFun hcross 0
    have hc1 : (n₁ ⨯₃ n₂) 1 = n 1 := congrFun hcross 1
    have hc2 : (n₁ ⨯₃ n₂) 2 = n 2 := congrFun hcross 2
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hc0 hc1 hc2
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      dotProduct, Fin.sum_univ_three] at hn ⊢
    linear_combination n 0 * hc0 + n 1 * hc1 + n 2 * hc2 + hn
  have hQ_so3 : Q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    exact ⟨hQT_mul, hQ_det⟩
  have hQe3 : Q *ᵥ ![0, 0, 1] = n := by
    ext i
    fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_three]
  calc rodrigues n θ
      = rodrigues (Q *ᵥ ![0, 0, 1]) θ := by rw [hQe3]
    _ = Q * rotZ θ * Qᵀ := (rodrigues_conj hQ_so3 ![0, 0, 1] θ).symm
    _ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n] := by simp [Q]

/-- For every unit vector `n` and angle `θ`, `rodrigues n θ ∈ specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rodrigues_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rodrigues_eq_exp_of_unit hn]
  exact Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ n

/-- `rotX θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotX θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-- `rotY θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-- `rotZ θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-! ### 3. Trace, fixed-axis characterization, and axis–angle uniqueness -/

/-- Trace of `rodrigues n θ` for a unit vector `n`: `trace (rodrigues n θ) = 1 + 2 * cos θ`. -/
theorem trace_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (rodrigues n θ).trace = 1 + 2 * Real.cos θ := by
  rw [rodrigues_eq_exp_of_unit hn, Matrix.trace_exp_smul_crossProductMatrix_of_unit hn θ]

/-- For a unit vector `n`, `rodrigues n θ = 1` if and only if `cos θ = 1`. -/
theorem rodrigues_eq_one_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ = 1 ↔ Real.cos θ = 1 := by
  rw [rodrigues_eq_exp_of_unit hn, Matrix.exp_smul_crossProductMatrix_eq_one_iff hn θ]

/-- For a unit vector `n` and `cos θ ≠ 1`, the `1`-eigenspace of `rodrigues n θ` is spanned by
`n`. -/
theorem rodrigues_mulVec_eq_self_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v = v ↔ ∃ c : ℝ, v = c • n := by
  rw [rodrigues_eq_exp_of_unit hn, Matrix.exp_smul_crossProductMatrix_mulVec_eq_self_iff hn hθ v]

/-- Exact characterization of equality between two nontrivial Rodrigues rotations:
for unit axes `n₁, n₂` and `cos θ₁ ≠ 1`, `rodrigues n₁ θ₁ = rodrigues n₂ θ₂` holds if and only
if either `(n₂ = n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = sin θ₁)` or
`(n₂ = -n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = -sin θ₁)`. -/
theorem rodrigues_eq_rodrigues_iff {n₁ n₂ : Fin 3 → ℝ} (hn₁ : n₁ ⬝ᵥ n₁ = 1) (hn₂ : n₂ ⬝ᵥ n₂ = 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : Real.cos θ₁ ≠ 1) :
    rodrigues n₁ θ₁ = rodrigues n₂ θ₂ ↔
      (n₂ = n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = Real.sin θ₁) ∨
      (n₂ = -n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = -Real.sin θ₁) := by
  rw [rodrigues_eq_exp_of_unit hn₁, rodrigues_eq_exp_of_unit hn₂,
    Matrix.exp_smul_crossProductMatrix_eq_iff hn₁ hn₂ hθ₁]

/-! ### 4. Compatibility with `Matrix.angleVectorRot` -/

/-- Evaluation of `angleVectorRot` on `t • n` for a unit vector `n` and `0 ≤ t`. -/
theorem angleVectorRot_smul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {t : ℝ} (ht : 0 ≤ t) :
    angleVectorRot (t • n) = rodrigues n t := by
  let _ := ht
  rw [angleVectorRot_smul_exp n t, rodrigues_eq_exp_of_unit hn]

end Matrix

namespace EuclideanGeometry

/-! ### 5. Spherical triangle side-angle-side laws -/

/-- Spherical law of cosines expression `cos a * cos b + sin a * sin b * cos C` for a spherical
triangle with two sides `a, b` and included angle `C`. -/
@[expose] noncomputable def sphericalCosRule (a b C : ℝ) : ℝ :=
  Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C

/-- Unfolding lemma for `EuclideanGeometry.sphericalCosRule`. -/
theorem sphericalCosRule_def (a b C : ℝ) :
    sphericalCosRule a b C = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C := by
  rfl

/-- When `a, b, C ∈ (0, π)`, `sphericalCosRule a b C < 1`. -/
theorem sphericalCosRule_lt_one {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalCosRule a b C < 1 := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hcosC : Real.cos C < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hC'.le hC
    simpa [Real.cos_zero] using h
  have hcos_sub : Real.cos (a - b) ≤ 1 := Real.cos_le_one (a - b)
  rw [Real.cos_sub] at hcos_sub
  dsimp [sphericalCosRule]
  nlinarith [mul_pos hsa hsb]

/-- When `a, b, C ∈ (0, π)`, `-1 < sphericalCosRule a b C`. -/
theorem neg_one_lt_sphericalCosRule {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    -1 < sphericalCosRule a b C := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hcosC : -1 < Real.cos C := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (sub_lt_self Real.pi hC).le
      (sub_pos.mpr hC')
    rw [Real.cos_pi_sub, Real.cos_zero] at h1
    linarith
  have hcos_add : -1 ≤ Real.cos (a + b) := Real.neg_one_le_cos (a + b)
  rw [Real.cos_add] at hcos_add
  dsimp [sphericalCosRule]
  nlinarith [mul_pos hsa hsb]

/-- Third side `c ∈ (0, π)` opposite angle `C` in a spherical triangle with sides `a, b` and
included angle `C`, defined by `c = arccos (sphericalCosRule a b C)`. -/
@[expose] noncomputable def sphericalSASThirdSide (a b C : ℝ) : ℝ :=
  Real.arccos (sphericalCosRule a b C)

/-- Cosine of `sphericalSASThirdSide a b C` for `a, b, C ∈ (0, π)`. -/
theorem cos_sphericalSASThirdSide {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.cos (sphericalSASThirdSide a b C) = sphericalCosRule a b C :=
  Real.cos_arccos (neg_one_lt_sphericalCosRule ha ha' hb hb' hC hC').le
    (sphericalCosRule_lt_one ha ha' hb hb' hC hC').le

/-- For `a, b, C ∈ (0, π)`, `sphericalSASThirdSide a b C ∈ (0, π)`. -/
theorem sphericalSASThirdSide_mem_Ioo {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalSASThirdSide a b C ∈ Set.Ioo 0 Real.pi := by
  refine ⟨Real.arccos_pos.mpr (sphericalCosRule_lt_one ha ha' hb hb' hC hC'),
    Real.arccos_lt_pi.mpr (neg_one_lt_sphericalCosRule ha ha' hb hb' hC hC')⟩

/-- Spherical law of sines / cosines Pythagorean identity:
`(sin c)^2 = (cos a * sin b - sin a * cos b * cos C)^2 + (sin a * sin C)^2`
whenever `cos c = sphericalCosRule a b C`. -/
theorem spherical_trig_pythagorean {a b c C : ℝ} (hc : Real.cos c = sphericalCosRule a b C) :
    Real.sin c ^ 2 =
      (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 +
      (Real.sin a * Real.sin C) ^ 2 := by
  have hsc_c : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq c]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have hcC : Real.cos C ^ 2 = 1 - Real.sin C ^ 2 := by linarith [Real.sin_sq_add_cos_sq C]
  rw [hsc_c, hc, sphericalCosRule]
  calc 1 - (Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C) ^ 2
      = 1 - (Real.cos a ^ 2 * Real.cos b ^ 2 +
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * Real.sin b ^ 2 * Real.cos C ^ 2) := by ring
    _ = 1 - ((1 - Real.sin a ^ 2) * (1 - Real.sin b ^ 2) +
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * Real.sin b ^ 2 * (1 - Real.sin C ^ 2)) := by rw [hca, hcb, hcC]
    _ = (1 - Real.sin a ^ 2) * Real.sin b ^ 2 -
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * (1 - Real.sin b ^ 2) * (1 - Real.sin C ^ 2) +
          Real.sin a ^ 2 * Real.sin C ^ 2 := by ring
    _ = (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 +
          (Real.sin a * Real.sin C) ^ 2 := by rw [← hca, ← hcb, ← hcC]; ring

/-- Angle `A ∈ (0, π)` opposite side `a` in a spherical triangle with sides `a, b` and included
angle `C`, defined by `A = arccos ((cos a * sin b - sin a * cos b * cos C) / sin c)`. -/
@[expose] noncomputable def sphericalSASAngle (a b C : ℝ) : ℝ :=
  Real.arccos
    ((Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) /
      Real.sin (sphericalSASThirdSide a b C))

/-- Cosine of `sphericalSASAngle a b C` for `a, b, C ∈ (0, π)`. -/
theorem cos_sphericalSASAngle {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.cos (sphericalSASAngle a b C) =
      (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) /
        Real.sin (sphericalSASThirdSide a b C) := by
  set c := sphericalSASThirdSide a b C
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hpyth := spherical_trig_pythagorean (cos_sphericalSASThirdSide ha ha' hb hb' hC hC')
  set num := Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C
  have hsq_le : (num / Real.sin c) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hsin_c 2)]
    linarith [sq_nonneg (Real.sin a * Real.sin C)]
  have hbounds : num / Real.sin c ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith
  exact Real.cos_arccos hbounds.1 hbounds.2

/-- Sine of `sphericalSASAngle a b C` for `a, b, C ∈ (0, π)`. -/
theorem sin_sphericalSASAngle {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.sin (sphericalSASAngle a b C) =
      Real.sin a * Real.sin C / Real.sin (sphericalSASThirdSide a b C) := by
  set c := sphericalSASThirdSide a b C
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hA_mem : sphericalSASAngle a b C ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsin_A_nonneg : 0 ≤ Real.sin (sphericalSASAngle a b C) :=
    Real.sin_nonneg_of_mem_Icc hA_mem
  have hcos_A := cos_sphericalSASAngle ha ha' hb hb' hC hC'
  have hpyth := spherical_trig_pythagorean (cos_sphericalSASThirdSide ha ha' hb hb' hC hC')
  have hsq : Real.sin (sphericalSASAngle a b C) ^ 2 =
      (Real.sin a * Real.sin C / Real.sin c) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (sphericalSASAngle a b C)
    rw [hcos_A, div_pow] at hsc
    rw [div_pow]
    have hne : Real.sin c ^ 2 ≠ 0 := (pow_pos hsin_c 2).ne'
    have hmul : Real.sin (sphericalSASAngle a b C) ^ 2 * Real.sin c ^ 2 =
        (Real.sin a * Real.sin C) ^ 2 := by
      have hsc' : Real.sin (sphericalSASAngle a b C) ^ 2 * Real.sin c ^ 2 +
          (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 =
          Real.sin c ^ 2 := by
        have hmul_c := congrArg (fun t => t * Real.sin c ^ 2) hsc
        have hdiv_cancel :
            (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 /
              Real.sin (sphericalSASThirdSide a b C) ^ 2 * Real.sin c ^ 2 =
            (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 :=
          div_mul_cancel₀ _ hne
        linarith
      dsimp [c] at hsc' ⊢
      linarith
    exact (eq_div_iff hne).mpr hmul
  have hrhs_nonneg : 0 ≤ Real.sin a * Real.sin C / Real.sin c := by positivity
  nlinarith

/-- For `a, b, C ∈ (0, π)`, `sphericalSASAngle a b C ∈ (0, π)`. -/
theorem sphericalSASAngle_mem_Ioo {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalSASAngle a b C ∈ Set.Ioo 0 Real.pi := by
  have hsinA := sin_sphericalSASAngle ha ha' hb hb' hC hC'
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin (sphericalSASThirdSide a b C) :=
    Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hsin_pos : 0 < Real.sin (sphericalSASAngle a b C) := by
    rw [hsinA]
    positivity
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have heq0 : sphericalSASAngle a b C = 0 := le_antisymm hle (Real.arccos_nonneg _)
    rw [heq0, Real.sin_zero] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  · by_contra hge
    push Not at hge
    have heqpi : sphericalSASAngle a b C = Real.pi := le_antisymm (Real.arccos_le_pi _) hge
    rw [heqpi, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos

/-- Spherical law of sines for `sphericalSASAngle` and `sphericalSASThirdSide`:
`sin (sphericalSASAngle a b C) / sin a = sin C / sin (sphericalSASThirdSide a b C)`. -/
theorem spherical_law_of_sines {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.sin (sphericalSASAngle a b C) / Real.sin a =
      Real.sin C / Real.sin (sphericalSASThirdSide a b C) := by
  rw [sin_sphericalSASAngle ha ha' hb hb' hC hC']
  have hsin_a : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  field_simp

/-- Strict monotonicity of `a ↦ sphericalSASAngle a b C` on `(0, π)` for fixed `b, C ∈ (0, π)`. -/
theorem strictMonoOn_sphericalSASAngle {b C : ℝ}
    (hb : 0 < b) (hb' : b < Real.pi) (hC : 0 < C) (hC' : C < Real.pi) :
    StrictMonoOn (fun a => sphericalSASAngle a b C) (Set.Ioo 0 Real.pi) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hsin_a₁ : 0 < Real.sin a₁ := Real.sin_pos_of_pos_of_lt_pi ha₁.1 ha₁.2
  have hsin_a₂ : 0 < Real.sin a₂ := Real.sin_pos_of_pos_of_lt_pi ha₂.1 ha₂.2
  have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hcot_anti : Real.cos a₂ / Real.sin a₂ < Real.cos a₁ / Real.sin a₁ := by
    rw [div_lt_div_iff₀ hsin_a₂ hsin_a₁]
    have hsub : 0 < Real.sin (a₂ - a₁) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [ha₁.1, ha₂.2])
    rw [Real.sin_sub] at hsub
    linarith
  set cotA : ℝ → ℝ := fun a =>
    (Real.cos a / Real.sin a * Real.sin b - Real.cos b * Real.cos C) / Real.sin C
  have hcotA_lt : cotA a₂ < cotA a₁ := by
    dsimp [cotA]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_right hcot_anti hsin_b) _)
      hsin_C
  have hcot_eq : ∀ a (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi),
      Real.cos (sphericalSASAngle a b C) / Real.sin (sphericalSASAngle a b C) = cotA a := by
    intro a ha
    have hcos := cos_sphericalSASAngle ha.1 ha.2 hb hb' hC hC'
    have hsin := sin_sphericalSASAngle ha.1 ha.2 hb hb' hC hC'
    have hsa : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
    have hsc : Real.sin (sphericalSASThirdSide a b C) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi
        (sphericalSASThirdSide_mem_Ioo ha.1 ha.2 hb hb' hC hC').1
        (sphericalSASThirdSide_mem_Ioo ha.1 ha.2 hb hb' hC hC').2).ne'
    rw [hcos, hsin]
    dsimp [cotA]
    field_simp [hsa, hsc, hsin_C.ne']
  rw [← hcot_eq a₁ ha₁, ← hcot_eq a₂ ha₂] at hcotA_lt
  set A₁ := sphericalSASAngle a₁ b C
  set A₂ := sphericalSASAngle a₂ b C
  have hA₁ := sphericalSASAngle_mem_Ioo ha₁.1 ha₁.2 hb hb' hC hC'
  have hA₂ := sphericalSASAngle_mem_Ioo ha₂.1 ha₂.2 hb hb' hC hC'
  have hsA₁ : 0 < Real.sin A₁ := Real.sin_pos_of_pos_of_lt_pi hA₁.1 hA₁.2
  have hsA₂ : 0 < Real.sin A₂ := Real.sin_pos_of_pos_of_lt_pi hA₂.1 hA₂.2
  rw [div_lt_div_iff₀ hsA₂ hsA₁] at hcotA_lt
  have hsin_sub : 0 < Real.sin (A₂ - A₁) := by
    rw [Real.sin_sub]
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have heq' : A₂ = A₁ := heq
    rw [heq', sub_self, Real.sin_zero] at hsin_sub
    exact lt_irrefl 0 hsin_sub
  · have hpos_sub : 0 < A₁ - A₂ := sub_pos.mpr hgt
    have hlt_pi : A₁ - A₂ < Real.pi := by linarith [hA₁.2, hA₂.1]
    have hsin_pos' : 0 < Real.sin (A₁ - A₂) := Real.sin_pos_of_pos_of_lt_pi hpos_sub hlt_pi
    have hneg : A₂ - A₁ = -(A₁ - A₂) := by ring
    rw [hneg, Real.sin_neg] at hsin_sub
    linarith

end EuclideanGeometry
