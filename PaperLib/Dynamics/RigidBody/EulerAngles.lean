module

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval

/-!
# Euler Angles on $\mathrm{SO}(3)$ and Rigid-Body Kinematics

Parameterization of the 3D special orthogonal group $\mathrm{SO}(3)$ by proper $Z$–$X$–$Z$
Euler angles $(\varphi, \theta, \psi)$ via elementary coordinate-axis rotations
`Dynamics.rotMatX`, `Dynamics.rotMatY`, and `Dynamics.rotMatZ`, global surjectivity onto
$\mathrm{SO}(3)$, Euler's kinematic equations for body angular velocity, and projection of a
conserved spatial angular momentum along the $z$-axis onto principal body axes.

1. **Elementary axis rotations**: `Dynamics.rotMatX`, `Dynamics.rotMatY`, and `Dynamics.rotMatZ`,
   together with additive, transpose, orthogonality, determinant, $\mathrm{SO}(3)$-membership,
   entrywise derivative, and matrix-exponential identities via
   `Dynamics.eq_mul_exp_of_deriv_eq_mul_const`.
2. **$Z$–$X$–$Z$ Euler angles and global surjectivity**: `Dynamics.eulerZXZ`, explicit action on
   the third standard basis vector and entry formulas for column 2 and row 2, and global
   surjectivity `Dynamics.exists_eulerZXZ_eq` onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ` with
   $\theta \in [0, \pi]$.
3. **Euler kinematic equations and angular-momentum projection**: entrywise derivative
   `Dynamics.hasDerivAt_eulerZXZ`, exact evaluation `Dynamics.bodyAngularVel_eulerZXZ` of
   `Dynamics.bodyAngularVel`, and the principal-axis angular-momentum projection
   `Dynamics.diagonal_mulVec_eulerZXZ_eq_of_spatial_e2`.
4. **Positive and negative witnesses**: explicit angular-velocity computation along
   `(2 * t, Real.pi / 2, 3 * t)`, a non-identity $\mathrm{SO}(3)$ Euler-angle matrix, and
   non-commutativity / non-identity counterexamples.

## Main declarations

- **Elementary axis rotations**: `Dynamics.rotMatX`, `Dynamics.rotMatX_def`,
  `Dynamics.rotMatX_apply`, `Dynamics.rotMatX_zero`, `Dynamics.rotMatX_add`,
  `Dynamics.rotMatX_neg`, `Dynamics.rotMatX_transpose`, `Dynamics.rotMatX_mul_transpose`,
  `Dynamics.transpose_mul_rotMatX`, `Dynamics.det_rotMatX`,
  `Dynamics.rotMatX_mem_specialOrthogonalGroup`, `Dynamics.hasDerivAt_rotMatX`,
  `Dynamics.rotMatX_eq_exp`; `Dynamics.rotMatY`, `Dynamics.rotMatY_def`,
  `Dynamics.rotMatY_apply`, `Dynamics.rotMatY_zero`, `Dynamics.rotMatY_add`,
  `Dynamics.rotMatY_neg`, `Dynamics.rotMatY_transpose`, `Dynamics.rotMatY_mul_transpose`,
  `Dynamics.transpose_mul_rotMatY`, `Dynamics.det_rotMatY`,
  `Dynamics.rotMatY_mem_specialOrthogonalGroup`, `Dynamics.hasDerivAt_rotMatY`,
  `Dynamics.rotMatY_eq_exp`; `Dynamics.rotMatZ`, `Dynamics.rotMatZ_def`,
  `Dynamics.rotMatZ_apply`, `Dynamics.rotMatZ_zero`, `Dynamics.rotMatZ_add`,
  `Dynamics.rotMatZ_neg`, `Dynamics.rotMatZ_transpose`, `Dynamics.rotMatZ_mul_transpose`,
  `Dynamics.transpose_mul_rotMatZ`, `Dynamics.det_rotMatZ`,
  `Dynamics.rotMatZ_mem_specialOrthogonalGroup`, `Dynamics.hasDerivAt_rotMatZ`,
  `Dynamics.rotMatZ_eq_exp`.
- **$Z$–$X$–$Z$ Euler angles**: `Dynamics.eulerZXZ`, `Dynamics.eulerZXZ_def`,
  `Dynamics.eulerZXZ_apply`, `Dynamics.eulerZXZ_mem_specialOrthogonalGroup`,
  `Dynamics.transpose_eulerZXZ_mulVec_e2`, `Dynamics.eulerZXZ_mulVec_e2`,
  `Dynamics.eulerZXZ_zero_two`, `Dynamics.eulerZXZ_one_two`, `Dynamics.eulerZXZ_two_two`,
  `Dynamics.eulerZXZ_two_zero`, `Dynamics.eulerZXZ_two_one`, `Dynamics.exists_eulerZXZ_eq`.
- **Euler kinematic equations**: `Dynamics.hasDerivAt_eulerZXZ`,
  `Dynamics.bodyAngularVel_eulerZXZ`, `Dynamics.diagonal_mulVec_eulerZXZ_eq_of_spatial_e2`.
- **Witnesses**: `Dynamics.bodyAngularVel_eulerZXZ_witness`,
  `Dynamics.eulerZXZ_nonidentity_witness`, `Dynamics.rotMatZ_mul_rotMatX_ne_comm`,
  `Dynamics.eulerZXZ_zero_pi_div_two_zero_ne_one`.

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Matrix
open scoped Matrix

/-! ### 1. Elementary axis rotations -/

section ElementaryRotations

/-- Elementary rotation matrix about the `0`-axis (`x`-axis) by angle `θ`. -/
noncomputable def rotMatX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

/-- Definitional expansion of `Dynamics.rotMatX`. -/
theorem rotMatX_def (θ : ℝ) :
    rotMatX θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 1, 1 => Real.cos θ
      | 1, 2 => -Real.sin θ
      | 2, 1 => Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0 := rfl

/-- Entry `(i, j)` of `Dynamics.rotMatX θ`. -/
@[simp, grind =]
theorem rotMatX_apply (θ : ℝ) (i j : Fin 3) :
    rotMatX θ i j = match i, j with
      | 0, 0 => 1
      | 1, 1 => Real.cos θ
      | 1, 2 => -Real.sin θ
      | 2, 1 => Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0 := rfl

/-- Rotation about the `0`-axis by angle `0` is the identity matrix. -/
@[simp]
theorem rotMatX_zero : rotMatX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `rotMatX`: `rotMatX (θ₁ + θ₂) = rotMatX θ₁ * rotMatX θ₂`. -/
theorem rotMatX_add (θ₁ θ₂ : ℝ) : rotMatX (θ₁ + θ₂) = rotMatX θ₁ * rotMatX θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMatX_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Real.cos_add, Real.sin_add] <;>
    ring

/-- The transpose of `rotMatX θ` is `rotMatX (-θ)`. -/
@[simp]
theorem rotMatX_transpose (θ : ℝ) : (rotMatX θ)ᵀ = rotMatX (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Negating the angle of `rotMatX` equals taking its transpose. -/
theorem rotMatX_neg (θ : ℝ) : rotMatX (-θ) = (rotMatX θ)ᵀ :=
  (rotMatX_transpose θ).symm

/-- Right orthogonality of `rotMatX θ`: `rotMatX θ * (rotMatX θ)ᵀ = 1`. -/
theorem rotMatX_mul_transpose (θ : ℝ) : rotMatX θ * (rotMatX θ)ᵀ = 1 := by
  rw [rotMatX_transpose, ← rotMatX_add, add_neg_cancel, rotMatX_zero]

/-- Left orthogonality of `rotMatX θ`: `(rotMatX θ)ᵀ * rotMatX θ = 1`. -/
theorem transpose_mul_rotMatX (θ : ℝ) : (rotMatX θ)ᵀ * rotMatX θ = 1 := by
  rw [rotMatX_transpose, ← rotMatX_add, neg_add_cancel, rotMatX_zero]

/-- Every `rotMatX θ` has determinant `1`. -/
theorem det_rotMatX (θ : ℝ) : (rotMatX θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotMatX_apply, Fin.isValue]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Every `rotMatX θ` lies in `SO(3)`. -/
theorem rotMatX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMatX θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rotMatX_mul_transpose θ), det_rotMatX θ⟩

/-- Entrywise derivative of `rotMatX`: `(d/dθ) R_x(θ) = R_x(θ) * ![1, 0, 0]^`. -/
theorem hasDerivAt_rotMatX (θ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotMatX s i j)
      ((rotMatX θ * TauCeti.crossProductMatrix ℝ ![1, 0, 0]) i j) θ := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      rotMatX_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    first
    | exact (hasDerivAt_const θ _).congr_deriv (by ring)
    | exact (Real.hasDerivAt_cos θ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin θ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin θ).fun_neg.congr_deriv (by ring)

/-- Matrix exponential formula `rotMatX θ = exp (θ • ![1, 0, 0]^)` via
`Dynamics.eq_mul_exp_of_deriv_eq_mul_const`. -/
theorem rotMatX_eq_exp (θ : ℝ) :
    rotMatX θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ ![1, 0, 0]) := by
  have h := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_rotMatX t i j) θ (Set.mem_univ θ)
  simpa only [rotMatX_zero, Matrix.one_mul, sub_zero] using h

/-- Elementary rotation matrix about the `1`-axis (`y`-axis) by angle `θ`. -/
noncomputable def rotMatY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 2 => Real.sin θ
    | 1, 1 => 1
    | 2, 0 => -Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

/-- Definitional expansion of `Dynamics.rotMatY`. -/
theorem rotMatY_def (θ : ℝ) :
    rotMatY θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 2 => Real.sin θ
      | 1, 1 => 1
      | 2, 0 => -Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0 := rfl

/-- Entry `(i, j)` of `Dynamics.rotMatY θ`. -/
@[simp, grind =]
theorem rotMatY_apply (θ : ℝ) (i j : Fin 3) :
    rotMatY θ i j = match i, j with
      | 0, 0 => Real.cos θ
      | 0, 2 => Real.sin θ
      | 1, 1 => 1
      | 2, 0 => -Real.sin θ
      | 2, 2 => Real.cos θ
      | _, _ => 0 := rfl

/-- Rotation about the `1`-axis by angle `0` is the identity matrix. -/
@[simp]
theorem rotMatY_zero : rotMatY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `rotMatY`: `rotMatY (θ₁ + θ₂) = rotMatY θ₁ * rotMatY θ₂`. -/
theorem rotMatY_add (θ₁ θ₂ : ℝ) : rotMatY (θ₁ + θ₂) = rotMatY θ₁ * rotMatY θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMatY_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Real.cos_add, Real.sin_add] <;>
    ring

/-- The transpose of `rotMatY θ` is `rotMatY (-θ)`. -/
@[simp]
theorem rotMatY_transpose (θ : ℝ) : (rotMatY θ)ᵀ = rotMatY (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Negating the angle of `rotMatY` equals taking its transpose. -/
theorem rotMatY_neg (θ : ℝ) : rotMatY (-θ) = (rotMatY θ)ᵀ :=
  (rotMatY_transpose θ).symm

/-- Right orthogonality of `rotMatY θ`: `rotMatY θ * (rotMatY θ)ᵀ = 1`. -/
theorem rotMatY_mul_transpose (θ : ℝ) : rotMatY θ * (rotMatY θ)ᵀ = 1 := by
  rw [rotMatY_transpose, ← rotMatY_add, add_neg_cancel, rotMatY_zero]

/-- Left orthogonality of `rotMatY θ`: `(rotMatY θ)ᵀ * rotMatY θ = 1`. -/
theorem transpose_mul_rotMatY (θ : ℝ) : (rotMatY θ)ᵀ * rotMatY θ = 1 := by
  rw [rotMatY_transpose, ← rotMatY_add, neg_add_cancel, rotMatY_zero]

/-- Every `rotMatY θ` has determinant `1`. -/
theorem det_rotMatY (θ : ℝ) : (rotMatY θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotMatY_apply, Fin.isValue]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Every `rotMatY θ` lies in `SO(3)`. -/
theorem rotMatY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMatY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rotMatY_mul_transpose θ), det_rotMatY θ⟩

/-- Entrywise derivative of `rotMatY`: `(d/dθ) R_y(θ) = R_y(θ) * ![0, 1, 0]^`. -/
theorem hasDerivAt_rotMatY (θ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotMatY s i j)
      ((rotMatY θ * TauCeti.crossProductMatrix ℝ ![0, 1, 0]) i j) θ := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      rotMatY_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    first
    | exact (hasDerivAt_const θ _).congr_deriv (by ring)
    | exact (Real.hasDerivAt_cos θ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin θ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin θ).fun_neg.congr_deriv (by ring)

/-- Matrix exponential formula `rotMatY θ = exp (θ • ![0, 1, 0]^)` via
`Dynamics.eq_mul_exp_of_deriv_eq_mul_const`. -/
theorem rotMatY_eq_exp (θ : ℝ) :
    rotMatY θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ ![0, 1, 0]) := by
  have h := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_rotMatY t i j) θ (Set.mem_univ θ)
  simpa only [rotMatY_zero, Matrix.one_mul, sub_zero] using h

/-- Elementary rotation matrix about the `2`-axis (`z`-axis) by angle `φ`. -/
noncomputable def rotMatZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => -Real.sin φ
    | 1, 0 => Real.sin φ
    | 1, 1 => Real.cos φ
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional expansion of `Dynamics.rotMatZ`. -/
theorem rotMatZ_def (φ : ℝ) :
    rotMatZ φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos φ
      | 0, 1 => -Real.sin φ
      | 1, 0 => Real.sin φ
      | 1, 1 => Real.cos φ
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Entry `(i, j)` of `Dynamics.rotMatZ φ`. -/
@[simp, grind =]
theorem rotMatZ_apply (φ : ℝ) (i j : Fin 3) :
    rotMatZ φ i j = match i, j with
      | 0, 0 => Real.cos φ
      | 0, 1 => -Real.sin φ
      | 1, 0 => Real.sin φ
      | 1, 1 => Real.cos φ
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Rotation about the `2`-axis by angle `0` is the identity matrix. -/
@[simp]
theorem rotMatZ_zero : rotMatZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `rotMatZ`: `rotMatZ (φ₁ + φ₂) = rotMatZ φ₁ * rotMatZ φ₂`. -/
theorem rotMatZ_add (φ₁ φ₂ : ℝ) : rotMatZ (φ₁ + φ₂) = rotMatZ φ₁ * rotMatZ φ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMatZ_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Real.cos_add, Real.sin_add] <;>
    ring

/-- The transpose of `rotMatZ φ` is `rotMatZ (-φ)`. -/
@[simp]
theorem rotMatZ_transpose (φ : ℝ) : (rotMatZ φ)ᵀ = rotMatZ (-φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Negating the angle of `rotMatZ` equals taking its transpose. -/
theorem rotMatZ_neg (φ : ℝ) : rotMatZ (-φ) = (rotMatZ φ)ᵀ :=
  (rotMatZ_transpose φ).symm

/-- Right orthogonality of `rotMatZ φ`: `rotMatZ φ * (rotMatZ φ)ᵀ = 1`. -/
theorem rotMatZ_mul_transpose (φ : ℝ) : rotMatZ φ * (rotMatZ φ)ᵀ = 1 := by
  rw [rotMatZ_transpose, ← rotMatZ_add, add_neg_cancel, rotMatZ_zero]

/-- Left orthogonality of `rotMatZ φ`: `(rotMatZ φ)ᵀ * rotMatZ φ = 1`. -/
theorem transpose_mul_rotMatZ (φ : ℝ) : (rotMatZ φ)ᵀ * rotMatZ φ = 1 := by
  rw [rotMatZ_transpose, ← rotMatZ_add, neg_add_cancel, rotMatZ_zero]

/-- Every `rotMatZ φ` has determinant `1`. -/
theorem det_rotMatZ (φ : ℝ) : (rotMatZ φ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotMatZ_apply, Fin.isValue]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- Every `rotMatZ φ` lies in `SO(3)`. -/
theorem rotMatZ_mem_specialOrthogonalGroup (φ : ℝ) :
    rotMatZ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (rotMatZ_mul_transpose φ), det_rotMatZ φ⟩

/-- Entrywise derivative of `rotMatZ`: `(d/dφ) R_z(φ) = R_z(φ) * ![0, 0, 1]^`. -/
theorem hasDerivAt_rotMatZ (φ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotMatZ s i j)
      ((rotMatZ φ * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) i j) φ := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      rotMatZ_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    first
    | exact (hasDerivAt_const φ _).congr_deriv (by ring)
    | exact (Real.hasDerivAt_cos φ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin φ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin φ).fun_neg.congr_deriv (by ring)

/-- Matrix exponential formula `rotMatZ φ = exp (φ • ![0, 0, 1]^)` via
`Dynamics.eq_mul_exp_of_deriv_eq_mul_const`. -/
theorem rotMatZ_eq_exp (φ : ℝ) :
    rotMatZ φ = NormedSpace.exp (φ • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) := by
  have h := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_rotMatZ t i j) φ (Set.mem_univ φ)
  simpa only [rotMatZ_zero, Matrix.one_mul, sub_zero] using h

end ElementaryRotations

/-! ### 2. Proper Z-X-Z Euler angles and global `SO(3)` surjectivity -/

section EulerZXZ

/-- Proper $Z$–$X$–$Z$ Euler-angle rotation matrix
`rotMatZ φ * rotMatX θ * rotMatZ ψ`. -/
noncomputable def eulerZXZ (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMatZ φ * rotMatX θ * rotMatZ ψ

/-- Definitional expansion of `Dynamics.eulerZXZ`. -/
theorem eulerZXZ_def (φ θ ψ : ℝ) :
    eulerZXZ φ θ ψ = rotMatZ φ * rotMatX θ * rotMatZ ψ := rfl

/-- Entry `(i, j)` of `Dynamics.eulerZXZ φ θ ψ`. -/
@[simp, grind =]
theorem eulerZXZ_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    eulerZXZ φ θ ψ i j = (rotMatZ φ * rotMatX θ * rotMatZ ψ) i j := rfl

/-- Every $Z$–$X$–$Z$ Euler-angle matrix lies in `SO(3)`. -/
theorem eulerZXZ_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    eulerZXZ φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotMatZ_mem_specialOrthogonalGroup φ)
      (rotMatX_mem_specialOrthogonalGroup θ))
    (rotMatZ_mem_specialOrthogonalGroup ψ)

/-- Action of `(eulerZXZ φ θ ψ)ᵀ` on the spatial `z`-axis basis vector `![0, 0, 1]`. -/
theorem transpose_eulerZXZ_mulVec_e2 (φ θ ψ : ℝ) :
    (eulerZXZ φ θ ψ)ᵀ *ᵥ ![0, 0, 1] =
      ![Real.sin θ * Real.sin ψ, Real.sin θ * Real.cos ψ, Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp only [eulerZXZ_def, Matrix.transpose_mul, rotMatZ_transpose, rotMatX_transpose,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply,
      rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.cos_neg, Real.sin_neg] <;>
    ring

/-- Action of `eulerZXZ φ θ ψ` on the body `z`-axis basis vector `![0, 0, 1]`. -/
theorem eulerZXZ_mulVec_e2 (φ θ ψ : ℝ) :
    eulerZXZ φ θ ψ *ᵥ ![0, 0, 1] =
      ![Real.sin φ * Real.sin θ, -Real.cos φ * Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp only [eulerZXZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      rotMatZ_apply, rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- Entry `(0, 2)` of `eulerZXZ φ θ ψ`. -/
theorem eulerZXZ_zero_two (φ θ ψ : ℝ) : eulerZXZ φ θ ψ 0 2 = Real.sin φ * Real.sin θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZXZ_mulVec_e2 φ θ ψ) 0

/-- Entry `(1, 2)` of `eulerZXZ φ θ ψ`. -/
theorem eulerZXZ_one_two (φ θ ψ : ℝ) : eulerZXZ φ θ ψ 1 2 = -Real.cos φ * Real.sin θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZXZ_mulVec_e2 φ θ ψ) 1

/-- Entry `(2, 2)` of `eulerZXZ φ θ ψ`. -/
theorem eulerZXZ_two_two (φ θ ψ : ℝ) : eulerZXZ φ θ ψ 2 2 = Real.cos θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZXZ_mulVec_e2 φ θ ψ) 2

/-- Entry `(2, 0)` of `eulerZXZ φ θ ψ`. -/
theorem eulerZXZ_two_zero (φ θ ψ : ℝ) : eulerZXZ φ θ ψ 2 0 = Real.sin θ * Real.sin ψ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (transpose_eulerZXZ_mulVec_e2 φ θ ψ) 0

/-- Entry `(2, 1)` of `eulerZXZ φ θ ψ`. -/
theorem eulerZXZ_two_one (φ θ ψ : ℝ) : eulerZXZ φ θ ψ 2 1 = Real.sin θ * Real.cos ψ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (transpose_eulerZXZ_mulVec_e2 φ θ ψ) 1

private lemma specialOrthogonal_eq_one_of_mulVec_e0_e2 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : M *ᵥ ![1, 0, 0] = ![1, 0, 0]) (h2 : M *ᵥ ![0, 0, 1] = ![0, 0, 1]) : M = 1 := by
  have he1 : (![0, 1, 0] : Fin 3 → ℝ) = ![0, 0, 1] ⨯₃ ![1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have h1 : M *ᵥ ![0, 1, 0] = ![0, 1, 0] := by
    rw [he1, ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM, h2, h0]
  have hs0 : (Pi.single 0 1 : Fin 3 → ℝ) = ![1, 0, 0] := by ext k; fin_cases k <;> simp
  have hs1 : (Pi.single 1 1 : Fin 3 → ℝ) = ![0, 1, 0] := by ext k; fin_cases k <;> simp
  have hs2 : (Pi.single 2 1 : Fin 3 → ℝ) = ![0, 0, 1] := by ext k; fin_cases k <;> simp
  refine Matrix.ext_col fun j ↦ ?_
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, Matrix.one_mulVec]
  fin_cases j
  · simp only [Fin.zero_eta, hs0, h0]
  · simp only [Fin.mk_one, hs1, h1]
  · simp only [Fin.reduceFinMk, hs2, h2]

private lemma exists_scaled_cos_sin {a b r : ℝ} (hr : 0 < r) (hab : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ α : ℝ, r * Real.cos α = a ∧ r * Real.sin α = b := by
  have h1 : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by field_simp [hr.ne']; exact hab
  obtain ⟨t, hcos, hsin⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq h1
  exact ⟨2 * Real.pi * t, by rw [hcos, mul_div_cancel₀ _ hr.ne'],
    by rw [hsin, mul_div_cancel₀ _ hr.ne']⟩

private lemma eq_of_transpose_mul_eq_one_of_so {R E : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hM : Rᵀ * E = 1) : E = R := by
  calc
    E = (R * Rᵀ) * E := by
      rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hR.1, Matrix.one_mul]
    _ = R * (Rᵀ * E) := Matrix.mul_assoc _ _ _
    _ = R := by rw [hM, Matrix.mul_one]

private lemma orthogonal_row_two_sq_sum {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
  have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hR) 2 2
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    sq] using h

private lemma orthogonal_col_sq_sum {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (j : Fin 3) :
    R 0 j ^ 2 + R 1 j ^ 2 + R 2 j ^ 2 = 1 := by
  have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR) j j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    sq] using h

private lemma mulVec_e0_eulerZXZ_zero_psi {φ θ : ℝ} :
    eulerZXZ φ θ 0 *ᵥ ![1, 0, 0] = ![Real.cos φ, Real.sin φ, 0] := by
  ext i
  fin_cases i <;>
    simp only [eulerZXZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      rotMatZ_apply, rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Real.cos_zero, Real.sin_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

private lemma mulVec_e2_eq_vec {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R *ᵥ ![0, 0, 1] = ![R 0 2, R 1 2, R 2 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma transpose_mulVec_e2_eq_vec {R : Matrix (Fin 3) (Fin 3) ℝ} :
    Rᵀ *ᵥ ![0, 0, 1] = ![R 2 0, R 2 1, R 2 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_e0_eq_vec {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R *ᵥ ![1, 0, 0] = ![R 0 0, R 1 0, R 2 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma exists_phi_eulerZXZ_zero_psi {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ}
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = R 2 2) :
    ∃ φ : ℝ, eulerZXZ φ θ 0 = R := by
  have hcol2 := orthogonal_col_sq_sum hR.1 2
  have hrow2 := orthogonal_row_two_sq_sum hR.1
  have hcol0 := orthogonal_col_sq_sum hR.1 0
  have h22sq : R 2 2 ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hsin, hcos] at hsc
    linarith
  have hz : R 0 2 = 0 ∧ R 1 2 = 0 ∧ R 2 0 = 0 ∧ R 2 1 = 0 := by
    rw [h22sq] at hcol2 hrow2
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h00 : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by rw [hz.2.2.1] at hcol0; linarith
  obtain ⟨φ, hcosφ, hsinφ⟩ := exists_scaled_cos_sin zero_lt_one (by simpa using h00)
  rw [one_mul] at hcosφ hsinφ
  have hv0 : R *ᵥ ![1, 0, 0] = ![Real.cos φ, Real.sin φ, 0] := by
    rw [mulVec_e0_eq_vec, hcosφ, hsinφ, hz.2.2.1]
  have hv2 : eulerZXZ φ θ 0 *ᵥ ![0, 0, 1] = R *ᵥ ![0, 0, 1] := by
    rw [eulerZXZ_mulVec_e2, mulVec_e2_eq_vec, hsin, hcos, hz.1, hz.2.1, mul_zero, mul_zero]
  refine ⟨φ, eq_of_transpose_mul_eq_one_of_so hR ?_⟩
  refine specialOrthogonal_eq_one_of_mulVec_e0_e2
    (Submonoid.mul_mem _ (transpose_mem_specialOrthogonalGroup hR)
      (eulerZXZ_mem_specialOrthogonalGroup φ θ 0)) ?_ ?_
  · rw [← Matrix.mulVec_mulVec, mulVec_e0_eulerZXZ_zero_psi, ← hv0, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, hv2, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, Matrix.one_mulVec]

/-- **Global surjectivity of Z-X-Z Euler angles onto `SO(3)`**: every matrix
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` admits Euler angles `(φ, θ, ψ)` with
`0 ≤ θ ≤ Real.pi` and `eulerZXZ φ θ ψ = R`. -/
theorem exists_eulerZXZ_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ ψ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ eulerZXZ φ θ ψ = R := by
  have hcol2 := orthogonal_col_sq_sum hR.1 2
  have hrow2 := orthogonal_row_two_sq_sum hR.1
  have hRt := transpose_mem_specialOrthogonalGroup hR
  have hR22_sq : R 2 2 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have hR22_le : -1 ≤ R 2 2 ∧ R 2 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  by_cases h1 : R 2 2 = 1
  · obtain ⟨φ, hφ⟩ := exists_phi_eulerZXZ_zero_psi hR Real.sin_zero (by rw [Real.cos_zero, h1])
    exact ⟨φ, 0, 0, le_rfl, Real.pi_pos.le, hφ⟩
  · by_cases hm1 : R 2 2 = -1
    · obtain ⟨φ, hφ⟩ := exists_phi_eulerZXZ_zero_psi hR Real.sin_pi (by rw [Real.cos_pi, hm1])
      exact ⟨φ, Real.pi, 0, Real.pi_pos.le, le_rfl, hφ⟩
    · have hlt : R 2 2 ^ 2 < 1 := lt_of_le_of_ne hR22_sq fun hsq ↦ by
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact h1 h
        · exact hm1 h
      set s : ℝ := √(1 - R 2 2 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hs_sq : s ^ 2 = 1 - R 2 2 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hR22_sq)
      set θ : ℝ := Real.arccos (R 2 2)
      have hθ_ge : 0 ≤ θ := Real.arccos_nonneg _
      have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi _
      have hcosθ : Real.cos θ = R 2 2 := Real.cos_arccos hR22_le.1 hR22_le.2
      have hsinθ : Real.sin θ = s := Real.sin_arccos (R 2 2)
      have hcol2' : (-R 1 2) ^ 2 + R 0 2 ^ 2 = s ^ 2 := by linarith
      have hrow2' : R 2 1 ^ 2 + R 2 0 ^ 2 = s ^ 2 := by linarith
      obtain ⟨φ, hcosφ, hsinφ⟩ := exists_scaled_cos_sin hs_pos hcol2'
      obtain ⟨ψ, hcosψ, hsinψ⟩ := exists_scaled_cos_sin hs_pos hrow2'
      set E : Matrix (Fin 3) (Fin 3) ℝ := eulerZXZ φ θ ψ
      set M : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * E
      have hM_SO : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
        Submonoid.mul_mem _ hRt (eulerZXZ_mem_specialOrthogonalGroup φ θ ψ)
      have hEe2 : E *ᵥ ![0, 0, 1] = R *ᵥ ![0, 0, 1] := by
        rw [eulerZXZ_mulVec_e2, mulVec_e2_eq_vec, hsinθ, hcosθ]
        have hs1 : Real.sin φ * s = R 0 2 := by linarith
        have hs2 : -Real.cos φ * s = R 1 2 := by linarith
        rw [hs1, hs2]
      have hEte2 : Eᵀ *ᵥ ![0, 0, 1] = Rᵀ *ᵥ ![0, 0, 1] := by
        rw [transpose_eulerZXZ_mulVec_e2, transpose_mulVec_e2_eq_vec, hsinθ, hcosθ, hsinψ, hcosψ]
      have hMe2 : M *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
        rw [← Matrix.mulVec_mulVec, hEe2, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, Matrix.one_mulVec]
      have hMv : M *ᵥ (Rᵀ *ᵥ ![0, 0, 1]) = Rᵀ *ᵥ ![0, 0, 1] := by
        have hEt : Eᵀ = Mᵀ * Rᵀ := by
          have hRM : R * M = E := by
            rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1, Matrix.one_mul]
          rw [← hRM, Matrix.transpose_mul]
        have hMt : Mᵀ *ᵥ (Rᵀ *ᵥ ![0, 0, 1]) = Rᵀ *ᵥ ![0, 0, 1] := by
          rw [Matrix.mulVec_mulVec, ← hEt, hEte2]
        calc
          M *ᵥ (Rᵀ *ᵥ ![0, 0, 1]) = M *ᵥ (Mᵀ *ᵥ (Rᵀ *ᵥ ![0, 0, 1])) := by rw [hMt]
          _ = (M * Mᵀ) *ᵥ (Rᵀ *ᵥ ![0, 0, 1]) := Matrix.mulVec_mulVec _ _ _
          _ = Rᵀ *ᵥ ![0, 0, 1] := by
            rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hM_SO.1, Matrix.one_mulVec]
      let u : Fin 3 → ℝ := Rᵀ *ᵥ ![0, 0, 1] - R 2 2 • ![0, 0, 1]
      have hu_vec : u = ![R 2 0, R 2 1, 0] := by
        ext i; fin_cases i <;> simp [u, transpose_mulVec_e2_eq_vec]
      have hMu : M *ᵥ u = u := by
        simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hMv, hMe2]
      let w : Fin 3 → ℝ := (Rᵀ *ᵥ ![0, 0, 1]) ⨯₃ ![0, 0, 1]
      have hw_vec : w = ![R 2 1, -R 2 0, 0] := by
        ext i; fin_cases i <;> simp [w, transpose_mulVec_e2_eq_vec]
      have hMw : M *ᵥ w = w := by
        rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM_SO, hMv, hMe2]
      have he0_comb : R 2 0 • u + R 2 1 • w = (s ^ 2) • ![1, 0, 0] := by
        ext i
        fin_cases i <;> simp [hu_vec, hw_vec] <;> linarith
      have hMe0 : M *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
        have hs2_ne : s ^ 2 ≠ 0 := (pow_pos hs_pos 2).ne'
        calc
          M *ᵥ ![1, 0, 0] = (s ^ 2)⁻¹ • (M *ᵥ ((s ^ 2) • ![1, 0, 0])) := by
            rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hs2_ne, one_smul]
          _ = (s ^ 2)⁻¹ • (M *ᵥ (R 2 0 • u + R 2 1 • w)) := by rw [he0_comb]
          _ = (s ^ 2)⁻¹ • (R 2 0 • u + R 2 1 • w) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMu, hMw]
          _ = ![1, 0, 0] := by
            rw [he0_comb, smul_smul, inv_mul_cancel₀ hs2_ne, one_smul]
      exact ⟨φ, θ, ψ, hθ_ge, hθ_le,
        eq_of_transpose_mul_eq_one_of_so hR
          (specialOrthogonal_eq_one_of_mulVec_e0_e2 hM_SO hMe0 hMe2)⟩

end EulerZXZ

/-! ### 3. Euler kinematic equations and angular-momentum projection -/

section EulerKinematics

private lemma hasDerivAt_mul_entry {m k n : Type*} [Fintype k]
    {A : ℝ → Matrix m k ℝ} {B : ℝ → Matrix k n ℝ} {A' : Matrix m k ℝ} {B' : Matrix k n ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma mul_crossProductMatrix_eq {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ u * U = U * TauCeti.crossProductMatrix ℝ (Uᵀ *ᵥ u) := by
  rw [← transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hU u,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hU.1, Matrix.one_mul]

/-- **Euler kinematic equations (entrywise matrix derivative)**: for differentiable Euler-angle
curves `φ`, `θ`, `ψ`, the derivative of `s ↦ eulerZXZ (φ s) (θ s) (ψ s)` equals
`eulerZXZ (φ t) (θ t) (ψ t) * Ω^`, where
`Ω = ![φ' * sin(θ t) * sin(ψ t) + θ' * cos(ψ t),
      φ' * sin(θ t) * cos(ψ t) - θ' * sin(ψ t),
      φ' * cos(θ t) + ψ']`. -/
theorem hasDerivAt_eulerZXZ {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ eulerZXZ (φ s) (θ s) (ψ s) i j)
      ((eulerZXZ (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ
          ![φ' * Real.sin (θ t) * Real.sin (ψ t) + θ' * Real.cos (ψ t),
            φ' * Real.sin (θ t) * Real.cos (ψ t) - θ' * Real.sin (ψ t),
            φ' * Real.cos (θ t) + ψ']) i j) t := by
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ rotMatZ (φ s)
  let C : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ rotMatX (θ s)
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ rotMatZ (ψ s)
  let D' : Matrix (Fin 3) (Fin 3) ℝ :=
    D t * TauCeti.crossProductMatrix ℝ (φ' • ![0, 0, 1])
  let C' : Matrix (Fin 3) (Fin 3) ℝ :=
    C t * TauCeti.crossProductMatrix ℝ (θ' • ![1, 0, 0])
  let B' : Matrix (Fin 3) (Fin 3) ℝ :=
    B t * TauCeti.crossProductMatrix ℝ (ψ' • ![0, 0, 1])
  have hD : ∀ a b, HasDerivAt (fun s ↦ D s a b) (D' a b) t := fun a b ↦ by
    have hcomp := (hasDerivAt_rotMatZ (φ t) a b).comp t hφ
    refine hcomp.congr_deriv ?_
    simp only [D', D, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm φ']
  have hC : ∀ a b, HasDerivAt (fun s ↦ C s a b) (C' a b) t := fun a b ↦ by
    have hcomp := (hasDerivAt_rotMatX (θ t) a b).comp t hθ
    refine hcomp.congr_deriv ?_
    simp only [C', C, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm θ']
  have hB : ∀ a b, HasDerivAt (fun s ↦ B s a b) (B' a b) t := fun a b ↦ by
    have hcomp := (hasDerivAt_rotMatZ (ψ t) a b).comp t hψ
    refine hcomp.congr_deriv ?_
    simp only [B', B, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm ψ']
  have hDC : ∀ a b, HasDerivAt (fun s ↦ (D s * C s) a b) ((D' * C t + D t * C') a b) t :=
    hasDerivAt_mul_entry hD hC
  have hDCB := hasDerivAt_mul_entry hDC hB i j
  refine hDCB.congr_deriv ?_
  have hCB_SO : C t * B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotMatX_mem_specialOrthogonalGroup (θ t))
      (rotMatZ_mem_specialOrthogonalGroup (ψ t))
  have hB_SO : B t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rotMatZ_mem_specialOrthogonalGroup (ψ t)
  have h1 : D' * C t * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (φ' • ![0, 0, 1])) := by
    calc
      D' * C t * B t = D t * (TauCeti.crossProductMatrix ℝ (φ' • ![0, 0, 1]) * (C t * B t)) := by
        simp only [D', Matrix.mul_assoc]
      _ = D t * ((C t * B t) *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (φ' • ![0, 0, 1]))) := by
        rw [mul_crossProductMatrix_eq hCB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((C t * B t)ᵀ *ᵥ (φ' • ![0, 0, 1])) := by
        simp only [Matrix.mul_assoc]
  have h2 : D t * C' * B t = D t * C t * B t *
      TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![1, 0, 0])) := by
    calc
      D t * C' * B t = D t * C t * (TauCeti.crossProductMatrix ℝ (θ' • ![1, 0, 0]) * B t) := by
        simp only [C', Matrix.mul_assoc]
      _ = D t * C t * (B t * TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![1, 0, 0]))) := by
        rw [mul_crossProductMatrix_eq hB_SO]
      _ = D t * C t * B t *
          TauCeti.crossProductMatrix ℝ ((B t)ᵀ *ᵥ (θ' • ![1, 0, 0])) := by
        simp only [Matrix.mul_assoc]
  have h3 : D t * C t * B' = D t * C t * B t * TauCeti.crossProductMatrix ℝ (ψ' • ![0, 0, 1]) := by
    simp only [B', Matrix.mul_assoc]
  have hvec : (C t * B t)ᵀ *ᵥ (φ' • ![0, 0, 1]) + (B t)ᵀ *ᵥ (θ' • ![1, 0, 0]) + ψ' • ![0, 0, 1] =
      ![φ' * Real.sin (θ t) * Real.sin (ψ t) + θ' * Real.cos (ψ t),
        φ' * Real.sin (θ t) * Real.cos (ψ t) - θ' * Real.sin (ψ t),
        φ' * Real.cos (θ t) + ψ'] := by
    ext k
    fin_cases k <;>
      simp only [C, B, Matrix.transpose_mul, rotMatZ_transpose, rotMatX_transpose,
        Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply, rotMatX_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Real.cos_neg, Real.sin_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;>
      ring
  have hmat : (D' * C t + D t * C') * B t + D t * C t * B' =
      eulerZXZ (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ
          ![φ' * Real.sin (θ t) * Real.sin (ψ t) + θ' * Real.cos (ψ t),
            φ' * Real.sin (θ t) * Real.cos (ψ t) - θ' * Real.sin (ψ t),
            φ' * Real.cos (θ t) + ψ'] := by
    rw [Matrix.add_mul, h1, h2, h3, ← Matrix.mul_add, ← Matrix.mul_add, ← map_add, ← map_add,
      hvec, eulerZXZ_def]
  exact congrFun₂ hmat i j

/-- **Euler kinematic equations for `Dynamics.bodyAngularVel`**: if `φ`, `θ`, `ψ` have
derivatives `φ'`, `θ'`, `ψ'` at `t` and `s ↦ eulerZXZ (φ s) (θ s) (ψ s)` has entrywise
derivative `R'` at `t`, then
`bodyAngularVel (eulerZXZ (φ t) (θ t) (ψ t)) R' =
  ![φ' * sin(θ t) * sin(ψ t) + θ' * cos(ψ t),
    φ' * sin(θ t) * cos(ψ t) - θ' * sin(ψ t),
    φ' * cos(θ t) + ψ']`. -/
theorem bodyAngularVel_eulerZXZ {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (hR' : ∀ i j, HasDerivAt (fun s ↦ eulerZXZ (φ s) (θ s) (ψ s) i j) (R' i j) t) :
    bodyAngularVel (eulerZXZ (φ t) (θ t) (ψ t)) R' =
      ![φ' * Real.sin (θ t) * Real.sin (ψ t) + θ' * Real.cos (ψ t),
        φ' * Real.sin (θ t) * Real.cos (ψ t) - θ' * Real.sin (ψ t),
        φ' * Real.cos (θ t) + ψ'] := by
  have heq : R' = eulerZXZ (φ t) (θ t) (ψ t) *
      TauCeti.crossProductMatrix ℝ
        ![φ' * Real.sin (θ t) * Real.sin (ψ t) + θ' * Real.cos (ψ t),
          φ' * Real.sin (θ t) * Real.cos (ψ t) - θ' * Real.sin (ψ t),
          φ' * Real.cos (θ t) + ψ'] := by
    ext i j
    exact (hR' i j).unique (hasDerivAt_eulerZXZ hφ hθ hψ i j)
  exact bodyAngularVel_of_eq_mul_crossProductMatrix
    (eulerZXZ_mem_specialOrthogonalGroup (φ t) (θ t) (ψ t)).1 heq

/-- **Principal-axis angular-momentum projection in Euler angles**: if
`Matrix.diagonal I *ᵥ Ω = (eulerZXZ φ θ ψ)ᵀ *ᵥ (nc • ![0, 0, 1])`, then
`I 0 * Ω 0 = nc * sin θ * sin ψ`, `I 1 * Ω 1 = nc * sin θ * cos ψ`, and
`I 2 * Ω 2 = nc * cos θ`. -/
theorem diagonal_mulVec_eulerZXZ_eq_of_spatial_e2 {I Ω : Fin 3 → ℝ} {φ θ ψ nc : ℝ}
    (h : Matrix.diagonal I *ᵥ Ω = (eulerZXZ φ θ ψ)ᵀ *ᵥ (nc • ![0, 0, 1])) :
    I 0 * Ω 0 = nc * Real.sin θ * Real.sin ψ ∧
      I 1 * Ω 1 = nc * Real.sin θ * Real.cos ψ ∧
      I 2 * Ω 2 = nc * Real.cos θ := by
  rw [Matrix.mulVec_smul, transpose_eulerZXZ_mulVec_e2] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mulVec_diagonal, mul_assoc] using congrFun h 0
  · simpa [Matrix.mulVec_diagonal, mul_assoc] using congrFun h 1
  · simpa [Matrix.mulVec_diagonal, mul_assoc] using congrFun h 2

end EulerKinematics

/-! ### 4. Positive and negative witnesses -/

section Witnesses

/-- Positive computation witness for `Dynamics.bodyAngularVel_eulerZXZ` along
`φ(s) = 2 * s`, `θ(s) = π / 2`, `ψ(s) = 3 * s`. -/
theorem bodyAngularVel_eulerZXZ_witness (t : ℝ) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ eulerZXZ (2 * s) (Real.pi / 2) (3 * s)
    bodyAngularVel (R t) (matrixEntryDeriv R t) =
      ![2 * Real.sin (3 * t), 2 * Real.cos (3 * t), 3] := by
  intro R
  have hφ : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
    ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).congr_deriv (by ring)
  have hθ : HasDerivAt (fun _ : ℝ ↦ Real.pi / 2) 0 t := hasDerivAt_const t (Real.pi / 2)
  have hψ : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t :=
    ((hasDerivAt_const t (3 : ℝ)).mul (hasDerivAt_id t)).congr_deriv (by ring)
  have hderiv := hasDerivAt_eulerZXZ hφ hθ hψ
  have hR' : ∀ i j, HasDerivAt (fun s ↦ R s i j) (matrixEntryDeriv R t i j) t := by
    intro i j
    rw [matrixEntryDeriv_eq hderiv]
    exact hderiv i j
  rw [bodyAngularVel_eulerZXZ hφ hθ hψ hR']
  ext i
  fin_cases i <;> simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Positive nontrivial witness: `eulerZXZ (π / 2) (π / 3) (π / 4)` lies in `SO(3)` and is not
the identity matrix. -/
theorem eulerZXZ_nonidentity_witness :
    eulerZXZ (Real.pi / 2) (Real.pi / 3) (Real.pi / 4) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      eulerZXZ (Real.pi / 2) (Real.pi / 3) (Real.pi / 4) ≠ 1 := by
  refine ⟨eulerZXZ_mem_specialOrthogonalGroup _ _ _, fun h ↦ ?_⟩
  have h22 := congrFun₂ h 2 2
  rw [eulerZXZ_two_two, Real.cos_pi_div_three, Matrix.one_apply_eq] at h22
  norm_num at h22

/-- Negative witness for non-commutativity of 3D elementary rotations:
`rotMatZ (π / 2) * rotMatX (π / 2) ≠ rotMatX (π / 2) * rotMatZ (π / 2)`. -/
theorem rotMatZ_mul_rotMatX_ne_comm :
    rotMatZ (Real.pi / 2) * rotMatX (Real.pi / 2) ≠
      rotMatX (Real.pi / 2) * rotMatZ (Real.pi / 2) := by
  intro h
  have h02 := congrFun₂ h 0 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, rotMatZ_apply, rotMatX_apply, Fin.isValue,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h02
  norm_num at h02

/-- Negative witness: `eulerZXZ 0 (π / 2) 0 ≠ 1`. -/
theorem eulerZXZ_zero_pi_div_two_zero_ne_one :
    eulerZXZ 0 (Real.pi / 2) 0 ≠ 1 := by
  intro h
  have h22 := congrFun₂ h 2 2
  rw [eulerZXZ_two_two, Real.cos_pi_div_two, Matrix.one_apply_eq] at h22
  norm_num at h22

end Witnesses

end Dynamics
