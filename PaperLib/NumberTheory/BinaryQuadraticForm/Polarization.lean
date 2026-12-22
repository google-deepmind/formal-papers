module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection

import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction

/-!
# Characteristic-Free Polarization, Module Equivalences, and Matrix Actions

This module develops characteristic-free polarization, canonical linear equivalences with quadratic
forms and bivariate degree-`2` homogeneous polynomials, doubled Gram (Hessian) and half-Gram
matrices, the covariant adjugate action of `M₂(R)`, untwisted and determinant-twisted actions of
`GL₂(R)`, and improper (`GL₂(ℤ)`) equivalence on `TauCeti.BinaryQuadraticForm R`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.polarForm`, `TauCeti.BinaryQuadraticForm.polarFormLinearMap`,
  `TauCeti.BinaryQuadraticForm.polarForm_symm`,
  `TauCeti.BinaryQuadraticForm.polarFormLinearMap_injective_iff`: the characteristic-free symmetric
  polar bilinear form on `Fin 2 → R` and the exact `2`-torsion-free criterion for injectivity of
  `f ↦ B_f`, together with witnesses over `ZMod 2` and `ℤ`.
* `TauCeti.BinaryQuadraticForm.toQuadraticForm`, `TauCeti.BinaryQuadraticForm.ofQuadraticForm`,
  `TauCeti.BinaryQuadraticForm.quadraticFormLinearEquiv`: the characteristic-free `R`-linear
  isomorphism `BinaryQuadraticForm R ≃ₗ[R] QuadraticForm R (Fin 2 → R)` and polar laws.
* `TauCeti.BinaryQuadraticForm.hessianMatrix`, `TauCeti.BinaryQuadraticForm.halfGramMatrix`,
  `TauCeti.BinaryQuadraticForm.det_hessianMatrix`, `TauCeti.BinaryQuadraticForm.det_halfGramMatrix`:
  the symmetric doubled Gram matrix `!![2a, b; b, 2c]` of determinant `-f.discrim` and, when `2` is
  invertible, the half-Gram matrix `(⅟2) • f.hessianMatrix`.
* `TauCeti.BinaryQuadraticForm.toHomogeneousPoly`, `TauCeti.BinaryQuadraticForm.ofHomogeneousPoly`,
  `TauCeti.BinaryQuadraticForm.homogeneousPolyLinearEquiv`,
  `TauCeti.BinaryQuadraticForm.eval_toHomogeneousPoly`: the `R`-linear isomorphism
  `BinaryQuadraticForm R ≃ₗ[R] MvPolynomial.homogeneousSubmodule (Fin 2) R 2` and compatibility
  with polynomial evaluation.
* `TauCeti.BinaryQuadraticForm.adjAct`, `TauCeti.BinaryQuadraticForm.adjActLinearMap`,
  `TauCeti.BinaryQuadraticForm.hessianMatrix_adjAct`, `TauCeti.BinaryQuadraticForm.discrim_adjAct`,
  `TauCeti.BinaryQuadraticForm.adjAct_coe_specialLinearGroup`: the covariant left monoid action of
  `Matrix (Fin 2) (Fin 2) R` by adjugate precomposition, its Hessian congruence law, discriminant
  scaling by `(det M)²`, and specialization to `SL(2, R)`.
* `TauCeti.BinaryQuadraticForm.glUntwistedAct`,
  `TauCeti.BinaryQuadraticForm.glUntwistedLinearEquiv`,
  `TauCeti.BinaryQuadraticForm.glTwistedAct`, `TauCeti.BinaryQuadraticForm.glTwistedLinearEquiv`,
  `TauCeti.BinaryQuadraticForm.discrim_glTwistedAct`, `TauCeti.BinaryQuadraticForm.reflGL`:
  untwisted and `(det g)⁻¹`-twisted `GL (Fin 2) R` actions and action of `diag(1, -1)`.
* `TauCeti.BinaryQuadraticForm.IsImproperlyEquiv`,
  `TauCeti.BinaryQuadraticForm.isImproperlyEquiv_iff_orbit_or_reflected`: improper equivalence of
  integral binary quadratic forms under `GL (Fin 2) ℤ`, invariance of discriminant, content,
  primitivity, and positive definiteness, orbit decomposition into `SL(2, ℤ)`-orbits of `f` and
  `f.reflected`, and separating witnesses at discriminant `-23`.

## References

* Monica Celis, Paulo Almeida, *Binary quadratic forms and the factorization method of Gauss*,
  arXiv:2103.17036 (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Polarization, quadratic maps, Hessian matrices, and homogeneous polynomials -/

section Polarization

variable {R : Type*} [CommRing R]

/-- The characteristic-free polar bilinear form of a binary quadratic form `f = ⟨a, b, c⟩`,
evaluating on `u, v : Fin 2 → R` to `2 * a * u 0 * v 0 + b * (u 0 * v 1 + u 1 * v 0) +
2 * c * u 1 * v 1`. -/
def polarForm (f : BinaryQuadraticForm R) : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ 2 * f.a * u 0 * v 0 + f.b * (u 0 * v 1 + u 1 * v 0) + 2 * f.c * u 1 * v 1)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional characterization of `polarForm` via `LinearMap.mk₂`. -/
theorem polarForm_def (f : BinaryQuadraticForm R) :
    f.polarForm = LinearMap.mk₂ R
      (fun u v ↦ 2 * f.a * u 0 * v 0 + f.b * (u 0 * v 1 + u 1 * v 0) + 2 * f.c * u 1 * v 1)
      (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
      (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := by
  rfl

/-- Evaluation formula for `f.polarForm u v`. -/
@[simp, grind =]
theorem polarForm_apply (f : BinaryQuadraticForm R) (u v : Fin 2 → R) :
    f.polarForm u v =
      2 * f.a * u 0 * v 0 + f.b * (u 0 * v 1 + u 1 * v 0) + 2 * f.c * u 1 * v 1 := by
  rfl

/-- The polar bilinear form of a binary quadratic form is symmetric in its two vector arguments. -/
theorem polarForm_comm (f : BinaryQuadraticForm R) (u v : Fin 2 → R) :
    f.polarForm u v = f.polarForm v u := by
  simp only [polarForm_apply]
  ring

/-- The polar bilinear form `f.polarForm` satisfies `LinearMap.IsSymm`. -/
theorem polarForm_symm (f : BinaryQuadraticForm R) : f.polarForm.IsSymm :=
  ⟨f.polarForm_comm⟩

/-- The `R`-linear map sending a binary quadratic form `f` to its polar bilinear form `f.polarForm`.
-/
def polarFormLinearMap : BinaryQuadraticForm R →ₗ[R] LinearMap.BilinForm R (Fin 2 → R) where
  toFun := polarForm
  map_add' f g := LinearMap.ext₂ fun u v ↦ by
    simp only [polarForm_apply, add_a, add_b, add_c, LinearMap.add_apply]
    ring
  map_smul' r f := LinearMap.ext₂ fun u v ↦ by
    simp only [polarForm_apply, smul_a', smul_b', smul_c', smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply]
    ring

/-- Evaluation of `polarFormLinearMap` on `f` equals `f.polarForm`. -/
@[simp, grind =]
theorem polarFormLinearMap_apply (f : BinaryQuadraticForm R) :
    polarFormLinearMap f = f.polarForm := by
  rfl

/-- Evaluating a binary quadratic form at a vector sum decomposes into the two quadratic values plus
the polar bilinear pairing. -/
theorem eval_add_vec (f : BinaryQuadraticForm R) (u v : Fin 2 → R) :
    f.eval (u 0 + v 0) (u 1 + v 1) =
      f.eval (u 0) (u 1) + f.eval (v 0) (v 1) + f.polarForm u v := by
  simp only [eval_def, polarForm_apply]
  ring

/-- On the diagonal, the polar bilinear form equals twice the quadratic evaluation. -/
theorem polarForm_self (f : BinaryQuadraticForm R) (u : Fin 2 → R) :
    f.polarForm u u = 2 * f.eval (u 0) (u 1) := by
  simp only [polarForm_apply, eval_def]
  ring

/-- The quadratic map `Fin 2 → R` to `R` associated with a binary quadratic form `f`, evaluating a
vector `u` to `f.eval (u 0) (u 1)`. -/
def toQuadraticForm (f : BinaryQuadraticForm R) : QuadraticForm R (Fin 2 → R) where
  toFun u := f.eval (u 0) (u 1)
  toFun_smul r u := by
    simp only [Pi.smul_apply, smul_eq_mul, eval_def]
    ring
  exists_companion' := ⟨f.polarForm, fun u v ↦ by
    simp only [Pi.add_apply, eval_add_vec]⟩

/-- Definitional formula for the underlying function of `toQuadraticForm`. -/
theorem toQuadraticForm_def (f : BinaryQuadraticForm R) :
    (f.toQuadraticForm : (Fin 2 → R) → R) = fun u ↦ f.eval (u 0) (u 1) := by
  rfl

/-- Evaluation of `f.toQuadraticForm` at a vector `u` equals `f.eval (u 0) (u 1)`. -/
@[simp, grind =]
theorem toQuadraticForm_apply (f : BinaryQuadraticForm R) (u : Fin 2 → R) :
    f.toQuadraticForm u = f.eval (u 0) (u 1) := by
  rfl

/-- Mathlib's `QuadraticMap.polar` of `f.toQuadraticForm` coincides with `f.polarForm`. -/
@[simp, grind =]
theorem polar_toQuadraticForm (f : BinaryQuadraticForm R) (u v : Fin 2 → R) :
    QuadraticMap.polar f.toQuadraticForm u v = f.polarForm u v := by
  simp only [QuadraticMap.polar, toQuadraticForm_apply, Pi.add_apply, eval_add_vec]
  abel

/-- The binary quadratic form extracted from a quadratic map `Q : QuadraticForm R (Fin 2 → R)` by
evaluating at the standard basis vectors `![1, 0]` and `![0, 1]` and their polar pairing. -/
def ofQuadraticForm (Q : QuadraticForm R (Fin 2 → R)) : BinaryQuadraticForm R :=
  ⟨Q ![1, 0], QuadraticMap.polar Q ![1, 0] ![0, 1], Q ![0, 1]⟩

/-- Definitional formula for `ofQuadraticForm`. -/
theorem ofQuadraticForm_def (Q : QuadraticForm R (Fin 2 → R)) :
    ofQuadraticForm Q = ⟨Q ![1, 0], QuadraticMap.polar Q ![1, 0] ![0, 1], Q ![0, 1]⟩ := by
  rfl

/-- Leading coefficient of `ofQuadraticForm Q` equals `Q ![1, 0]`. -/
@[simp, grind =]
theorem ofQuadraticForm_a (Q : QuadraticForm R (Fin 2 → R)) :
    (ofQuadraticForm Q).a = Q ![1, 0] := by
  rfl

/-- Middle coefficient of `ofQuadraticForm Q` equals `QuadraticMap.polar Q ![1, 0] ![0, 1]`. -/
@[simp, grind =]
theorem ofQuadraticForm_b (Q : QuadraticForm R (Fin 2 → R)) :
    (ofQuadraticForm Q).b = QuadraticMap.polar Q ![1, 0] ![0, 1] := by
  rfl

/-- Third coefficient of `ofQuadraticForm Q` equals `Q ![0, 1]`. -/
@[simp, grind =]
theorem ofQuadraticForm_c (Q : QuadraticForm R (Fin 2 → R)) :
    (ofQuadraticForm Q).c = Q ![0, 1] := by
  rfl

private theorem vec_eq_smul_basis (u : Fin 2 → R) :
    u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- Characteristic-free `R`-linear isomorphism between `BinaryQuadraticForm R` and
`QuadraticForm R (Fin 2 → R)`. -/
def quadraticFormLinearEquiv : BinaryQuadraticForm R ≃ₗ[R] QuadraticForm R (Fin 2 → R) where
  toFun := toQuadraticForm
  map_add' f g := QuadraticMap.ext fun u ↦ by simp
  map_smul' r f := QuadraticMap.ext fun u ↦ by simp
  invFun := ofQuadraticForm
  left_inv f := by
    ext
    · simp
    · simp only [ofQuadraticForm_b, polar_toQuadraticForm, polarForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp
  right_inv Q := QuadraticMap.ext fun u ↦ by
    have hu := vec_eq_smul_basis u
    conv_rhs => rw [hu]
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right]
    simp only [toQuadraticForm_apply, ofQuadraticForm_def, eval_mk, smul_eq_mul]
    ring

/-- Forward action of `quadraticFormLinearEquiv` equals `toQuadraticForm`. -/
@[simp, grind =]
theorem quadraticFormLinearEquiv_apply (f : BinaryQuadraticForm R) :
    quadraticFormLinearEquiv f = f.toQuadraticForm := by
  rfl

/-- Inverse action of `quadraticFormLinearEquiv` equals `ofQuadraticForm`. -/
@[simp, grind =]
theorem quadraticFormLinearEquiv_symm_apply (Q : QuadraticForm R (Fin 2 → R)) :
    quadraticFormLinearEquiv.symm Q = ofQuadraticForm Q := by
  rfl

/-- `ofQuadraticForm` is a left inverse to `toQuadraticForm`. -/
@[simp]
theorem ofQuadraticForm_toQuadraticForm (f : BinaryQuadraticForm R) :
    ofQuadraticForm f.toQuadraticForm = f :=
  quadraticFormLinearEquiv.left_inv f

/-- `toQuadraticForm` is a left inverse to `ofQuadraticForm`. -/
@[simp]
theorem toQuadraticForm_ofQuadraticForm (Q : QuadraticForm R (Fin 2 → R)) :
    (ofQuadraticForm Q).toQuadraticForm = Q :=
  quadraticFormLinearEquiv.right_inv Q

/-- The doubled Gram (or Hessian) matrix `Matrix.of ![![2 * f.a, f.b], ![f.b, 2 * f.c]]` of a binary
quadratic form `f` over `R`. -/
def hessianMatrix (f : BinaryQuadraticForm R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2 * f.a, f.b], ![f.b, 2 * f.c]]

/-- Definitional formula for `hessianMatrix`. -/
theorem hessianMatrix_def (f : BinaryQuadraticForm R) :
    f.hessianMatrix = Matrix.of ![![2 * f.a, f.b], ![f.b, 2 * f.c]] := by
  rfl

/-- The `(0, 0)` entry of `f.hessianMatrix` equals `2 * f.a`. -/
@[simp, grind =]
theorem hessianMatrix_zero_zero (f : BinaryQuadraticForm R) :
    f.hessianMatrix 0 0 = 2 * f.a := by
  rfl

/-- The `(0, 1)` entry of `f.hessianMatrix` equals `f.b`. -/
@[simp, grind =]
theorem hessianMatrix_zero_one (f : BinaryQuadraticForm R) :
    f.hessianMatrix 0 1 = f.b := by
  rfl

/-- The `(1, 0)` entry of `f.hessianMatrix` equals `f.b`. -/
@[simp, grind =]
theorem hessianMatrix_one_zero (f : BinaryQuadraticForm R) :
    f.hessianMatrix 1 0 = f.b := by
  rfl

/-- The `(1, 1)` entry of `f.hessianMatrix` equals `2 * f.c`. -/
@[simp, grind =]
theorem hessianMatrix_one_one (f : BinaryQuadraticForm R) :
    f.hessianMatrix 1 1 = 2 * f.c := by
  rfl

/-- The doubled Gram matrix `f.hessianMatrix` is symmetric (`H_fᵀ = H_f`). -/
theorem isSymm_hessianMatrix (f : BinaryQuadraticForm R) : f.hessianMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The bilinear pairing determined by `f.hessianMatrix` equals `f.polarForm`. -/
theorem dotProduct_mulVec_hessianMatrix (f : BinaryQuadraticForm R) (u v : Fin 2 → R) :
    u ⬝ᵥ (f.hessianMatrix *ᵥ v) = f.polarForm u v := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, hessianMatrix_zero_zero,
    hessianMatrix_zero_one, hessianMatrix_one_zero, hessianMatrix_one_one, polarForm_apply]
  ring

/-- Evaluating `u ⬝ᵥ (f.hessianMatrix *ᵥ u)` yields `2 * f.eval (u 0) (u 1)`. -/
theorem quad_hessianMatrix (f : BinaryQuadraticForm R) (u : Fin 2 → R) :
    u ⬝ᵥ (f.hessianMatrix *ᵥ u) = 2 * f.eval (u 0) (u 1) := by
  rw [dotProduct_mulVec_hessianMatrix, polarForm_self]

/-- The determinant of `f.hessianMatrix` is `4 * f.a * f.c - f.b ^ 2 = -f.discrim`. -/
@[simp, grind =]
theorem det_hessianMatrix (f : BinaryQuadraticForm R) :
    f.hessianMatrix.det = -f.discrim := by
  rw [Matrix.det_fin_two, hessianMatrix_zero_zero, hessianMatrix_zero_one,
    hessianMatrix_one_zero, hessianMatrix_one_one, discrim_def, _root_.discrim]
  ring

/-- When `2` is invertible in `R`, the half-Gram matrix `(⅟(2 : R)) • f.hessianMatrix` of `f`
has entries `a`, `⅟2 * b`, `⅟2 * b`, and `c`. -/
def halfGramMatrix [Invertible (2 : R)] (f : BinaryQuadraticForm R) : Matrix (Fin 2) (Fin 2) R :=
  (⅟(2 : R)) • f.hessianMatrix

/-- Definitional formula for `halfGramMatrix`. -/
theorem halfGramMatrix_def [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix = (⅟(2 : R)) • f.hessianMatrix := by
  rfl

/-- The `(0, 0)` entry of `f.halfGramMatrix` equals `f.a`. -/
@[simp, grind =]
theorem halfGramMatrix_zero_zero [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix 0 0 = f.a := by
  simp only [halfGramMatrix_def, Matrix.smul_apply, hessianMatrix_zero_zero, smul_eq_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

/-- The `(0, 1)` entry of `f.halfGramMatrix` equals `⅟(2 : R) * f.b`. -/
@[simp, grind =]
theorem halfGramMatrix_zero_one [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix 0 1 = ⅟(2 : R) * f.b := by
  rfl

/-- The `(1, 0)` entry of `f.halfGramMatrix` equals `⅟(2 : R) * f.b`. -/
@[simp, grind =]
theorem halfGramMatrix_one_zero [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix 1 0 = ⅟(2 : R) * f.b := by
  rfl

/-- The `(1, 1)` entry of `f.halfGramMatrix` equals `f.c`. -/
@[simp, grind =]
theorem halfGramMatrix_one_one [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix 1 1 = f.c := by
  simp only [halfGramMatrix_def, Matrix.smul_apply, hessianMatrix_one_one, smul_eq_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

/-- The half-Gram matrix `f.halfGramMatrix` is symmetric whenever `2` is invertible in `R`. -/
theorem isSymm_halfGramMatrix [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix.IsSymm :=
  f.isSymm_hessianMatrix.smul (⅟(2 : R))

/-- When `2` is invertible in `R`, `u ⬝ᵥ (f.halfGramMatrix *ᵥ u)` equals
`f.eval (u 0) (u 1)`. -/
theorem dotProduct_mulVec_halfGramMatrix_self [Invertible (2 : R)]
    (f : BinaryQuadraticForm R) (u : Fin 2 → R) :
    u ⬝ᵥ (f.halfGramMatrix *ᵥ u) = f.eval (u 0) (u 1) := by
  rw [halfGramMatrix_def, Matrix.smul_mulVec, dotProduct_smul, quad_hessianMatrix, smul_eq_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

/-- When `2` is invertible in `R`, the determinant of `f.halfGramMatrix` equals
`-(⅟(2 : R) ^ 2 * f.discrim)`. -/
@[simp, grind =]
theorem det_halfGramMatrix [Invertible (2 : R)] (f : BinaryQuadraticForm R) :
    f.halfGramMatrix.det = -((⅟(2 : R)) ^ 2 * f.discrim) := by
  rw [halfGramMatrix_def, Matrix.det_smul, Fintype.card_fin, det_hessianMatrix, mul_neg]

/-- The homogeneous polynomial `C f.a * X 0 ^ 2 + C f.b * X 0 * X 1 + C f.c * X 1 ^ 2` in the
degree-`2` homogeneous submodule `MvPolynomial.homogeneousSubmodule (Fin 2) R 2`. -/
noncomputable def toHomogeneousPoly (f : BinaryQuadraticForm R) :
    MvPolynomial.homogeneousSubmodule (Fin 2) R 2 :=
  ⟨C f.a * X 0 ^ 2 + C f.b * X 0 * X 1 + C f.c * X 1 ^ 2, by
    rw [mem_homogeneousSubmodule]
    have hX0 : IsHomogeneous (X (0 : Fin 2) : MvPolynomial (Fin 2) R) 1 := isHomogeneous_X R 0
    have hX1 : IsHomogeneous (X (1 : Fin 2) : MvPolynomial (Fin 2) R) 1 := isHomogeneous_X R 1
    exact (((hX0.pow 2).C_mul f.a).add ((hX0.C_mul f.b).mul hX1)).add ((hX1.pow 2).C_mul f.c)⟩

/-- Definitional formula for the underlying multivariate polynomial of `toHomogeneousPoly`. -/
@[simp, grind =]
theorem coe_toHomogeneousPoly (f : BinaryQuadraticForm R) :
    (f.toHomogeneousPoly : MvPolynomial (Fin 2) R) =
      C f.a * X 0 ^ 2 + C f.b * X 0 * X 1 + C f.c * X 1 ^ 2 := by
  rfl

/-- Inverse map extracting a binary quadratic form from a degree-`2` homogeneous bivariate
polynomial by reading the coefficients of `X 0 ^ 2`, `X 0 * X 1`, and `X 1 ^ 2`. -/
noncomputable def ofHomogeneousPoly (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    BinaryQuadraticForm R :=
  ⟨P.val.coeff (Finsupp.single 0 2),
   P.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
   P.val.coeff (Finsupp.single 1 2)⟩

/-- Definitional formula for `ofHomogeneousPoly`. -/
theorem ofHomogeneousPoly_def (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    ofHomogeneousPoly P =
      ⟨P.val.coeff (Finsupp.single 0 2),
       P.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
       P.val.coeff (Finsupp.single 1 2)⟩ := by
  rfl

/-- Leading coefficient of `ofHomogeneousPoly P` is the `X 0 ^ 2` coefficient of `P`. -/
@[simp, grind =]
theorem ofHomogeneousPoly_a (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    (ofHomogeneousPoly P).a = P.val.coeff (Finsupp.single 0 2) := by
  rfl

/-- Middle coefficient of `ofHomogeneousPoly P` is the `X 0 * X 1` coefficient of `P`. -/
@[simp, grind =]
theorem ofHomogeneousPoly_b (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    (ofHomogeneousPoly P).b = P.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  rfl

/-- Third coefficient of `ofHomogeneousPoly P` is the `X 1 ^ 2` coefficient of `P`. -/
@[simp, grind =]
theorem ofHomogeneousPoly_c (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    (ofHomogeneousPoly P).c = P.val.coeff (Finsupp.single 1 2) := by
  rfl

private theorem toHomogeneousPoly_eq_monomials (f : BinaryQuadraticForm R) :
    (f.toHomogeneousPoly : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2) f.a +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) f.b +
        monomial (Finsupp.single 1 2) f.c := by
  rw [coe_toHomogeneousPoly]
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 0 1) 1 := by
    simpa only [pow_one] using (X_pow_eq_monomial (R := R) (n := (0 : Fin 2)) (e := 1))
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 1 1) 1 := by
    simpa only [pow_one] using (X_pow_eq_monomial (R := R) (n := (1 : Fin 2)) (e := 1))
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [mul_assoc, hX0, hX1, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]

private theorem degree_two_finsupp_cases (d : Fin 2 →₀ ℕ) (hd : d.degree = 2) :
    d = Finsupp.single 0 2 ∨
      d = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
      d = Finsupp.single 1 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  have h0 : d 0 ≤ 2 := by omega
  interval_cases h : d 0
  · right; right
    ext i; fin_cases i <;> simp <;> omega
  · right; left
    ext i; fin_cases i <;> simp <;> omega
  · left
    ext i; fin_cases i <;> simp <;> omega

private theorem single_one_one_ne_single_two_zero :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 := by
  intro h; have h0 := congr($h 0); simp at h0

private theorem single_zero_two_ne_single_two_zero :
    Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := by
  intro h; have h0 := congr($h 0); simp at h0

private theorem single_zero_two_ne_single_one_one :
    Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
  intro h; have h0 := congr($h 0); simp at h0

/-- Characteristic-free `R`-linear isomorphism between `BinaryQuadraticForm R` and the degree-`2`
homogeneous bivariate polynomial submodule `MvPolynomial.homogeneousSubmodule (Fin 2) R 2`. -/
noncomputable def homogeneousPolyLinearEquiv :
    BinaryQuadraticForm R ≃ₗ[R] MvPolynomial.homogeneousSubmodule (Fin 2) R 2 where
  toFun := toHomogeneousPoly
  map_add' f g := Subtype.ext <| by
    simp only [Submodule.coe_add, coe_toHomogeneousPoly, add_a, add_b, add_c, map_add]
    ring
  map_smul' r f := Subtype.ext <| by
    simp only [SetLike.val_smul, coe_toHomogeneousPoly, smul_a', smul_b', smul_c', smul_eq_mul,
      map_mul, RingHom.id_apply, Algebra.smul_def, algebraMap_eq]
    ring
  invFun := ofHomogeneousPoly
  left_inv f := by
    classical
    ext
    · rw [ofHomogeneousPoly_a, toHomogeneousPoly_eq_monomials]
      simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, ↓reduceIte,
        single_one_one_ne_single_two_zero.symm, single_zero_two_ne_single_two_zero.symm, add_zero]
    · rw [ofHomogeneousPoly_b, toHomogeneousPoly_eq_monomials]
      simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, ↓reduceIte,
        single_one_one_ne_single_two_zero, single_zero_two_ne_single_one_one.symm, zero_add,
        add_zero]
    · rw [ofHomogeneousPoly_c, toHomogeneousPoly_eq_monomials]
      simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, ↓reduceIte,
        single_zero_two_ne_single_two_zero, single_zero_two_ne_single_one_one, zero_add]
  right_inv P := Subtype.ext <| by
    classical
    ext d
    rw [toHomogeneousPoly_eq_monomials]
    simp only [ofHomogeneousPoly_def, AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial]
    by_cases hd : d.degree = 2
    · rcases degree_two_finsupp_cases d hd with rfl | rfl | rfl
      · simp only [↓reduceIte, single_one_one_ne_single_two_zero.symm,
          single_zero_two_ne_single_two_zero.symm, add_zero]
      · simp only [↓reduceIte, single_one_one_ne_single_two_zero,
          single_zero_two_ne_single_one_one.symm, zero_add, add_zero]
      · simp only [↓reduceIte, single_zero_two_ne_single_two_zero,
          single_zero_two_ne_single_one_one, zero_add]
    · have hP : P.val.coeff d = 0 := P.property.coeff_eq_zero hd
      have hd0 : d ≠ Finsupp.single (0 : Fin 2) 2 := by
        rintro rfl; exact hd (by simp [Finsupp.degree_eq_sum])
      have hd1 : d ≠ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 := by
        rintro rfl; exact hd (by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two])
      have hd2 : d ≠ Finsupp.single (1 : Fin 2) 2 := by
        rintro rfl; exact hd (by simp [Finsupp.degree_eq_sum])
      simp only [hP, hd0, hd1, hd2, ↓reduceIte, add_zero]

/-- Forward action of `homogeneousPolyLinearEquiv` equals `toHomogeneousPoly`. -/
@[simp, grind =]
theorem homogeneousPolyLinearEquiv_apply (f : BinaryQuadraticForm R) :
    homogeneousPolyLinearEquiv f = f.toHomogeneousPoly := by
  rfl

/-- Inverse action of `homogeneousPolyLinearEquiv` equals `ofHomogeneousPoly`. -/
@[simp, grind =]
theorem homogeneousPolyLinearEquiv_symm_apply
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    homogeneousPolyLinearEquiv.symm P = ofHomogeneousPoly P := by
  rfl

/-- `ofHomogeneousPoly` is a left inverse to `toHomogeneousPoly`. -/
@[simp]
theorem ofHomogeneousPoly_toHomogeneousPoly (f : BinaryQuadraticForm R) :
    ofHomogeneousPoly f.toHomogeneousPoly = f :=
  homogeneousPolyLinearEquiv.left_inv f

/-- `toHomogeneousPoly` is a left inverse to `ofHomogeneousPoly`. -/
@[simp]
theorem toHomogeneousPoly_ofHomogeneousPoly
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) :
    (ofHomogeneousPoly P).toHomogeneousPoly = P :=
  homogeneousPolyLinearEquiv.right_inv P

/-- Evaluating the homogeneous bivariate polynomial `f.toHomogeneousPoly` at `![x, y]` recovers
`f.eval x y`. -/
theorem eval_toHomogeneousPoly (f : BinaryQuadraticForm R) (x y : R) :
    MvPolynomial.eval ![x, y] (f.toHomogeneousPoly : MvPolynomial (Fin 2) R) = f.eval x y := by
  simp [coe_toHomogeneousPoly, eval_def]

/-- The polar bilinear form `f.polarForm` vanishes identically if and only if `2 * f.a = 0`,
`f.b = 0`, and `2 * f.c = 0`. -/
theorem polarForm_eq_zero_iff (f : BinaryQuadraticForm R) :
    f.polarForm = 0 ↔ 2 * f.a = 0 ∧ f.b = 0 ∧ 2 * f.c = 0 := by
  constructor
  · intro h
    have h00 := LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0]) ![1, 0]
    have h01 := LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0]) ![0, 1]
    have h11 := LinearMap.congr_fun (LinearMap.congr_fun h ![0, 1]) ![0, 1]
    simp only [polarForm_apply, LinearMap.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h01 h11
    exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h11⟩
  · rintro ⟨ha, hb, hc⟩
    refine LinearMap.ext₂ fun u v ↦ ?_
    simp only [polarForm_apply, LinearMap.zero_apply, ha, hb, hc, zero_mul, add_zero]

/-- The polar map `polarFormLinearMap` is injective if and only if multiplication by `2` has
trivial kernel on `R`. -/
theorem polarFormLinearMap_injective_iff :
    Function.Injective (polarFormLinearMap (R := R)) ↔ ∀ r : R, 2 * r = 0 → r = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj r hr
    have hf0 : polarFormLinearMap (⟨r, 0, 0⟩ : BinaryQuadraticForm R) = 0 :=
      (polarForm_eq_zero_iff ⟨r, 0, 0⟩).mpr ⟨hr, rfl, mul_zero 2⟩
    exact congrArg BinaryQuadraticForm.a (hinj ⟨r, 0, 0⟩ hf0)
  · intro h2 f hf
    obtain ⟨ha, hb, hc⟩ := (polarForm_eq_zero_iff f).mp hf
    ext
    · exact h2 f.a ha
    · exact hb
    · exact h2 f.c hc

end Polarization

section PolarWitnesses

/-- Over `ZMod 2`, the nonzero binary quadratic form `⟨1, 0, 0⟩` has identically zero polar
bilinear form. -/
@[simp]
theorem polarForm_mk_one_zero_zero_zmod_two :
    (⟨1, 0, 0⟩ : BinaryQuadraticForm (ZMod 2)).polarForm = 0 :=
  (polarForm_eq_zero_iff ⟨1, 0, 0⟩).mpr ⟨by decide, rfl, by decide⟩

/-- Over `ZMod 2`, the form `⟨1, 0, 0⟩` evaluates to `1 ≠ 0` on `![1, 0]` even though its
polar bilinear form vanishes. -/
theorem toQuadraticForm_mk_one_zero_zero_zmod_two :
    (⟨1, 0, 0⟩ : BinaryQuadraticForm (ZMod 2)).toQuadraticForm ![1, 0] = 1 ∧
      (1 : ZMod 2) ≠ 0 :=
  ⟨by simp, by decide⟩

/-- Over `ZMod 2`, the polar map `polarFormLinearMap` is not injective. -/
theorem not_injective_polarFormLinearMap_zmod_two :
    ¬ Function.Injective (polarFormLinearMap (R := ZMod 2)) := by
  rw [polarFormLinearMap_injective_iff]
  push Not
  exact ⟨1, by decide, by decide⟩

/-- Over `ℤ`, the polar map `polarFormLinearMap` is injective. -/
theorem injective_polarFormLinearMap_int :
    Function.Injective (polarFormLinearMap (R := ℤ)) :=
  polarFormLinearMap_injective_iff.mpr fun _ hr ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    (hr.trans (mul_zero 2).symm)

end PolarWitnesses

/-! ### Adjugate `M₂(R)` action and untwisted / determinant-twisted `GL₂(R)` actions -/

section MatrixActions

variable {R : Type*} [CommRing R]

/-- The covariant left action `M ⊙ f` of `M : Matrix (Fin 2) (Fin 2) R` on a binary quadratic
form `f = ⟨a, b, c⟩` by adjugate coordinate substitution `(x, y) ↦ adj(M) (x, y)`. -/
def adjAct (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    BinaryQuadraticForm R where
  a := f.a * M 1 1 ^ 2 - f.b * M 1 0 * M 1 1 + f.c * M 1 0 ^ 2
  b := f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) - 2 * f.a * M 0 1 * M 1 1 - 2 * f.c * M 0 0 * M 1 0
  c := f.a * M 0 1 ^ 2 - f.b * M 0 0 * M 0 1 + f.c * M 0 0 ^ 2

/-- Definitional formula for `adjAct`. -/
theorem adjAct_def (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    adjAct M f =
      { a := f.a * M 1 1 ^ 2 - f.b * M 1 0 * M 1 1 + f.c * M 1 0 ^ 2
        b := f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) - 2 * f.a * M 0 1 * M 1 1 -
          2 * f.c * M 0 0 * M 1 0
        c := f.a * M 0 1 ^ 2 - f.b * M 0 0 * M 0 1 + f.c * M 0 0 ^ 2 } := by
  rfl

/-- Leading coefficient of `adjAct M f`. -/
@[simp, grind =]
theorem adjAct_a (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    (adjAct M f).a = f.a * M 1 1 ^ 2 - f.b * M 1 0 * M 1 1 + f.c * M 1 0 ^ 2 := by
  rfl

/-- Middle coefficient of `adjAct M f`. -/
@[simp, grind =]
theorem adjAct_b (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    (adjAct M f).b =
      f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) - 2 * f.a * M 0 1 * M 1 1 -
        2 * f.c * M 0 0 * M 1 0 := by
  rfl

/-- Third coefficient of `adjAct M f`. -/
@[simp, grind =]
theorem adjAct_c (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    (adjAct M f).c = f.a * M 0 1 ^ 2 - f.b * M 0 0 * M 0 1 + f.c * M 0 0 ^ 2 := by
  rfl

/-- Evaluating `adjAct M f` at `(x, y)` substitutes the adjugate coordinates
`(M 1 1 * x - M 0 1 * y, -M 1 0 * x + M 0 0 * y)`. -/
@[simp, grind =]
theorem eval_adjAct (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) (x y : R) :
    (adjAct M f).eval x y = f.eval (M 1 1 * x - M 0 1 * y) (-M 1 0 * x + M 0 0 * y) := by
  simp only [eval_def, adjAct_a, adjAct_b, adjAct_c]
  ring

/-- The `2 × 2` identity matrix acts trivially under `adjAct`. -/
@[simp, grind =]
theorem one_adjAct (f : BinaryQuadraticForm R) :
    adjAct (1 : Matrix (Fin 2) (Fin 2) R) f = f := by
  ext <;> simp

/-- Covariant monoid action law `adjAct (M * N) f = adjAct M (adjAct N f)` for `2 × 2` matrices. -/
theorem mul_adjAct (M N : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    adjAct (M * N) f = adjAct M (adjAct N f) := by
  ext <;> simp only [adjAct_a, adjAct_b, adjAct_c, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Adjugate precomposition fixes the zero binary quadratic form. -/
@[simp, grind =]
theorem adjAct_zero (M : Matrix (Fin 2) (Fin 2) R) :
    adjAct M (0 : BinaryQuadraticForm R) = 0 := by
  ext <;> simp

/-- Adjugate precomposition distributes over addition of binary quadratic forms. -/
@[simp, grind =]
theorem adjAct_add (M : Matrix (Fin 2) (Fin 2) R) (f₁ f₂ : BinaryQuadraticForm R) :
    adjAct M (f₁ + f₂) = adjAct M f₁ + adjAct M f₂ := by
  ext <;> simp only [adjAct_a, adjAct_b, adjAct_c, add_a, add_b, add_c] <;> ring

/-- Adjugate precomposition commutes with scalar multiplication by `R`. -/
@[simp, grind =]
theorem adjAct_smul (M : Matrix (Fin 2) (Fin 2) R) (r : R) (f : BinaryQuadraticForm R) :
    adjAct M (r • f) = r • adjAct M f := by
  ext <;> simp only [adjAct_a, adjAct_b, adjAct_c, smul_a', smul_b', smul_c', smul_eq_mul] <;> ring

/-- `adjAct M` bundled as an `R`-linear endomorphism of `BinaryQuadraticForm R`. -/
def adjActLinearMap (M : Matrix (Fin 2) (Fin 2) R) :
    BinaryQuadraticForm R →ₗ[R] BinaryQuadraticForm R where
  toFun := adjAct M
  map_add' := adjAct_add M
  map_smul' r f := by simpa only [RingHom.id_apply] using adjAct_smul M r f

/-- Evaluation of `adjActLinearMap M` on `f` equals `adjAct M f`. -/
@[simp, grind =]
theorem adjActLinearMap_apply (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    adjActLinearMap M f = adjAct M f := by
  rfl

/-- On doubled Gram matrices, `adjAct M` acts by congruence via `Matrix.adjugate M`. -/
theorem hessianMatrix_adjAct (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    (adjAct M f).hessianMatrix = (Matrix.adjugate M)ᵀ * f.hessianMatrix * Matrix.adjugate M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hessianMatrix_zero_zero, hessianMatrix_zero_one,
      hessianMatrix_one_zero, hessianMatrix_one_one, adjAct_a, adjAct_b, adjAct_c] <;>
    ring

/-- Adjugate precomposition by `M` scales the discriminant of `f` by `M.det ^ 2`. -/
@[simp, grind =]
theorem discrim_adjAct (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuadraticForm R) :
    (adjAct M f).discrim = M.det ^ 2 * f.discrim := by
  simp only [discrim_def, _root_.discrim, adjAct_a, adjAct_b, adjAct_c, Matrix.det_fin_two]
  ring

/-- For `γ : SL(2, R)`, `adjAct` of the underlying matrix coincides identically with `γ • f`. -/
@[simp, grind =]
theorem adjAct_coe_specialLinearGroup (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    adjAct (γ : Matrix (Fin 2) (Fin 2) R) f = γ • f := by
  ext <;> simp

/-- The untwisted left action `g ⊙ f` of `g : GL (Fin 2) R` on `BinaryQuadraticForm R`,
restricting `adjAct` along `GL (Fin 2) R → Matrix (Fin 2) (Fin 2) R`. -/
def glUntwistedAct (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) : BinaryQuadraticForm R :=
  adjAct (g : Matrix (Fin 2) (Fin 2) R) f

/-- Definitional formula for `glUntwistedAct`. -/
theorem glUntwistedAct_def (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glUntwistedAct g f = adjAct (g : Matrix (Fin 2) (Fin 2) R) f := by
  rfl

/-- The identity element of `GL (Fin 2) R` acts trivially under `glUntwistedAct`. -/
@[simp, grind =]
theorem one_glUntwistedAct (f : BinaryQuadraticForm R) :
    glUntwistedAct (1 : GL (Fin 2) R) f = f :=
  one_adjAct f

/-- Group action law `glUntwistedAct (g * h) f = glUntwistedAct g (glUntwistedAct h f)`. -/
theorem mul_glUntwistedAct (g h : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glUntwistedAct (g * h) f = glUntwistedAct g (glUntwistedAct h f) :=
  mul_adjAct (g : Matrix (Fin 2) (Fin 2) R) (h : Matrix (Fin 2) (Fin 2) R) f

/-- The untwisted `GL (Fin 2) R` action fixes the zero binary quadratic form. -/
@[simp, grind =]
theorem glUntwistedAct_zero (g : GL (Fin 2) R) :
    glUntwistedAct g (0 : BinaryQuadraticForm R) = 0 :=
  adjAct_zero _

/-- The untwisted `GL (Fin 2) R` action distributes over addition of binary quadratic forms. -/
@[simp, grind =]
theorem glUntwistedAct_add (g : GL (Fin 2) R) (f₁ f₂ : BinaryQuadraticForm R) :
    glUntwistedAct g (f₁ + f₂) = glUntwistedAct g f₁ + glUntwistedAct g f₂ :=
  adjAct_add _ f₁ f₂

/-- The untwisted `GL (Fin 2) R` action commutes with scalar multiplication by `R`. -/
@[simp, grind =]
theorem glUntwistedAct_smul (g : GL (Fin 2) R) (r : R) (f : BinaryQuadraticForm R) :
    glUntwistedAct g (r • f) = r • glUntwistedAct g f :=
  adjAct_smul _ r f

/-- Under `glUntwistedAct g`, the discriminant scales by `(g : Matrix (Fin 2) (Fin 2) R).det ^ 2`.
-/
@[simp, grind =]
theorem discrim_glUntwistedAct (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    (glUntwistedAct g f).discrim = (g : Matrix (Fin 2) (Fin 2) R).det ^ 2 * f.discrim :=
  discrim_adjAct (g : Matrix (Fin 2) (Fin 2) R) f

/-- Restricting `glUntwistedAct` along `SL(2, R) → GL (Fin 2) R` recovers `γ • f`. -/
@[simp, grind =]
theorem glUntwistedAct_specialLinearGroup (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    glUntwistedAct (γ : GL (Fin 2) R) f = γ • f := by
  rw [glUntwistedAct_def, SpecialLinearGroup.coe_GL_coe_matrix, adjAct_coe_specialLinearGroup]

/-- The untwisted `GL (Fin 2) R` action bundled as an `R`-linear automorphism of
`BinaryQuadraticForm R`. -/
def glUntwistedLinearEquiv (g : GL (Fin 2) R) :
    BinaryQuadraticForm R ≃ₗ[R] BinaryQuadraticForm R where
  toFun := glUntwistedAct g
  map_add' := glUntwistedAct_add g
  map_smul' r f := by simpa only [RingHom.id_apply] using glUntwistedAct_smul g r f
  invFun := glUntwistedAct g⁻¹
  left_inv f := by rw [← mul_glUntwistedAct, inv_mul_cancel, one_glUntwistedAct]
  right_inv f := by rw [← mul_glUntwistedAct, mul_inv_cancel, one_glUntwistedAct]

/-- Forward action of `glUntwistedLinearEquiv g` equals `glUntwistedAct g`. -/
@[simp, grind =]
theorem glUntwistedLinearEquiv_apply (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glUntwistedLinearEquiv g f = glUntwistedAct g f := by
  rfl

/-- Inverse action of `glUntwistedLinearEquiv g` equals `glUntwistedAct g⁻¹`. -/
@[simp, grind =]
theorem glUntwistedLinearEquiv_symm_apply (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    (glUntwistedLinearEquiv g).symm f = glUntwistedAct g⁻¹ f := by
  rfl

/-- The determinant-twisted left action `g ⋆ f = (det g)⁻¹ • (g ⊙ f)` of `g : GL (Fin 2) R`
on `BinaryQuadraticForm R`, preserving discriminant over every commutative ring `R`. -/
def glTwistedAct (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) : BinaryQuadraticForm R :=
  ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) • adjAct (g : Matrix (Fin 2) (Fin 2) R) f

/-- Definitional formula for `glTwistedAct`. -/
theorem glTwistedAct_def (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glTwistedAct g f =
      ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) •
        adjAct (g : Matrix (Fin 2) (Fin 2) R) f := by
  rfl

/-- The identity element of `GL (Fin 2) R` acts trivially under `glTwistedAct`. -/
@[simp, grind =]
theorem one_glTwistedAct (f : BinaryQuadraticForm R) :
    glTwistedAct (1 : GL (Fin 2) R) f = f := by
  simp [glTwistedAct_def]

/-- Group action law `glTwistedAct (g * h) f = glTwistedAct g (glTwistedAct h f)` for the
determinant-twisted `GL (Fin 2) R` action. -/
theorem mul_glTwistedAct (g h : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glTwistedAct (g * h) f = glTwistedAct g (glTwistedAct h f) := by
  simp only [glTwistedAct_def, Units.smul_def]
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.GeneralLinearGroup.coe_mul, mul_adjAct,
    adjAct_smul, smul_smul, mul_comm]

/-- The determinant-twisted `GL (Fin 2) R` action fixes the zero binary quadratic form. -/
@[simp, grind =]
theorem glTwistedAct_zero (g : GL (Fin 2) R) :
    glTwistedAct g (0 : BinaryQuadraticForm R) = 0 := by
  simp [glTwistedAct_def]

/-- The determinant-twisted `GL (Fin 2) R` action distributes over addition of forms. -/
@[simp, grind =]
theorem glTwistedAct_add (g : GL (Fin 2) R) (f₁ f₂ : BinaryQuadraticForm R) :
    glTwistedAct g (f₁ + f₂) = glTwistedAct g f₁ + glTwistedAct g f₂ := by
  simp [glTwistedAct_def, smul_add]

/-- The determinant-twisted `GL (Fin 2) R` action commutes with scalar multiplication by `R`. -/
@[simp, grind =]
theorem glTwistedAct_smul (g : GL (Fin 2) R) (r : R) (f : BinaryQuadraticForm R) :
    glTwistedAct g (r • f) = r • glTwistedAct g f := by
  simp only [glTwistedAct_def, Units.smul_def]
  rw [adjAct_smul, smul_smul, smul_smul, mul_comm]

/-- The determinant-twisted `GL (Fin 2) R` action bundled as an `R`-linear automorphism of
`BinaryQuadraticForm R`. -/
def glTwistedLinearEquiv (g : GL (Fin 2) R) :
    BinaryQuadraticForm R ≃ₗ[R] BinaryQuadraticForm R where
  toFun := glTwistedAct g
  map_add' := glTwistedAct_add g
  map_smul' r f := by simpa only [RingHom.id_apply] using glTwistedAct_smul g r f
  invFun := glTwistedAct g⁻¹
  left_inv f := by rw [← mul_glTwistedAct, inv_mul_cancel, one_glTwistedAct]
  right_inv f := by rw [← mul_glTwistedAct, mul_inv_cancel, one_glTwistedAct]

/-- Forward action of `glTwistedLinearEquiv g` equals `glTwistedAct g`. -/
@[simp, grind =]
theorem glTwistedLinearEquiv_apply (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    glTwistedLinearEquiv g f = glTwistedAct g f := by
  rfl

/-- Inverse action of `glTwistedLinearEquiv g` equals `glTwistedAct g⁻¹`. -/
@[simp, grind =]
theorem glTwistedLinearEquiv_symm_apply (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    (glTwistedLinearEquiv g).symm f = glTwistedAct g⁻¹ f := by
  rfl

/-- Exact discriminant invariance `(glTwistedAct g f).discrim = f.discrim` for every
`g : GL (Fin 2) R` over an arbitrary commutative ring `R`. -/
@[simp, grind =]
theorem discrim_glTwistedAct (g : GL (Fin 2) R) (f : BinaryQuadraticForm R) :
    (glTwistedAct g f).discrim = f.discrim := by
  have hunit : (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) *
      (g : Matrix (Fin 2) (Fin 2) R).det = 1 :=
    (Matrix.GeneralLinearGroup.det g).inv_mul
  rw [glTwistedAct_def, Units.smul_def, discrim_smul', discrim_adjAct]
  calc
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) ^ 2 *
        ((g : Matrix (Fin 2) (Fin 2) R).det ^ 2 * f.discrim)
      = ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R) *
          (g : Matrix (Fin 2) (Fin 2) R).det) ^ 2 * f.discrim := by ring
    _ = f.discrim := by rw [hunit, one_pow, one_mul]

/-- Restricting `glTwistedAct` along `SL(2, R) → GL (Fin 2) R` recovers the standard `SL(2, R)`
action `γ • f`. -/
@[simp, grind =]
theorem glTwistedAct_specialLinearGroup (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    glTwistedAct (γ : GL (Fin 2) R) f = γ • f := by
  simp [glTwistedAct_def]

/-- The orientation-reversing coordinate reflection `diag(1, -1)` in `GL (Fin 2) R`. -/
def reflGL : GL (Fin 2) R where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional matrix entries of `reflGL`. -/
theorem reflGL_def :
    ((reflGL : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![0, -1]] := by
  rfl

/-- The coordinate reflection `reflGL` is an involution (`reflGL * reflGL = 1`). -/
@[simp]
theorem reflGL_mul_self : (reflGL : GL (Fin 2) R) * reflGL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflGL_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant of `reflGL` in `Rˣ` equals `-1`. -/
@[simp, grind =]
theorem det_reflGL : Matrix.GeneralLinearGroup.det (reflGL : GL (Fin 2) R) = -1 := by
  ext
  simp [reflGL_def, Matrix.det_fin_two]

/-- Under the untwisted `GL (Fin 2) R` action, `reflGL` sends `f = ⟨a, b, c⟩` to `f.reflected =
⟨a, -b, c⟩`. -/
@[simp, grind =]
theorem glUntwistedAct_reflGL (f : BinaryQuadraticForm R) :
    glUntwistedAct reflGL f = f.reflected := by
  ext <;> simp [glUntwistedAct_def, reflGL_def]

/-- Under the determinant-twisted `GL (Fin 2) R` action, `reflGL` sends `f = ⟨a, b, c⟩` to
`-f.reflected = ⟨-a, b, -c⟩`. -/
@[simp, grind =]
theorem glTwistedAct_reflGL (f : BinaryQuadraticForm R) :
    glTwistedAct reflGL f = -f.reflected := by
  have hdet : (((Matrix.GeneralLinearGroup.det (reflGL : GL (Fin 2) R))⁻¹ : Rˣ) : R) = -1 := by
    rw [det_reflGL, inv_neg, inv_one, Units.val_neg, Units.val_one]
  rw [glTwistedAct_def, Units.smul_def, ← glUntwistedAct_def, hdet, glUntwistedAct_reflGL,
    neg_one_smul]

end MatrixActions

/-! ### Improper (`GL₂(ℤ)`) equivalence over `ℤ` and discriminant `-23` witnesses -/

section ImproperEquiv

/-- Two integral binary quadratic forms `f₁, f₂ : BinaryQuadraticForm ℤ` are improperly (or
extendedly) equivalent if `f₁` lies in the untwisted `GL (Fin 2) ℤ`-orbit of `f₂`. -/
def IsImproperlyEquiv (f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  ∃ g : GL (Fin 2) ℤ, glUntwistedAct g f₂ = f₁

/-- Definitional formula for `IsImproperlyEquiv`. -/
@[simp, grind =]
theorem isImproperlyEquiv_iff (f₁ f₂ : BinaryQuadraticForm ℤ) :
    IsImproperlyEquiv f₁ f₂ ↔ ∃ g : GL (Fin 2) ℤ, glUntwistedAct g f₂ = f₁ :=
  Iff.rfl

/-- Improper equivalence of integral binary quadratic forms is reflexive. -/
@[refl]
theorem IsImproperlyEquiv.refl (f : BinaryQuadraticForm ℤ) : IsImproperlyEquiv f f :=
  ⟨1, one_glUntwistedAct f⟩

/-- Improper equivalence of integral binary quadratic forms is symmetric. -/
@[symm]
theorem IsImproperlyEquiv.symm {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f₁ f₂) : IsImproperlyEquiv f₂ f₁ := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [← mul_glUntwistedAct, inv_mul_cancel, one_glUntwistedAct]⟩

/-- Improper equivalence of integral binary quadratic forms is transitive. -/
@[trans]
theorem IsImproperlyEquiv.trans {f₁ f₂ f₃ : BinaryQuadraticForm ℤ}
    (h₁₂ : IsImproperlyEquiv f₁ f₂) (h₂₃ : IsImproperlyEquiv f₂ f₃) :
    IsImproperlyEquiv f₁ f₃ := by
  obtain ⟨g₁, rfl⟩ := h₁₂
  obtain ⟨g₂, rfl⟩ := h₂₃
  exact ⟨g₁ * g₂, mul_glUntwistedAct g₁ g₂ f₃⟩

/-- Two integral binary quadratic forms lie in the same untwisted `GL (Fin 2) ℤ`-orbit if and only
if the first lies in the `SL(2, ℤ)`-orbit of either the second form or its reflection. -/
theorem isImproperlyEquiv_iff_orbit_or_reflected (f₁ f₂ : BinaryQuadraticForm ℤ) :
    IsImproperlyEquiv f₁ f₂ ↔
      (∃ γ : SL(2, ℤ), γ • f₂ = f₁) ∨
        (∃ γ : SL(2, ℤ), γ • f₂.reflected = f₁) := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det g) with hdet | hdet
    · left
      have hg1 : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        simpa using congrArg Units.val hdet
      let γ : SL(2, ℤ) := ⟨g, hg1⟩
      refine ⟨γ, ?_⟩
      have hγ_gl : (γ : GL (Fin 2) ℤ) = g := by
        ext i j
        rfl
      rw [← glUntwistedAct_specialLinearGroup, hγ_gl]
    · right
      have hg_neg : (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
        simpa using congrArg Units.val hdet
      have hJ : ((reflGL : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
        rw [reflGL_def, Matrix.det_fin_two]
        norm_num
      let γ : SL(2, ℤ) := ⟨((g * reflGL : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hg_neg, hJ]
        norm_num⟩
      refine ⟨γ, ?_⟩
      have hγ_gl : (γ : GL (Fin 2) ℤ) = g * reflGL := by
        ext i j
        rfl
      calc
        γ • f₂.reflected
          = glUntwistedAct (γ : GL (Fin 2) ℤ) (glUntwistedAct reflGL f₂) := by
            rw [glUntwistedAct_reflGL, glUntwistedAct_specialLinearGroup]
        _ = glUntwistedAct ((γ : GL (Fin 2) ℤ) * reflGL) f₂ :=
            (mul_glUntwistedAct _ _ _).symm
        _ = glUntwistedAct g f₂ := by
            rw [hγ_gl, mul_assoc, reflGL_mul_self, mul_one]
  · rintro (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ⟨γ, glUntwistedAct_specialLinearGroup γ f₂⟩
    · refine ⟨(γ : GL (Fin 2) ℤ) * reflGL, ?_⟩
      rw [mul_glUntwistedAct, glUntwistedAct_reflGL, glUntwistedAct_specialLinearGroup]

/-- Improperly equivalent integral binary quadratic forms have equal discriminants. -/
theorem IsImproperlyEquiv.discrim_eq {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f₁ f₂) : f₁.discrim = f₂.discrim := by
  rcases (isImproperlyEquiv_iff_orbit_or_reflected f₁ f₂).mp h with
    ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact discrim_smul γ f₂
  · rw [discrim_smul, discrim_reflected]

/-- Improperly equivalent integral binary quadratic forms have equal content. -/
theorem IsImproperlyEquiv.content_eq {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f₁ f₂) : f₁.content = f₂.content := by
  rcases (isImproperlyEquiv_iff_orbit_or_reflected f₁ f₂).mp h with
    ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact content_smul f₂ γ
  · rw [content_smul, content_reflected]

/-- Improper equivalence over `ℤ` preserves primitivity. -/
theorem IsImproperlyEquiv.isPrimitive_iff {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f₁ f₂) : f₁.IsPrimitive ↔ f₂.IsPrimitive := by
  rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.isPrimitive_iff, h.content_eq]

/-- Improper equivalence over `ℤ` preserves `posDef D` for every `D ≠ 0`. -/
theorem IsImproperlyEquiv.mem_posDef_iff {D : ℕ} [NeZero D] {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f₁ f₂) : f₁ ∈ posDef D ↔ f₂ ∈ posDef D := by
  have imp {q₁ q₂ : BinaryQuadraticForm ℤ} (hq : IsImproperlyEquiv q₁ q₂)
      (hm : q₂ ∈ posDef D) : q₁ ∈ posDef D := by
    rcases (isImproperlyEquiv_iff_orbit_or_reflected q₁ q₂).mp hq with
      ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · exact (posDef D).smul_mem γ hm
    · have href : q₂.reflected ∈ posDef D := by
        rw [mem_posDef] at hm ⊢
        rwa [discrim_reflected, reflected_a]
      exact (posDef D).smul_mem γ href
  exact ⟨imp h.symm, imp h⟩

/-- At discriminant `-23`, the forms `⟨2, 1, 3⟩` and `⟨2, -1, 3⟩` are improperly equivalent
via `reflGL`. -/
theorem isImproperlyEquiv_mk_two_one_three_mk_two_neg_one_three :
    IsImproperlyEquiv ⟨2, 1, 3⟩ ⟨2, -1, 3⟩ :=
  ⟨reflGL, by ext <;> simp⟩

/-- At discriminant `-23`, the improperly equivalent reduced forms `⟨2, 1, 3⟩` and
`⟨2, -1, 3⟩` lie in distinct `SL(2, ℤ)`-orbits. -/
theorem not_exists_smul_mk_two_neg_one_three :
    ¬ ∃ γ : SL(2, ℤ), γ • (⟨2, -1, 3⟩ : BinaryQuadraticForm ℤ) = ⟨2, 1, 3⟩ := by
  rintro ⟨γ, hγ⟩
  let f₁ : posDef 23 := ⟨⟨2, 1, 3⟩, by
    rw [mem_posDef]
    refine ⟨?_, by decide⟩
    rw [discrim_def, _root_.discrim]
    norm_num⟩
  let f₂ : posDef 23 := ⟨⟨2, -1, 3⟩, by
    rw [mem_posDef]
    refine ⟨?_, by decide⟩
    rw [discrim_def, _root_.discrim]
    norm_num⟩
  have hr₁ : IsReducedForm f₁.val := by decide
  have hr₂ : IsReducedForm f₂.val := by decide
  have hval : (γ • f₂).val = f₁.val := by
    rw [SubMulAction.val_smul]
    exact hγ
  have hq : (Quotient.mk'' f₁ : MulAction.orbitRel.Quotient SL(2, ℤ) (posDef 23)) =
      Quotient.mk'' f₂ :=
    Quotient.sound' ⟨γ, Subtype.ext hval⟩
  have heq := orbit_mk_injOn_isReducedForm hr₁ hr₂ hq
  have hb := congrArg (fun x : posDef 23 ↦ x.val.b) heq
  norm_num [f₁, f₂] at hb

/-- The forms `⟨1, 0, 1⟩` (discriminant `-4`) and `⟨2, 1, 3⟩` (discriminant `-23`) are not
improperly equivalent over `ℤ`. -/
theorem not_isImproperlyEquiv_mk_one_zero_one_mk_two_one_three :
    ¬ IsImproperlyEquiv ⟨1, 0, 1⟩ ⟨2, 1, 3⟩ := by
  intro h
  have hd := h.discrim_eq
  rw [discrim_def, discrim_def, _root_.discrim, _root_.discrim] at hd
  norm_num at hd

/-- Non-vacuity witness: there exist distinct integral binary quadratic forms that are improperly
equivalent. -/
theorem exists_isImproperlyEquiv :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, f₁ ≠ f₂ ∧ IsImproperlyEquiv f₁ f₂ := by
  refine ⟨⟨2, 1, 3⟩, ⟨2, -1, 3⟩, ?_,
    isImproperlyEquiv_mk_two_one_three_mk_two_neg_one_three⟩
  intro h
  have hb := congrArg BinaryQuadraticForm.b h
  norm_num at hb

/-- Non-tautology witness: there exist integral binary quadratic forms that are not improperly
equivalent. -/
theorem exists_not_isImproperlyEquiv :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ, ¬ IsImproperlyEquiv f₁ f₂ :=
  ⟨⟨1, 0, 1⟩, ⟨2, 1, 3⟩, not_isImproperlyEquiv_mk_one_zero_one_mk_two_one_three⟩

end ImproperEquiv

end TauCeti.BinaryQuadraticForm
