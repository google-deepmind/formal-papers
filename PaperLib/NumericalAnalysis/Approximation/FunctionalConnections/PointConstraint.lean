/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.TwoCoord
public import Mathlib.Basic.Real.Basic

/-!
# Finite-Support Point-Evaluation Constraints and TFC Sharpness Witnesses

This module specializes the Theory of Functional Connections (TFC) to finite-support
point-evaluation linear constraints `FunctionalConnections.pointConstraint w` induced by finitely
supported scalar weights `w : A →₀ F`, and establishes non-vacuity and hypothesis-sharpness
witnesses for both univariate and two-coordinate TFC.

For any commutative semiring `F` and `F`-module `V`, `FunctionalConnections.pointConstraint w`
automatically satisfies scalar-action compatibility
(`FunctionalConnections.pointConstraint_smul_const`) and two-coordinate Fubini commutation
(`FunctionalConnections.pointConstraint_prod_comm`). Concrete realizations on
`String → Fin 2 → ℝ` and `ℝ × ℝ → (ℝ → ℝ)` and counterexamples demonstrate that nonsingular
support matrices, scalar-action compatibility, boundary compatibility, and operator commutation are
each necessary. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `FunctionalConnections.pointConstraint`: finite-support linear combination of point evaluations
  `u ↦ ∑ x ∈ w.support, w x • u x`.

## Main results

- `FunctionalConnections.pointConstraint_def`, `FunctionalConnections.pointConstraint_apply`,
  `FunctionalConnections.pointConstraint_single`,
  `FunctionalConnections.pointConstraint_smul_const`,
  `FunctionalConnections.pointConstraint_sub_single`: definitional, single-point, two-point
  difference, and automatic scalar-action compatibility laws.
- `FunctionalConnections.apply_univariate_pointConstraint`,
  `FunctionalConnections.range_univariate_pointConstraint_eq`: specialization of univariate TFC
  satisfaction and range characterization to finite-support point-evaluation constraints.
- `FunctionalConnections.pointConstraint_prod_comm`: automatic Fubini commutation for
  finite-support point-evaluation constraints on product domains `A₁ × A₂`.
- `FunctionalConnections.apply_twoCoord_pointConstraint_left`,
  `FunctionalConnections.apply_twoCoord_pointConstraint_right`,
  `FunctionalConnections.range_twoCoord_pointConstraint_eq`: specialization of two-coordinate TFC
  slice constraints and range characterization to finite-support point-evaluation constraints.
- `FunctionalConnections.exists_string_fin2_univariate_witness`,
  `FunctionalConnections.exists_twoCoord_witness`: non-vacuity witnesses on
  `String → Fin 2 → ℝ` and `ℝ × ℝ → (ℝ → ℝ)`.
- `FunctionalConnections.exists_singular_supportMatrix_univariate_failure`,
  `FunctionalConnections.exists_noncompatible_operator_univariate_failure`,
  `FunctionalConnections.exists_incompatible_boundary_twoCoord_failure`,
  `FunctionalConnections.exists_noncommuting_twoCoord_failure`: sharpness counterexamples showing
  the necessity of nonsingular support matrices, scalar compatibility, boundary compatibility, and
  operator commutation.

## References

- D. Mortari, "The Theory of Connections: Connecting Points", *Mathematics* **5** (2017), 57,
  `doi:10.3390/math5040057`.
- C. Leake, H. Johnston, and D. Mortari, "The Multivariate Theory of Functional Connections:
  Theory, Proofs, and Application in Partial Differential Equations", *Mathematics* **8** (2020),
  1303, `doi:10.3390/math8081303`.
- M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  `doi:10.1017/cbo9781139171502`.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, `ISBN 0-07-054236-8`.
* Carl Leake, *The Theory of Functional Connections on Vector Spaces*, arXiv:2302.10223 (2023)
  (source licensed under CC BY 4.0).

## Tags

Theory of Functional Connections, point evaluation, constraint operator, Fubini commutation,
sharpness counterexample
-/

public section

namespace FunctionalConnections

section PointConstraint

section CommSemiring

variable {A F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- Finite-support linear combination of point evaluations `u ↦ ∑ x ∈ w.support, w x • u x`
associated with a finitely supported weight `w : A →₀ F`. -/
@[expose]
def pointConstraint (w : A →₀ F) : (A → V) →ₗ[F] V where
  toFun u := w.sum fun x c ↦ c • u x
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, smul_add]
    exact Finsupp.sum_add
  map_smul' a u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm _ a]
    simp_rw [← smul_smul, ← Finsupp.smul_sum]

/-- Definitional unfolding of `FunctionalConnections.pointConstraint` as a map `(A → V) → V`. -/
theorem pointConstraint_def (w : A →₀ F) :
    (pointConstraint (V := V) w : (A → V) → V) = fun u ↦ w.sum fun x c ↦ c • u x :=
  rfl

/-- Application of `FunctionalConnections.pointConstraint` to a function `u : A → V`. -/
@[grind =]
theorem pointConstraint_apply (w : A →₀ F) (u : A → V) :
    pointConstraint w u = w.sum fun x c ↦ c • u x :=
  rfl

/-- Evaluating a single-point constraint `Finsupp.single x c` returns `c • u x`. -/
@[simp, grind =]
theorem pointConstraint_single (x : A) (c : F) (u : A → V) :
    pointConstraint (Finsupp.single x c) u = c • u x := by
  rw [pointConstraint_apply, Finsupp.sum_single_index (zero_smul F (u x))]

/-- **Automatic scalar compatibility**: every `FunctionalConnections.pointConstraint w` satisfies
`pointConstraint w (fun x ↦ f x • v) = pointConstraint w f • v`. -/
theorem pointConstraint_smul_const (w : A →₀ F) (f : A → F) (v : V) :
    pointConstraint w (fun x ↦ f x • v) = pointConstraint w f • v := by
  rw [pointConstraint_apply, pointConstraint_apply]
  simp only [Finsupp.sum, Finset.sum_smul, smul_eq_mul, smul_smul]

end CommSemiring

section CommRing

variable {A F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- Evaluating a two-point difference constraint `Finsupp.single x c - Finsupp.single y d`
returns `c • u x - d • u y`. -/
@[simp, grind =]
theorem pointConstraint_sub_single (x y : A) (c d : F) (u : A → V) :
    pointConstraint (Finsupp.single x c - Finsupp.single y d) u = c • u x - d • u y := by
  rw [pointConstraint_apply, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
    Finsupp.sum_single_index (zero_smul F (u x)), Finsupp.sum_single_index (zero_smul F (u y))]

end CommRing

section UnivariateField

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V]

/-- Specialization of `FunctionalConnections.apply_univariate` to finite-support
point-evaluation constraints `pointConstraint (w i)`. -/
theorem apply_univariate_pointConstraint {w : ι → A →₀ F} {κ : ι → V} {s : ι → A → F}
    (hdet : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det ≠ 0) (g : A → V) (l : ι) :
    pointConstraint (w l)
      (univariate (fun i ↦ pointConstraint (w i)) (fun i ↦ pointConstraint (w i)) κ s g) =
      κ l :=
  apply_univariate (fun i f v ↦ pointConstraint_smul_const (w i) f v) hdet g l

/-- Specialization of `FunctionalConnections.range_univariate_eq` to finite-support
point-evaluation constraints `pointConstraint (w i)`. -/
theorem range_univariate_pointConstraint_eq {w : ι → A →₀ F} {κ : ι → V} {s : ι → A → F}
    (hdet : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det ≠ 0) :
    Set.range
        (univariate (fun i ↦ pointConstraint (w i)) (fun i ↦ pointConstraint (w i)) κ s) =
      {u : A → V | ∀ i, pointConstraint (w i) u = κ i} :=
  range_univariate_eq (fun i f v ↦ pointConstraint_smul_const (w i) f v) hdet

end UnivariateField

section ProdComm

variable {A₁ A₂ F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- **Automatic Fubini commutation for finite-support point-evaluation constraints**: applying
`pointConstraint w₁` and `pointConstraint w₂` along the two coordinates of `A₁ × A₂` commutes for
every `f : A₁ × A₂ → V`. -/
theorem pointConstraint_prod_comm (w₁ : A₁ →₀ F) (w₂ : A₂ →₀ F) (f : A₁ × A₂ → V) :
    pointConstraint w₁ (fun x ↦ pointConstraint w₂ (fun y ↦ f (x, y))) =
      pointConstraint w₂ (fun y ↦ pointConstraint w₁ (fun x ↦ f (x, y))) := by
  simp only [pointConstraint_apply, Finsupp.sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm]

end ProdComm

section TwoCoordField

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable [Field F] [AddCommGroup V] [Module F V]

/-- Specialization of `FunctionalConnections.apply_twoCoord_left` to finite-support
point-evaluation constraints, discharging scalar compatibility and Fubini commutation
automatically. -/
theorem apply_twoCoord_pointConstraint_left {w₁ : ι₁ → A₁ →₀ F} {κ₁ : ι₁ → A₂ → V}
    {s₁ : ι₁ → A₁ → F} {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hdet₁ : (supportMatrix (fun i ↦ pointConstraint (w₁ i)) s₁).det ≠ 0)
    (hbdry : ∀ i j, pointConstraint (w₂ j) (κ₁ i) = pointConstraint (w₁ i) (κ₂ j))
    (g : A₁ × A₂ → V) (l : ι₁) :
    sliceOne (pointConstraint (w₁ l))
      (twoCoord (fun i ↦ pointConstraint (w₁ i)) (fun i ↦ pointConstraint (w₁ i)) κ₁ s₁
        (fun j ↦ pointConstraint (w₂ j)) (fun j ↦ pointConstraint (w₂ j)) κ₂ s₂ g) = κ₁ l :=
  apply_twoCoord_left (fun i f v ↦ pointConstraint_smul_const (w₁ i) f v) hdet₁
    (fun i j ↦ pointConstraint_prod_comm (w₂ j) (w₁ i) (fun q : A₂ × A₁ ↦ g (q.2, q.1)))
    hbdry l

/-- Specialization of `FunctionalConnections.apply_twoCoord_right` to finite-support
point-evaluation constraints. -/
theorem apply_twoCoord_pointConstraint_right (w₁ : ι₁ → A₁ →₀ F) (κ₁ : ι₁ → A₂ → V)
    (s₁ : ι₁ → A₁ → F) {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hdet₂ : (supportMatrix (fun j ↦ pointConstraint (w₂ j)) s₂).det ≠ 0)
    (g : A₁ × A₂ → V) (l : ι₂) :
    sliceTwo (pointConstraint (w₂ l))
      (twoCoord (fun i ↦ pointConstraint (w₁ i)) (fun i ↦ pointConstraint (w₁ i)) κ₁ s₁
        (fun j ↦ pointConstraint (w₂ j)) (fun j ↦ pointConstraint (w₂ j)) κ₂ s₂ g) = κ₂ l :=
  apply_twoCoord_right (fun i ↦ pointConstraint (w₁ i)) (fun i ↦ pointConstraint (w₁ i)) κ₁ s₁
    (fun j f v ↦ pointConstraint_smul_const (w₂ j) f v) hdet₂ g l

/-- Specialization of `FunctionalConnections.range_twoCoord_eq` to finite-support
point-evaluation constraints. -/
theorem range_twoCoord_pointConstraint_eq {w₁ : ι₁ → A₁ →₀ F} {κ₁ : ι₁ → A₂ → V}
    {s₁ : ι₁ → A₁ → F} {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hdet₁ : (supportMatrix (fun i ↦ pointConstraint (w₁ i)) s₁).det ≠ 0)
    (hdet₂ : (supportMatrix (fun j ↦ pointConstraint (w₂ j)) s₂).det ≠ 0)
    (hbdry : ∀ i j, pointConstraint (w₂ j) (κ₁ i) = pointConstraint (w₁ i) (κ₂ j)) :
    Set.range
        (twoCoord (fun i ↦ pointConstraint (w₁ i)) (fun i ↦ pointConstraint (w₁ i)) κ₁ s₁
          (fun j ↦ pointConstraint (w₂ j)) (fun j ↦ pointConstraint (w₂ j)) κ₂ s₂) =
      {u : A₁ × A₂ → V |
        (∀ i, sliceOne (pointConstraint (w₁ i)) u = κ₁ i) ∧
          (∀ j, sliceTwo (pointConstraint (w₂ j)) u = κ₂ j)} :=
  range_twoCoord_eq (fun i f v ↦ pointConstraint_smul_const (w₁ i) f v) hdet₁
    (fun j f v ↦ pointConstraint_smul_const (w₂ j) f v) hdet₂
    (fun g i j ↦ pointConstraint_prod_comm (w₂ j) (w₁ i) (fun q : A₂ × A₁ ↦ g (q.2, q.1)))
    hbdry

end TwoCoordField

end PointConstraint

section Witnesses

/-- **Non-vacuity witness on `String → Fin 2 → ℝ`**: exhibits two non-trivial point-evaluation
constraints (a value constraint at `"tfc"` and a relative difference constraint between `"dont"`
and `"panic"`), string-length support functions with invertible support matrix, and two distinct
free functions whose constrained expressions are distinct and both satisfy the constraints. -/
theorem exists_string_fin2_univariate_witness :
    ∃ (w : Fin 2 → String →₀ ℝ) (κ : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → String → ℝ)
      (g₁ g₂ : String → Fin 2 → ℝ),
      let C : Fin 2 → (String → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := fun i ↦ pointConstraint (w i)
      let C_F : Fin 2 → (String → ℝ) →ₗ[ℝ] ℝ := fun i ↦ pointConstraint (w i)
      (supportMatrix C_F s).det ≠ 0 ∧
        (∀ i, C i (univariate C C_F κ s g₁) = κ i) ∧
        (∀ i, C i (univariate C C_F κ s g₂) = κ i) ∧
        univariate C C_F κ s g₁ ≠ univariate C C_F κ s g₂ := by
  let w : Fin 2 → String →₀ ℝ := fun i ↦
    if i = 0 then Finsupp.single "tfc" 1
    else Finsupp.single "dont" 1 - Finsupp.single "panic" 1
  let κ : Fin 2 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then (if j = 0 then 3 else 4) else (if j = 0 then 1 else -2)
  let s : Fin 2 → String → ℝ := fun i str ↦ if i = 0 then 1 else (str.length : ℝ)
  let g₁ : String → Fin 2 → ℝ := fun _ _ ↦ 0
  let g₂ : String → Fin 2 → ℝ := fun str _ ↦ if str = "witness" then 1 else 0
  have hdet_eq : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det = -1 := by
    rw [Matrix.det_fin_two]
    simp only [supportMatrix_apply]
    dsimp only [w, s]
    simp only [Fin.isValue, ↓reduceIte, pointConstraint_single, smul_eq_mul, mul_one, one_ne_zero,
      pointConstraint_sub_single, one_mul, sub_self, mul_zero, sub_zero]
    have h4 : "dont".length = 4 := rfl
    have h5 : "panic".length = 5 := rfl
    rw [h4, h5]
    norm_num
  have hdet : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det ≠ 0 := by
    rw [hdet_eq]
    norm_num
  refine ⟨w, κ, s, g₁, g₂, hdet, apply_univariate_pointConstraint hdet g₁,
    apply_univariate_pointConstraint hdet g₂, ?_⟩
  intro heq
  have h0 : univariate (fun i ↦ pointConstraint (w i)) (fun i ↦ pointConstraint (w i))
      κ s g₁ "witness" 0 =
    univariate (fun i ↦ pointConstraint (w i)) (fun i ↦ pointConstraint (w i))
      κ s g₂ "witness" 0 := congrFun (congrFun heq "witness") 0
  have hproj : projection (fun i ↦ pointConstraint (w i)) κ g₁ =
      projection (fun i ↦ pointConstraint (w i)) κ g₂ := by
    ext i j
    rw [projection_apply, projection_apply]
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, pointConstraint_single, one_smul,
        Pi.sub_apply, sub_right_inj, w, g₁, g₂]
      rfl
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, pointConstraint_sub_single,
        one_smul, Pi.sub_apply, sub_zero, w, g₁, g₂]
      norm_num
  simp only [univariate_apply, univariateWith_apply, hproj, Pi.add_apply, zero_add,
    g₁, g₂, ↓reduceIte] at h0
  norm_num at h0

/-- **Sharpness witness 1 (singular support matrix)**: linearly dependent support functions yield
a singular `supportMatrix` with determinant `0`, admitting no right inverse `α` with `S * α = 1`,
for which `FunctionalConnections.univariate` fails the constraint. -/
theorem exists_singular_supportMatrix_univariate_failure :
    ∃ (C : Fin 2 → (ℝ → ℝ) →ₗ[ℝ] ℝ) (κ : Fin 2 → ℝ) (s : Fin 2 → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ i (f : ℝ → ℝ) (v : ℝ), C i (fun x ↦ f x • v) = C i f • v) ∧
      (supportMatrix C s).det = 0 ∧
      (¬ ∃ α : Matrix (Fin 2) (Fin 2) ℝ, supportMatrix C s * α = 1) ∧
      ∃ l, C l (univariate C C κ s g) ≠ κ l := by
  let w : Fin 2 → ℝ →₀ ℝ := fun i ↦ if i = 0 then Finsupp.single 0 1 else Finsupp.single 1 1
  let C : Fin 2 → (ℝ → ℝ) →ₗ[ℝ] ℝ := fun i ↦ pointConstraint (w i)
  let κ : Fin 2 → ℝ := fun _ ↦ 1
  let s : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  have hdet : (supportMatrix C s).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [supportMatrix_apply, C, w, s, Fin.isValue, ↓reduceIte, pointConstraint_single,
      smul_eq_mul, mul_one, one_ne_zero, sub_self]
  refine ⟨C, κ, s, g, fun i f v ↦ pointConstraint_smul_const (w i) f v, hdet, ?_, 0, ?_⟩
  · rintro ⟨α, hα⟩
    exact Matrix.det_ne_zero_of_right_inverse hα hdet
  · have hinv : (supportMatrix C s)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; exact not_isUnit_zero)
    have huniv : univariate C C κ s g = g := by
      ext x
      simp only [univariate_apply, univariateWith_apply, hinv, switchingFun_apply,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_smul, add_zero]
    rw [huniv]
    simp only [C, w, g, κ, Fin.isValue, ↓reduceIte, pointConstraint_single, smul_zero, ne_eq,
      zero_ne_one, not_false_eq_true]

/-- **Sharpness witness 2 (failure of scalar-multiple compatibility `hcompat`)**: exhibits a linear
constraint operator `C : Fin 1 → (ℝ → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` applying a non-scalar matrix
to `u 0` that fails `hcompat` for every `C_F'`, together with invertible support data `(C_F, s)`
for which `FunctionalConnections.univariate` fails `C 0 (univariate C C_F κ s g) = κ 0`. -/
theorem exists_noncompatible_operator_univariate_failure :
    ∃ (C : Fin 1 → (ℝ → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (C_F : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] ℝ) (κ : Fin 1 → Fin 2 → ℝ)
      (s : Fin 1 → ℝ → ℝ) (g : ℝ → Fin 2 → ℝ),
      (¬ ∃ C_F' : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] ℝ,
        ∀ i (f : ℝ → ℝ) (v : Fin 2 → ℝ), C i (fun x ↦ f x • v) = C_F' i f • v) ∧
      (supportMatrix C_F s).det ≠ 0 ∧
      C 0 (univariate C C_F κ s g) ≠ κ 0 := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v j ↦ if j = 0 then 2 * v 0 else v 1
      map_add' := fun u v ↦ by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Pi.add_apply, mul_add]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Pi.add_apply]
      map_smul' := fun a v ↦ by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            mul_left_comm, RingHom.id_apply]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply] }
  let C : Fin 1 → (ℝ → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    fun _ ↦ T.comp (pointConstraint (Finsupp.single (0 : ℝ) (1 : ℝ)))
  let C_F : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ pointConstraint (Finsupp.single (0 : ℝ) (1 : ℝ))
  let κ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let s : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let g : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hmat : supportMatrix C_F s = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [supportMatrix_apply, C_F, s, pointConstraint_single, smul_eq_mul, mul_one,
      Matrix.one_apply_eq]
  refine ⟨C, C_F, κ, s, g, ?_, ?_, ?_⟩
  · rintro ⟨C_F', hcompat⟩
    have h := hcompat 0 (fun _ ↦ 1) (fun _ ↦ 1)
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [C, T, LinearMap.coe_comp, Function.comp_apply, pointConstraint_single, one_smul,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ↓reduceIte, mul_one, Pi.smul_apply,
      smul_eq_mul, one_ne_zero] at h0 h1
    linarith
  · rw [hmat, Matrix.det_one]
    exact one_ne_zero
  · have hinv : (supportMatrix C_F s)⁻¹ = 1 := by rw [hmat, inv_one]
    have huniv : univariate C C_F κ s g = fun _ _ ↦ 1 := by
      ext x j
      simp only [univariate_apply, univariateWith_apply, hinv, switchingFun_apply,
        projection_apply, C, T, s, g, κ, Fin.sum_univ_one, Fin.isValue, Matrix.one_apply_eq,
        mul_one, one_smul, Pi.add_apply, zero_add, LinearMap.coe_comp, Function.comp_apply,
        pointConstraint_single, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      split_ifs <;> norm_num
    intro heq
    have h0 := congrFun heq 0
    rw [huniv] at h0
    simp only [C, T, κ, LinearMap.coe_comp, Function.comp_apply, pointConstraint_single, one_smul,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ↓reduceIte, mul_one, OfNat.ofNat_ne_one] at h0

/-- **Non-vacuity witness on `ℝ × ℝ → (ℝ → ℝ)`**: exhibits two non-trivial boundary-evaluation
constraints in each coordinate taking values in the infinite-dimensional vector space `ℝ → ℝ`,
invertible support matrices, compatible boundary data, and two distinct free functions whose
two-coordinate constrained expressions are distinct while both simultaneously satisfy all four
slice constraints. -/
theorem exists_twoCoord_witness :
    ∃ (w₁ w₂ : Fin 2 → ℝ →₀ ℝ) (κ₁ κ₂ : Fin 2 → ℝ → (ℝ → ℝ))
      (s₁ s₂ : Fin 2 → ℝ → ℝ) (g₁ g₂ : ℝ × ℝ → (ℝ → ℝ)),
      let C₁ : Fin 2 → (ℝ → (ℝ → ℝ)) →ₗ[ℝ] (ℝ → ℝ) := fun i ↦ pointConstraint (w₁ i)
      let C_F₁ : Fin 2 → (ℝ → ℝ) →ₗ[ℝ] ℝ := fun i ↦ pointConstraint (w₁ i)
      let C₂ : Fin 2 → (ℝ → (ℝ → ℝ)) →ₗ[ℝ] (ℝ → ℝ) := fun j ↦ pointConstraint (w₂ j)
      let C_F₂ : Fin 2 → (ℝ → ℝ) →ₗ[ℝ] ℝ := fun j ↦ pointConstraint (w₂ j)
      (supportMatrix C_F₁ s₁).det ≠ 0 ∧ (supportMatrix C_F₂ s₂).det ≠ 0 ∧
      (∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) ∧
      (∀ i, sliceOne (C₁ i) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₁) = κ₁ i) ∧
      (∀ j, sliceTwo (C₂ j) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₁) = κ₂ j) ∧
      (∀ i, sliceOne (C₁ i) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₂) = κ₁ i) ∧
      (∀ j, sliceTwo (C₂ j) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₂) = κ₂ j) ∧
      twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₁ ≠ twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g₂ := by
  let w : Fin 2 → ℝ →₀ ℝ := fun i ↦ if i = 0 then Finsupp.single 0 1 else Finsupp.single 1 1
  let s : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 1 else x
  let u₀ : ℝ × ℝ → (ℝ → ℝ) := fun p z ↦ p.1 + 2 * p.2 + z
  let κ₁ : Fin 2 → ℝ → (ℝ → ℝ) := fun i y ↦ u₀ (if i = 0 then 0 else 1, y)
  let κ₂ : Fin 2 → ℝ → (ℝ → ℝ) := fun j x ↦ u₀ (x, if j = 0 then 0 else 1)
  let g₁ : ℝ × ℝ → (ℝ → ℝ) := fun _ _ ↦ 0
  let g₂ : ℝ × ℝ → (ℝ → ℝ) := fun p z ↦ p.1 * (p.1 - 1) * p.2 * (p.2 - 1) * (z + 1)
  have hdet_eq : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [supportMatrix_apply, w, s, Fin.isValue, ↓reduceIte, pointConstraint_single,
      smul_eq_mul, mul_one, one_ne_zero, mul_zero, sub_zero]
  have hdet : (supportMatrix (fun i ↦ pointConstraint (w i)) s).det ≠ 0 := by
    rw [hdet_eq]; exact one_ne_zero
  have hbdry : ∀ i j, pointConstraint (w j) (κ₁ i) = pointConstraint (w i) (κ₂ j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> ext z <;>
      simp only [w, κ₁, κ₂, u₀, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero,
        pointConstraint_single, one_smul]
  refine ⟨w, w, κ₁, κ₂, s, s, g₁, g₂, hdet, hdet, hbdry,
    apply_twoCoord_pointConstraint_left hdet hbdry g₁,
    apply_twoCoord_pointConstraint_right w κ₁ s hdet g₁,
    apply_twoCoord_pointConstraint_left hdet hbdry g₂,
    apply_twoCoord_pointConstraint_right w κ₁ s hdet g₂, ?_⟩
  intro heq
  have hg₂_x : ∀ i y, pointConstraint (w i) (fun x ↦ g₂ (x, y)) = 0 := by
    intro i y
    fin_cases i <;> ext z <;>
      simp only [w, g₂, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero,
        pointConstraint_single, zero_sub, zero_mul, one_smul, Pi.zero_apply, sub_self, mul_zero]
  have hg₂_y : ∀ j x, pointConstraint (w j) (fun y ↦ g₂ (x, y)) = 0 := by
    intro j x
    fin_cases j <;> ext z <;>
      simp only [w, g₂, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero,
        pointConstraint_single, mul_zero, zero_mul, one_smul, Pi.zero_apply, sub_self]
  have hg₁_x : ∀ i y, pointConstraint (w i) (fun x ↦ g₁ (x, y)) = 0 := fun _ _ ↦ map_zero _
  have hg₁_y : ∀ j x, pointConstraint (w j) (fun y ↦ g₁ (x, y)) = 0 := fun _ _ ↦ map_zero _
  have hsub : g₁ (2, 2) 0 = g₂ (2, 2) 0 := by
    have hval := congrArg (fun v : ℝ → ℝ ↦ v 0) (congrFun heq (2, 2))
    rw [twoCoord_apply, twoCoord_apply, twoCoordWith_eq_expanded, twoCoordWith_eq_expanded] at hval
    simp only [hg₁_x, hg₁_y, hg₂_x, hg₂_y, Pi.add_apply, Pi.sub_apply] at hval
    linarith
  norm_num [g₁, g₂] at hsub

/-- **Sharpness witness 1 (incompatible boundary data)**: when `κ₁(0) = 0 ≠ 1 = κ₂(0)` at the
corner `(0, 0)`, scalar compatibility, support-matrix invertibility, and pairwise operator
commutation all hold, yet `twoCoord` fails the coordinate-1 constraint and the two composition
orders disagree. -/
theorem exists_incompatible_boundary_twoCoord_failure :
    ∃ (C₁ C₂ : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] ℝ) (κ₁ κ₂ : Fin 1 → ℝ → ℝ)
      (s₁ s₂ : Fin 1 → ℝ → ℝ) (g : ℝ × ℝ → ℝ),
      (∀ i (f : ℝ → ℝ) (v : ℝ), C₁ i (fun x ↦ f x • v) = C₁ i f • v) ∧
      (∀ j (f : ℝ → ℝ) (v : ℝ), C₂ j (fun y ↦ f y • v) = C₂ j f • v) ∧
      (supportMatrix C₁ s₁).det ≠ 0 ∧ (supportMatrix C₂ s₂).det ≠ 0 ∧
      (∀ (u : ℝ × ℝ → ℝ) i j,
        C₂ j (fun y ↦ C₁ i (fun x ↦ u (x, y))) = C₁ i (fun x ↦ C₂ j (fun y ↦ u (x, y)))) ∧
      C₂ 0 (κ₁ 0) ≠ C₁ 0 (κ₂ 0) ∧
      sliceOne (C₁ 0) (twoCoord C₁ C₁ κ₁ s₁ C₂ C₂ κ₂ s₂ g) ≠ κ₁ 0 ∧
      twoCoordRight C₂ C₂ κ₂ s₂ (twoCoordLeft C₁ C₁ κ₁ s₁ g) ≠
        twoCoordLeft C₁ C₁ κ₁ s₁ (twoCoordRight C₂ C₂ κ₂ s₂ g) := by
  let w : ℝ →₀ ℝ := Finsupp.single 0 1
  let C : Fin 1 → (ℝ → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ pointConstraint w
  let κ₁ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let κ₂ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let s : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let g : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hmat : supportMatrix C s = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [supportMatrix_apply, C, w, s, pointConstraint_single, smul_eq_mul, mul_one,
      Matrix.one_apply_eq]
  have hdet : (supportMatrix C s).det ≠ 0 := by rw [hmat, Matrix.det_one]; exact one_ne_zero
  have hinv : (supportMatrix C s)⁻¹ = 1 := by rw [hmat, inv_one]
  refine ⟨C, C, κ₁, κ₂, s, s, g,
    fun _ f v ↦ pointConstraint_smul_const w f v,
    fun _ f v ↦ pointConstraint_smul_const w f v, hdet, hdet,
    fun u _ _ ↦ pointConstraint_prod_comm w w (fun q : ℝ × ℝ ↦ u (q.2, q.1)), ?_, ?_, ?_⟩
  · simp only [C, w, κ₁, κ₂, pointConstraint_single, smul_eq_mul, mul_one]
    norm_num
  · intro heq
    have h0 := congrFun heq 0
    rw [sliceOne_apply] at h0
    have hval : ∀ x, twoCoord C C κ₁ s C C κ₂ s g (x, 0) = 1 := by
      intro x
      rw [twoCoord_apply, twoCoordWith_eq_expanded, hinv]
      simp only [switchingFun_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
        mul_one, one_smul, C, w, κ₁, κ₂, s, g, pointConstraint_single, zero_add]
      norm_num
    simp only [hval] at h0
    simp only [C, w, κ₁, pointConstraint_single, smul_eq_mul, mul_one, one_ne_zero] at h0
  · intro heq
    have h00 := congrFun heq (0, 0)
    rw [twoCoordRight_apply, twoCoordLeft_apply, twoCoordRightWith_apply,
      twoCoordLeftWith_apply, hinv] at h00
    dsimp only at h00
    simp only [univariateWith_apply, switchingFun_apply, projection_apply, twoCoordLeft_apply,
      twoCoordRight_apply, twoCoordLeftWith_apply, twoCoordRightWith_apply, hinv,
      Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, one_smul, C, w, κ₁, κ₂, s, g,
      pointConstraint_single, smul_zero, sub_self, zero_add, add_zero, sub_zero] at h00
    norm_num at h00

/-- Helper constructing an `ℝ`-linear functional on `ℕ → ℝ` extending the eventual-constant limit
via `LinearMap.exists_extend`. -/
private theorem exists_eventualConst_limit_linearMap :
    ∃ Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ (u : ℕ → ℝ) (c : ℝ) (N : ℕ), (∀ n, N ≤ n → u n = c) → Λ u = c := by
  let p : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {u | ∃ (c : ℝ) (N : ℕ), ∀ n, N ≤ n → u n = c}
      zero_mem' := ⟨0, 0, fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro u₁ u₂ ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
        exact ⟨c₁ + c₂, max N₁ N₂, fun n hn ↦ by
          dsimp; rw [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]⟩
      smul_mem' := by
        rintro a u ⟨c, N, h⟩
        exact ⟨a * c, N, fun n hn ↦ by dsimp; rw [h n hn]⟩ }
  have huniq : ∀ (u : ℕ → ℝ) {c₁ c₂ : ℝ} {N₁ N₂ : ℕ},
      (∀ n, N₁ ≤ n → u n = c₁) → (∀ n, N₂ ≤ n → u n = c₂) → c₁ = c₂ := by
    intro u c₁ c₂ N₁ N₂ h₁ h₂
    rw [← h₁ (max N₁ N₂) (le_max_left N₁ N₂), h₂ (max N₁ N₂) (le_max_right N₁ N₂)]
  classical
  let limVal : p → ℝ := fun u ↦ u.property.choose
  have hlimVal : ∀ (u : p) (c : ℝ) (N : ℕ), (∀ n, N ≤ n → u.val n = c) → limVal u = c := by
    intro u c N hc
    obtain ⟨N₀, hN₀⟩ := u.property.choose_spec
    exact huniq u.val hN₀ hc
  let limP : p →ₗ[ℝ] ℝ :=
    { toFun := limVal
      map_add' := fun u₁ u₂ ↦ by
        obtain ⟨N₁, h₁⟩ := u₁.property.choose_spec
        obtain ⟨N₂, h₂⟩ := u₂.property.choose_spec
        exact hlimVal (u₁ + u₂) (limVal u₁ + limVal u₂) (max N₁ N₂) fun n hn ↦ by
          change u₁.val n + u₂.val n = limVal u₁ + limVal u₂
          rw [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]
      map_smul' := fun a u ↦ by
        obtain ⟨N, h⟩ := u.property.choose_spec
        exact hlimVal (a • u) (a * limVal u) N fun n hn ↦ by
          change a * u.val n = a * limVal u; rw [h n hn] }
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend limP
  refine ⟨Λ, fun u c N hc ↦ ?_⟩
  have hu : u ∈ p := ⟨c, N, hc⟩
  exact (DFunLike.congr_fun hΛ ⟨u, hu⟩).trans (hlimVal ⟨u, hu⟩ c N hc)

/-- **Sharpness witness 2 (non-commuting operators)**: on `ℕ × ℕ → ℝ`, using a linear extension
`Λ` of the eventual-constant limit functional, scalar compatibility, support-matrix invertibility,
and boundary compatibility (`κ₁ = κ₂ = 0`) all hold, yet `Λ` fails Fubini commutation on
`1_{m ≤ n}`, causing `twoCoord` to fail the first-coordinate constraint and the two composition
orders to disagree. -/
theorem exists_noncommuting_twoCoord_failure :
    ∃ (C₁ C₂ : Fin 1 → (ℕ → ℝ) →ₗ[ℝ] ℝ) (κ₁ κ₂ : Fin 1 → ℕ → ℝ)
      (s₁ s₂ : Fin 1 → ℕ → ℝ) (g : ℕ × ℕ → ℝ),
      (∀ i (f : ℕ → ℝ) (v : ℝ), C₁ i (fun m ↦ f m • v) = C₁ i f • v) ∧
      (∀ j (f : ℕ → ℝ) (v : ℝ), C₂ j (fun n ↦ f n • v) = C₂ j f • v) ∧
      (supportMatrix C₁ s₁).det ≠ 0 ∧ (supportMatrix C₂ s₂).det ≠ 0 ∧
      (∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) ∧
      C₂ 0 (fun n ↦ C₁ 0 (fun m ↦ g (m, n))) ≠ C₁ 0 (fun m ↦ C₂ 0 (fun n ↦ g (m, n))) ∧
      sliceOne (C₁ 0) (twoCoord C₁ C₁ κ₁ s₁ C₂ C₂ κ₂ s₂ g) ≠ κ₁ 0 ∧
      twoCoordRight C₂ C₂ κ₂ s₂ (twoCoordLeft C₁ C₁ κ₁ s₁ g) ≠
        twoCoordLeft C₁ C₁ κ₁ s₁ (twoCoordRight C₂ C₂ κ₂ s₂ g) := by
  obtain ⟨Λ, hΛ⟩ := exists_eventualConst_limit_linearMap
  let C : Fin 1 → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ Λ
  let κ : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
  let s : Fin 1 → ℕ → ℝ := fun _ _ ↦ 1
  let g : ℕ × ℕ → ℝ := fun p ↦ if p.1 ≤ p.2 then 1 else 0
  have hΛ_const : ∀ c : ℝ, Λ (fun _ ↦ c) = c := fun c ↦ hΛ (fun _ ↦ c) c 0 fun _ _ ↦ rfl
  have hcompat : ∀ i (f : ℕ → ℝ) (v : ℝ), C i (fun m ↦ f m • v) = C i f • v := by
    intro _ f v
    have hfv : (fun m ↦ f m • v) = v • f := by
      ext m; simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfv]; dsimp only [C]; rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hmat : supportMatrix C s = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [supportMatrix_apply, C, s, hΛ_const 1, Matrix.one_apply_eq]
  have hdet : (supportMatrix C s).det ≠ 0 := by rw [hmat, Matrix.det_one]; exact one_ne_zero
  have hinv : (supportMatrix C s)⁻¹ = 1 := by rw [hmat, inv_one]
  have hgm : ∀ n : ℕ, Λ (fun m ↦ g (m, n)) = 0 := by
    intro n
    refine hΛ (fun m ↦ g (m, n)) 0 (n + 1) fun m hm ↦ ?_
    have hnot : ¬ m ≤ n := by omega
    simp only [g, hnot, ↓reduceIte]
  have hgn : ∀ m : ℕ, Λ (fun n ↦ g (m, n)) = 1 := by
    intro m; exact hΛ (fun n ↦ g (m, n)) 1 m fun n hn ↦ by simp only [g, hn, ↓reduceIte]
  have hleft_eq : twoCoordLeft C C κ s g = g :=
    twoCoordLeft_def C C κ s g ▸ by
      ext ⟨m, n⟩; rw [twoCoordLeftWith_apply]
      exact congrFun (univariateWith_eq_self fun i ↦ by fin_cases i; exact hgm n) m
  have hright_eq : twoCoordRight C C κ s g = fun p ↦ g p - 1 := by
    ext ⟨m, n⟩
    rw [twoCoordRight_apply, twoCoordRightWith_apply, hinv]
    dsimp only
    rw [univariateWith_apply]
    simp only [Fin.sum_univ_one, switchingFun_apply, Matrix.one_apply_eq, mul_one,
      projection_apply, C, κ, s, hgn m, zero_sub, one_smul]
    ring
  refine ⟨C, C, κ, κ, s, s, g, hcompat, hcompat, hdet, hdet,
    fun i j ↦ by fin_cases i; fin_cases j; rfl, ?_, ?_, ?_⟩
  · dsimp only [C]; simp only [hgm, hgn, hΛ_const]; norm_num
  · intro heq
    have h0 := congrFun heq 0
    have htwo : twoCoord C C κ s C C κ s g = fun p ↦ g p - 1 := by
      change twoCoordRight C C κ s (twoCoordLeft C C κ s g) = _
      rw [hleft_eq, hright_eq]
    rw [htwo, sliceOne_apply] at h0
    have hsub : (fun m ↦ g (m, 0) - 1) = (fun m ↦ g (m, 0)) - fun _ ↦ (1 : ℝ) := rfl
    rw [hsub] at h0
    dsimp only [C, κ] at h0
    rw [map_sub, hgm 0, hΛ_const 1] at h0
    norm_num at h0
  · intro heq
    have h00 := congrFun heq (0, 0)
    rw [hleft_eq, hright_eq] at h00
    have hrhs : twoCoordLeft C C κ s (fun p ↦ g p - 1) (0, 0) = 1 := by
      rw [twoCoordLeft_apply, twoCoordLeftWith_apply, hinv]
      dsimp only
      rw [univariateWith_apply]
      have hgm' : Λ (fun m ↦ g (m, 0) - 1) = -1 := by
        change Λ ((fun m ↦ g (m, 0)) - fun _ ↦ (1 : ℝ)) = -1
        rw [map_sub, hgm 0, hΛ_const 1]; ring
      simp only [Fin.sum_univ_one, switchingFun_apply, Matrix.one_apply_eq, mul_one,
        projection_apply, C, κ, s, hgm', one_smul]
      norm_num [g]
    rw [hrhs] at h00
    norm_num [g] at h00

end Witnesses

end FunctionalConnections

end
