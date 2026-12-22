module


public import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Sherman–Morrison–Woodbury Matrix Inversion and Positive-Definite Capacitance Theory

General Sherman–Morrison–Woodbury matrix inversion theory across arbitrary rings, commutative
rings, fields, star-ordered fields, and `RCLike` scalar fields (`ℝ` and `ℂ`), extending
`Mathlib.LinearAlgebra.Matrix.Invertible`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, and
`TauCeti.LinearAlgebra.Matrix.SchurComplement`.

## Main declarations

* **Ring-general identities (`[Ring R]`)**: one-sided Woodbury and dual-capacitance inverse
  identities (`Matrix.add_mul_mul_mul_woodbury_eq_one`, `Matrix.woodbury_mul_add_mul_mul_eq_one`,
  `Matrix.capacitance_mul_woodburyDual_eq_one`, `Matrix.woodburyDual_mul_capacitance_eq_one`),
  push-through identities, bundled `Matrix.woodburyUnit`, inverse uniqueness, and
  `Matrix.isUnit_add_mul_mul_iff_of_mul_eq_one`.
* **Commutative-ring `Matrix.inv` & determinant API (`[CommRing R]`)**: generalized matrix
  determinant lemma (`Matrix.det_add_mul_mul_eq_mul_det`), `Matrix.isUnit_add_mul_mul_iff`,
  `Matrix.woodbury_inv_eq_sub_of_isUnit` (complementing Mathlib's `Matrix.add_mul_mul_inv_eq_sub`),
  dual capacitance inverses, and Searle push-through (`Matrix.one_add_mul_inv_mul_eq`).
* **Scaled, cleared-denominator & rank-one API (`[CommRing R]` / `[Field K]`)**: scaled updates
  `A₁ + c • (A₂ * A₄)`, cleared-denominator Tikhonov updates `A₁ + (μ / d) • (A₂ * A₄)` (valid for
  all `μ` including `0`), and Sherman–Morrison rank-one formulas over commutative rings and fields.
* **Hermitian positive-definite Woodbury & capacitance theory**: hypothesis-free `PosDef`
  Woodbury and rank-one inversion over star-ordered fields, plus `[RCLike 𝕜]` (`ℝ` and `ℂ`)
  capacitance positivity (`Matrix.PosSemidef.posDef_smul_one_add_smul_mul_conjTranspose`) and
  scaled Tikhonov inversion (`Matrix.PosDef.woodbury_inv_add_div_smul_conjTranspose_mul_self`).
* **Hua's matrix inversion identity**: commutative-ring invertibility equivalence and Hua
  formulas (`Matrix.isUnit_inv_sub_inv_iff`, `Matrix.hua_inv_eq`, `Matrix.hua_inv_eq'`) together
  with positive-definite difference preservation (`Matrix.PosDef.inv_sub_inv_posDef`,
  `Matrix.PosDef.sub_posDef_iff_inv_sub_inv_posDef`, `Matrix.PosDef.hua_inv_eq`,
  `Matrix.PosDef.hua_inv_eq'`).
* **Witnesses**: concrete `2 × 2` real and complex Hermitian `PosDef` Woodbury and Hua witnesses,
  plus `Fin 1` sharpness counterexamples refuting the literal `+` sign, singular capacitance,
  and singular difference omissions.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Ring-general algebraic Woodbury identities (no commutativity required) -/

section RingPushThrough

variable {n k R : Type*} [Ring R] [Fintype n] [Fintype k] [DecidableEq k]

/-- Right push-through identity over an arbitrary ring `R`: if `D * (B₃ + A₄ * B₁ * A₂) = 1`,
then `(B₁ - B₁ * A₂ * D * A₄ * B₁) * A₂ = B₁ * A₂ * D * B₃`. -/
theorem woodbury_mul_right_of_mul_eq_one (B₁ : Matrix n n R) (A₂ : Matrix n k R)
    (B₃ : Matrix k k R) (A₄ : Matrix k n R) {D : Matrix k k R}
    (hC : D * (B₃ + A₄ * B₁ * A₂) = 1) :
    (B₁ - B₁ * A₂ * D * A₄ * B₁) * A₂ = B₁ * A₂ * D * B₃ := by
  have hsub : (1 : Matrix k k R) - D * A₄ * B₁ * A₂ = D * B₃ := by
    rw [← hC, Matrix.mul_add]; simp only [Matrix.mul_assoc]; abel
  calc (B₁ - B₁ * A₂ * D * A₄ * B₁) * A₂
      = B₁ * A₂ * (1 : Matrix k k R) - B₁ * A₂ * (D * A₄ * B₁ * A₂) := by
        rw [Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = B₁ * A₂ * ((1 : Matrix k k R) - D * A₄ * B₁ * A₂) := (Matrix.mul_sub _ _ _).symm
    _ = B₁ * A₂ * D * B₃ := by rw [hsub]; simp only [Matrix.mul_assoc]

/-- Left push-through identity over an arbitrary ring `R`: if `(B₃ + A₄ * B₁ * A₂) * D = 1`,
then `A₄ * (B₁ - B₁ * A₂ * D * A₄ * B₁) = B₃ * D * A₄ * B₁`. -/
theorem mul_woodbury_left_of_mul_eq_one (B₁ : Matrix n n R) (A₂ : Matrix n k R)
    (B₃ : Matrix k k R) (A₄ : Matrix k n R) {D : Matrix k k R}
    (hC : (B₃ + A₄ * B₁ * A₂) * D = 1) :
    A₄ * (B₁ - B₁ * A₂ * D * A₄ * B₁) = B₃ * D * A₄ * B₁ := by
  have hsub : (1 : Matrix k k R) - A₄ * B₁ * A₂ * D = B₃ * D := by
    rw [← hC, Matrix.add_mul]; abel
  calc A₄ * (B₁ - B₁ * A₂ * D * A₄ * B₁)
      = (1 : Matrix k k R) * (A₄ * B₁) - (A₄ * B₁ * A₂ * D) * (A₄ * B₁) := by
        rw [Matrix.mul_sub, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix k k R) - A₄ * B₁ * A₂ * D) * (A₄ * B₁) := (Matrix.sub_mul _ _ _).symm
    _ = B₃ * D * A₄ * B₁ := by rw [hsub]; simp only [Matrix.mul_assoc]

end RingPushThrough

section RingGeneral

variable {n k R : Type*} [Ring R] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- **Right-sided ring-general Woodbury identity**: over any (possibly noncommutative) ring `R`,
given right inverses `A₁ * B₁ = 1`, `A₃ * B₃ = 1`, and `(B₃ + A₄ * B₁ * A₂) * D = 1`,
`B₁ - B₁ * A₂ * D * A₄ * B₁` is a right inverse of `A₁ + A₂ * A₃ * A₄`. -/
theorem add_mul_mul_mul_woodbury_eq_one {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ : Matrix k k R} (A₄ : Matrix k n R) {D : Matrix k k R}
    (hA₁ : A₁ * B₁ = 1) (hA₃ : A₃ * B₃ = 1) (hC : (B₃ + A₄ * B₁ * A₂) * D = 1) :
    (A₁ + A₂ * A₃ * A₄) * (B₁ - B₁ * A₂ * D * A₄ * B₁) = 1 := by
  have hfac : A₂ + A₂ * A₃ * A₄ * B₁ * A₂ = A₂ * A₃ * (B₃ + A₄ * B₁ * A₂) := by
    calc A₂ + A₂ * A₃ * A₄ * B₁ * A₂
        = A₂ * (A₃ * B₃) + A₂ * A₃ * A₄ * B₁ * A₂ := by rw [hA₃, Matrix.mul_one]
      _ = A₂ * A₃ * (B₃ + A₄ * B₁ * A₂) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  have hterm :
      A₂ * D * A₄ * B₁ + A₂ * A₃ * A₄ * B₁ * A₂ * D * A₄ * B₁ = A₂ * A₃ * A₄ * B₁ := by
    calc A₂ * D * A₄ * B₁ + A₂ * A₃ * A₄ * B₁ * A₂ * D * A₄ * B₁
        = (A₂ + A₂ * A₃ * A₄ * B₁ * A₂) * D * A₄ * B₁ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = A₂ * A₃ * ((B₃ + A₄ * B₁ * A₂) * D) * A₄ * B₁ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = A₂ * A₃ * A₄ * B₁ := by rw [hC, Matrix.mul_one]
  have hA₁B₁ : A₁ * (B₁ * A₂ * D * A₄ * B₁) = A₂ * D * A₄ * B₁ := by
    calc A₁ * (B₁ * A₂ * D * A₄ * B₁) = (A₁ * B₁) * A₂ * D * A₄ * B₁ := by
          simp only [Matrix.mul_assoc]
      _ = A₂ * D * A₄ * B₁ := by rw [hA₁, Matrix.one_mul]
  calc (A₁ + A₂ * A₃ * A₄) * (B₁ - B₁ * A₂ * D * A₄ * B₁)
      = A₁ * B₁ + A₂ * A₃ * A₄ * B₁ -
          (A₁ * (B₁ * A₂ * D * A₄ * B₁) + A₂ * A₃ * A₄ * (B₁ * A₂ * D * A₄ * B₁)) := by
        simp only [Matrix.add_mul, Matrix.mul_sub]
    _ = 1 + A₂ * A₃ * A₄ * B₁ -
          (A₂ * D * A₄ * B₁ + A₂ * A₃ * A₄ * B₁ * A₂ * D * A₄ * B₁) := by
        rw [hA₁, hA₁B₁]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hterm, add_sub_cancel_right]

/-- **Left-sided ring-general Woodbury identity**: over any (possibly noncommutative) ring `R`,
given left inverses `B₁ * A₁ = 1`, `B₃ * A₃ = 1`, and `D * (B₃ + A₄ * B₁ * A₂) = 1`,
`B₁ - B₁ * A₂ * D * A₄ * B₁` is a left inverse of `A₁ + A₂ * A₃ * A₄`. -/
theorem woodbury_mul_add_mul_mul_eq_one {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ : Matrix k k R} (A₄ : Matrix k n R) {D : Matrix k k R}
    (hA₁ : B₁ * A₁ = 1) (hA₃ : B₃ * A₃ = 1) (hC : D * (B₃ + A₄ * B₁ * A₂) = 1) :
    (B₁ - B₁ * A₂ * D * A₄ * B₁) * (A₁ + A₂ * A₃ * A₄) = 1 := by
  have hfac : A₄ + A₄ * B₁ * A₂ * A₃ * A₄ = (B₃ + A₄ * B₁ * A₂) * A₃ * A₄ := by
    calc A₄ + A₄ * B₁ * A₂ * A₃ * A₄
        = (B₃ * A₃) * A₄ + A₄ * B₁ * A₂ * A₃ * A₄ := by rw [hA₃, Matrix.one_mul]
      _ = (B₃ + A₄ * B₁ * A₂) * A₃ * A₄ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hterm :
      B₁ * A₂ * D * A₄ + B₁ * A₂ * D * A₄ * B₁ * A₂ * A₃ * A₄ = B₁ * A₂ * A₃ * A₄ := by
    calc B₁ * A₂ * D * A₄ + B₁ * A₂ * D * A₄ * B₁ * A₂ * A₃ * A₄
        = B₁ * A₂ * D * (A₄ + A₄ * B₁ * A₂ * A₃ * A₄) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = B₁ * A₂ * (D * (B₃ + A₄ * B₁ * A₂)) * A₃ * A₄ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = B₁ * A₂ * A₃ * A₄ := by rw [hC, Matrix.mul_one]
  calc (B₁ - B₁ * A₂ * D * A₄ * B₁) * (A₁ + A₂ * A₃ * A₄)
      = B₁ * A₁ + B₁ * (A₂ * A₃ * A₄) -
          (B₁ * A₂ * D * A₄ * (B₁ * A₁) + B₁ * A₂ * D * A₄ * B₁ * (A₂ * A₃ * A₄)) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 1 + B₁ * A₂ * A₃ * A₄ -
          (B₁ * A₂ * D * A₄ + B₁ * A₂ * D * A₄ * B₁ * A₂ * A₃ * A₄) := by
        rw [hA₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hterm, add_sub_cancel_right]

/-- **Dual right-sided capacitance inverse identity**: swapping `(A₁, B₁) ↔ (B₃, A₃)` and
`(A₂, A₄) ↔ (A₄, A₂)` in `Matrix.add_mul_mul_mul_woodbury_eq_one`. -/
theorem capacitance_mul_woodburyDual_eq_one {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ : Matrix k k R} (A₄ : Matrix k n R) {E : Matrix n n R}
    (hA₁ : B₁ * A₁ = 1) (hA₃ : B₃ * A₃ = 1) (hM : (A₁ + A₂ * A₃ * A₄) * E = 1) :
    (B₃ + A₄ * B₁ * A₂) * (A₃ - A₃ * A₄ * E * A₂ * A₃) = 1 :=
  add_mul_mul_mul_woodbury_eq_one A₄ A₂ hA₃ hA₁ hM

/-- **Dual left-sided capacitance inverse identity**: swapping `(A₁, B₁) ↔ (B₃, A₃)` and
`(A₂, A₄) ↔ (A₄, A₂)` in `Matrix.woodbury_mul_add_mul_mul_eq_one`. -/
theorem woodburyDual_mul_capacitance_eq_one {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ : Matrix k k R} (A₄ : Matrix k n R) {E : Matrix n n R}
    (hA₁ : A₁ * B₁ = 1) (hA₃ : A₃ * B₃ = 1) (hM : E * (A₁ + A₂ * A₃ * A₄) = 1) :
    (A₃ - A₃ * A₄ * E * A₂ * A₃) * (B₃ + A₄ * B₁ * A₂) = 1 :=
  woodbury_mul_add_mul_mul_eq_one A₄ A₂ hA₃ hA₁ hM

/-- Bundled unit in `(Matrix n n R)ˣ` for `A₁ + A₂ * A₃ * A₄` over any ring `R`, with explicit
Woodbury inverse `B₁ - B₁ * A₂ * D * A₄ * B₁`. -/
def woodburyUnit {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ B₃ : Matrix k k R}
    (A₄ : Matrix k n R) {D : Matrix k k R} (hA₁R : A₁ * B₁ = 1) (hA₁L : B₁ * A₁ = 1)
    (hA₃R : A₃ * B₃ = 1) (hA₃L : B₃ * A₃ = 1) (hCR : (B₃ + A₄ * B₁ * A₂) * D = 1)
    (hCL : D * (B₃ + A₄ * B₁ * A₂) = 1) : (Matrix n n R)ˣ where
  val := A₁ + A₂ * A₃ * A₄
  inv := B₁ - B₁ * A₂ * D * A₄ * B₁
  val_inv := add_mul_mul_mul_woodbury_eq_one A₂ A₄ hA₁R hA₃R hCR
  inv_val := woodbury_mul_add_mul_mul_eq_one A₂ A₄ hA₁L hA₃L hCL

/-- Definitional equation for `Matrix.woodburyUnit`. -/
theorem woodburyUnit_def {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ B₃ : Matrix k k R}
    (A₄ : Matrix k n R) {D : Matrix k k R} (hA₁R : A₁ * B₁ = 1) (hA₁L : B₁ * A₁ = 1)
    (hA₃R : A₃ * B₃ = 1) (hA₃L : B₃ * A₃ = 1) (hCR : (B₃ + A₄ * B₁ * A₂) * D = 1)
    (hCL : D * (B₃ + A₄ * B₁ * A₂) = 1) :
    woodburyUnit A₂ A₄ hA₁R hA₁L hA₃R hA₃L hCR hCL =
      { val := A₁ + A₂ * A₃ * A₄
        inv := B₁ - B₁ * A₂ * D * A₄ * B₁
        val_inv := add_mul_mul_mul_woodbury_eq_one A₂ A₄ hA₁R hA₃R hCR
        inv_val := woodbury_mul_add_mul_mul_eq_one A₂ A₄ hA₁L hA₃L hCL } := rfl

/-- Underlying matrix of `Matrix.woodburyUnit` is `A₁ + A₂ * A₃ * A₄`. -/
@[simp, grind =]
theorem coe_woodburyUnit {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ B₃ : Matrix k k R}
    (A₄ : Matrix k n R) {D : Matrix k k R} (hA₁R : A₁ * B₁ = 1) (hA₁L : B₁ * A₁ = 1)
    (hA₃R : A₃ * B₃ = 1) (hA₃L : B₃ * A₃ = 1) (hCR : (B₃ + A₄ * B₁ * A₂) * D = 1)
    (hCL : D * (B₃ + A₄ * B₁ * A₂) = 1) :
    (woodburyUnit A₂ A₄ hA₁R hA₁L hA₃R hA₃L hCR hCL : Matrix n n R) = A₁ + A₂ * A₃ * A₄ := rfl

/-- Underlying matrix of `(Matrix.woodburyUnit ...)⁻¹` is `B₁ - B₁ * A₂ * D * A₄ * B₁`. -/
@[simp, grind =]
theorem coe_woodburyUnit_inv {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ B₃ : Matrix k k R}
    (A₄ : Matrix k n R) {D : Matrix k k R} (hA₁R : A₁ * B₁ = 1) (hA₁L : B₁ * A₁ = 1)
    (hA₃R : A₃ * B₃ = 1) (hA₃L : B₃ * A₃ = 1) (hCR : (B₃ + A₄ * B₁ * A₂) * D = 1)
    (hCL : D * (B₃ + A₄ * B₁ * A₂) = 1) :
    (((woodburyUnit A₂ A₄ hA₁R hA₁L hA₃R hA₃L hCR hCL)⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) =
      B₁ - B₁ * A₂ * D * A₄ * B₁ := rfl

/-- **Ring-general bidirectional Woodbury invertibility equivalence**: over any (possibly
noncommutative) ring `R`, given two-sided inverse pairs `(A₁, B₁)` and `(A₃, B₃)`,
`A₁ + A₂ * A₃ * A₄` is a unit if and only if `B₃ + A₄ * B₁ * A₂` is a unit. -/
theorem isUnit_add_mul_mul_iff_of_mul_eq_one {A₁ B₁ : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ : Matrix k k R} (A₄ : Matrix k n R) (hA₁R : A₁ * B₁ = 1) (hA₁L : B₁ * A₁ = 1)
    (hA₃R : A₃ * B₃ = 1) (hA₃L : B₃ * A₃ = 1) :
    IsUnit (A₁ + A₂ * A₃ * A₄) ↔ IsUnit (B₃ + A₄ * B₁ * A₂) := by
  constructor
  · rintro ⟨u, hu⟩
    have hMR : (A₁ + A₂ * A₃ * A₄) * (u.inv : Matrix n n R) = 1 := by rw [← hu]; exact u.val_inv
    have hML : (u.inv : Matrix n n R) * (A₁ + A₂ * A₃ * A₄) = 1 := by rw [← hu]; exact u.inv_val
    exact ⟨woodburyUnit A₄ A₂ hA₃L hA₃R hA₁L hA₁R hMR hML, rfl⟩
  · rintro ⟨u, hu⟩
    have hCR : (B₃ + A₄ * B₁ * A₂) * (u.inv : Matrix k k R) = 1 := by rw [← hu]; exact u.val_inv
    have hCL : (u.inv : Matrix k k R) * (B₃ + A₄ * B₁ * A₂) = 1 := by rw [← hu]; exact u.inv_val
    exact ⟨woodburyUnit A₂ A₄ hA₁R hA₁L hA₃R hA₃L hCR hCL, rfl⟩

/-- Uniqueness of any left inverse `E` of `A₁ + A₂ * A₃ * A₄` against the explicit Woodbury formula
over an arbitrary ring `R`. -/
theorem eq_woodbury_inv_of_mul_eq_one {A₁ B₁ E : Matrix n n R} (A₂ : Matrix n k R)
    {A₃ B₃ D : Matrix k k R} (A₄ : Matrix k n R) (hA₁R : A₁ * B₁ = 1) (hA₃R : A₃ * B₃ = 1)
    (hCR : (B₃ + A₄ * B₁ * A₂) * D = 1) (hEL : E * (A₁ + A₂ * A₃ * A₄) = 1) :
    E = B₁ - B₁ * A₂ * D * A₄ * B₁ := by
  calc E = E * 1 := (Matrix.mul_one E).symm
    _ = E * ((A₁ + A₂ * A₃ * A₄) * (B₁ - B₁ * A₂ * D * A₄ * B₁)) := by
        rw [add_mul_mul_mul_woodbury_eq_one A₂ A₄ hA₁R hA₃R hCR]
    _ = (E * (A₁ + A₂ * A₃ * A₄)) * (B₁ - B₁ * A₂ * D * A₄ * B₁) := (Matrix.mul_assoc _ _ _).symm
    _ = B₁ - B₁ * A₂ * D * A₄ * B₁ := by rw [hEL, Matrix.one_mul]

end RingGeneral

/-! ### 2. Commutative-ring `Matrix.inv` (`⁻¹`), determinant, and push-through API -/

section CommRingAPI

variable {n k R : Type*} [CommRing R] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- **Generalized Matrix Determinant Lemma**: over any commutative ring `R`, when `A₁` and `A₃`
are invertible, `(A₁ + A₂ * A₃ * A₄).det = A₁.det * A₃.det * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det`. -/
theorem det_add_mul_mul_eq_mul_det {A₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ : Matrix k k R}
    (A₄ : Matrix k n R) (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃) :
    (A₁ + A₂ * A₃ * A₄).det = A₁.det * A₃.det * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det := by
  have hA₁det := (isUnit_iff_isUnit_det A₁).mp hA₁
  have hA₃det := (isUnit_iff_isUnit_det A₃).mp hA₃
  have hfac : (1 : Matrix k k R) + A₄ * A₁⁻¹ * (A₂ * A₃) = (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) * A₃ := by
    rw [Matrix.add_mul, nonsing_inv_mul A₃ hA₃det]; simp only [Matrix.mul_assoc]
  calc (A₁ + A₂ * A₃ * A₄).det
      = A₁.det * (1 + A₄ * A₁⁻¹ * (A₂ * A₃)).det := det_add_mul (A₂ * A₃) A₄ hA₁det
    _ = A₁.det * ((A₃⁻¹ + A₄ * A₁⁻¹ * A₂) * A₃).det := by rw [hfac]
    _ = A₁.det * ((A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det * A₃.det) := by rw [det_mul]
    _ = A₁.det * A₃.det * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det := by ring

/-- **Bidirectional Woodbury invertibility equivalence** over a commutative ring `R`. -/
theorem isUnit_add_mul_mul_iff {A₁ : Matrix n n R} (A₂ : Matrix n k R) {A₃ : Matrix k k R}
    (A₄ : Matrix k n R) (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃) :
    IsUnit (A₁ + A₂ * A₃ * A₄) ↔ IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) :=
  isUnit_add_mul_mul_iff_of_mul_eq_one A₂ A₄
    (mul_nonsing_inv A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁))
    (nonsing_inv_mul A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁))
    (mul_nonsing_inv A₃ ((isUnit_iff_isUnit_det A₃).mp hA₃))
    (nonsing_inv_mul A₃ ((isUnit_iff_isUnit_det A₃).mp hA₃))

/-- **Sherman–Morrison–Woodbury matrix inversion formula** over a commutative ring `R`, given
invertibility of `A₁`, `A₃`, and `A₁ + A₂ * A₃ * A₄` (complementing Mathlib's
`Matrix.add_mul_mul_inv_eq_sub`). -/
theorem woodbury_inv_eq_sub_of_isUnit {A₁ : Matrix n n R} {A₂ : Matrix n k R}
    {A₃ : Matrix k k R} {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃)
    (hM : IsUnit (A₁ + A₂ * A₃ * A₄)) :
    (A₁ + A₂ * A₃ * A₄)⁻¹ = A₁⁻¹ - A₁⁻¹ * A₂ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ :=
  add_mul_mul_inv_eq_sub A₁ A₂ A₃ A₄ hA₁ hA₃ ((isUnit_add_mul_mul_iff A₂ A₄ hA₁ hA₃).mp hM)

/-- **Dual Woodbury capacitance inverse formula**, given invertibility of `A₁ + A₂ * A₃ * A₄`. -/
theorem woodbury_capacitance_inv_eq_sub {A₁ : Matrix n n R} {A₂ : Matrix n k R}
    {A₃ : Matrix k k R} {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃)
    (hM : IsUnit (A₁ + A₂ * A₃ * A₄)) :
    (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ = A₃ - A₃ * A₄ * (A₁ + A₂ * A₃ * A₄)⁻¹ * A₂ * A₃ :=
  inv_eq_right_inv <| capacitance_mul_woodburyDual_eq_one A₂ A₄
    (nonsing_inv_mul A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁))
    (nonsing_inv_mul A₃ ((isUnit_iff_isUnit_det A₃).mp hA₃))
    (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM))

/-- **Dual Woodbury capacitance inverse formula**, given invertibility of
`A₃⁻¹ + A₄ * A₁⁻¹ * A₂`. -/
theorem woodbury_capacitance_inv_eq_sub_of_isUnit {A₁ : Matrix n n R} {A₂ : Matrix n k R}
    {A₃ : Matrix k k R} {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃)
    (hC : IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)) :
    (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ = A₃ - A₃ * A₄ * (A₁ + A₂ * A₃ * A₄)⁻¹ * A₂ * A₃ :=
  woodbury_capacitance_inv_eq_sub hA₁ hA₃ ((isUnit_add_mul_mul_iff A₂ A₄ hA₁ hA₃).mpr hC)

/-- Right push-through identity for `Matrix.inv`. -/
theorem woodbury_inv_mul_eq {A₁ : Matrix n n R} {A₂ : Matrix n k R} {A₃ : Matrix k k R}
    {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃)
    (hC : IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)) :
    (A₁ + A₂ * A₃ * A₄)⁻¹ * A₂ = A₁⁻¹ * A₂ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₃⁻¹ := by
  rw [add_mul_mul_inv_eq_sub A₁ A₂ A₃ A₄ hA₁ hA₃ hC]
  exact woodbury_mul_right_of_mul_eq_one A₁⁻¹ A₂ A₃⁻¹ A₄
    (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hC))

/-- Left push-through identity for `Matrix.inv`. -/
theorem mul_woodbury_inv_eq {A₁ : Matrix n n R} {A₂ : Matrix n k R} {A₃ : Matrix k k R}
    {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃)
    (hC : IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)) :
    A₄ * (A₁ + A₂ * A₃ * A₄)⁻¹ = A₃⁻¹ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ := by
  rw [add_mul_mul_inv_eq_sub A₁ A₂ A₃ A₄ hA₁ hA₃ hC]
  exact mul_woodbury_left_of_mul_eq_one A₁⁻¹ A₂ A₃⁻¹ A₄
    (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC))

/-- Specialization of `Matrix.isUnit_add_mul_mul_iff` with inner factor `A₃ = 1`. -/
theorem isUnit_add_mul_iff {A₁ : Matrix n n R} (A₂ : Matrix n k R) (A₄ : Matrix k n R)
    (hA₁ : IsUnit A₁) :
    IsUnit (A₁ + A₂ * A₄) ↔ IsUnit ((1 : Matrix k k R) + A₄ * A₁⁻¹ * A₂) := by
  simpa only [Matrix.mul_one, inv_one] using isUnit_add_mul_mul_iff A₂ A₄ hA₁ isUnit_one

/-- Woodbury inverse formula for `A₁ + A₂ * A₄`, given invertibility of `1 + A₄ * A₁⁻¹ * A₂`. -/
theorem woodbury_inv_add_mul {A₁ : Matrix n n R} {A₂ : Matrix n k R} {A₄ : Matrix k n R}
    (hA₁ : IsUnit A₁) (hC : IsUnit ((1 : Matrix k k R) + A₄ * A₁⁻¹ * A₂)) :
    (A₁ + A₂ * A₄)⁻¹ =
      A₁⁻¹ - A₁⁻¹ * A₂ * ((1 : Matrix k k R) + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ := by
  simpa only [Matrix.mul_one, inv_one] using
    add_mul_mul_inv_eq_sub A₁ A₂ (1 : Matrix k k R) A₄ hA₁ isUnit_one (by simpa)

/-- Woodbury inverse formula for `A₁ + A₂ * A₄`, given invertibility of `A₁ + A₂ * A₄`. -/
theorem woodbury_inv_add_mul_of_isUnit {A₁ : Matrix n n R} {A₂ : Matrix n k R}
    {A₄ : Matrix k n R} (hA₁ : IsUnit A₁) (hM : IsUnit (A₁ + A₂ * A₄)) :
    (A₁ + A₂ * A₄)⁻¹ =
      A₁⁻¹ - A₁⁻¹ * A₂ * ((1 : Matrix k k R) + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ :=
  woodbury_inv_add_mul hA₁ ((isUnit_add_mul_iff A₂ A₄ hA₁).mp hM)

/-- **Sylvester / Jacobson invertibility swap**: over any commutative ring `R`,
`IsUnit (1 + A₂ * A₄) ↔ IsUnit (1 + A₄ * A₂)`. -/
theorem isUnit_one_add_mul_iff (A₂ : Matrix n k R) (A₄ : Matrix k n R) :
    IsUnit ((1 : Matrix n n R) + A₂ * A₄) ↔ IsUnit ((1 : Matrix k k R) + A₄ * A₂) := by
  simpa only [inv_one, Matrix.mul_one] using
    isUnit_add_mul_iff A₂ A₄ (isUnit_one (M := Matrix n n R))

/-- **Searle push-through identity**: over any commutative ring `R`, if `1 + A₂ * A₄` is a unit,
then `(1 + A₂ * A₄)⁻¹ * A₂ = A₂ * (1 + A₄ * A₂)⁻¹`. -/
theorem one_add_mul_inv_mul_eq {A₂ : Matrix n k R} {A₄ : Matrix k n R}
    (h : IsUnit ((1 : Matrix n n R) + A₂ * A₄)) :
    ((1 : Matrix n n R) + A₂ * A₄)⁻¹ * A₂ = A₂ * ((1 : Matrix k k R) + A₄ * A₂)⁻¹ := by
  have hC : IsUnit ((1 : Matrix k k R) + A₄ * A₂) := (isUnit_one_add_mul_iff A₂ A₄).mp h
  simpa only [Matrix.mul_one, Matrix.one_mul, inv_one] using
    woodbury_inv_mul_eq (A₁ := (1 : Matrix n n R)) (A₂ := A₂) (A₃ := (1 : Matrix k k R))
      (A₄ := A₄) isUnit_one isUnit_one (by simpa)

end CommRingAPI

section HuaCommRing

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Difference of inverses identity `B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹` over a commutative ring. -/
theorem inv_sub_inv_eq_inv_mul_sub_mul_inv' {A B : Matrix n n R} (hA : IsUnit A)
    (hB : IsUnit B) :
    B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹ := by
  have hAdet := (isUnit_iff_isUnit_det A).mp hA
  have hBdet := (isUnit_iff_isUnit_det B).mp hB
  calc B⁻¹ - A⁻¹
      = (A⁻¹ * A) * B⁻¹ - A⁻¹ * (B * B⁻¹) := by
        rw [nonsing_inv_mul A hAdet, mul_nonsing_inv B hBdet, Matrix.one_mul, Matrix.mul_one]
    _ = A⁻¹ * (A - B) * B⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Over a commutative ring `R`, for invertible matrices `A` and `B`, `B⁻¹ - A⁻¹` is invertible
if and only if `A - B` is invertible. -/
theorem isUnit_inv_sub_inv_iff {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (B⁻¹ - A⁻¹) ↔ IsUnit (A - B) := by
  rw [Matrix.inv_sub_inv (iff_of_true hB hA)]
  have hBinv : IsUnit B⁻¹ := isUnit_nonsing_inv_iff.mpr hB
  have hAinv : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hA
  refine ⟨fun h ↦ ?_, fun h ↦ (hBinv.mul h).mul hAinv⟩
  lift B⁻¹ to (Matrix n n R)ˣ using hBinv with uB
  lift A⁻¹ to (Matrix n n R)ˣ using hAinv with uA
  have heq : A - B = (uB⁻¹).val * (uB.val * (A - B) * uA.val) * (uA⁻¹).val := by
    calc A - B = 1 * (A - B) * 1 := by simp
      _ = ((uB⁻¹).val * uB.val) * (A - B) * (uA.val * (uA⁻¹).val) := by
          rw [uB.inv_mul, uA.mul_inv]
      _ = (uB⁻¹).val * (uB.val * (A - B) * uA.val) * (uA⁻¹).val := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact ((Units.isUnit uB⁻¹).mul h).mul (Units.isUnit uA⁻¹)

/-- **One-sided Hua product identity**: over any commutative ring `R`, if `A`, `B`, and
`B⁻¹ - A⁻¹` are invertible, then `((B⁻¹ - A⁻¹)⁻¹ + A) * (A⁻¹ - A⁻¹ * B * A⁻¹) = 1`. -/
theorem add_inv_sub_inv_mul_eq_one {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B)
    (hC : IsUnit (B⁻¹ - A⁻¹)) :
    ((B⁻¹ - A⁻¹)⁻¹ + A) * (A⁻¹ - A⁻¹ * B * A⁻¹) = 1 := by
  have hAdet := (isUnit_iff_isUnit_det A).mp hA
  have hBdet := (isUnit_iff_isUnit_det B).mp hB
  have hCdet := (isUnit_iff_isUnit_det _).mp hC
  have hleft : (B⁻¹ - A⁻¹) * (B * A⁻¹) = A⁻¹ - A⁻¹ * B * A⁻¹ := by
    rw [Matrix.sub_mul, ← Matrix.mul_assoc B⁻¹ B A⁻¹, nonsing_inv_mul B hBdet, Matrix.one_mul,
      Matrix.mul_assoc]
  have hinv : (B⁻¹ - A⁻¹)⁻¹ * (A⁻¹ - A⁻¹ * B * A⁻¹) = B * A⁻¹ := by
    rw [← hleft, ← Matrix.mul_assoc, nonsing_inv_mul _ hCdet, Matrix.one_mul]
  calc ((B⁻¹ - A⁻¹)⁻¹ + A) * (A⁻¹ - A⁻¹ * B * A⁻¹)
      = (B⁻¹ - A⁻¹)⁻¹ * (A⁻¹ - A⁻¹ * B * A⁻¹) + A * (A⁻¹ - A⁻¹ * B * A⁻¹) :=
        Matrix.add_mul _ _ _
    _ = B * A⁻¹ + (A * A⁻¹ - (A * A⁻¹) * B * A⁻¹) := by
        rw [hinv, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ + (1 - B * A⁻¹) := by rw [mul_nonsing_inv A hAdet, Matrix.one_mul]
    _ = 1 := by abel

/-- Invertibility of `(B⁻¹ - A⁻¹)⁻¹ + A` over a commutative ring `R`. -/
theorem isUnit_add_inv_sub_inv_of_isUnit {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B)
    (hC : IsUnit (B⁻¹ - A⁻¹)) : IsUnit ((B⁻¹ - A⁻¹)⁻¹ + A) := by
  have hdet := congrArg Matrix.det (add_inv_sub_inv_mul_eq_one hA hB hC)
  rw [det_mul, det_one] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- **Hua's matrix inversion identity** over a commutative ring `R`, assuming `IsUnit (B⁻¹ - A⁻¹)`:
`((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹`. -/
theorem hua_inv_eq_of_isUnit_sub_inv {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B)
    (hC : IsUnit (B⁻¹ - A⁻¹)) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹ :=
  inv_eq_right_inv (add_inv_sub_inv_mul_eq_one hA hB hC)

/-- **Factored Hua's matrix inversion identity** over a commutative ring `R`, assuming
`IsUnit (B⁻¹ - A⁻¹)`: `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹`. -/
theorem hua_inv_eq_of_isUnit_sub_inv' {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B)
    (hC : IsUnit (B⁻¹ - A⁻¹)) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹ := by
  have hAdet := (isUnit_iff_isUnit_det A).mp hA
  rw [hua_inv_eq_of_isUnit_sub_inv hA hB hC]
  symm
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ A A⁻¹, mul_nonsing_inv A hAdet,
    Matrix.mul_one]

/-- **Hua's matrix inversion identity** over a commutative ring `R`, assuming `IsUnit (A - B)`:
`((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹`. -/
theorem hua_inv_eq {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) (hAB : IsUnit (A - B)) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹ :=
  hua_inv_eq_of_isUnit_sub_inv hA hB ((isUnit_inv_sub_inv_iff hA hB).mpr hAB)

/-- **Factored Hua's matrix inversion identity** over a commutative ring `R`, assuming
`IsUnit (A - B)`: `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹`. -/
theorem hua_inv_eq' {A B : Matrix n n R} (hA : IsUnit A) (hB : IsUnit B) (hAB : IsUnit (A - B)) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹ :=
  hua_inv_eq_of_isUnit_sub_inv' hA hB ((isUnit_inv_sub_inv_iff hA hB).mpr hAB)

end HuaCommRing

/-! ### 3. Scaled, cleared-denominator, and Sherman–Morrison rank-one API -/

section FieldScaled

variable {n k K : Type*} [Field K] [Fintype n] [DecidableEq n] [DecidableEq k]

private theorem isUnit_smul_iff_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : K} (hc : c ≠ 0) (A : Matrix m m K) : IsUnit (c • A) ↔ IsUnit A := by
  have hsmul : c • A = (c • (1 : Matrix m m K)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix m m K)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  rw [hsmul, IsUnit.mul_iff]; exact and_iff_right hcU

private theorem inv_smul_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : K} (hc : c ≠ 0) (A : Matrix m m K) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := A) c ((isUnit_iff_isUnit_det A).mp hA)
  · have hcA : ¬ IsUnit (c • A).det := by
      rwa [← isUnit_iff_isUnit_det, isUnit_smul_iff_of_ne_zero hc]
    rw [nonsing_inv_apply_not_isUnit (c • A) hcA,
      nonsing_inv_apply_not_isUnit A (by rwa [← isUnit_iff_isUnit_det]), smul_zero]

private theorem inv_div_smul_one_add {A₁ : Matrix n n K} (A₂ : Matrix n k K) (A₄ : Matrix k n K)
    {μ d : K} (hμ : μ ≠ 0) :
    (μ / d)⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂ =
      μ⁻¹ • (d • (1 : Matrix k k K) + μ • (A₄ * A₁⁻¹ * A₂)) := by
  rw [smul_add, smul_smul, smul_smul, inv_div, inv_mul_cancel₀ hμ, one_smul, div_eq_inv_mul]

variable [Fintype k]

/-- Determinant factorization for `A₁ + c • (A₂ * A₄)` (`c ≠ 0`) over a field `K`. -/
theorem det_add_smul_mul_eq_mul_det {A₁ : Matrix n n K} (A₂ : Matrix n k K) (A₄ : Matrix k n K)
    {c : K} (hc : c ≠ 0) (hA₁ : IsUnit A₁) :
    (A₁ + c • (A₂ * A₄)).det =
      A₁.det * c ^ Fintype.card k * (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂).det := by
  have hcU : IsUnit (c • (1 : Matrix k k K)) := (isUnit_smul_iff_of_ne_zero hc 1).mpr isUnit_one
  have hmul : c • (A₂ * A₄) = A₂ * (c • (1 : Matrix k k K)) * A₄ := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmul, det_add_mul_mul_eq_mul_det A₂ A₄ hA₁ hcU, inv_smul_of_ne_zero hc, inv_one, det_smul,
    det_one, mul_one]

/-- Bidirectional invertibility equivalence for `A₁ + c • (A₂ * A₄)` (`c ≠ 0`) over a field `K`. -/
theorem isUnit_add_smul_mul_iff {A₁ : Matrix n n K} (A₂ : Matrix n k K) (A₄ : Matrix k n K)
    {c : K} (hc : c ≠ 0) (hA₁ : IsUnit A₁) :
    IsUnit (A₁ + c • (A₂ * A₄)) ↔ IsUnit (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂) := by
  have hcU : IsUnit (c • (1 : Matrix k k K)) := (isUnit_smul_iff_of_ne_zero hc 1).mpr isUnit_one
  have hmul : c • (A₂ * A₄) = A₂ * (c • (1 : Matrix k k K)) * A₄ := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmul, isUnit_add_mul_mul_iff A₂ A₄ hA₁ hcU, inv_smul_of_ne_zero hc, inv_one]

/-- Scaled Woodbury inverse formula for `A₁ + c • (A₂ * A₄)` (`c ≠ 0`) over a field `K`. -/
theorem woodbury_inv_add_smul_mul {A₁ : Matrix n n K} {A₂ : Matrix n k K} {A₄ : Matrix k n K}
    {c : K} (hc : c ≠ 0) (hA₁ : IsUnit A₁)
    (hC : IsUnit (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂)) :
    (A₁ + c • (A₂ * A₄))⁻¹ =
      A₁⁻¹ - A₁⁻¹ * A₂ * (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ := by
  have hcU : IsUnit (c • (1 : Matrix k k K)) := (isUnit_smul_iff_of_ne_zero hc 1).mpr isUnit_one
  have hmul : c • (A₂ * A₄) = A₂ * (c • (1 : Matrix k k K)) * A₄ := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hinv : (c • (1 : Matrix k k K))⁻¹ = c⁻¹ • (1 : Matrix k k K) := by
    rw [inv_smul_of_ne_zero hc, inv_one]
  rw [hmul]
  simpa only [hinv] using
    add_mul_mul_inv_eq_sub A₁ A₂ (c • 1) A₄ hA₁ hcU (by simpa only [hinv] using hC)

/-- Scaled Woodbury inverse formula assuming invertibility of `A₁ + c • (A₂ * A₄)`. -/
theorem woodbury_inv_add_smul_mul_of_isUnit {A₁ : Matrix n n K} {A₂ : Matrix n k K}
    {A₄ : Matrix k n K} {c : K} (hc : c ≠ 0) (hA₁ : IsUnit A₁)
    (hM : IsUnit (A₁ + c • (A₂ * A₄))) :
    (A₁ + c • (A₂ * A₄))⁻¹ =
      A₁⁻¹ - A₁⁻¹ * A₂ * (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ :=
  woodbury_inv_add_smul_mul hc hA₁ ((isUnit_add_smul_mul_iff A₂ A₄ hc hA₁).mp hM)

/-- Scaled Woodbury inverse formula written with an explicit inner scalar matrix `c • 1`. -/
theorem woodbury_inv_add_mul_smul_one_mul {A₁ : Matrix n n K} {A₂ : Matrix n k K}
    {A₄ : Matrix k n K} {c : K} (hc : c ≠ 0) (hA₁ : IsUnit A₁)
    (hC : IsUnit (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂)) :
    (A₁ + A₂ * (c • (1 : Matrix k k K)) * A₄)⁻¹ =
      A₁⁻¹ - A₁⁻¹ * A₂ * (c⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ := by
  have hmul : A₂ * (c • (1 : Matrix k k K)) * A₄ = c • (A₂ * A₄) := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmul]; exact woodbury_inv_add_smul_mul hc hA₁ hC

/-- **Cleared-denominator invertibility equivalence** over a field `K`: valid for all `μ : K`
(including `μ = 0`) and `d ≠ 0`. -/
theorem isUnit_add_div_smul_mul_iff {A₁ : Matrix n n K} (A₂ : Matrix n k K) (A₄ : Matrix k n K)
    {μ d : K} (hd : d ≠ 0) (hA₁ : IsUnit A₁) :
    IsUnit (A₁ + (μ / d) • (A₂ * A₄)) ↔
      IsUnit (d • (1 : Matrix k k K) + μ • (A₄ * A₁⁻¹ * A₂)) := by
  by_cases hμ : μ = 0
  · subst hμ; simp [hA₁, (isUnit_smul_iff_of_ne_zero hd 1).mpr isUnit_one]
  · rw [isUnit_add_smul_mul_iff A₂ A₄ (div_ne_zero hμ hd) hA₁,
      inv_div_smul_one_add A₂ A₄ hμ, isUnit_smul_iff_of_ne_zero (inv_ne_zero hμ)]

/-- **Cleared-denominator Woodbury inverse formula** over a field `K`: valid for all `μ : K`
(including `μ = 0`) and `d ≠ 0`. -/
theorem woodbury_inv_add_div_smul_mul {A₁ : Matrix n n K} {A₂ : Matrix n k K} {A₄ : Matrix k n K}
    {μ d : K} (hd : d ≠ 0) (hA₁ : IsUnit A₁)
    (hC : IsUnit (d • (1 : Matrix k k K) + μ • (A₄ * A₁⁻¹ * A₂))) :
    (A₁ + (μ / d) • (A₂ * A₄))⁻¹ =
      A₁⁻¹ - μ • (A₁⁻¹ * A₂ *
        (d • (1 : Matrix k k K) + μ • (A₄ * A₁⁻¹ * A₂))⁻¹ * A₄ * A₁⁻¹) := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have hscale := inv_div_smul_one_add (A₁ := A₁) A₂ A₄ (d := d) hμ
    have hC' : IsUnit ((μ / d)⁻¹ • (1 : Matrix k k K) + A₄ * A₁⁻¹ * A₂) := by
      rw [hscale, isUnit_smul_iff_of_ne_zero (inv_ne_zero hμ)]; exact hC
    rw [woodbury_inv_add_smul_mul (div_ne_zero hμ hd) hA₁ hC', hscale,
      inv_smul_of_ne_zero (inv_ne_zero hμ), inv_inv]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Cleared-denominator Woodbury inverse formula** assuming invertibility of
`A₁ + (μ / d) • (A₂ * A₄)`. -/
theorem woodbury_inv_add_div_smul_mul_of_isUnit {A₁ : Matrix n n K} {A₂ : Matrix n k K}
    {A₄ : Matrix k n K} {μ d : K} (hd : d ≠ 0) (hA₁ : IsUnit A₁)
    (hM : IsUnit (A₁ + (μ / d) • (A₂ * A₄))) :
    (A₁ + (μ / d) • (A₂ * A₄))⁻¹ =
      A₁⁻¹ - μ • (A₁⁻¹ * A₂ *
        (d • (1 : Matrix k k K) + μ • (A₄ * A₁⁻¹ * A₂))⁻¹ * A₄ * A₁⁻¹) :=
  woodbury_inv_add_div_smul_mul hd hA₁ ((isUnit_add_div_smul_mul_iff A₂ A₄ hd hA₁).mp hM)

end FieldScaled

section ShermanMorrison

/-- **Factored rank-one Matrix Determinant Lemma** over a commutative ring `R`:
for invertible `A`, `(A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))`. -/
theorem det_add_vecMulVec_eq_mul {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) (u v : n → R) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hdet := (isUnit_iff_isUnit_det A).mp hA
  rw [det_add_vecMulVec, nonsing_inv_apply A hdet, smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_add, mul_one, ← mul_assoc, hdet.mul_val_inv, one_mul]

/-- **Sherman–Morrison formula** over a commutative ring `R`, given `IsUnit (A + vecMulVec u v)`
(complementing `Matrix.inv_add_vecMulVec`). -/
theorem inv_add_vecMulVec_of_isUnit {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) {u v : n → R} (hM : IsUnit (A + vecMulVec u v)) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) :=
  inv_add_vecMulVec A hA u v ((isUnit_add_vecMulVec_iff A hA u v).mp hM)

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Sherman–Morrison invertibility equivalence** over a field `K`. -/
theorem sherman_morrison_isUnit_iff {A : Matrix n n K} (hA : IsUnit A) (u v : n → K) :
    IsUnit (A + vecMulVec u v) ↔ 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 := by
  rw [isUnit_add_vecMulVec_iff A hA u v, isUnit_iff_ne_zero]

/-- **Sherman–Morrison formula over a field `K`**, given `1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0`. -/
theorem sherman_morrison_inv {A : Matrix n n K} (hA : IsUnit A) {u v : n → K}
    (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  simpa only [Ring.inverse_eq_inv'] using inv_add_vecMulVec A hA u v (isUnit_iff_ne_zero.mpr hd)

/-- **Sherman–Morrison formula over a field `K`**, given `IsUnit (A + vecMulVec u v)`. -/
theorem sherman_morrison_inv_of_isUnit {A : Matrix n n K} (hA : IsUnit A) {u v : n → K}
    (hM : IsUnit (A + vecMulVec u v)) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) :=
  sherman_morrison_inv hA ((sherman_morrison_isUnit_iff hA u v).mp hM)

/-- Invertibility equivalence for `A + c • vecMulVec u v` over a field `K` (valid for all `c`). -/
theorem sherman_morrison_isUnit_add_smul_iff {A : Matrix n n K} (hA : IsUnit A) (c : K)
    (u v : n → K) :
    IsUnit (A + c • vecMulVec u v) ↔ 1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ u)) ≠ 0 := by
  have hsmul : c • vecMulVec u v = vecMulVec (c • u) v := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [hsmul, sherman_morrison_isUnit_iff hA, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- **Scalar-weighted Sherman–Morrison formula** over a field `K` (valid for all `c : K`,
including `c = 0`). -/
theorem sherman_morrison_inv_add_smul_vecMulVec {A : Matrix n n K} (hA : IsUnit A) (c : K)
    {u v : n → K} (hd : 1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ u)) ≠ 0) :
    (A + c • vecMulVec u v)⁻¹ =
      A⁻¹ - (c / (1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ u)))) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  have hsmul : c • vecMulVec u v = vecMulVec (c • u) v := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  have hd' : 1 + v ⬝ᵥ (A⁻¹ *ᵥ (c • u)) ≠ 0 := by
    simpa [mulVec_smul, dotProduct_smul, smul_eq_mul] using hd
  rw [hsmul, sherman_morrison_inv hA hd']
  congr 1; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, mulVec_smul, Pi.smul_apply,
    dotProduct_smul]
  ring

end ShermanMorrison

/-! ### 4. Hermitian positive-definite Woodbury and capacitance theory -/

section PosDefStarRing

variable {n k R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- Adding a positive-semidefinite congruence `Uᴴ * Q * U` preserves positive definiteness. -/
theorem PosDef.add_conjTranspose_mul_posSemidef_mul [Finite n] [Fintype k] {P : Matrix n n R}
    {Q : Matrix k k R} (hP : P.PosDef) (hQ : Q.PosSemidef) (U : Matrix k n R) :
    (P + Uᴴ * Q * U).PosDef :=
  hP.add_posSemidef (hQ.conjTranspose_mul_mul_same U)

/-- Adding a positive-semidefinite congruence `U * Q * Uᴴ` preserves positive definiteness. -/
theorem PosDef.add_mul_posSemidef_mul_conjTranspose [Finite n] [Fintype k] {P : Matrix n n R}
    {Q : Matrix k k R} (hP : P.PosDef) (hQ : Q.PosSemidef) (U : Matrix n k R) :
    (P + U * Q * Uᴴ).PosDef :=
  hP.add_posSemidef (hQ.mul_mul_conjTranspose_same U)

end PosDefStarRing

section PosDefField

variable {n k K : Type*} [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]

/-- If `P` and `Q` are positive definite, then `P + Uᴴ * Q * U` is positive definite. -/
theorem PosDef.woodbury_posDef [Finite n] [Fintype k] {P : Matrix n n K} {Q : Matrix k k K}
    (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n K) : (P + Uᴴ * Q * U).PosDef :=
  hP.add_conjTranspose_mul_posSemidef_mul hQ.posSemidef U

/-- If `P` and `Q` are positive definite, then `Q⁻¹ + U * P⁻¹ * Uᴴ` is positive definite. -/
theorem PosDef.woodbury_capacitance_posDef [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {P : Matrix n n K} {Q : Matrix k k K} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n K) :
    (Q⁻¹ + U * P⁻¹ * Uᴴ).PosDef :=
  hQ.inv.add_mul_posSemidef_mul_conjTranspose hP.inv.posSemidef U

/-- If `P` and `Q` are positive definite, then `P + Uᴴ * Q * U` is automatically invertible. -/
theorem PosDef.woodbury_isUnit [Fintype n] [Fintype k] [DecidableEq n]
    {P : Matrix n n K} {Q : Matrix k k K} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n K) :
    IsUnit (P + Uᴴ * Q * U) :=
  (hP.woodbury_posDef hQ U).isUnit

/-- If `P` and `Q` are positive definite, then `Q⁻¹ + U * P⁻¹ * Uᴴ` is automatically invertible. -/
theorem PosDef.woodbury_capacitance_isUnit [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {P : Matrix n n K} {Q : Matrix k k K} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n K) :
    IsUnit (Q⁻¹ + U * P⁻¹ * Uᴴ) :=
  (hP.woodbury_capacitance_posDef hQ U).isUnit

/-- **Hypothesis-free positive-definite Woodbury inversion**: if `P` and `Q` are positive
definite, `(P + Uᴴ * Q * U)⁻¹ = P⁻¹ - P⁻¹ * Uᴴ * (Q⁻¹ + U * P⁻¹ * Uᴴ)⁻¹ * U * P⁻¹`. -/
theorem PosDef.woodbury_inv_eq_sub [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {P : Matrix n n K} {Q : Matrix k k K} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n K) :
    (P + Uᴴ * Q * U)⁻¹ = P⁻¹ - P⁻¹ * Uᴴ * (Q⁻¹ + U * P⁻¹ * Uᴴ)⁻¹ * U * P⁻¹ :=
  Matrix.add_mul_mul_inv_eq_sub P Uᴴ Q U hP.isUnit hQ.isUnit (hP.woodbury_capacitance_isUnit hQ U)

/-- **Dual hypothesis-free positive-definite Woodbury inversion** for `P + U * Q * Uᴴ`. -/
theorem PosDef.woodbury_inv_eq_sub' [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {P : Matrix n n K} {Q : Matrix k k K} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix n k K) :
    (P + U * Q * Uᴴ)⁻¹ = P⁻¹ - P⁻¹ * U * (Q⁻¹ + Uᴴ * P⁻¹ * U)⁻¹ * Uᴴ * P⁻¹ :=
  Matrix.add_mul_mul_inv_eq_sub P U Q Uᴴ hP.isUnit hQ.isUnit
    (hQ.inv.add_conjTranspose_mul_posSemidef_mul hP.inv.posSemidef U).isUnit

/-- A positive-definite matrix plus a Hermitian rank-one outer product `vecMulVec u (star u)` is
positive definite over any star-ordered field. -/
theorem PosDef.add_vecMulVec_self_star [Finite n] [StarOrderedRing K] {P : Matrix n n K}
    (hP : P.PosDef) (u : n → K) : (P + vecMulVec u (star u)).PosDef :=
  have := Fintype.ofFinite n
  hP.add_posSemidef (posSemidef_vecMulVec_self_star u)

/-- **Hypothesis-free positive-definite Sherman–Morrison formula** over any star-ordered field. -/
theorem PosDef.inv_add_vecMulVec_self_star [Fintype n] [DecidableEq n] [StarOrderedRing K]
    {P : Matrix n n K} (hP : P.PosDef) (u : n → K) :
    (P + vecMulVec u (star u))⁻¹ =
      P⁻¹ - (1 + star u ⬝ᵥ (P⁻¹ *ᵥ u))⁻¹ • vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) :=
  sherman_morrison_inv_of_isUnit hP.isUnit (hP.add_vecMulVec_self_star u).isUnit

/-- **Positive-definite inverse difference**: over any partially ordered `*`-field `K`, if `B`
and `A - B` are positive definite, then `B⁻¹ - A⁻¹` is positive definite. -/
theorem PosDef.inv_sub_inv_posDef [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hB : B.PosDef) (hAB : (A - B).PosDef) : (B⁻¹ - A⁻¹).PosDef := by
  have hA_eq : A = B + (1 : Matrix n n K)ᴴ * (A - B) * 1 := by
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, add_sub_cancel]
  have hW := hB.woodbury_inv_eq_sub hAB (1 : Matrix n n K)
  rw [← hA_eq, conjTranspose_one] at hW
  simp only [Matrix.mul_one, Matrix.one_mul] at hW
  have hsub : B⁻¹ - A⁻¹ = (B⁻¹)ᴴ * ((A - B)⁻¹ + B⁻¹)⁻¹ * B⁻¹ := by
    rw [hW, sub_sub_cancel, hB.inv.isHermitian.eq]
  rw [hsub]
  exact (hAB.inv.add_posSemidef hB.inv.posSemidef).inv.conjTranspose_mul_mul_same
    hB.inv.mulVec_injective

/-- Over any partially ordered `*`-field `K`, if `A`, `B`, and `B⁻¹ - A⁻¹` are positive definite,
then `A - B` is positive definite. -/
theorem PosDef.sub_posDef_of_inv_sub_inv_posDef [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hA : A.PosDef) (hB : B.PosDef) (hC : (B⁻¹ - A⁻¹).PosDef) : (A - B).PosDef := by
  have h := hA.inv.inv_sub_inv_posDef hC
  let _ := hA.isUnit.invertible
  let _ := hB.isUnit.invertible
  simpa [inv_inv_of_invertible] using h

/-- For positive-definite matrices `A` and `B` over a partially ordered `*`-field `K`,
`B⁻¹ - A⁻¹` is positive definite if and only if `A - B` is positive definite. -/
theorem PosDef.sub_posDef_iff_inv_sub_inv_posDef [Fintype n] [DecidableEq n]
    {A B : Matrix n n K} (hA : A.PosDef) (hB : B.PosDef) :
    (B⁻¹ - A⁻¹).PosDef ↔ (A - B).PosDef :=
  ⟨hA.sub_posDef_of_inv_sub_inv_posDef hB, hB.inv_sub_inv_posDef⟩

/-- If `B` and `A - B` are positive definite, then `(B⁻¹ - A⁻¹)⁻¹ + A` is positive definite. -/
theorem PosDef.add_inv_sub_inv_posDef [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hB : B.PosDef) (hAB : (A - B).PosDef) : ((B⁻¹ - A⁻¹)⁻¹ + A).PosDef :=
  (hB.inv_sub_inv_posDef hAB).inv.add_posSemidef
    (by simpa only [add_sub_cancel] using (hB.add_posSemidef hAB.posSemidef).posSemidef)

/-- **Positive-definite Hua matrix inversion identity**: if `B` and `A - B` are positive definite,
then `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹`. -/
theorem PosDef.hua_inv_eq [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hB : B.PosDef) (hAB : (A - B).PosDef) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹ := by
  have hA : A.PosDef := by simpa only [add_sub_cancel] using hB.add_posSemidef hAB.posSemidef
  exact Matrix.hua_inv_eq hA.isUnit hB.isUnit hAB.isUnit

/-- **Factored positive-definite Hua matrix inversion identity**: if `B` and `A - B` are positive
definite, then `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹`. -/
theorem PosDef.hua_inv_eq' [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hB : B.PosDef) (hAB : (A - B).PosDef) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹ := by
  have hA : A.PosDef := by simpa only [add_sub_cancel] using hB.add_posSemidef hAB.posSemidef
  exact Matrix.hua_inv_eq' hA.isUnit hB.isUnit hAB.isUnit

omit [AddLeftMono K] in
/-- Factored positive-definite Hua matrix inversion identity assuming `A.PosDef`, `B.PosDef`,
and `(B⁻¹ - A⁻¹).PosDef`. -/
theorem PosDef.hua_inv_eq_of_inv_sub_inv' [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hA : A.PosDef) (hB : B.PosDef) (hC : (B⁻¹ - A⁻¹).PosDef) :
    ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = A⁻¹ * (A - B) * A⁻¹ :=
  Matrix.hua_inv_eq_of_isUnit_sub_inv' hA.isUnit hB.isUnit hC.isUnit

end PosDefField

section PosDefRCLike

open scoped ComplexOrder

private theorem ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private theorem ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

variable {n k 𝕜 : Type*} [RCLike 𝕜]

/-- **Capacitance positivity theorem** over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`): if `0 < d`,
`0 ≤ μ`, and `Ψ.PosSemidef`, then `((d : 𝕜) • 1 + (μ : 𝕜) • (U * Ψ * Uᴴ)).PosDef`. -/
theorem PosSemidef.posDef_smul_one_add_smul_mul_conjTranspose [Fintype n] [Finite k]
    [DecidableEq k] {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) {Ψ : Matrix n n 𝕜}
    (hΨ : Ψ.PosSemidef) (U : Matrix k n 𝕜) :
    ((d : 𝕜) • (1 : Matrix k k 𝕜) + (μ : 𝕜) • (U * Ψ * Uᴴ)).PosDef :=
  ((PosDef.one (n := k) (R := 𝕜)).smul (ofReal_pos_rclike hd)).add_posSemidef
    ((hΨ.mul_mul_conjTranspose_same U).smul (ofReal_nonneg_rclike hμ))

/-- **Capacitance invertibility theorem** over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`). -/
theorem PosSemidef.isUnit_smul_one_add_smul_mul_conjTranspose [Fintype n] [Fintype k]
    [DecidableEq k] {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) {Ψ : Matrix n n 𝕜}
    (hΨ : Ψ.PosSemidef) (U : Matrix k n 𝕜) :
    IsUnit ((d : 𝕜) • (1 : Matrix k k 𝕜) + (μ : 𝕜) • (U * Ψ * Uᴴ)) :=
  (hΨ.posDef_smul_one_add_smul_mul_conjTranspose hd hμ U).isUnit

/-- Adding `((μ / d : ℝ) : 𝕜) • (Uᴴ * U)` (`0 < d`, `0 ≤ μ`) preserves positive definiteness. -/
theorem PosDef.add_div_smul_conjTranspose_mul_self [Finite n] [Fintype k] {P : Matrix n n 𝕜}
    (hP : P.PosDef) {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (U : Matrix k n 𝕜) :
    (P + ((μ / d : ℝ) : 𝕜) • (Uᴴ * U)).PosDef :=
  have := Fintype.ofFinite n
  hP.add_posSemidef ((posSemidef_conjTranspose_mul_self U).smul
    (ofReal_nonneg_rclike (div_nonneg hμ hd.le)))

/-- Scaled capacitance positivity over `[RCLike 𝕜]`: if `P.PosDef`, `0 < d`, and `0 ≤ μ`, then
`(d : 𝕜) • 1 + (μ : 𝕜) • (U * P⁻¹ * Uᴴ)` is positive definite. -/
theorem PosDef.capacitance_smul_one_add_smul_posDef [Fintype n] [Finite k] [DecidableEq n]
    [DecidableEq k] {P : Matrix n n 𝕜} (hP : P.PosDef) {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ)
    (U : Matrix k n 𝕜) :
    ((d : 𝕜) • (1 : Matrix k k 𝕜) + (μ : 𝕜) • (U * P⁻¹ * Uᴴ)).PosDef :=
  hP.inv.posSemidef.posDef_smul_one_add_smul_mul_conjTranspose hd hμ U

/-- **Scaled positive-definite Tikhonov / super-resolution Woodbury formula** over `[RCLike 𝕜]`
(covering both `ℝ` and `ℂ`), valid for all `0 < d` and `0 ≤ μ` with zero extra `IsUnit`
assumptions. -/
theorem PosDef.woodbury_inv_add_div_smul_conjTranspose_mul_self [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {P : Matrix n n 𝕜} (hP : P.PosDef) {d μ : ℝ}
    (hd : 0 < d) (hμ : 0 ≤ μ) (U : Matrix k n 𝕜) :
    (P + ((μ / d : ℝ) : 𝕜) • (Uᴴ * U))⁻¹ =
      P⁻¹ - (μ : 𝕜) • (P⁻¹ * Uᴴ *
        ((d : 𝕜) • (1 : Matrix k k 𝕜) + (μ : 𝕜) • (U * P⁻¹ * Uᴴ))⁻¹ * U * P⁻¹) := by
  have hdK : (d : 𝕜) ≠ 0 := by simpa [map_eq_zero] using hd.ne'
  have hdiv : ((μ / d : ℝ) : 𝕜) = (μ : 𝕜) / (d : 𝕜) := by
    rw [eq_div_iff hdK, ← RCLike.ofReal_mul, div_mul_cancel₀ μ hd.ne']
  rw [hdiv]
  exact woodbury_inv_add_div_smul_mul hdK hP.isUnit
    (hP.capacitance_smul_one_add_smul_posDef hd hμ U).isUnit

/-- Dual scaled positive-definiteness for `P + ((μ / d : ℝ) : 𝕜) • (U * Uᴴ)` over `[RCLike 𝕜]`. -/
theorem PosDef.add_div_smul_self_mul_conjTranspose [Finite n] [Fintype k] {P : Matrix n n 𝕜}
    (hP : P.PosDef) {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (U : Matrix n k 𝕜) :
    (P + ((μ / d : ℝ) : 𝕜) • (U * Uᴴ)).PosDef := by
  simpa only [conjTranspose_conjTranspose] using
    hP.add_div_smul_conjTranspose_mul_self hd hμ Uᴴ

/-- Dual scaled positive-definite Woodbury formula for `P + ((μ / d : ℝ) : 𝕜) • (U * Uᴴ)` over
`[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), valid for all `0 < d` and `0 ≤ μ`. -/
theorem PosDef.woodbury_inv_add_div_smul_self_mul_conjTranspose [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {P : Matrix n n 𝕜} (hP : P.PosDef) {d μ : ℝ}
    (hd : 0 < d) (hμ : 0 ≤ μ) (U : Matrix n k 𝕜) :
    (P + ((μ / d : ℝ) : 𝕜) • (U * Uᴴ))⁻¹ =
      P⁻¹ - (μ : 𝕜) • (P⁻¹ * U *
        ((d : 𝕜) • (1 : Matrix k k 𝕜) + (μ : 𝕜) • (Uᴴ * P⁻¹ * U))⁻¹ * Uᴴ * P⁻¹) := by
  simpa only [conjTranspose_conjTranspose] using
    hP.woodbury_inv_add_div_smul_conjTranspose_mul_self hd hμ Uᴴ

end PosDefRCLike

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ComplexOrder

/-- **Concrete `2 × 2` real positive-definite Woodbury witness**: `P = diag(2, 4)`, `U = [1, 2]`,
`d = 2`, `μ = 1` over `ℝ` gives `P + (1/2) • (Uᴴ * U) = [[5/2, 1], [1, 6]]`, capacitance `[7/2]`,
and exact inverse `[[3/7, -1/14], [-1/14, 5/28]]`. -/
theorem exists_woodbury_real_posDef_witness :
    Nontrivial (Fin 2) ∧
      let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
      let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
      P.PosDef ∧
        (P + (1 / 2 : ℝ) • (Uᴴ * U)).PosDef ∧
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • (U * P⁻¹ * Uᴴ)) =
          Matrix.of ![![(7 / 2 : ℝ)]] ∧
        (P + (1 / 2 : ℝ) • (Uᴴ * U))⁻¹ =
          Matrix.of ![![(3 / 7 : ℝ), -(1 / 14 : ℝ)], ![-(1 / 14 : ℝ), (5 / 28 : ℝ)]] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
  set U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPinv : P⁻¹ = diagonal ![1 / 2, 1 / 4] := inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hCap : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • (U * P⁻¹ * Uᴴ) =
      Matrix.of ![![(7 / 2 : ℝ)]] := by
    rw [hPinv]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, diagonal_apply, Fin.sum_univ_two, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
    norm_num
  have hCapInv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • (U * P⁻¹ * Uᴴ))⁻¹ =
      Matrix.of ![![(2 / 7 : ℝ)]] := by
    rw [hCap]; apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hM : (P + (1 / 2 : ℝ) • (Uᴴ * U)).PosDef := by
    simpa [RCLike.ofReal_real_eq_id] using
      hP.add_div_smul_conjTranspose_mul_self (d := (2 : ℝ)) (μ := (1 : ℝ))
        (by norm_num) (by norm_num) U
  have hW : (P + (1 / 2 : ℝ) • (Uᴴ * U))⁻¹ =
      P⁻¹ - (1 : ℝ) • (P⁻¹ * Uᴴ *
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • (U * P⁻¹ * Uᴴ))⁻¹ * U * P⁻¹) := by
    simpa [RCLike.ofReal_real_eq_id] using
      hP.woodbury_inv_add_div_smul_conjTranspose_mul_self (d := (2 : ℝ)) (μ := (1 : ℝ))
        (by norm_num) (by norm_num) U
  refine ⟨hP, hM, hCap, ?_⟩
  rw [hW, hCapInv, hPinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul] <;> norm_num

/-- **Concrete `2 × 2` complex Hermitian positive-definite Woodbury witness**: `P = diag(2, 2)`,
`U = [1, i]`, `d = 2`, `μ = 2` over `ℂ` yields the genuinely non-real Hermitian positive-definite
matrix `[[3, i], [-i, 3]]`, real capacitance `[4]`, and inverse
`[[3/8, -i/8], [i/8, 3/8]]`. -/
theorem exists_woodbury_complex_posDef_witness :
    Nontrivial (Fin 2) ∧
      let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 2]
      let U : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, Complex.I]]
      P.PosDef ∧
        (P + ((2 / 2 : ℝ) : ℂ) • (Uᴴ * U)).PosDef ∧
        ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + ((2 : ℝ) : ℂ) • (U * P⁻¹ * Uᴴ) =
          Matrix.of ![![(4 : ℂ)]] ∧
        (P + ((2 / 2 : ℝ) : ℂ) • (Uᴴ * U))⁻¹ =
          Matrix.of ![![(3 / 8 : ℂ), -(Complex.I / 8)], ![Complex.I / 8, (3 / 8 : ℂ)]] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 2]
  set U : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, Complex.I]]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by rw [RCLike.pos_iff]; fin_cases i <;> simp
  have hPinv : P⁻¹ = diagonal ![1 / 2, 1 / 2] := inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hCap : ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + ((2 : ℝ) : ℂ) • (U * P⁻¹ * Uᴴ) =
      Matrix.of ![![(4 : ℂ)]] := by
    rw [hPinv]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, diagonal_apply, Fin.sum_univ_two, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.star_def,
      Complex.ofReal_ofNat]
    norm_num; ring_nf; norm_num [Complex.I_sq]
  have hCapInv :
      (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + ((2 : ℝ) : ℂ) • (U * P⁻¹ * Uᴴ))⁻¹ =
        Matrix.of ![![(1 / 4 : ℂ)]] := by
    rw [hCap]; apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hM : (P + ((2 / 2 : ℝ) : ℂ) • (Uᴴ * U)).PosDef :=
    hP.add_div_smul_conjTranspose_mul_self (d := (2 : ℝ)) (μ := (2 : ℝ))
      (by norm_num) (by norm_num) U
  have hW : (P + ((2 / 2 : ℝ) : ℂ) • (Uᴴ * U))⁻¹ =
      P⁻¹ - ((2 : ℝ) : ℂ) • (P⁻¹ * Uᴴ *
        (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          ((2 : ℝ) : ℂ) • (U * P⁻¹ * Uᴴ))⁻¹ * U * P⁻¹) :=
    hP.woodbury_inv_add_div_smul_conjTranspose_mul_self (d := (2 : ℝ)) (μ := (2 : ℝ))
      (by norm_num) (by norm_num) U
  refine ⟨hP, hM, hCap, ?_⟩
  rw [hW, hCapInv, hPinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.star_def,
      Complex.ofReal_ofNat]
  · norm_num
  · norm_num; ring
  · norm_num; ring
  · norm_num; ring_nf; norm_num [Complex.I_sq]

/-- **Sharpness counterexample refuting the literal `+` sign in Woodbury** over any field `K` with
`(2 : K) ≠ 0`: on `Fin 1`, `A₁ = A₂ = A₃ = A₄ = 1` gives `2⁻¹ ≠ 1 + 2⁻¹`. -/
theorem exists_woodbury_literal_plus_counterexample_of_two_ne_zero (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    ∃ A₁ A₂ A₃ A₄ : Matrix (Fin 1) (Fin 1) K,
      IsUnit A₁ ∧ IsUnit A₃ ∧ IsUnit (A₁ + A₂ * A₃ * A₄) ∧
        IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) ∧
        (A₁ + A₂ * A₃ * A₄)⁻¹ ≠
          A₁⁻¹ + A₁⁻¹ * A₂ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ := by
  have htwo : (1 : Matrix (Fin 1) (Fin 1) K) + 1 = (2 : K) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [one_add_one_eq_two]
  have htwoU : IsUnit ((2 : K) • (1 : Matrix (Fin 1) (Fin 1) K)) :=
    ⟨⟨(2 : K) • 1, (2 : K)⁻¹ • 1, by simp [smul_smul, h2], by simp [smul_smul, h2]⟩, rfl⟩
  have htwoInv : ((2 : K) • (1 : Matrix (Fin 1) (Fin 1) K))⁻¹ = (2 : K)⁻¹ • 1 :=
    inv_eq_right_inv (by simp [smul_smul, h2])
  refine ⟨1, 1, 1, 1, isUnit_one, isUnit_one, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_one, htwo] using htwoU
  · simpa only [inv_one, Matrix.mul_one, htwo] using htwoU
  · simp only [inv_one, Matrix.mul_one, Matrix.one_mul, htwo, htwoInv]
    intro heq
    have h00 := congrFun₂ heq 0 0
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    have h01 : (0 : K) = 1 := by
      have := congrArg (· - (2 : K)⁻¹) h00
      simp [add_sub_cancel_right] at this
    exact zero_ne_one h01

/-- Concrete real counterexample on `Fin 1` refuting the literal `+` sign in Woodbury
(`A₁ = A₂ = A₃ = A₄ = 1`, where `1/2 ≠ 3/2`). -/
theorem exists_woodbury_literal_plus_counterexample :
    ∃ A₁ A₂ A₃ A₄ : Matrix (Fin 1) (Fin 1) ℝ,
      IsUnit A₁ ∧ IsUnit A₃ ∧ IsUnit (A₁ + A₂ * A₃ * A₄) ∧
        IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) ∧
        (A₁ + A₂ * A₃ * A₄)⁻¹ ≠
          A₁⁻¹ + A₁⁻¹ * A₂ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹ :=
  exists_woodbury_literal_plus_counterexample_of_two_ne_zero ℝ (by norm_num)

/-- **Sharpness counterexample showing singular capacitance** over any nontrivial commutative ring
`R`: on `Fin 1`, `A₁ = 1, A₂ = 1, A₃ = -1, A₄ = 1` has `A₁` and `A₃` invertible, yet
`A₃⁻¹ + A₄ * A₁⁻¹ * A₂ = 0` and `A₁ + A₂ * A₃ * A₄ = 0` are both singular. -/
theorem exists_woodbury_singular_capacitance_counterexample (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ A₁ A₂ A₃ A₄ : Matrix (Fin 1) (Fin 1) R,
      IsUnit A₁ ∧ IsUnit A₃ ∧
        A₃⁻¹ + A₄ * A₁⁻¹ * A₂ = 0 ∧ ¬ IsUnit (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) ∧
        A₁ + A₂ * A₃ * A₄ = 0 ∧ ¬ IsUnit (A₁ + A₂ * A₃ * A₄) ∧
        (A₁ + A₂ * A₃ * A₄) *
          (A₁⁻¹ - A₁⁻¹ * A₂ * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂)⁻¹ * A₄ * A₁⁻¹) ≠ 1 := by
  have hnegInv : (-1 : Matrix (Fin 1) (Fin 1) R)⁻¹ = -1 := inv_eq_right_inv (by simp)
  have hzero_ne_one : (0 : Matrix (Fin 1) (Fin 1) R) ≠ 1 :=
    fun h ↦ zero_ne_one (congrFun₂ h 0 0)
  refine ⟨1, 1, -1, 1, isUnit_one, isUnit_one.neg, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hnegInv]
  · simp [hnegInv]
  · simp
  · simp
  · simp [hzero_ne_one]

/-- **Concrete `2 × 2` real positive-definite Hua witness**: `A = [[4, 1], [1, 2]]` and
`B = diag(2, 1)` satisfy `B.PosDef` and `(A - B).PosDef`, giving
`(B⁻¹ - A⁻¹)⁻¹ = [[6, -2], [-2, 3]]` and `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = (1/49) [[5, 1], [1, 10]]`. -/
theorem exists_hua_real_posDef_witness :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 2]]
      let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
      B.PosDef ∧
        (A - B).PosDef ∧
        (B⁻¹ - A⁻¹).PosDef ∧
        ((B⁻¹ - A⁻¹)⁻¹ + A).PosDef ∧
        ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ =
          Matrix.of ![![(5 / 49 : ℝ), (1 / 49 : ℝ)], ![(1 / 49 : ℝ), (10 / 49 : ℝ)]] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 2]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAB : (A - B).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    · simp only [star_trivial, dotProduct_mulVec]
      have hquad : (x ᵥ* (A - B)) ⬝ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 := by
        simp only [dotProduct, vecMul, Fin.sum_univ_two, Matrix.sub_apply, A, B, Matrix.of_apply,
          diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        norm_num; ring
      rw [hquad]
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hAinv : A⁻¹ = Matrix.of ![![(2 / 7 : ℝ), -(1 / 7 : ℝ)], ![-(1 / 7 : ℝ), (4 / 7 : ℝ)]] :=
    inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, A] <;> norm_num
  have hHua := hB.hua_inv_eq' hAB
  refine ⟨hB, hAB, hB.inv_sub_inv_posDef hAB, hB.add_inv_sub_inv_posDef hAB, ?_⟩
  rw [hHua, hAinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, A, B, Matrix.of_apply,
      diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- **Sharpness counterexample showing singular difference in Hua's identity**: over any nontrivial
commutative ring `R`, on `Fin 1`, `A = 1` and `B = 1` are units, yet `A - B = 0` and `B⁻¹ - A⁻¹ = 0`
are singular and `((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ = 1 ≠ 0 = A⁻¹ * (A - B) * A⁻¹`. -/
theorem exists_hua_singular_difference_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 1) (Fin 1) R,
      IsUnit A ∧ IsUnit B ∧
        A - B = 0 ∧ ¬ IsUnit (A - B) ∧
        B⁻¹ - A⁻¹ = 0 ∧ ¬ IsUnit (B⁻¹ - A⁻¹) ∧
        ((B⁻¹ - A⁻¹)⁻¹ + A)⁻¹ ≠ A⁻¹ * (A - B) * A⁻¹ := by
  have hone_ne_zero : (1 : Matrix (Fin 1) (Fin 1) R) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun₂ h 0 0)
  refine ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp, by simp, by simp, ?_⟩
  simp [hone_ne_zero]

end Witnesses

end Matrix
