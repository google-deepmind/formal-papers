/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import PaperLib.Algebra.NonAssociative.NearlyAssociative.Basic

import Mathlib.Tactic.TFAE

/-!
# Invariant Bilinear Forms and Quadratic Nearly Associative Algebras

A bilinear form `B` on a nonassociative algebra `A` over a commutative semiring `R` is *invariant*
(or *associative*) if `B (x * y) z = B x (y * z)` for all `x, y, z : A`, and makes `A` a
*quadratic algebra* if `B` is symmetric, nondegenerate, and invariant.

This module develops invariant bilinear forms and quadratic nearly associative algebras:

1. `LinearMap.BilinForm.IsInvariant` and its closure under zero, addition, negation, and scalar
   multiplication, together with cyclic invariance `B (x * y) z = B y (z * x)` for symmetric
   invariant forms (`LinearMap.BilinForm.IsInvariant.symm_mul_comm`).
2. Equivalence of `NearlyAssociative.IsRAlgebra`, `NearlyAssociative.IsLAlgebra`,
   `NearlyAssociative.IsLRAlgebra`, and `NearlyAssociative.IsNearlyAssociative` in any quadratic
   algebra over an arbitrary commutative ring without finite-dimensionality assumptions
   (`NearlyAssociative.quadratic_r_l_lr_na_tfae`).
3. `NearlyAssociative.HyperbolicSixAlg`: a six-dimensional nonassociative, noncommutative
   quadratic nearly associative and `LR`-algebra over `ℚ` equipped with a split hyperbolic
   invariant bilinear form.

## Main definitions

- `LinearMap.BilinForm.IsInvariant`: invariance (`B (x * y) z = B x (y * z)`) of bilinear forms on
  magmas with module structure.
- `NearlyAssociative.IsQuadratic`: symmetric, nondegenerate, invariant bilinear forms.
- `NearlyAssociative.HyperbolicSixAlg`, `NearlyAssociative.HyperbolicSixAlg.mulOp`,
  `NearlyAssociative.HyperbolicSixAlg.quadForm`: concrete six-dimensional hyperbolic quadratic
  nearly associative algebra over `ℚ` with its split hyperbolic invariant bilinear form.

## Main results

- `LinearMap.BilinForm.IsInvariant.zero`, `LinearMap.BilinForm.IsInvariant.add`,
  `LinearMap.BilinForm.IsInvariant.neg`, `LinearMap.BilinForm.IsInvariant.smul`,
  `LinearMap.BilinForm.IsInvariant.symm_mul_comm`: algebraic closure and cyclic invariance.
- `NearlyAssociative.quadratic_isLAlgebra_iff_isRAlgebra`,
  `NearlyAssociative.quadratic_isNearlyAssociative_iff_isLAlgebra`,
  `NearlyAssociative.quadratic_isNearlyAssociative_iff_isRAlgebra`,
  `NearlyAssociative.quadratic_isNearlyAssociative_iff_isLRAlgebra`,
  `NearlyAssociative.quadratic_r_l_lr_na_tfae`: equivalence of one-sided commutativity,
  bicommutativity, and near associativity on quadratic algebras over any commutative ring.
- `NearlyAssociative.HyperbolicSixAlg.isQuadratic_quadForm`,
  `NearlyAssociative.HyperbolicSixAlg.nonassoc_and_noncomm`: verification that `quadForm` is
  quadratic on `HyperbolicSixAlg` and that `HyperbolicSixAlg` is neither associative nor
  commutative.

## References

- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics **22**,
  Academic Press, New York, 1966.
- K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov, *Rings That Are Nearly
  Associative*, Pure and Applied Mathematics **104**, Academic Press, New York, 1982.
- S. Okubo, *Introduction to Octonion and Other Non-Associative Algebras in Physics*, Cambridge
  University Press, 1995, `doi:10.1017/cbo9780511524479`.
- D. Burde, K. Dekimpe, and S. Deschamps, *LR-algebras*, Contemporary Mathematics, American
  Mathematical Society, 2009, `doi:10.1090/conm/491/09612`.
* Elisabete Barreiro, Saïd Benayadi, Carla Rizzo, *Bialgebra theory for nearly associative
  algebras and LR-algebras: Equivalence, characterization, and LR-Yang-Baxter equation*,
  arXiv:2409.00390 (2024) (source licensed under CC BY 4.0).

## Tags

nonassociative algebra, nearly associative algebra, invariant bilinear form, quadratic algebra,
LR-algebra
-/

public section

/-! ### 1. Invariant bilinear forms -/

namespace LinearMap.BilinForm

section Semiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Mul A]

/-- A bilinear form `B` on an `R`-module `A` equipped with a multiplication is *invariant* if
`B (x * y) z = B x (y * z)` for all `x, y, z : A`. -/
def IsInvariant (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B (x * y) z = B x (y * z)

/-- Unapplied propositional equality for `LinearMap.BilinForm.IsInvariant`. -/
theorem isInvariant_def (B : LinearMap.BilinForm R A) :
    B.IsInvariant = ∀ x y z : A, B (x * y) z = B x (y * z) := by
  rfl

/-- Characterization of `LinearMap.BilinForm.IsInvariant` by `B (x * y) z = B x (y * z)`. -/
theorem isInvariant_iff (B : LinearMap.BilinForm R A) :
    B.IsInvariant ↔ ∀ x y z : A, B (x * y) z = B x (y * z) := Iff.rfl

/-- The zero bilinear form is invariant. -/
theorem IsInvariant.zero : (0 : LinearMap.BilinForm R A).IsInvariant :=
  fun _ _ _ ↦ rfl

/-- The sum of two invariant bilinear forms is invariant. -/
protected theorem IsInvariant.add {B₁ B₂ : LinearMap.BilinForm R A}
    (hB₁ : B₁.IsInvariant) (hB₂ : B₂.IsInvariant) :
    (B₁ + B₂).IsInvariant :=
  fun x y z ↦ by simp only [add_apply, hB₁ x y z, hB₂ x y z]

/-- Scalar multiples of an invariant bilinear form are invariant. -/
protected theorem IsInvariant.smul {α : Type*} [Monoid α] [DistribMulAction α R]
    [SMulCommClass R α R] (a : α) {B : LinearMap.BilinForm R A} (hB : B.IsInvariant) :
    (a • B).IsInvariant :=
  fun x y z ↦ by simp [hB x y z]

/-- A symmetric invariant bilinear form satisfies `B (x * y) z = B y (z * x)` (and cyclic
invariance `B (x * y) z = B (y * z) x`) for all `x, y, z : A`. -/
theorem IsInvariant.symm_mul_comm {B : LinearMap.BilinForm R A}
    (hB : B.IsInvariant) (hsym : B.IsSymm) (x y z : A) :
    B (x * y) z = B y (z * x) :=
  calc B (x * y) z = B x (y * z) := hB x y z
    _ = B (y * z) x := hsym.eq x (y * z)
    _ = B y (z * x) := hB y z x

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A] [Mul A]

/-- The negation of an invariant bilinear form is invariant. -/
protected theorem IsInvariant.neg {B : LinearMap.BilinForm R A} (hB : B.IsInvariant) :
    (-B).IsInvariant :=
  fun x y z ↦ by simp [hB x y z]

end Ring

end LinearMap.BilinForm

/-! ### 2. Quadratic algebras and equivalence of `R`-, `L`-, `LR`-, and nearly associative laws -/

namespace NearlyAssociative

section QuadraticDefs

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Mul A]

/-- A bilinear form `B` makes `A` a *quadratic algebra* if `B` is symmetric, nondegenerate, and
invariant (`B (x * y) z = B x (y * z)`). -/
def IsQuadratic (B : LinearMap.BilinForm R A) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ B.IsInvariant

/-- Unapplied propositional equality for `NearlyAssociative.IsQuadratic`. -/
theorem isQuadratic_def (B : LinearMap.BilinForm R A) :
    IsQuadratic B = (B.IsSymm ∧ B.Nondegenerate ∧ B.IsInvariant) := by
  rfl

/-- Characterization of `NearlyAssociative.IsQuadratic` as symmetry, nondegeneracy, and
invariance. -/
theorem isQuadratic_iff (B : LinearMap.BilinForm R A) :
    IsQuadratic B ↔ B.IsSymm ∧ B.Nondegenerate ∧ B.IsInvariant := Iff.rfl

/-- Symmetry extracted from `NearlyAssociative.IsQuadratic`. -/
theorem IsQuadratic.isSymm {B : LinearMap.BilinForm R A} (hB : IsQuadratic B) :
    B.IsSymm := hB.1

/-- Nondegeneracy extracted from `NearlyAssociative.IsQuadratic`. -/
theorem IsQuadratic.nondegenerate {B : LinearMap.BilinForm R A} (hB : IsQuadratic B) :
    B.Nondegenerate := hB.2.1

/-- Invariance extracted from `NearlyAssociative.IsQuadratic`. -/
theorem IsQuadratic.isInvariant {B : LinearMap.BilinForm R A} (hB : IsQuadratic B) :
    B.IsInvariant := hB.2.2

end QuadraticDefs

section QuadraticEquiv

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Mul A]
  {B : LinearMap.BilinForm R A}

/-- In any quadratic `R`-algebra `(A, B)`, left-commutativity (`IsLAlgebra A`) and
right-commutativity (`IsRAlgebra A`) are equivalent without finite-dimensionality assumptions. -/
theorem quadratic_isLAlgebra_iff_isRAlgebra (hB : IsQuadratic B) :
    IsLAlgebra A ↔ IsRAlgebra A := by
  rw [isLAlgebra_iff, isRAlgebra_iff]
  have hdiff (x y z t : A) :
      B (x * y * z - x * z * y) t = B x (y * (z * t) - z * (y * t)) := by
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      hB.isInvariant (x * y) z t, hB.isInvariant x y (z * t),
      hB.isInvariant (x * z) y t, hB.isInvariant x z (y * t)]
  refine ⟨fun hl x y z ↦ sub_eq_zero.mp (hB.nondegenerate.1 _ fun t ↦ ?_),
    fun hr y z t ↦ sub_eq_zero.mp (hB.nondegenerate.2 _ fun x ↦ ?_)⟩
  · rw [hdiff, hl y z t, sub_self, LinearMap.BilinForm.zero_right]
  · rw [← hdiff, hr x y z, sub_self, LinearMap.BilinForm.zero_left]

/-- In any quadratic `R`-algebra `(A, B)`, near associativity (`IsNearlyAssociative A`) is
equivalent to left-commutativity (`IsLAlgebra A`). -/
theorem quadratic_isNearlyAssociative_iff_isLAlgebra (hB : IsQuadratic B) :
    IsNearlyAssociative A ↔ IsLAlgebra A := by
  rw [isNearlyAssociative_iff, isLAlgebra_iff]
  refine ⟨fun hna x y z ↦ sub_eq_zero.mp (hB.nondegenerate.1 _ fun t ↦ ?_),
    fun hl x y z ↦ sub_eq_zero.mp (hB.nondegenerate.1 _ fun t ↦ ?_)⟩
  · rw [LinearMap.BilinForm.sub_left, sub_eq_zero]
    calc B (x * (y * z)) t = B x (y * z * t) := hB.isInvariant x (y * z) t
      _ = B x (z * (t * y)) := by rw [hna y z t]
      _ = B (x * z) (t * y) := (hB.isInvariant x z (t * y)).symm
      _ = B (y * (x * z)) t := (hB.isInvariant.symm_mul_comm hB.isSymm y (x * z) t).symm
  · rw [LinearMap.BilinForm.sub_left, sub_eq_zero]
    calc B (x * y * z) t = B z (t * (x * y)) :=
          hB.isInvariant.symm_mul_comm hB.isSymm (x * y) z t
      _ = B z (x * (t * y)) := by rw [hl t x y]
      _ = B (z * x) (t * y) := (hB.isInvariant z x (t * y)).symm
      _ = B (y * (z * x)) t := (hB.isInvariant.symm_mul_comm hB.isSymm y (z * x) t).symm

/-- In any quadratic `R`-algebra `(A, B)`, near associativity (`IsNearlyAssociative A`) is
equivalent to right-commutativity (`IsRAlgebra A`). -/
theorem quadratic_isNearlyAssociative_iff_isRAlgebra (hB : IsQuadratic B) :
    IsNearlyAssociative A ↔ IsRAlgebra A :=
  (quadratic_isNearlyAssociative_iff_isLAlgebra hB).trans
    (quadratic_isLAlgebra_iff_isRAlgebra hB)

/-- In any quadratic `R`-algebra `(A, B)`, near associativity (`IsNearlyAssociative A`) is
equivalent to bicommutativity (`IsLRAlgebra A`). -/
theorem quadratic_isNearlyAssociative_iff_isLRAlgebra (hB : IsQuadratic B) :
    IsNearlyAssociative A ↔ IsLRAlgebra A := by
  rw [isLRAlgebra_iff, quadratic_isNearlyAssociative_iff_isLAlgebra hB]
  exact ⟨fun hl ↦ ⟨hl, (quadratic_isLAlgebra_iff_isRAlgebra hB).mp hl⟩, fun h ↦ h.1⟩

/-- In any quadratic `R`-algebra `(A, B)`, `IsRAlgebra A`, `IsLAlgebra A`, `IsLRAlgebra A`, and
`IsNearlyAssociative A` are pairwise equivalent. -/
theorem quadratic_r_l_lr_na_tfae (hB : IsQuadratic B) :
    List.TFAE [IsRAlgebra A, IsLAlgebra A, IsLRAlgebra A, IsNearlyAssociative A] := by
  tfae_have 1 ↔ 2 := (quadratic_isLAlgebra_iff_isRAlgebra hB).symm
  tfae_have 2 ↔ 4 := (quadratic_isNearlyAssociative_iff_isLAlgebra hB).symm
  tfae_have 3 ↔ 4 := (quadratic_isNearlyAssociative_iff_isLRAlgebra hB).symm
  tfae_finish

end QuadraticEquiv

/-! ### 3. Concrete six-dimensional hyperbolic quadratic nearly associative algebra over `ℚ` -/

/-- Six-dimensional nonassociative, noncommutative quadratic nearly associative algebra over `ℚ`
with basis products `e₀ e₁ = e₂`, `e₁ e₀ = e₃`, `e₁ e₃ = e₂ e₁ = e₄`, `e₀ e₂ = e₃ e₀ = e₅` and
split hyperbolic invariant bilinear pairing `(e₀ ↔ e₄, e₁ ↔ e₅, e₂ ↔ e₃)`. -/
@[expose] def HyperbolicSixAlg : Type := Fin 6 → ℚ

namespace HyperbolicSixAlg

/-- Additive commutative group structure on `HyperbolicSixAlg`. -/
instance instAddCommGroup : AddCommGroup HyperbolicSixAlg :=
  inferInstanceAs (AddCommGroup (Fin 6 → ℚ))

/-- `ℚ`-module structure on `HyperbolicSixAlg`. -/
instance instModule : Module ℚ HyperbolicSixAlg :=
  inferInstanceAs (Module ℚ (Fin 6 → ℚ))

/-- `HyperbolicSixAlg` is nontrivial. -/
instance instNontrivial : Nontrivial HyperbolicSixAlg :=
  inferInstanceAs (Nontrivial (Fin 6 → ℚ))

/-- Bilinear multiplication on `HyperbolicSixAlg`:
`e₀ e₁ = e₂`, `e₁ e₀ = e₃`, `e₁ e₃ = e₂ e₁ = e₄`, and `e₀ e₂ = e₃ e₀ = e₅`. -/
@[expose] def mulOp (x y : HyperbolicSixAlg) : HyperbolicSixAlg
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 1
  | 3 => x 1 * y 0
  | 4 => x 1 * y 3 + x 2 * y 1
  | 5 => x 0 * y 2 + x 3 * y 0

/-- Multiplication instance on `HyperbolicSixAlg`. -/
instance instMul : Mul HyperbolicSixAlg := ⟨mulOp⟩

@[simp] private lemma zero_apply (i : Fin 6) : (0 : HyperbolicSixAlg) i = 0 := rfl

@[simp] private lemma add_apply (x y : HyperbolicSixAlg) (i : Fin 6) :
    (x + y) i = x i + y i := rfl

@[simp] private lemma sub_apply (x y : HyperbolicSixAlg) (i : Fin 6) :
    (x - y) i = x i - y i := rfl

@[simp] private lemma smul_apply (r : ℚ) (x : HyperbolicSixAlg) (i : Fin 6) :
    (r • x) i = r * x i := rfl

@[simp] private lemma mul_apply (x y : HyperbolicSixAlg) (i : Fin 6) :
    (x * y) i = mulOp x y i := rfl

/-- Non-unital nonassociative ring structure on `HyperbolicSixAlg`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing HyperbolicSixAlg where
  __ := instAddCommGroup
  __ := instMul
  zero_mul x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- Left scalar tower compatibility on `HyperbolicSixAlg`. -/
instance instIsScalarTower : IsScalarTower ℚ HyperbolicSixAlg HyperbolicSixAlg where
  smul_assoc r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- Right scalar commutativity on `HyperbolicSixAlg`. -/
instance instSMulCommClass : SMulCommClass ℚ HyperbolicSixAlg HyperbolicSixAlg where
  smul_comm r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- `HyperbolicSixAlg` is nearly associative. -/
instance instIsNearlyAssociative : IsNearlyAssociative HyperbolicSixAlg where
  nearly_assoc x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- Split hyperbolic symmetric nondegenerate invariant bilinear form on `HyperbolicSixAlg`. -/
def quadForm : LinearMap.BilinForm ℚ HyperbolicSixAlg :=
  LinearMap.mk₂ ℚ
    (fun x y : HyperbolicSixAlg ↦
      x 0 * y 4 + x 4 * y 0 + x 1 * y 5 + x 5 * y 1 + x 2 * y 3 + x 3 * y 2)
    (fun x₁ x₂ y ↦ by simp only [add_apply]; ring)
    (fun c x y ↦ by simp only [smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [add_apply]; ring)
    (fun c x y ↦ by simp only [smul_apply, smul_eq_mul]; ring)

/-- Coordinate evaluation of `HyperbolicSixAlg.quadForm`. -/
@[simp, grind =] theorem quadForm_apply (x y : HyperbolicSixAlg) :
    quadForm x y = x 0 * y 4 + x 4 * y 0 + x 1 * y 5 + x 5 * y 1 + x 2 * y 3 + x 3 * y 2 := by
  rfl

private def basisVec (k : Fin 6) : HyperbolicSixAlg := fun i ↦ if i = k then 1 else 0

private lemma eq_zero_of_forall_quadForm_eq_zero (x : HyperbolicSixAlg)
    (hx : ∀ y : HyperbolicSixAlg, quadForm x y = 0) : x = 0 := by
  funext i
  fin_cases i <;>
    first
    | simpa [quadForm_apply, basisVec] using hx (basisVec 4)
    | simpa [quadForm_apply, basisVec] using hx (basisVec 5)
    | simpa [quadForm_apply, basisVec] using hx (basisVec 3)
    | simpa [quadForm_apply, basisVec] using hx (basisVec 2)
    | simpa [quadForm_apply, basisVec] using hx (basisVec 0)
    | simpa [quadForm_apply, basisVec] using hx (basisVec 1)

/-- `HyperbolicSixAlg.quadForm` is symmetric, nondegenerate, and invariant. -/
theorem isQuadratic_quadForm : IsQuadratic quadForm := by
  have hsym : quadForm.IsSymm := ⟨fun x y ↦ by simp only [quadForm_apply]; ring⟩
  refine ⟨hsym, ⟨eq_zero_of_forall_quadForm_eq_zero, fun y hy ↦
    eq_zero_of_forall_quadForm_eq_zero y fun x ↦ (hsym.eq x y).symm.trans (hy x)⟩,
    fun x y z ↦ ?_⟩
  simp only [quadForm_apply, mul_apply, mulOp]; ring

/-- `HyperbolicSixAlg` is an `LR`-algebra (bicommutative). -/
instance instIsLRAlgebra : IsLRAlgebra HyperbolicSixAlg :=
  (quadratic_isNearlyAssociative_iff_isLRAlgebra isQuadratic_quadForm).mp inferInstance

/-- `HyperbolicSixAlg` is a quadratic nearly associative and `LR`-algebra that is neither
associative nor commutative. -/
theorem nonassoc_and_noncomm :
    IsQuadratic quadForm ∧ IsNearlyAssociative HyperbolicSixAlg ∧
      IsLRAlgebra HyperbolicSixAlg ∧
      (∃ x y z : HyperbolicSixAlg, associator x y z ≠ 0) ∧
      (∃ x y : HyperbolicSixAlg, x * y ≠ y * x) := by
  refine ⟨isQuadratic_quadForm, inferInstance, inferInstance,
    ⟨basisVec 0, basisVec 1, basisVec 1, fun h ↦ ?_⟩,
    ⟨basisVec 0, basisVec 1, fun h ↦ ?_⟩⟩
  · have h4 := congrFun h 4
    simp [associator_apply, mulOp, basisVec] at h4
  · have h2 := congrFun h 2
    simp [mulOp, basisVec] at h2

end HyperbolicSixAlg

end NearlyAssociative

end
