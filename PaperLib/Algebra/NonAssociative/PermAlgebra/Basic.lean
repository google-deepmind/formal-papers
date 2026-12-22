module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Perm Algebras, Representations, Matched Pairs, and Manin Triples

Foundational theory of perm rings and perm algebras over an arbitrary commutative ring `R`:
associative rings and `R`-algebras satisfying right-factor commutativity
`x * (y * z) = x * (z * y)`, representations and dual representations, semidirect products,
matched pairs and bicrossed products, invariant and skew-symmetric Frobenius forms, Manin
triples, and two-dimensional separation witnesses.

## Main declarations

- `PermRing`, `PermAlgebra`, `PermAlgebra.IsLeftPerm`, `PermAlgebra.IsRightPerm`,
  `PermAlgebra.isLeftPerm_iff`, `PermAlgebra.isRightPerm_iff`, `PermAlgebra.mul_left_perm`,
  `PermAlgebra.mul_right_perm`, `PermAlgebra.IsLeftPerm.mul_left_comm`,
  `PermAlgebra.IsRightPerm.mul_right_comm`, `CommMagma.toIsLeftPerm`, `CommMagma.toIsRightPerm`,
  `MulOpposite.instIsRightPerm`, `MulOpposite.instIsLeftPerm`, `MulOpposite.isRightPerm_iff`,
  `MulOpposite.isLeftPerm_iff`, `PermRing.toIsRightPerm`, `PermRing.ofIsRightPerm`,
  `PermAlgebra.exists_permRing_toNonUnitalRing_eq`, `LinearMap.IsPermMul`,
  `LinearMap.BilinAlg.permRing`, `LinearMap.BilinAlg.permAlgebra`, `PermAlgebra.mul`,
  `PermAlgebra.isPermMul_mul`, `PermAlgebra.leftMul`, `PermAlgebra.rightMul`.
- `PermAlgebra.IsRep`, `PermAlgebra.isRep_zero`, `PermAlgebra.isRep_adjoint`,
  `PermAlgebra.IsRepHom`, `PermAlgebra.IsRepEquiv`, `PermAlgebra.dualAction`,
  `PermAlgebra.isRep_dual_of_isRep`, `PermAlgebra.isRep_dual_iff`, `PermAlgebra.dualActionOn`,
  `PermAlgebra.evalEquivOfDual`, `PermAlgebra.evalDualActionOn`, `PermAlgebra.coadjointLeftOn`,
  `PermAlgebra.coadjointRightOn`, `PermAlgebra.evalCoadjointLeftOn`,
  `PermAlgebra.evalCoadjointRightOn`, `PermAlgebra.semidirectMul`,
  `PermAlgebra.isPermMul_semidirectMul_iff`.
- `PermAlgebra.bicrossedMul`, `PermAlgebra.IsMatchedPair`, `PermAlgebra.isPermMul_bicrossedMul_iff`.
- `PermAlgebra.IsInvariantBilin`, `PermAlgebra.IsSkewSymmBilin`,
  `PermAlgebra.IsInvariantBilin.apply_swap_eq_of_isSkewSymmBilin`, `PermAlgebra.IsFrobenius`,
  `PermAlgebra.IsSkewSymmFrobenius`,
  `PermAlgebra.IsSkewSymmFrobenius.isRepEquiv_adjoint_coadjoint`,
  `PermAlgebra.bicrossedManinPairing`, `PermAlgebra.bicrossedManinPairing_nondegenerate`,
  `PermAlgebra.IsManinTriple`, `PermAlgebra.IsManinTriple.eq_bicrossedMul`,
  `PermAlgebra.exists_isManinTriple_iff_isMatchedPair`.
- `PermAlgebra.rightProjPermMul`, `PermAlgebra.stdSkewBilin`,
  `PermAlgebra.isSkewSymmFrobenius_rightProjPermMul`, `PermAlgebra.leftProjNonPermMul`,
  `PermAlgebra.not_isPermMul_leftProjNonPermMul`.

## References

* Tianshui Ma, Feiyan Song, *Admissible Yang-Baxter equation for Nijenhuis perm algebras*,
  arXiv:2410.07496 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Perm Magmas, Perm Rings, Perm Algebras, and Bilinear Multiplications -/

namespace PermAlgebra

section PermClasses

/-- A multiplicative magma satisfies the *left permutative identity* (`PermAlgebra.IsLeftPerm`) if
`(x * y) * z = (y * x) * z` for all `x, y, z`. -/
class IsLeftPerm (P : Type*) [Mul P] : Prop where
  /-- Left permutative identity: `(x * y) * z = (y * x) * z`. -/
  protected mul_left_perm : ∀ x y z : P, x * y * z = y * x * z

/-- A multiplicative magma satisfies the *right permutative identity* (`PermAlgebra.IsRightPerm`)
if `x * (y * z) = x * (z * y)` for all `x, y, z`. -/
class IsRightPerm (P : Type*) [Mul P] : Prop where
  /-- Right permutative identity: `x * (y * z) = x * (z * y)`. -/
  protected mul_right_perm : ∀ x y z : P, x * (y * z) = x * (z * y)

/-- Left permutative identity `x * y * z = y * x * z` in an `IsLeftPerm` magma. -/
theorem mul_left_perm {P : Type*} [Mul P] [IsLeftPerm P] (x y z : P) :
    x * y * z = y * x * z :=
  IsLeftPerm.mul_left_perm x y z

/-- Right permutative identity `x * (y * z) = x * (z * y)` in an `IsRightPerm` magma. -/
theorem mul_right_perm {P : Type*} [Mul P] [IsRightPerm P] (x y z : P) :
    x * (y * z) = x * (z * y) :=
  IsRightPerm.mul_right_perm x y z

/-- Characterization of `IsLeftPerm` via `(x * y) * z = (y * x) * z`. -/
@[grind =]
theorem isLeftPerm_iff {P : Type*} [Mul P] :
    IsLeftPerm P ↔ ∀ x y z : P, x * y * z = y * x * z :=
  ⟨fun h ↦ h.mul_left_perm, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsRightPerm` via `x * (y * z) = x * (z * y)`. -/
@[grind =]
theorem isRightPerm_iff {P : Type*} [Mul P] :
    IsRightPerm P ↔ ∀ x y z : P, x * (y * z) = x * (z * y) :=
  ⟨fun h ↦ h.mul_right_perm, fun h ↦ ⟨h⟩⟩

/-- In an associative left perm semigroup, `x * (y * z) = y * (x * z)`. -/
theorem IsLeftPerm.mul_left_comm {P : Type*} [Semigroup P] [IsLeftPerm P] (x y z : P) :
    x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_left_perm x y z, mul_assoc]

/-- In an associative right perm semigroup, `x * y * z = x * z * y`. -/
theorem IsRightPerm.mul_right_comm {P : Type*} [Semigroup P] [IsRightPerm P] (x y z : P) :
    x * y * z = x * z * y := by
  rw [mul_assoc, mul_right_perm x y z, ← mul_assoc]

end PermClasses

end PermAlgebra

namespace CommMagma

open PermAlgebra

/-- Every commutative magma satisfies the left permutative identity. -/
instance (priority := 100) toIsLeftPerm {P : Type*} [CommMagma P] : IsLeftPerm P where
  mul_left_perm x y z := by rw [mul_comm x y]

/-- Every commutative magma satisfies the right permutative identity. -/
instance (priority := 100) toIsRightPerm {P : Type*} [CommMagma P] : IsRightPerm P where
  mul_right_perm x y z := by rw [mul_comm y z]

end CommMagma

namespace MulOpposite

open PermAlgebra

/-- The multiplicative opposite of a left perm magma is a right perm magma. -/
instance instIsRightPerm {P : Type*} [Mul P] [IsLeftPerm P] : IsRightPerm Pᵐᵒᵖ where
  mul_right_perm x y z := unop_injective <| by
    simp only [unop_mul]
    exact mul_left_perm z.unop y.unop x.unop

/-- The multiplicative opposite of a right perm magma is a left perm magma. -/
instance instIsLeftPerm {P : Type*} [Mul P] [IsRightPerm P] : IsLeftPerm Pᵐᵒᵖ where
  mul_left_perm x y z := unop_injective <| by
    simp only [unop_mul]
    exact mul_right_perm z.unop y.unop x.unop

/-- `Pᵐᵒᵖ` is a right perm magma if and only if `P` is a left perm magma. -/
theorem isRightPerm_iff {P : Type*} [Mul P] : IsRightPerm Pᵐᵒᵖ ↔ IsLeftPerm P := by
  refine ⟨fun h ↦ PermAlgebra.isLeftPerm_iff.mpr fun x y z ↦ ?_, fun _ ↦ inferInstance⟩
  have h' := congrArg unop (h.mul_right_perm (op z) (op y) (op x))
  simpa only [unop_mul, unop_op] using h'

/-- `Pᵐᵒᵖ` is a left perm magma if and only if `P` is a right perm magma. -/
theorem isLeftPerm_iff {P : Type*} [Mul P] : IsLeftPerm Pᵐᵒᵖ ↔ IsRightPerm P := by
  refine ⟨fun h ↦ PermAlgebra.isRightPerm_iff.mpr fun x y z ↦ ?_, fun _ ↦ inferInstance⟩
  have h' := congrArg unop (h.mul_left_perm (op z) (op y) (op x))
  simpa only [unop_mul, unop_op] using h'

end MulOpposite

/-- A *perm ring* is an associative non-unital ring satisfying `x * (y * z) = x * (z * y)`. -/
class PermRing (A : Type*) extends NonUnitalRing A where
  /-- Right-factor commutativity `x * (y * z) = x * (z * y)`. -/
  mul_right_comm_mul (x y z : A) : x * (y * z) = x * (z * y)

/-- Every `PermRing` satisfies `PermAlgebra.IsRightPerm`. -/
instance (priority := 100) PermRing.toIsRightPerm {A : Type*} [PermRing A] :
    PermAlgebra.IsRightPerm A :=
  ⟨PermRing.mul_right_comm_mul⟩

/-- Construct a `PermRing` from a `NonUnitalRing` satisfying `PermAlgebra.IsRightPerm`. -/
@[expose, instance_reducible]
def PermRing.ofIsRightPerm (A : Type*) [NonUnitalRing A] [PermAlgebra.IsRightPerm A] :
    PermRing A :=
  ⟨PermAlgebra.mul_right_perm⟩

/-- A *perm algebra* over a commutative ring `R` is a perm ring with compatible `R`-module
structure. -/
class PermAlgebra (R A : Type*) [CommRing R] [PermRing A] extends
    Module R A, IsScalarTower R A A, SMulCommClass R A A

namespace LinearMap

section IsPermMul
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear multiplication `mul` is a *perm multiplication* if it is associative and
satisfies `mul x (mul y z) = mul x (mul z y)` for all `x, y, z : A`. -/
def IsPermMul (mul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsAssociative mul ∧ ∀ x y z : A, mul x (mul y z) = mul x (mul z y)

/-- Definitional unfolding of `LinearMap.IsPermMul`. -/
theorem isPermMul_def (mul : A →ₗ[R] A →ₗ[R] A) :
    IsPermMul mul =
      (IsAssociative mul ∧ ∀ x y z : A, mul x (mul y z) = mul x (mul z y)) := by rfl

/-- Equivalence characterization of `LinearMap.IsPermMul`. -/
@[simp, grind =]
theorem isPermMul_iff {mul : A →ₗ[R] A →ₗ[R] A} :
    IsPermMul mul ↔
      (∀ x y z : A, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : A, mul x (mul y z) = mul x (mul z y)) := by rfl

theorem IsPermMul.isAssociative {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    IsAssociative mul := h.1

theorem IsPermMul.isLeftSymmetric {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    IsLeftSymmetric mul := isLeftSymmetric_of_isAssociative h.isAssociative

theorem IsPermMul.mul_assoc {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) (x y z : A) :
    mul (mul x y) z = mul x (mul y z) := h.1 x y z

theorem IsPermMul.mul_right_comm {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) (x y z : A) :
    mul x (mul y z) = mul x (mul z y) := h.2 x y z

theorem IsPermMul.mul_mul_comm {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) (x y z : A) :
    mul (mul x y) z = mul (mul x z) y := by
  rw [h.mul_assoc, h.mul_right_comm, ← h.mul_assoc]

theorem isPermMul_zero : IsPermMul (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- A perm multiplication `mul` equips `BilinAlg mul` with a `PermRing` structure. -/
@[expose, instance_reducible]
def BilinAlg.permRing {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    PermRing (BilinAlg mul) where
  __ := BilinAlg.nonUnitalRing h.isAssociative
  mul_right_comm_mul x y z := by
    ext; simp only [BilinAlg.mul_val]; exact h.mul_right_comm x.val y.val z.val

/-- A perm multiplication `mul` equips `BilinAlg mul` with a `PermAlgebra R` structure. -/
@[expose, instance_reducible]
def BilinAlg.permAlgebra {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    @PermAlgebra R (BilinAlg mul) _ (BilinAlg.permRing h) :=
  @PermAlgebra.mk R (BilinAlg mul) _ (BilinAlg.permRing h) _ _ _

/-- Dot-notation bridge from `IsPermMul mul` to `PermRing (BilinAlg mul)`. -/
@[expose, instance_reducible]
def IsPermMul.toPermRing {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    PermRing (BilinAlg mul) := BilinAlg.permRing h

/-- Dot-notation bridge from `IsPermMul mul` to `PermAlgebra R (BilinAlg mul)`. -/
@[expose, instance_reducible]
def IsPermMul.toPermAlgebra {mul : A →ₗ[R] A →ₗ[R] A} (h : IsPermMul mul) :
    @PermAlgebra R (BilinAlg mul) _ (BilinAlg.permRing h) := BilinAlg.permAlgebra h

end IsPermMul

end LinearMap

namespace PermAlgebra

/-- Every commutative non-unital associative ring carries a canonical `PermRing` structure. -/
@[expose, instance_reducible]
def permRingOfNonUnitalCommRing (B : Type*) [NonUnitalCommRing B] : PermRing B :=
  PermRing.ofIsRightPerm B

/-- Every commutative non-unital associative `R`-algebra carries a canonical `PermAlgebra R`. -/
@[expose, instance_reducible]
def permAlgebraOfNonUnitalCommRing (R B : Type*) [CommRing R] [NonUnitalCommRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] :
    @PermAlgebra R B _ (permRingOfNonUnitalCommRing B) :=
  @PermAlgebra.mk R B _ (permRingOfNonUnitalCommRing B) _ _ _

section PermBasic
variable {R A : Type*} [CommRing R]

/-- A `NonUnitalRing A` extends to a `PermRing A` iff it satisfies right-factor commutativity. -/
theorem exists_permRing_toNonUnitalRing_eq [r : NonUnitalRing A] :
    (∃ p : PermRing A, p.toNonUnitalRing = r) ↔ ∀ x y z : A, x * (y * z) = x * (z * y) := by
  refine ⟨fun ⟨p, hp⟩ x y z ↦ ?_, fun h ↦ ⟨⟨h⟩, rfl⟩⟩
  have hmul := @PermRing.mul_right_comm_mul A p x y z
  cases p; cases hp; exact hmul

theorem mul_right_comm_mul [PermRing A] (x y z : A) : x * (y * z) = x * (z * y) :=
  PermRing.mul_right_comm_mul x y z

theorem mul_mul_comm [PermRing A] (x y z : A) : (x * y) * z = (x * z) * y := by
  rw [mul_assoc, mul_right_comm_mul, ← mul_assoc]

theorem mul_assoc_right_comm [PermRing A] (x y z : A) : (x * y) * z = x * (z * y) := by
  rw [mul_assoc, mul_right_comm_mul]

variable (R A) in
/-- Multiplication of a `PermAlgebra R A` bundled as an `R`-bilinear map. -/
def mul [PermRing A] [PermAlgebra R A] : A →ₗ[R] A →ₗ[R] A := LinearMap.mul R A

/-- Definitional unfolding of `PermAlgebra.mul`. -/
theorem mul_def [PermRing A] [PermAlgebra R A] : mul R A = LinearMap.mul R A := by rfl

/-- Evaluation of `PermAlgebra.mul`. -/
@[simp, grind =]
theorem mul_apply [PermRing A] [PermAlgebra R A] (x y : A) : mul R A x y = x * y := by rfl

theorem isPermMul_mul [PermRing A] [PermAlgebra R A] : LinearMap.IsPermMul (mul R A) :=
  ⟨fun x y z ↦ by simp only [mul_apply, mul_assoc],
   fun x y z ↦ by simp only [mul_apply, PermRing.mul_right_comm_mul]⟩

theorem isLeftSymmetric_mul [PermRing A] [PermAlgebra R A] :
    LinearMap.IsLeftSymmetric (mul R A) :=
  (isPermMul_mul (R := R) (A := A)).isLeftSymmetric

end PermBasic

/-! ### 2. Multiplication Operators, Representations, Duals, and Semidirect Products -/

section RepDefs
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Bundled left multiplication map `A →ₗ[R] Module.End R A` associated to `mul`. -/
def leftMul (mul : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := mul

/-- Definitional unfolding of `PermAlgebra.leftMul`. -/
theorem leftMul_def (mul : A →ₗ[R] A →ₗ[R] A) : leftMul mul = mul := by rfl

/-- Evaluation of `PermAlgebra.leftMul`. -/
@[simp, grind =]
theorem leftMul_apply (mul : A →ₗ[R] A →ₗ[R] A) (x y : A) : leftMul mul x y = mul x y := by rfl

theorem leftMul_eq_linearMap (mul : A →ₗ[R] A →ₗ[R] A) (x : A) :
    leftMul mul x = LinearMap.leftMul mul x := by rfl

@[simp, grind =] theorem leftMul_zero :
    leftMul (0 : A →ₗ[R] A →ₗ[R] A) = 0 := by ext x y; simp

/-- Bundled right multiplication map `A →ₗ[R] Module.End R A` associated to `mul`. -/
def rightMul (mul : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := mul.flip

/-- Definitional unfolding of `PermAlgebra.rightMul`. -/
theorem rightMul_def (mul : A →ₗ[R] A →ₗ[R] A) : rightMul mul = mul.flip := by rfl

/-- Evaluation of `PermAlgebra.rightMul`. -/
@[simp, grind =]
theorem rightMul_apply (mul : A →ₗ[R] A →ₗ[R] A) (x y : A) : rightMul mul x y = mul y x := by rfl

theorem rightMul_eq_linearMap (mul : A →ₗ[R] A →ₗ[R] A) (x : A) :
    rightMul mul x = LinearMap.rightMul mul x := by rfl

@[simp, grind =] theorem rightMul_zero :
    rightMul (0 : A →ₗ[R] A →ₗ[R] A) = 0 := by ext x y; simp

/-- A pair `(l, r)` of `R`-linear maps `A →ₗ[R] Module.End R V` is a *representation* of
`(A, mul)` if `r (mul x y) = r y ∘ r x = r x ∘ r y` and
`l (mul x y) = l x ∘ l y = l x ∘ r y = r y ∘ l x`. -/
def IsRep (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) : Prop :=
  (∀ x y : A, ∀ v : V, r (mul x y) v = r y (r x v) ∧ r y (r x v) = r x (r y v)) ∧
    (∀ x y : A, ∀ v : V, l (mul x y) v = l x (l y v) ∧ l x (l y v) = l x (r y v) ∧
      l x (r y v) = r y (l x v))

/-- Definitional unfolding of `PermAlgebra.IsRep`. -/
theorem isRep_def (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsRep mul l r =
      ((∀ x y : A, ∀ v : V, r (mul x y) v = r y (r x v) ∧ r y (r x v) = r x (r y v)) ∧
        (∀ x y : A, ∀ v : V, l (mul x y) v = l x (l y v) ∧ l x (l y v) = l x (r y v) ∧
          l x (r y v) = r y (l x v))) := by rfl

/-- Equivalence unfolding of `PermAlgebra.IsRep`. -/
@[simp, grind =]
theorem isRep_iff {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V} :
    IsRep mul l r ↔
      (∀ x y : A, ∀ v : V, r (mul x y) v = r y (r x v) ∧ r y (r x v) = r x (r y v)) ∧
        (∀ x y : A, ∀ v : V, l (mul x y) v = l x (l y v) ∧ l x (l y v) = l x (r y v) ∧
          l x (r y v) = r y (l x v)) := by rfl

section
variable {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}

theorem IsRep.r_mul (h : IsRep mul l r) (x y : A) (v : V) : r (mul x y) v = r y (r x v) :=
  (h.1 x y v).1

theorem IsRep.r_comm (h : IsRep mul l r) (x y : A) (v : V) : r y (r x v) = r x (r y v) :=
  (h.1 x y v).2

theorem IsRep.l_mul (h : IsRep mul l r) (x y : A) (v : V) : l (mul x y) v = l x (l y v) :=
  (h.2 x y v).1

theorem IsRep.l_comp_l_eq_l_comp_r (h : IsRep mul l r) (x y : A) (v : V) :
    l x (l y v) = l x (r y v) := (h.2 x y v).2.1

theorem IsRep.l_comp_r_eq_r_comp_l (h : IsRep mul l r) (x y : A) (v : V) :
    l x (r y v) = r y (l x v) := (h.2 x y v).2.2

theorem IsRep.r_mul_swap (h : IsRep mul l r) (x y : A) (v : V) :
    r (mul x y) v = r (mul y x) v :=
  (h.r_mul x y v).trans ((h.r_comm x y v).trans (h.r_mul y x v).symm)

theorem IsRep.l_mul_eq_r_l (h : IsRep mul l r) (x y : A) (v : V) :
    l (mul x y) v = r y (l x v) :=
  (h.l_mul x y v).trans ((h.l_comp_l_eq_l_comp_r x y v).trans (h.l_comp_r_eq_r_comp_l x y v))

end

theorem isRep_zero (mul : A →ₗ[R] A →ₗ[R] A) : IsRep mul (0 : A →ₗ[R] Module.End R V) 0 :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- **Adjoint representation**: for any perm multiplication `mul`, `(leftMul mul, rightMul mul)`
is a representation of `(A, mul)` on `A`. -/
theorem isRep_adjoint {mul : A →ₗ[R] A →ₗ[R] A} (h : LinearMap.IsPermMul mul) :
    IsRep mul (leftMul mul) (rightMul mul) := by
  refine ⟨fun x y v ↦ ⟨?_, ?_⟩, fun x y v ↦ ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [leftMul_apply, rightMul_apply]
  · exact (h.mul_assoc v x y).symm
  · rw [h.mul_assoc v x y, h.mul_right_comm v x y, ← h.mul_assoc v y x]
  · exact h.mul_assoc x y v
  · exact h.mul_right_comm x y v
  · exact (h.mul_assoc x v y).symm

end RepDefs

theorem isRep_regular (R A : Type*) [CommRing R] [PermRing A] [PermAlgebra R A] :
    IsRep (mul R A) (leftMul (mul R A)) (rightMul (mul R A)) :=
  isRep_adjoint (isPermMul_mul (R := R) (A := A))

section RepHomAndEquiv
variable {R A₁ V₁ A₂ V₂ A₃ V₃ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup A₃] [Module R A₃] [AddCommGroup V₃] [Module R V₃]

/-- A pair `(φ, f)` of `R`-linear maps is a *representation morphism* if `φ` preserves
multiplication and `f` intertwines both actions along `φ`. -/
def IsRepHom (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁)
    (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (l₂ r₂ : A₂ →ₗ[R] Module.End R V₂)
    (φ : A₁ →ₗ[R] A₂) (f : V₁ →ₗ[R] V₂) : Prop :=
  (∀ x y : A₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
    ∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ (φ x) (f v) ∧ f (r₁ x v) = r₂ (φ x) (f v)

/-- Definitional unfolding of `PermAlgebra.IsRepHom`. -/
theorem isRepHom_def (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁)
    (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (l₂ r₂ : A₂ →ₗ[R] Module.End R V₂)
    (φ : A₁ →ₗ[R] A₂) (f : V₁ →ₗ[R] V₂) :
    IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f =
      ((∀ x y : A₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
        ∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ (φ x) (f v) ∧ f (r₁ x v) = r₂ (φ x) (f v)) := by
  rfl

/-- Equivalence unfolding of `PermAlgebra.IsRepHom`. -/
@[simp, grind =]
theorem isRepHom_iff {mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {l₁ r₁ : A₁ →ₗ[R] Module.End R V₁}
    {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {l₂ r₂ : A₂ →ₗ[R] Module.End R V₂}
    {φ : A₁ →ₗ[R] A₂} {f : V₁ →ₗ[R] V₂} :
    IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f ↔
      (∀ x y : A₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
        ∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ (φ x) (f v) ∧ f (r₁ x v) = r₂ (φ x) (f v) := by
  rfl

section
variable {mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {l₁ r₁ : A₁ →ₗ[R] Module.End R V₁}
  {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {l₂ r₂ : A₂ →ₗ[R] Module.End R V₂}
  {mul₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {l₃ r₃ : A₃ →ₗ[R] Module.End R V₃}
  {φ : A₁ →ₗ[R] A₂} {f : V₁ →ₗ[R] V₂}

theorem IsRepHom.map_mul (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f) (x y : A₁) :
    φ (mul₁ x y) = mul₂ (φ x) (φ y) := h.1 x y

theorem IsRepHom.map_l (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f) (x : A₁) (v : V₁) :
    f (l₁ x v) = l₂ (φ x) (f v) := (h.2 x v).1

theorem IsRepHom.map_r (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f) (x : A₁) (v : V₁) :
    f (r₁ x v) = r₂ (φ x) (f v) := (h.2 x v).2

theorem IsRepHom.id (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) :
    IsRepHom mul₁ l₁ r₁ mul₁ l₁ r₁ LinearMap.id LinearMap.id :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem IsRepHom.comp {φ₂ : A₂ →ₗ[R] A₃} {f₂ : V₂ →ₗ[R] V₃}
    (h₂ : IsRepHom mul₂ l₂ r₂ mul₃ l₃ r₃ φ₂ f₂) (h₁ : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f) :
    IsRepHom mul₁ l₁ r₁ mul₃ l₃ r₃ (φ₂.comp φ) (f₂.comp f) :=
  ⟨fun x y ↦ by simp only [LinearMap.comp_apply, h₁.map_mul, h₂.map_mul],
   fun x v ↦ ⟨by simp only [LinearMap.comp_apply, h₁.map_l, h₂.map_l],
     by simp only [LinearMap.comp_apply, h₁.map_r, h₂.map_r]⟩⟩

theorem IsRepHom.isRep_of_injective (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f)
    (hf : Function.Injective f) (h₂ : IsRep mul₂ l₂ r₂) : IsRep mul₁ l₁ r₁ := by
  refine ⟨fun x y v ↦ ⟨hf ?_, hf ?_⟩, fun x y v ↦ ⟨hf ?_, hf ?_, hf ?_⟩⟩
  · simp only [h.map_r, h.map_mul, h₂.r_mul]
  · simp only [h.map_r, h₂.r_comm]
  · simp only [h.map_l, h.map_mul, h₂.l_mul]
  · simp only [h.map_l, h.map_r, h₂.l_comp_l_eq_l_comp_r]
  · simp only [h.map_l, h.map_r, h₂.l_comp_r_eq_r_comp_l]

theorem IsRepHom.isRep_of_surjective (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f)
    (hφ : Function.Surjective φ) (hf : Function.Surjective f) (h₁ : IsRep mul₁ l₁ r₁) :
    IsRep mul₂ l₂ r₂ := by
  refine ⟨fun x' y' v' ↦ ?_, fun x' y' v' ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hφ x'; obtain ⟨y, rfl⟩ := hφ y'; obtain ⟨v, rfl⟩ := hf v'
    exact ⟨by simp only [← h.map_mul, ← h.map_r, h₁.r_mul], by simp only [← h.map_r, h₁.r_comm]⟩
  · obtain ⟨x, rfl⟩ := hφ x'; obtain ⟨y, rfl⟩ := hφ y'; obtain ⟨v, rfl⟩ := hf v'
    exact ⟨by simp only [← h.map_mul, ← h.map_l, h₁.l_mul],
      by simp only [← h.map_l, ← h.map_r, h₁.l_comp_l_eq_l_comp_r],
      by simp only [← h.map_l, ← h.map_r, h₁.l_comp_r_eq_r_comp_l]⟩

end

/-- Equivalence of action pairs `(l₁, r₁)` and `(l₂, r₂)` along `f : V₁ ≃ₗ[R] V₂`. -/
def IsRepEquiv (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) (l₂ r₂ : A₁ →ₗ[R] Module.End R V₂)
    (f : V₁ ≃ₗ[R] V₂) : Prop :=
  ∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ x (f v) ∧ f (r₁ x v) = r₂ x (f v)

/-- Definitional unfolding of `PermAlgebra.IsRepEquiv`. -/
theorem isRepEquiv_def (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) (l₂ r₂ : A₁ →ₗ[R] Module.End R V₂)
    (f : V₁ ≃ₗ[R] V₂) :
    IsRepEquiv l₁ r₁ l₂ r₂ f =
      (∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ x (f v) ∧ f (r₁ x v) = r₂ x (f v)) := by rfl

/-- Equivalence unfolding of `PermAlgebra.IsRepEquiv`. -/
@[simp, grind =]
theorem isRepEquiv_iff {l₁ r₁ : A₁ →ₗ[R] Module.End R V₁} {l₂ r₂ : A₁ →ₗ[R] Module.End R V₂}
    {f : V₁ ≃ₗ[R] V₂} :
    IsRepEquiv l₁ r₁ l₂ r₂ f ↔
      ∀ x : A₁, ∀ v : V₁, f (l₁ x v) = l₂ x (f v) ∧ f (r₁ x v) = r₂ x (f v) := by rfl

section
variable {l₁ r₁ : A₁ →ₗ[R] Module.End R V₁} {l₂ r₂ : A₁ →ₗ[R] Module.End R V₂}
  {l₃ r₃ : A₁ →ₗ[R] Module.End R V₃} {f : V₁ ≃ₗ[R] V₂}

theorem IsRepEquiv.map_l (h : IsRepEquiv l₁ r₁ l₂ r₂ f) (x : A₁) (v : V₁) :
    f (l₁ x v) = l₂ x (f v) := (h x v).1

theorem IsRepEquiv.map_r (h : IsRepEquiv l₁ r₁ l₂ r₂ f) (x : A₁) (v : V₁) :
    f (r₁ x v) = r₂ x (f v) := (h x v).2

theorem IsRepEquiv.refl (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) :
    IsRepEquiv l₁ r₁ l₁ r₁ (LinearEquiv.refl R V₁) := fun _ _ ↦ ⟨rfl, rfl⟩

theorem IsRepEquiv.symm (h : IsRepEquiv l₁ r₁ l₂ r₂ f) : IsRepEquiv l₂ r₂ l₁ r₁ f.symm :=
  fun x v' ↦ ⟨f.injective (by simp only [LinearEquiv.apply_symm_apply, h.map_l]),
    f.injective (by simp only [LinearEquiv.apply_symm_apply, h.map_r])⟩

theorem IsRepEquiv.trans {g : V₂ ≃ₗ[R] V₃} (h₁ : IsRepEquiv l₁ r₁ l₂ r₂ f)
    (h₂ : IsRepEquiv l₂ r₂ l₃ r₃ g) : IsRepEquiv l₁ r₁ l₃ r₃ (f.trans g) := fun x v ↦
  ⟨by simp only [LinearEquiv.trans_apply, h₁.map_l, h₂.map_l],
   by simp only [LinearEquiv.trans_apply, h₁.map_r, h₂.map_r]⟩

theorem isRepEquiv_conj (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) (f : V₁ ≃ₗ[R] V₂) :
    IsRepEquiv l₁ r₁ (f.conj.toLinearMap ∘ₗ l₁) (f.conj.toLinearMap ∘ₗ r₁) f := fun x v ↦ by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_apply,
    LinearEquiv.symm_apply_apply, and_self]

theorem isRepHom_id_iff_isRepEquiv (mul : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (l₁ r₁ : A₁ →ₗ[R] Module.End R V₁) (l₂ r₂ : A₁ →ₗ[R] Module.End R V₂) (f : V₁ ≃ₗ[R] V₂) :
    IsRepHom mul l₁ r₁ mul l₂ r₂ LinearMap.id f.toLinearMap ↔ IsRepEquiv l₁ r₁ l₂ r₂ f :=
  ⟨fun h x v ↦ h.2 x v, fun h ↦ ⟨fun _ _ ↦ rfl, h⟩⟩

theorem IsRepEquiv.isRepHom (h : IsRepEquiv l₁ r₁ l₂ r₂ f) (mul : A₁ →ₗ[R] A₁ →ₗ[R] A₁) :
    IsRepHom mul l₁ r₁ mul l₂ r₂ LinearMap.id f.toLinearMap :=
  (isRepHom_id_iff_isRepEquiv mul l₁ r₁ l₂ r₂ f).mpr h

theorem IsRepEquiv.isRep_iff (h : IsRepEquiv l₁ r₁ l₂ r₂ f) (mul : A₁ →ₗ[R] A₁ →ₗ[R] A₁) :
    IsRep mul l₁ r₁ ↔ IsRep mul l₂ r₂ :=
  ⟨fun h₁ ↦ (h.isRepHom mul).isRep_of_surjective Function.surjective_id f.surjective h₁,
   fun h₂ ↦ (h.isRepHom mul).isRep_of_injective f.injective h₂⟩

theorem IsRep.conj {mul : A₁ →ₗ[R] A₁ →ₗ[R] A₁} (h : IsRep mul l₁ r₁) (f : V₁ ≃ₗ[R] V₂) :
    IsRep mul (f.conj.toLinearMap ∘ₗ l₁) (f.conj.toLinearMap ∘ₗ r₁) :=
  ((isRepEquiv_conj l₁ r₁ f).isRep_iff mul).mp h

end

end RepHomAndEquiv

section DualAction
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Dual action `f* : A →ₗ[R] Module.End R (Module.Dual R V)` sending `x` to `(f x).dualMap`. -/
def dualAction (f : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  Module.Dual.transpose ∘ₗ f

/-- Definitional unfolding of `PermAlgebra.dualAction`. -/
theorem dualAction_def (f : A →ₗ[R] Module.End R V) :
    dualAction f = Module.Dual.transpose ∘ₗ f := by rfl

/-- Evaluation of `PermAlgebra.dualAction`. -/
@[simp, grind =]
theorem dualAction_apply (f : A →ₗ[R] Module.End R V) (x : A) (ξ : Module.Dual R V) (v : V) :
    dualAction f x ξ v = ξ (f x v) := by rfl

@[simp, grind =] theorem dualAction_zero :
    dualAction (0 : A →ₗ[R] Module.End R V) = 0 := by ext x ξ v; simp

@[simp, grind =] theorem dualAction_add (f g : A →ₗ[R] Module.End R V) :
    dualAction (f + g) = dualAction f + dualAction g := by ext x ξ v; simp

@[simp, grind =] theorem dualAction_neg (f : A →ₗ[R] Module.End R V) :
    dualAction (-f) = -dualAction f := by ext x ξ v; simp

@[simp, grind =] theorem dualAction_sub (f g : A →ₗ[R] Module.End R V) :
    dualAction (f - g) = dualAction f - dualAction g := by ext x ξ v; simp

/-- **Dual representation**: if `(l, r)` is a representation on `V`, then
`(dualAction r - dualAction l, dualAction r)` is a representation on `Module.Dual R V`. -/
theorem isRep_dual_of_isRep {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    (h : IsRep mul l r) : IsRep mul (dualAction r - dualAction l) (dualAction r) := by
  refine ⟨fun x y ξ ↦ ⟨?_, ?_⟩, fun x y ξ ↦ ⟨?_, ?_, ?_⟩⟩ <;> ext v <;>
    simp only [LinearMap.sub_apply, dualAction_apply, map_sub]
  · rw [h.r_mul x y v, h.r_comm x y v]
  · rw [h.r_comm x y v]
  · rw [h.r_mul x y v, h.l_mul x y v, h.l_comp_l_eq_l_comp_r x y v, h.l_comp_r_eq_r_comp_l x y v,
      ← h.l_comp_l_eq_l_comp_r y x v]
    abel
  · rw [← h.l_comp_l_eq_l_comp_r y x v]; abel
  · rw [h.r_comm x y v, h.l_comp_r_eq_r_comp_l x y v]

/-- **Dual representation characterization**: when `Module.Dual.eval R V` is injective,
`(dualAction r - dualAction l, dualAction r)` is a representation iff `(l, r)` is. -/
theorem isRep_dual_iff {mul : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    (hEval : Function.Injective (Module.Dual.eval R V)) :
    IsRep mul (dualAction r - dualAction l) (dualAction r) ↔ IsRep mul l r := by
  refine ⟨fun hd ↦ ?_, isRep_dual_of_isRep⟩
  have hrm (x y : A) (v : V) : r (mul x y) v = r x (r y v) := hEval <| by
    ext ξ; simpa [dualAction_apply] using DFunLike.congr_fun (hd.r_mul x y ξ) v
  have hrc (x y : A) (v : V) : r y (r x v) = r x (r y v) := hEval <| by
    ext ξ; simpa [dualAction_apply] using DFunLike.congr_fun (hd.r_comm y x ξ) v
  have hll_lr (x y : A) (v : V) : l x (l y v) = l x (r y v) := hEval <| by
    ext ξ; have h0 := DFunLike.congr_fun (hd.l_comp_l_eq_l_comp_r y x ξ) v
    simp only [LinearMap.sub_apply, dualAction_apply, map_sub] at h0
    exact eq_of_sub_eq_zero <| by
      simp only [Module.Dual.eval_apply]; rw [← sub_eq_zero.mpr h0]; abel
  have hlr_rl (x y : A) (v : V) : l x (r y v) = r y (l x v) := hEval <| by
    ext ξ; have h0 := DFunLike.congr_fun (hd.l_comp_r_eq_r_comp_l x y ξ) v
    simp only [LinearMap.sub_apply, dualAction_apply, map_sub, hrc x y v] at h0
    exact eq_of_sub_eq_zero <| by
      simp only [Module.Dual.eval_apply]; rw [← sub_eq_zero.mpr h0]; abel
  have hlm (x y : A) (v : V) : l (mul x y) v = l x (l y v) := hEval <| by
    ext ξ; have h0 := DFunLike.congr_fun (hd.l_mul x y ξ) v
    simp only [LinearMap.sub_apply, dualAction_apply, map_sub] at h0
    rw [hrm x y v, hrc x y v, hll_lr y x v, ← hlr_rl x y v, ← hll_lr x y v] at h0
    exact eq_of_sub_eq_zero <| by
      simp only [Module.Dual.eval_apply]; rw [← sub_eq_zero.mpr h0.symm]; abel
  exact ⟨fun x y v ↦ ⟨(hrm x y v).trans (hrc y x v), hrc x y v⟩,
    fun x y v ↦ ⟨hlm x y v, hll_lr x y v, hlr_rl x y v⟩⟩

theorem isRep_dual_iff_of_free [Module.Free R V] {mul : A →ₗ[R] A →ₗ[R] A}
    {l r : A →ₗ[R] Module.End R V} :
    IsRep mul (dualAction r - dualAction l) (dualAction r) ↔ IsRep mul l r :=
  isRep_dual_iff (Module.Free.chooseBasis R V).eval_injective

theorem isRep_coadjoint {mul : A →ₗ[R] A →ₗ[R] A} (h : LinearMap.IsPermMul mul) :
    IsRep mul (dualAction (rightMul mul) - dualAction (leftMul mul)) (dualAction (rightMul mul)) :=
  isRep_dual_of_isRep (isRep_adjoint h)

end DualAction

section TransferredDualActions
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Transfer `dualAction f` from `Module.Dual R A` to `B` along `e : B ≃ₗ[R] Module.Dual R A`. -/
def dualActionOn (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    A →ₗ[R] Module.End R B :=
  e.symm.conj.toLinearMap ∘ₗ dualAction f

theorem dualActionOn_def (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    dualActionOn e f = e.symm.conj.toLinearMap ∘ₗ dualAction f := by rfl

@[simp, grind =]
theorem apply_dualActionOn (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A)
    (x : A) (b : B) (y : A) : e (dualActionOn e f x b) y = e b (f x y) := by
  simp only [dualActionOn_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, dualAction_apply]

@[simp, grind =] theorem dualActionOn_zero (e : B ≃ₗ[R] Module.Dual R A) :
    dualActionOn e (0 : A →ₗ[R] Module.End R A) = 0 := by ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_add (e : B ≃ₗ[R] Module.Dual R A)
    (f g : A →ₗ[R] Module.End R A) :
    dualActionOn e (f + g) = dualActionOn e f + dualActionOn e g := by
  ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_neg (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) : dualActionOn e (-f) = -dualActionOn e f := by
  ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_sub (e : B ≃ₗ[R] Module.Dual R A)
    (f g : A →ₗ[R] Module.End R A) :
    dualActionOn e (f - g) = dualActionOn e f - dualActionOn e g := by
  ext x b; apply e.injective; ext y; simp

/-- Transferred dual equivalence `A ≃ₗ[R] Module.Dual R B` when `A` is reflexive. -/
noncomputable def evalEquivOfDual [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    A ≃ₗ[R] Module.Dual R B :=
  (Module.evalEquiv R A).trans e.dualMap

theorem evalEquivOfDual_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    evalEquivOfDual e = (Module.evalEquiv R A).trans e.dualMap := by rfl

@[simp, grind =]
theorem evalEquivOfDual_apply [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (x : A) (b : B) : evalEquivOfDual e x b = e b x := by rfl

/-- Transfer `dualAction g` from `Module.Dual R B` to `A` along `evalEquivOfDual e`. -/
noncomputable def evalDualActionOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) : B →ₗ[R] Module.End R A :=
  dualActionOn (evalEquivOfDual e) g

theorem evalDualActionOn_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e g = dualActionOn (evalEquivOfDual e) g := by rfl

@[simp, grind =]
theorem apply_evalDualActionOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) (b₁ b₂ : B) (x : A) :
    e b₁ (evalDualActionOn e g b₂ x) = e (g b₂ b₁) x := by
  simpa only [evalDualActionOn_def, evalEquivOfDual_apply] using
    apply_dualActionOn (evalEquivOfDual e) g b₂ x b₁

@[simp, grind =] theorem evalDualActionOn_zero [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    evalDualActionOn e (0 : B →ₗ[R] Module.End R B) = 0 := by simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_add [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g₁ g₂ : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (g₁ + g₂) = evalDualActionOn e g₁ + evalDualActionOn e g₂ := by
  simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_neg [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (-g) = -evalDualActionOn e g := by simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_sub [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g₁ g₂ : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (g₁ - g₂) = evalDualActionOn e g₁ - evalDualActionOn e g₂ := by
  simp [evalDualActionOn_def]

/-- Left coadjoint action of `A` on `B` transferred along `e : B ≃ₗ[R] Module.Dual R A`. -/
def coadjointLeftOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R B :=
  dualActionOn e (rightMul mul) - dualActionOn e (leftMul mul)

theorem coadjointLeftOn_def (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) :
    coadjointLeftOn e mul = dualActionOn e (rightMul mul) - dualActionOn e (leftMul mul) := by
  rfl

@[simp, grind =]
theorem apply_coadjointLeftOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (b : B) (y : A) :
    e (coadjointLeftOn e mul x b) y = e b (mul y x) - e b (mul x y) := by
  simp only [coadjointLeftOn_def, LinearMap.sub_apply, map_sub, apply_dualActionOn,
    rightMul_apply, leftMul_apply]

/-- Right coadjoint action of `A` on `B` transferred along `e : B ≃ₗ[R] Module.Dual R A`. -/
def coadjointRightOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R B :=
  dualActionOn e (rightMul mul)

theorem coadjointRightOn_def (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A) :
    coadjointRightOn e mul = dualActionOn e (rightMul mul) := by rfl

@[simp, grind =]
theorem apply_coadjointRightOn (e : B ≃ₗ[R] Module.Dual R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (b : B) (y : A) : e (coadjointRightOn e mul x b) y = e b (mul y x) := by
  simp only [coadjointRightOn_def, apply_dualActionOn, rightMul_apply]

/-- Left coadjoint action of `B` on `A` transferred along `evalEquivOfDual e`. -/
noncomputable def evalCoadjointLeftOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) : B →ₗ[R] Module.End R A :=
  evalDualActionOn e (rightMul mul) - evalDualActionOn e (leftMul mul)

theorem evalCoadjointLeftOn_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) :
    evalCoadjointLeftOn e mul =
      evalDualActionOn e (rightMul mul) - evalDualActionOn e (leftMul mul) := by rfl

@[simp, grind =]
theorem apply_evalCoadjointLeftOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ : B) (x : A) :
    e b₁ (evalCoadjointLeftOn e mul b₂ x) = e (mul b₁ b₂) x - e (mul b₂ b₁) x := by
  simp only [evalCoadjointLeftOn_def, LinearMap.sub_apply, map_sub, apply_evalDualActionOn,
    rightMul_apply, leftMul_apply]

/-- Right coadjoint action of `B` on `A` transferred along `evalEquivOfDual e`. -/
noncomputable def evalCoadjointRightOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) : B →ₗ[R] Module.End R A :=
  evalDualActionOn e (rightMul mul)

theorem evalCoadjointRightOn_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) :
    evalCoadjointRightOn e mul = evalDualActionOn e (rightMul mul) := by rfl

@[simp, grind =]
theorem apply_evalCoadjointRightOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (mul : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ : B) (x : A) :
    e b₁ (evalCoadjointRightOn e mul b₂ x) = e (mul b₁ b₂) x := by
  simp only [evalCoadjointRightOn_def, apply_evalDualActionOn, rightMul_apply]

theorem isRep_coadjointOn (e : B ≃ₗ[R] Module.Dual R A) {mul : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsPermMul mul) :
    IsRep mul (coadjointLeftOn e mul) (coadjointRightOn e mul) := by
  have hc := (isRep_coadjoint h).conj e.symm
  have hL : e.symm.conj.toLinearMap ∘ₗ
      (dualAction (rightMul mul) - dualAction (leftMul mul)) = coadjointLeftOn e mul := by
    ext x b; simp [coadjointLeftOn_def, dualActionOn_def]
  simpa only [hL, coadjointRightOn_def, dualActionOn_def] using hc

theorem isRep_evalCoadjointOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    {mul : B →ₗ[R] B →ₗ[R] B} (h : LinearMap.IsPermMul mul) :
    IsRep mul (evalCoadjointLeftOn e mul) (evalCoadjointRightOn e mul) := by
  simpa only [evalCoadjointLeftOn_def, evalCoadjointRightOn_def, evalDualActionOn_def,
    coadjointLeftOn_def, coadjointRightOn_def] using isRep_coadjointOn (evalEquivOfDual e) h

end TransferredDualActions

section Semidirect
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Semidirect product multiplication on `A × V`: `(x, u), (y, v) ↦ (mul x y, l x v + r y u)`. -/
def semidirectMul (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun p q ↦ (mul p.1 q.1, l p.1 q.2 + r q.1 p.2))
    (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
    (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
    (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem semidirectMul_def (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    semidirectMul mul l r = LinearMap.mk₂ R (fun p q : A × V ↦ (mul p.1 q.1, l p.1 q.2 + r q.1 p.2))
      (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
      (fun _ _ _ ↦ by ext <;> simp [smul_add])
      (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
      (fun _ _ _ ↦ by ext <;> simp [smul_add]) := by rfl

@[simp, grind =]
theorem semidirectMul_apply (mul : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (p q : A × V) : semidirectMul mul l r p q = (mul p.1 q.1, l p.1 q.2 + r q.1 p.2) := by rfl

theorem isPermMul_semidirectMul_iff_and (mul : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) :
    LinearMap.IsPermMul (semidirectMul mul l r) ↔ LinearMap.IsPermMul mul ∧ IsRep mul l r := by
  rw [LinearMap.isPermMul_iff, LinearMap.isPermMul_iff, isRep_iff]
  constructor
  · rintro ⟨hAs, hRC⟩
    have hrm (x y : A) (u : V) := (congrArg Prod.snd (hAs (0, u) (x, 0) (y, 0))).symm
    simp only [semidirectMul_apply, map_zero, add_zero, zero_add] at hrm
    refine ⟨⟨fun _ _ _ ↦ by simpa using congrArg Prod.fst (hAs (_, 0) (_, 0) (_, 0)),
        fun _ _ _ ↦ by simpa using congrArg Prod.fst (hRC (_, 0) (_, 0) (_, 0))⟩,
      ⟨fun x y u ↦ ⟨hrm x y u, by
          rw [← hrm x y u, ← hrm y x u]
          simpa using congrArg Prod.snd (hRC (0, u) (x, 0) (y, 0))⟩,
       fun x y w ↦ ⟨by simpa using congrArg Prod.snd (hAs (x, 0) (y, 0) (0, w)),
        by simpa using congrArg Prod.snd (hRC (x, 0) (y, 0) (0, w)),
        by simpa using (congrArg Prod.snd (hAs (x, 0) (0, w) (y, 0))).symm⟩⟩⟩
  · rintro ⟨⟨hA, hRC⟩, ⟨hR, hL⟩⟩
    refine ⟨fun p q s ↦ Prod.ext (hA _ _ _) ?_, fun p q s ↦ Prod.ext (hRC _ _ _) ?_⟩ <;>
      simp only [semidirectMul_apply, map_add]
    · rw [(hL p.1 q.1 s.2).1, (hL p.1 s.1 q.2).2.2, (hR q.1 s.1 p.2).1]; abel
    · rw [(hL p.1 q.1 s.2).2.1, (hL p.1 s.1 q.2).2.1, (hR q.1 s.1 p.2).1,
        (hR s.1 q.1 p.2).1, (hR q.1 s.1 p.2).2]; abel

/-- **Semidirect product characterization**: for a perm multiplication `mul`,
`semidirectMul mul l r` is a perm multiplication iff `(l, r)` is a representation. -/
theorem isPermMul_semidirectMul_iff {mul : A →ₗ[R] A →ₗ[R] A} (h : LinearMap.IsPermMul mul)
    (l r : A →ₗ[R] Module.End R V) :
    LinearMap.IsPermMul (semidirectMul mul l r) ↔ IsRep mul l r := by
  rw [isPermMul_semidirectMul_iff_and]; exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩

theorem IsRepHom.semidirectMap_mul {A₂ V₂ : Type*} [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup V₂] [Module R V₂] {mul₁ : A →ₗ[R] A →ₗ[R] A} {l₁ r₁ : A →ₗ[R] Module.End R V}
    {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {l₂ r₂ : A₂ →ₗ[R] Module.End R V₂}
    {φ : A →ₗ[R] A₂} {f : V →ₗ[R] V₂} (h : IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f)
    (p q : A × V) :
    (φ (semidirectMul mul₁ l₁ r₁ p q).1, f (semidirectMul mul₁ l₁ r₁ p q).2) =
      semidirectMul mul₂ l₂ r₂ (φ p.1, f p.2) (φ q.1, f q.2) := by
  simp only [semidirectMul_apply, map_add, h.map_mul, h.map_l, h.map_r]

end Semidirect

/-! ### 3. Matched Pairs and Bicrossed Products -/

section MatchedPair
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Bicrossed product multiplication on `A × B`, sending
`(a, x), (b, y) ↦ (mulA a b + lB x b + rB y a, mulB x y + lA a y + rA b x)`. -/
def bicrossedMul (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R
    (fun p q ↦ (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
      mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2))
    (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
    (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
    (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem bicrossedMul_def (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    bicrossedMul mulA mulB lA rA lB rB = LinearMap.mk₂ R
      (fun p q : A × B ↦ (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
        mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2))
      (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
      (fun _ _ _ ↦ by ext <;> simp [smul_add])
      (fun _ _ _ ↦ by ext <;> simp [add_assoc, add_left_comm])
      (fun _ _ _ ↦ by ext <;> simp [smul_add]) := by rfl

@[simp, grind =]
theorem bicrossedMul_apply (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (p q : A × B) :
    bicrossedMul mulA mulB lA rA lB rB p q =
      (mulA p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
        mulB p.2 q.2 + lA p.1 q.2 + rA q.1 p.2) := by rfl

/-- A tuple `(mulA, mulB, lA, rA, lB, rB)` is a *matched pair of perm algebras* if `mulA` and
`mulB` are perm multiplications, `(lA, rA)` and `(lB, rB)` are representations, and the four
coupled matched-pair equation families hold. -/
def IsMatchedPair (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  LinearMap.IsPermMul mulA ∧ LinearMap.IsPermMul mulB ∧ IsRep mulA lA rA ∧ IsRep mulB lB rB ∧
    (∀ (x₁ x₂ : A) (y : B),
      lB y (mulA x₁ x₂) = mulA (lB y x₁) x₂ + lB (rA x₁ y) x₂ ∧
      lB y (mulA x₁ x₂) = lB y (mulA x₂ x₁)) ∧
    (∀ (x₁ x₂ : A) (y : B),
      rB y (mulA x₁ x₂) = mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ ∧
      mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁ ∧
      mulA (rB y x₁) x₂ + lB (lA x₁ y) x₂ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁) ∧
    (∀ (x : A) (y₁ y₂ : B),
      lA x (mulB y₁ y₂) = mulB (lA x y₁) y₂ + lA (rB y₁ x) y₂ ∧
      lA x (mulB y₁ y₂) = lA x (mulB y₂ y₁)) ∧
    (∀ (x : A) (y₁ y₂ : B),
      rA x (mulB y₁ y₂) = mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ ∧
      mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁ ∧
      mulB (rA x y₁) y₂ + lA (lB y₁ x) y₂ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁)

theorem isMatchedPair_def (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair mulA mulB lA rA lB rB =
      (LinearMap.IsPermMul mulA ∧ LinearMap.IsPermMul mulB ∧ IsRep mulA lA rA ∧ IsRep mulB lB rB ∧
        (∀ (x₁ x₂ : A) (y : B),
          lB y (mulA x₁ x₂) = mulA (lB y x₁) x₂ + lB (rA x₁ y) x₂ ∧
          lB y (mulA x₁ x₂) = lB y (mulA x₂ x₁)) ∧
        (∀ (x₁ x₂ : A) (y : B),
          rB y (mulA x₁ x₂) = mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ ∧
          mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁ ∧
          mulA (rB y x₁) x₂ + lB (lA x₁ y) x₂ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁) ∧
        (∀ (x : A) (y₁ y₂ : B),
          lA x (mulB y₁ y₂) = mulB (lA x y₁) y₂ + lA (rB y₁ x) y₂ ∧
          lA x (mulB y₁ y₂) = lA x (mulB y₂ y₁)) ∧
        (∀ (x : A) (y₁ y₂ : B),
          rA x (mulB y₁ y₂) = mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ ∧
          mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁ ∧
          mulB (rA x y₁) y₂ + lA (lB y₁ x) y₂ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁)) := by
  rfl

@[simp, grind =]
theorem isMatchedPair_iff {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A} :
    IsMatchedPair mulA mulB lA rA lB rB ↔
      LinearMap.IsPermMul mulA ∧ LinearMap.IsPermMul mulB ∧ IsRep mulA lA rA ∧ IsRep mulB lB rB ∧
        (∀ (x₁ x₂ : A) (y : B),
          lB y (mulA x₁ x₂) = mulA (lB y x₁) x₂ + lB (rA x₁ y) x₂ ∧
          lB y (mulA x₁ x₂) = lB y (mulA x₂ x₁)) ∧
        (∀ (x₁ x₂ : A) (y : B),
          rB y (mulA x₁ x₂) = mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ ∧
          mulA x₁ (rB y x₂) + rB (lA x₂ y) x₁ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁ ∧
          mulA (rB y x₁) x₂ + lB (lA x₁ y) x₂ = mulA x₁ (lB y x₂) + rB (rA x₂ y) x₁) ∧
        (∀ (x : A) (y₁ y₂ : B),
          lA x (mulB y₁ y₂) = mulB (lA x y₁) y₂ + lA (rB y₁ x) y₂ ∧
          lA x (mulB y₁ y₂) = lA x (mulB y₂ y₁)) ∧
        (∀ (x : A) (y₁ y₂ : B),
          rA x (mulB y₁ y₂) = mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ ∧
          mulB y₁ (rA x y₂) + rA (lB y₂ x) y₁ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁ ∧
          mulB (rA x y₁) y₂ + lA (lB y₁ x) y₂ = mulB y₁ (lA x y₂) + rA (rB y₂ x) y₁) := by
  rfl

theorem IsMatchedPair.symm {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (h : IsMatchedPair mulA mulB lA rA lB rB) : IsMatchedPair mulB mulA lB rB lA rA :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun y₁ y₂ x ↦ h.2.2.2.2.2.2.1 x y₁ y₂,
    fun y₁ y₂ x ↦ h.2.2.2.2.2.2.2 x y₁ y₂, fun y x₁ x₂ ↦ h.2.2.2.2.1 x₁ x₂ y,
    fun y x₁ x₂ ↦ h.2.2.2.2.2.1 x₁ x₂ y⟩

theorem isMatchedPair_zero {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    (hA : LinearMap.IsPermMul mulA) (hB : LinearMap.IsPermMul mulB) :
    IsMatchedPair mulA mulB (0 : A →ₗ[R] Module.End R B) 0 (0 : B →ₗ[R] Module.End R A) 0 :=
  ⟨hA, hB, isRep_zero mulA, isRep_zero mulB, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private lemma bicrossed_assoc_add₃ {M : Type*} [AddCommGroup M] [Module R M]
    (μ : M →ₗ[R] M →ₗ[R] M) {x₁ x₂ y₁ y₂ z₁ z₂ : M}
    (h111 : μ (μ x₁ y₁) z₁ = μ x₁ (μ y₁ z₁)) (h112 : μ (μ x₁ y₁) z₂ = μ x₁ (μ y₁ z₂))
    (h121 : μ (μ x₁ y₂) z₁ = μ x₁ (μ y₂ z₁)) (h211 : μ (μ x₂ y₁) z₁ = μ x₂ (μ y₁ z₁))
    (h122 : μ (μ x₁ y₂) z₂ = μ x₁ (μ y₂ z₂)) (h212 : μ (μ x₂ y₁) z₂ = μ x₂ (μ y₁ z₂))
    (h221 : μ (μ x₂ y₂) z₁ = μ x₂ (μ y₂ z₁)) (h222 : μ (μ x₂ y₂) z₂ = μ x₂ (μ y₂ z₂)) :
    μ (μ (x₁ + x₂) (y₁ + y₂)) (z₁ + z₂) = μ (x₁ + x₂) (μ (y₁ + y₂) (z₁ + z₂)) := by
  simp only [map_add, LinearMap.add_apply, h111, h112, h121, h211, h122, h212, h221, h222]

private lemma bicrossed_rcomm_add₃ {M : Type*} [AddCommGroup M] [Module R M]
    (μ : M →ₗ[R] M →ₗ[R] M) {x₁ x₂ y₁ y₂ z₁ z₂ : M}
    (h111 : μ x₁ (μ y₁ z₁) = μ x₁ (μ z₁ y₁)) (h112 : μ x₁ (μ y₁ z₂) = μ x₁ (μ z₂ y₁))
    (h121 : μ x₁ (μ y₂ z₁) = μ x₁ (μ z₁ y₂)) (h211 : μ x₂ (μ y₁ z₁) = μ x₂ (μ z₁ y₁))
    (h122 : μ x₁ (μ y₂ z₂) = μ x₁ (μ z₂ y₂)) (h212 : μ x₂ (μ y₁ z₂) = μ x₂ (μ z₂ y₁))
    (h221 : μ x₂ (μ y₂ z₁) = μ x₂ (μ z₁ y₂)) (h222 : μ x₂ (μ y₂ z₂) = μ x₂ (μ z₂ y₂)) :
    μ (x₁ + x₂) (μ (y₁ + y₂) (z₁ + z₂)) = μ (x₁ + x₂) (μ (z₁ + z₂) (y₁ + y₂)) := by
  simp only [map_add, LinearMap.add_apply, h111, h112, h121, h211, h122, h212, h221, h222]; abel

/-- **Bicrossed product characterization**: `bicrossedMul mulA mulB lA rA lB rB` is a perm
multiplication iff `(mulA, mulB, lA, rA, lB, rB)` is a matched pair of perm algebras. -/
theorem isPermMul_bicrossedMul_iff (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    LinearMap.IsPermMul (bicrossedMul mulA mulB lA rA lB rB) ↔
      IsMatchedPair mulA mulB lA rA lB rB := by
  rw [LinearMap.isPermMul_iff, isMatchedPair_iff]
  let μ := bicrossedMul mulA mulB lA rA lB rB
  change ((∀ u v w, μ (μ u v) w = μ u (μ v w)) ∧ (∀ u v w, μ u (μ v w) = μ u (μ w v))) ↔ _
  constructor
  · rintro ⟨hAs, hRC⟩
    have hrA (x₁ x₂ : A) (y : B) := (congrArg Prod.snd (hAs (0, y) (x₁, 0) (x₂, 0))).symm
    have hrB (y₁ y₂ : B) (x : A) := (congrArg Prod.fst (hAs (x, 0) (0, y₁) (0, y₂))).symm
    simp only [μ, bicrossedMul_apply, map_zero, LinearMap.zero_apply, zero_add, add_zero] at hrA hrB
    refine ⟨⟨fun _ _ _ ↦ by simpa [μ] using congrArg Prod.fst (hAs (_, 0) (_, 0) (_, 0)),
        fun _ _ _ ↦ by simpa [μ] using congrArg Prod.fst (hRC (_, 0) (_, 0) (_, 0))⟩,
      ⟨fun _ _ _ ↦ by simpa [μ] using congrArg Prod.snd (hAs (0, _) (0, _) (0, _)),
        fun _ _ _ ↦ by simpa [μ] using congrArg Prod.snd (hRC (0, _) (0, _) (0, _))⟩,
      ⟨fun x₁ x₂ y ↦ ⟨hrA x₁ x₂ y, by
          rw [← hrA x₁ x₂ y, ← hrA x₂ x₁ y]
          simpa [μ] using congrArg Prod.snd (hRC (0, y) (x₁, 0) (x₂, 0))⟩,
       fun x₁ x₂ y ↦ ⟨by simpa [μ] using congrArg Prod.snd (hAs (x₁, 0) (x₂, 0) (0, y)),
        by simpa [μ] using congrArg Prod.snd (hRC (x₁, 0) (x₂, 0) (0, y)),
        by simpa [μ] using (congrArg Prod.snd (hAs (x₁, 0) (0, y) (x₂, 0))).symm⟩⟩,
      ⟨fun y₁ y₂ x ↦ ⟨hrB y₁ y₂ x, by
          rw [← hrB y₁ y₂ x, ← hrB y₂ y₁ x]
          simpa [μ] using congrArg Prod.fst (hRC (x, 0) (0, y₁) (0, y₂))⟩,
       fun y₁ y₂ x ↦ ⟨by simpa [μ] using congrArg Prod.fst (hAs (0, y₁) (0, y₂) (x, 0)),
        by simpa [μ] using congrArg Prod.fst (hRC (0, y₁) (0, y₂) (x, 0)),
        by simpa [μ] using (congrArg Prod.fst (hAs (0, y₁) (x, 0) (0, y₂))).symm⟩⟩,
      fun x₁ x₂ y ↦ ⟨by simpa [μ] using (congrArg Prod.fst (hAs (0, y) (x₁, 0) (x₂, 0))).symm,
        by simpa [μ] using congrArg Prod.fst (hRC (0, y) (x₁, 0) (x₂, 0))⟩,
      fun x₁ x₂ y ↦ ⟨by simpa [μ] using congrArg Prod.fst (hAs (x₁, 0) (x₂, 0) (0, y)),
        by simpa [μ] using congrArg Prod.fst (hRC (x₁, 0) (x₂, 0) (0, y)),
        by simpa [μ] using congrArg Prod.fst (hAs (x₁, 0) (0, y) (x₂, 0))⟩,
      fun x y₁ y₂ ↦ ⟨by simpa [μ] using (congrArg Prod.snd (hAs (x, 0) (0, y₁) (0, y₂))).symm,
        by simpa [μ] using congrArg Prod.snd (hRC (x, 0) (0, y₁) (0, y₂))⟩,
      fun x y₁ y₂ ↦ ⟨by simpa [μ] using congrArg Prod.snd (hAs (0, y₁) (0, y₂) (x, 0)),
        by simpa [μ] using congrArg Prod.snd (hRC (0, y₁) (0, y₂) (x, 0)),
        by simpa [μ] using congrArg Prod.snd (hAs (0, y₁) (x, 0) (0, y₂))⟩⟩
  · rintro ⟨hmulA, hmulB, hRepA, hRepB, h1, h2, h3, h4⟩
    have hSplit (p : A × B) : p = (p.1, (0 : B)) + ((0 : A), p.2) := by ext <;> simp
    refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩ <;> rw [hSplit u, hSplit v, hSplit w]
    · exact bicrossed_assoc_add₃ μ (by ext <;> simp [μ, hmulA.mul_assoc])
        (by ext <;> simp [μ, (h2 _ _ _).1, hRepA.l_mul])
        (by ext <;> simp [μ, (h2 _ _ _).2.2, hRepA.l_comp_r_eq_r_comp_l])
        (by ext <;> simp [μ, (h1 _ _ _).1, hRepA.r_mul])
        (by ext <;> simp [μ, (h3 _ _ _).1, hRepB.r_mul])
        (by ext <;> simp [μ, (h4 _ _ _).2.2, hRepB.l_comp_r_eq_r_comp_l])
        (by ext <;> simp [μ, (h4 _ _ _).1, hRepB.l_mul]) (by ext <;> simp [μ, hmulB.mul_assoc])
    · exact bicrossed_rcomm_add₃ μ (by ext <;> simp [μ, hmulA.mul_right_comm])
        (by ext <;> simp [μ, (h2 _ _ _).2.1, hRepA.l_comp_l_eq_l_comp_r])
        (by ext <;> simp [μ, (h2 _ _ _).2.1, hRepA.l_comp_l_eq_l_comp_r])
        (by ext <;> simp [μ, (h1 _ _ _).2, hRepA.r_mul_swap])
        (by ext <;> simp [μ, (h3 _ _ _).2, hRepB.r_mul_swap])
        (by ext <;> simp [μ, (h4 _ _ _).2.1, hRepB.l_comp_l_eq_l_comp_r])
        (by ext <;> simp [μ, (h4 _ _ _).2.1, hRepB.l_comp_l_eq_l_comp_r])
        (by ext <;> simp [μ, hmulB.mul_right_comm])

end MatchedPair

/-! ### 4. Invariant Bilinear Forms, Frobenius Perm Algebras, and Manin Triples -/

section Frobenius
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear form `B` is *invariant* with respect to `mul` if
`B (mul x y) z = B y (mul z x) - B y (mul x z)` for all `x, y, z : A`. -/
def IsInvariantBilin (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) : Prop :=
  ∀ x y z : A, B (mul x y) z = B y (mul z x) - B y (mul x z)

theorem isInvariantBilin_def (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) :
    IsInvariantBilin mul B = (∀ x y z : A, B (mul x y) z = B y (mul z x) - B y (mul x z)) := by
  rfl

@[simp, grind =]
theorem isInvariantBilin_iff {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R} :
    IsInvariantBilin mul B ↔ ∀ x y z : A, B (mul x y) z = B y (mul z x) - B y (mul x z) := by
  rfl

theorem isInvariantBilin_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    IsInvariantBilin mul (0 : A →ₗ[R] A →ₗ[R] R) := fun _ _ _ ↦ by simp

theorem IsInvariantBilin.add {mul : A →ₗ[R] A →ₗ[R] A} {B₁ B₂ : A →ₗ[R] A →ₗ[R] R}
    (h₁ : IsInvariantBilin mul B₁) (h₂ : IsInvariantBilin mul B₂) :
    IsInvariantBilin mul (B₁ + B₂) := fun x y z ↦ by
  simp only [LinearMap.add_apply, h₁ x y z, h₂ x y z]; abel

theorem IsInvariantBilin.neg {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsInvariantBilin mul B) : IsInvariantBilin mul (-B) := fun x y z ↦ by
  simp only [LinearMap.neg_apply, h x y z]; abel

theorem IsInvariantBilin.smul (c : R) {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsInvariantBilin mul B) : IsInvariantBilin mul (c • B) := fun x y z ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h x y z, mul_sub]

/-- An `R`-bilinear form `B` is *skew-symmetric* if `B x y = -B y x` for all `x, y : A`. -/
def IsSkewSymmBilin (B : A →ₗ[R] A →ₗ[R] R) : Prop := ∀ x y : A, B x y = -B y x

theorem isSkewSymmBilin_def (B : A →ₗ[R] A →ₗ[R] R) :
    IsSkewSymmBilin B = (∀ x y : A, B x y = -B y x) := by rfl

@[simp, grind =]
theorem isSkewSymmBilin_iff {B : A →ₗ[R] A →ₗ[R] R} :
    IsSkewSymmBilin B ↔ ∀ x y : A, B x y = -B y x := by rfl

theorem isSkewSymmBilin_zero : IsSkewSymmBilin (0 : A →ₗ[R] A →ₗ[R] R) := fun _ _ ↦ by simp

theorem IsSkewSymmBilin.add {B₁ B₂ : A →ₗ[R] A →ₗ[R] R} (h₁ : IsSkewSymmBilin B₁)
    (h₂ : IsSkewSymmBilin B₂) : IsSkewSymmBilin (B₁ + B₂) := fun x y ↦ by
  simp only [LinearMap.add_apply, h₁ x y, h₂ x y]; abel

theorem IsSkewSymmBilin.neg {B : A →ₗ[R] A →ₗ[R] R} (h : IsSkewSymmBilin B) :
    IsSkewSymmBilin (-B) := fun x y ↦ by simp only [LinearMap.neg_apply, h x y]

theorem IsSkewSymmBilin.smul (c : R) {B : A →ₗ[R] A →ₗ[R] R} (h : IsSkewSymmBilin B) :
    IsSkewSymmBilin (c • B) := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h x y, mul_neg]

theorem IsSkewSymmBilin.separatingRight_iff_separatingLeft {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsSkewSymmBilin B) : B.SeparatingRight ↔ B.SeparatingLeft :=
  ⟨fun hR x hx ↦ hR x fun y ↦ by rw [h y x, hx y, neg_zero],
   fun hL y hy ↦ hL y fun x ↦ by rw [h y x, hy x, neg_zero]⟩

theorem IsSkewSymmBilin.nondegenerate_of_separatingLeft {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsSkewSymmBilin B) (hL : B.SeparatingLeft) : B.Nondegenerate :=
  ⟨hL, h.separatingRight_iff_separatingLeft.mpr hL⟩

theorem IsInvariantBilin.apply_swap_eq_of_isSkewSymmBilin {mul : A →ₗ[R] A →ₗ[R] A}
    {B : A →ₗ[R] A →ₗ[R] R} (hInv : IsInvariantBilin mul B) (hSkew : IsSkewSymmBilin B)
    (x y z : A) : B (mul x y) z = B x (mul z y) := by
  rw [hInv x y z, hSkew x (mul z y), hInv z y x]; abel

/-- A pair `(mul, B)` is a *Frobenius perm algebra* if `mul` is a perm multiplication and `B` is
nondegenerate and invariant. -/
def IsFrobenius (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) : Prop :=
  LinearMap.IsPermMul mul ∧ B.Nondegenerate ∧ IsInvariantBilin mul B

theorem isFrobenius_def (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) :
    IsFrobenius mul B = (LinearMap.IsPermMul mul ∧ B.Nondegenerate ∧ IsInvariantBilin mul B) := by
  rfl

@[simp, grind =]
theorem isFrobenius_iff {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R} :
    IsFrobenius mul B ↔ LinearMap.IsPermMul mul ∧ B.Nondegenerate ∧ IsInvariantBilin mul B := by
  rfl

theorem IsFrobenius.isPermMul {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsFrobenius mul B) : LinearMap.IsPermMul mul := h.1

theorem IsFrobenius.nondegenerate {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsFrobenius mul B) : B.Nondegenerate := h.2.1

theorem IsFrobenius.isInvariantBilin {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsFrobenius mul B) : IsInvariantBilin mul B := h.2.2

theorem isFrobenius_zero [Subsingleton A] (mul : A →ₗ[R] A →ₗ[R] A) :
    IsFrobenius mul (0 : A →ₗ[R] A →ₗ[R] R) :=
  ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    ⟨fun x _ ↦ Subsingleton.elim x 0, fun y _ ↦ Subsingleton.elim y 0⟩, isInvariantBilin_zero mul⟩

/-- A pair `(mul, B)` is a *skew-symmetric Frobenius perm algebra* if `IsFrobenius mul B` and
`IsSkewSymmBilin B`. -/
def IsSkewSymmFrobenius (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) : Prop :=
  IsFrobenius mul B ∧ IsSkewSymmBilin B

theorem isSkewSymmFrobenius_def (mul : A →ₗ[R] A →ₗ[R] A) (B : A →ₗ[R] A →ₗ[R] R) :
    IsSkewSymmFrobenius mul B = (IsFrobenius mul B ∧ IsSkewSymmBilin B) := by rfl

@[simp, grind =]
theorem isSkewSymmFrobenius_iff {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R} :
    IsSkewSymmFrobenius mul B ↔ IsFrobenius mul B ∧ IsSkewSymmBilin B := by rfl

theorem isSkewSymmFrobenius_iff_expanded {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R} :
    IsSkewSymmFrobenius mul B ↔
      LinearMap.IsPermMul mul ∧ IsSkewSymmBilin B ∧ B.Nondegenerate ∧ IsInvariantBilin mul B :=
  ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.1, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.2.1, h.2.2.2⟩, h.2.1⟩⟩

theorem IsSkewSymmFrobenius.isFrobenius {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsSkewSymmFrobenius mul B) : IsFrobenius mul B := h.1

theorem IsSkewSymmFrobenius.isSkewSymmBilin {mul : A →ₗ[R] A →ₗ[R] A} {B : A →ₗ[R] A →ₗ[R] R}
    (h : IsSkewSymmFrobenius mul B) : IsSkewSymmBilin B := h.2

theorem isSkewSymmFrobenius_zero [Subsingleton A] (mul : A →ₗ[R] A →ₗ[R] A) :
    IsSkewSymmFrobenius mul (0 : A →ₗ[R] A →ₗ[R] R) :=
  ⟨isFrobenius_zero mul, isSkewSymmBilin_zero⟩

/-- **Adjoint–coadjoint equivalence** on a skew-symmetric Frobenius perm algebra. -/
theorem IsSkewSymmFrobenius.isRepEquiv_adjoint_coadjoint {mul : A →ₗ[R] A →ₗ[R] A}
    {B : A →ₗ[R] A →ₗ[R] R} (h : IsSkewSymmFrobenius mul B) (e : A ≃ₗ[R] Module.Dual R A)
    (he : ∀ x y : A, e x y = B x y) :
    IsRepEquiv (leftMul mul) (rightMul mul)
      (dualAction (rightMul mul) - dualAction (leftMul mul)) (dualAction (rightMul mul)) e := by
  intro x y
  refine ⟨LinearMap.ext fun z ↦ ?_, LinearMap.ext fun z ↦ ?_⟩
  · simp only [leftMul_apply, LinearMap.sub_apply, dualAction_apply, rightMul_apply, he]
    exact h.isFrobenius.isInvariantBilin x y z
  · simp only [rightMul_apply, dualAction_apply, he]
    exact h.isFrobenius.isInvariantBilin.apply_swap_eq_of_isSkewSymmBilin h.isSkewSymmBilin y x z

end Frobenius

section ManinTriple
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Standard skew-symmetric Manin pairing `((x, a), (y, b)) ↦ e b x - e a y` on `A × B`. -/
def bicrossedManinPairing (e : B ≃ₗ[R] Module.Dual R A) : (A × B) →ₗ[R] (A × B) →ₗ[R] R :=
  LinearMap.mk₂ R (fun p q ↦ e q.2 p.1 - e p.2 q.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_sub])

theorem bicrossedManinPairing_def (e : B ≃ₗ[R] Module.Dual R A) :
    bicrossedManinPairing e = LinearMap.mk₂ R (fun p q : A × B ↦ e q.2 p.1 - e p.2 q.1)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_sub])
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_sub]) := by rfl

@[simp, grind =]
theorem bicrossedManinPairing_apply (e : B ≃ₗ[R] Module.Dual R A) (p q : A × B) :
    bicrossedManinPairing e p q = e q.2 p.1 - e p.2 q.1 := by rfl

theorem bicrossedManinPairing_inl_inl (e : B ≃ₗ[R] Module.Dual R A) (x y : A) :
    bicrossedManinPairing e (x, 0) (y, 0) = 0 := by simp

theorem bicrossedManinPairing_inr_inr (e : B ≃ₗ[R] Module.Dual R A) (a b : B) :
    bicrossedManinPairing e (0, a) (0, b) = 0 := by simp

theorem bicrossedManinPairing_isSkewSymmBilin (e : B ≃ₗ[R] Module.Dual R A) :
    IsSkewSymmBilin (bicrossedManinPairing e) := fun p q ↦ by
  simp only [bicrossedManinPairing_apply, neg_sub]

theorem bicrossedManinPairing_nondegenerate_of_eval_injective (e : B ≃ₗ[R] Module.Dual R A)
    (hEval : Function.Injective (Module.Dual.eval R A)) :
    (bicrossedManinPairing e).Nondegenerate := by
  refine (bicrossedManinPairing_isSkewSymmBilin e).nondegenerate_of_separatingLeft fun p hp ↦ ?_
  ext
  · apply hEval; ext ξ
    have h0 := hp (0, e.symm ξ)
    simp only [bicrossedManinPairing_apply, e.apply_symm_apply, map_zero, sub_zero] at h0
    simpa only [Module.Dual.eval_apply, Prod.fst_zero, map_zero, LinearMap.zero_apply] using h0
  · apply e.injective; ext y
    have h0 := hp (y, 0)
    simp only [bicrossedManinPairing_apply, map_zero, LinearMap.zero_apply, zero_sub,
      neg_eq_zero] at h0
    simpa only [Prod.snd_zero, map_zero, LinearMap.zero_apply] using h0

theorem bicrossedManinPairing_nondegenerate [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) : (bicrossedManinPairing e).Nondegenerate :=
  bicrossedManinPairing_nondegenerate_of_eval_injective e (Module.evalEquiv R A).injective

theorem bicrossedManinPairing_coadjoint_isInvariantBilin [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) :
    IsInvariantBilin
      (bicrossedMul mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
        (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB))
      (bicrossedManinPairing e) := by
  intro u v w
  simp only [bicrossedManinPairing_apply, bicrossedMul_apply, map_add, LinearMap.add_apply,
    apply_coadjointLeftOn, apply_coadjointRightOn, apply_evalCoadjointLeftOn,
    apply_evalCoadjointRightOn]
  abel

/-- A multiplication `mulD` forms a *(standard) Manin triple of perm algebras* extending
`(mulA, mulB)` along `e : B ≃ₗ[R] Module.Dual R A` if `mulD` restricts to `mulA` on `A × 0` and
`mulB` on `0 × B` and `(mulD, bicrossedManinPairing e)` is a Frobenius perm algebra. -/
def IsManinTriple (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (e : B ≃ₗ[R] Module.Dual R A) (mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)) : Prop :=
  (∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0)) ∧
    (∀ a b : B, mulD (0, a) (0, b) = (0, mulB a b)) ∧
    IsFrobenius mulD (bicrossedManinPairing e)

theorem isManinTriple_def (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (e : B ≃ₗ[R] Module.Dual R A) (mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)) :
    IsManinTriple mulA mulB e mulD =
      ((∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0)) ∧
        (∀ a b : B, mulD (0, a) (0, b) = (0, mulB a b)) ∧
        IsFrobenius mulD (bicrossedManinPairing e)) := by rfl

@[simp, grind =]
theorem isManinTriple_iff {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {e : B ≃ₗ[R] Module.Dual R A} {mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)} :
    IsManinTriple mulA mulB e mulD ↔
      (∀ x y : A, mulD (x, 0) (y, 0) = (mulA x y, 0)) ∧
        (∀ a b : B, mulD (0, a) (0, b) = (0, mulB a b)) ∧
        IsFrobenius mulD (bicrossedManinPairing e) := by rfl

theorem IsManinTriple.isFrobenius {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {e : B ≃ₗ[R] Module.Dual R A} {mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)}
    (h : IsManinTriple mulA mulB e mulD) : IsFrobenius mulD (bicrossedManinPairing e) := h.2.2

theorem IsManinTriple.isSkewSymmFrobenius {mulA : A →ₗ[R] A →ₗ[R] A}
    {mulB : B →ₗ[R] B →ₗ[R] B} {e : B ≃ₗ[R] Module.Dual R A}
    {mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)} (h : IsManinTriple mulA mulB e mulD) :
    IsSkewSymmFrobenius mulD (bicrossedManinPairing e) :=
  ⟨h.2.2, bicrossedManinPairing_isSkewSymmBilin e⟩

/-- Uniqueness of the Manin-triple multiplication on `A × B`. -/
theorem IsManinTriple.eq_bicrossedMul [Module.IsReflexive R A]
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {e : B ≃ₗ[R] Module.Dual R A} {mulD : (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B)}
    (h : IsManinTriple mulA mulB e mulD) :
    mulD = bicrossedMul mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
      (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB) := by
  have hInv := h.isFrobenius.isInvariantBilin
  have hSwap := hInv.apply_swap_eq_of_isSkewSymmBilin (bicrossedManinPairing_isSkewSymmBilin e)
  have hAB (x : A) (b : B) :
      mulD (x, 0) (0, b) = (evalCoadjointRightOn e mulB b x, coadjointLeftOn e mulA x b) := by
    ext
    · apply (Module.evalEquiv R A).injective; ext ξ; obtain ⟨a, rfl⟩ := e.surjective ξ
      have h2 := hSwap (x, 0) (0, b) (0, a)
      simp only [h.2.1 a b, bicrossedManinPairing_apply, map_zero, sub_zero] at h2
      simpa [apply_evalCoadjointRightOn] using h2
    · apply e.injective; ext y; have h2 := hInv (x, 0) (0, b) (y, 0)
      rw [h.1 y x, h.1 x y] at h2
      simp only [bicrossedManinPairing_apply, map_zero, LinearMap.zero_apply, zero_sub] at h2
      exact neg_injective (by simp only [apply_coadjointLeftOn]; rw [h2]; abel)
  have hBA (a : B) (y : A) :
      mulD (0, a) (y, 0) = (evalCoadjointLeftOn e mulB a y, coadjointRightOn e mulA y a) := by
    ext
    · apply (Module.evalEquiv R A).injective; ext ξ; obtain ⟨b, rfl⟩ := e.surjective ξ
      have h2 := hInv (0, a) (y, 0) (0, b)
      rw [h.2.1 b a, h.2.1 a b] at h2
      simp only [bicrossedManinPairing_apply, map_zero, sub_zero] at h2
      simpa [apply_evalCoadjointLeftOn] using h2
    · apply e.injective; ext x; have h2 := hSwap (0, a) (y, 0) (x, 0)
      rw [h.1 x y] at h2
      simp only [bicrossedManinPairing_apply, map_zero, LinearMap.zero_apply, zero_sub] at h2
      exact neg_injective (by simpa [apply_coadjointRightOn] using h2)
  apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
  have hSplit (u : A × B) : u = (u.1, (0 : B)) + ((0 : A), u.2) := by ext <;> simp
  conv_lhs => rw [hSplit p, hSplit q]
  simp only [map_add, LinearMap.add_apply, h.1, h.2.1, hAB, hBA, bicrossedMul_apply]
  ext <;> simp; abel

theorem isManinTriple_bicrossedMul_iff [Module.IsReflexive R A]
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) (e : B ≃ₗ[R] Module.Dual R A) :
    IsManinTriple mulA mulB e
        (bicrossedMul mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
          (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB)) ↔
      IsMatchedPair mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
        (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB) :=
  ⟨fun h ↦ (isPermMul_bicrossedMul_iff _ _ _ _ _ _).mp h.isFrobenius.isPermMul,
   fun h ↦ ⟨fun x y ↦ by simp, fun a b ↦ by simp, (isPermMul_bicrossedMul_iff _ _ _ _ _ _).mpr h,
     bicrossedManinPairing_nondegenerate e,
     bicrossedManinPairing_coadjoint_isInvariantBilin e mulA mulB⟩⟩

/-- **Manin triple ↔ matched pair equivalence**: when `A` is reflexive, a Manin triple
extending `(mulA, mulB)` with `bicrossedManinPairing e` exists iff `(mulA, mulB)` with the
coadjoint actions forms a matched pair. -/
theorem exists_isManinTriple_iff_isMatchedPair [Module.IsReflexive R A]
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) (e : B ≃ₗ[R] Module.Dual R A) :
    (∃ mulD, IsManinTriple mulA mulB e mulD) ↔
      IsMatchedPair mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
        (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB) := by
  refine ⟨fun ⟨mulD, hD⟩ ↦ ?_, fun hMP ↦ ⟨_, (isManinTriple_bicrossedMul_iff mulA mulB e).mpr hMP⟩⟩
  rw [hD.eq_bicrossedMul] at hD
  exact (isManinTriple_bicrossedMul_iff mulA mulB e).mp hD

end ManinTriple

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Two-dimensional perm multiplication `(x₁, x₂) · (y₁, y₂) = (x₁ * y₁, x₂ * y₁)` on `R × R`. -/
def rightProjPermMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add])
    (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_left_comm])

theorem rightProjPermMul_def (R : Type*) [CommRing R] :
    rightProjPermMul R = LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.2 * y.1))
      (fun _ _ _ ↦ by ext <;> simp [add_mul])
      (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by ext <;> simp [mul_add])
      (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_left_comm]) := by rfl

@[simp, grind =]
theorem rightProjPermMul_apply (R : Type*) [CommRing R] (x y : R × R) :
    rightProjPermMul R x y = (x.1 * y.1, x.2 * y.1) := by rfl

theorem isPermMul_rightProjPermMul (R : Type*) [CommRing R] :
    LinearMap.IsPermMul (rightProjPermMul R) :=
  ⟨fun x y z ↦ by ext <;> simp [mul_assoc], fun x y z ↦ by ext <;> simp [mul_left_comm, mul_comm]⟩

theorem not_comm_rightProjPermMul (R : Type*) [CommRing R] [Nontrivial R] :
    rightProjPermMul R (1, 0) (0, 1) ≠ rightProjPermMul R (0, 1) (1, 0) := fun h ↦ by
  have hs := congrArg Prod.snd h
  simp only [rightProjPermMul_apply, mul_one, mul_zero] at hs
  exact zero_ne_one hs

/-- Standard skew-symmetric bilinear form `((x₁, x₂), (y₁, y₂)) ↦ x₁ * y₂ - x₂ * y₁` on `R × R`.
-/
def stdSkewBilin (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem stdSkewBilin_def (R : Type*) [CommRing R] :
    stdSkewBilin R = LinearMap.mk₂ R (fun x y : R × R ↦ x.1 * y.2 - x.2 * y.1)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := by rfl

@[simp, grind =]
theorem stdSkewBilin_apply (R : Type*) [CommRing R] (x y : R × R) :
    stdSkewBilin R x y = x.1 * y.2 - x.2 * y.1 := by rfl

theorem isSkewSymmFrobenius_rightProjPermMul (R : Type*) [CommRing R] :
    IsSkewSymmFrobenius (rightProjPermMul R) (stdSkewBilin R) := by
  have hSkew : IsSkewSymmBilin (stdSkewBilin R) := fun x y ↦ by
    simp only [stdSkewBilin_apply]; ring
  have hLeft : (stdSkewBilin R).SeparatingLeft := fun x hx ↦ by
    have h0 := hx (0, 1); have h1 := hx (1, 0)
    simp only [stdSkewBilin_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h0 h1
    exact Prod.ext h0 h1
  refine ⟨⟨isPermMul_rightProjPermMul R, hSkew.nondegenerate_of_separatingLeft hLeft,
    fun x y z ↦ ?_⟩, hSkew⟩
  simp only [stdSkewBilin_apply, rightProjPermMul_apply]; ring

/-- Associative multiplication `(x₁, x₂) · (y₁, y₂) = (x₁ * y₁, x₁ * y₂)` on `R × R` failing
right-factor commutativity over nontrivial `R`. -/
def leftProjNonPermMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add])
    (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_left_comm])

theorem leftProjNonPermMul_def (R : Type*) [CommRing R] :
    leftProjNonPermMul R = LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, x.1 * y.2))
      (fun _ _ _ ↦ by ext <;> simp [add_mul])
      (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by ext <;> simp [mul_add])
      (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul, mul_left_comm]) := by rfl

@[simp, grind =]
theorem leftProjNonPermMul_apply (R : Type*) [CommRing R] (x y : R × R) :
    leftProjNonPermMul R x y = (x.1 * y.1, x.1 * y.2) := by rfl

theorem isAssociative_leftProjNonPermMul (R : Type*) [CommRing R] :
    LinearMap.IsAssociative (leftProjNonPermMul R) := fun x y z ↦ by
  ext <;> simp [mul_assoc]

theorem not_isPermMul_leftProjNonPermMul (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ LinearMap.IsPermMul (leftProjNonPermMul R) := fun h ↦ by
  have hs := congrArg Prod.snd (h.mul_right_comm (1, 0) (1, 0) (0, 1))
  simp only [leftProjNonPermMul_apply, mul_one, mul_zero] at hs
  exact one_ne_zero hs

/-- Non-trivial Manin-triple witness on `(R × R) × Module.Dual R (R × R)`. -/
private theorem rightProj_maninTriple_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let e := LinearEquiv.refl R (Module.Dual R (R × R))
    let lA := coadjointLeftOn e (rightProjPermMul R)
    let rA := coadjointRightOn e (rightProjPermMul R)
    lA ≠ 0 ∧ rA ≠ 0 ∧
      IsManinTriple (rightProjPermMul R) (0 : Module.Dual R (R × R) →ₗ[R]
        Module.Dual R (R × R) →ₗ[R] Module.Dual R (R × R)) e
        (bicrossedMul (rightProjPermMul R) 0 lA rA 0 0) := by
  intro e lA rA
  let b : Module.Dual R (R × R) := LinearMap.snd R R R
  have hlA : lA ≠ 0 := fun h ↦ by
    have h0 : e (lA (0, 1) b) (1, 0) = 0 := by rw [h]; simp
    have h1 : e (lA (0, 1) b) (1, 0) = -1 := by
      dsimp only [lA, b]; rw [apply_coadjointLeftOn]; simp [e]
    exact one_ne_zero (neg_eq_zero.mp (h1.symm.trans h0))
  have hrA : rA ≠ 0 := fun h ↦ by
    have h0 : e (rA (1, 0) b) (0, 1) = 0 := by rw [h]; simp
    have h1 : e (rA (1, 0) b) (0, 1) = 1 := by
      dsimp only [rA, b]; rw [apply_coadjointRightOn]; simp [e]
    exact one_ne_zero (h1.symm.trans h0)
  have hMP : IsMatchedPair (rightProjPermMul R) (0 : Module.Dual R (R × R) →ₗ[R]
      Module.Dual R (R × R) →ₗ[R] Module.Dual R (R × R)) lA rA 0 0 :=
    ⟨isPermMul_rightProjPermMul R, LinearMap.isPermMul_zero,
      isRep_coadjointOn e (isPermMul_rightProjPermMul R), isRep_zero 0,
      fun _ _ _ ↦ ⟨by ext <;> simp, by ext <;> simp⟩,
      fun _ _ _ ↦ ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp⟩,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hZero : evalCoadjointLeftOn e (0 : Module.Dual R (R × R) →ₗ[R]
      Module.Dual R (R × R) →ₗ[R] Module.Dual R (R × R)) = 0 ∧
      evalCoadjointRightOn e (0 : Module.Dual R (R × R) →ₗ[R]
      Module.Dual R (R × R) →ₗ[R] Module.Dual R (R × R)) = 0 := by
    simp [evalCoadjointLeftOn_def, evalCoadjointRightOn_def]
  have hMT := (isManinTriple_bicrossedMul_iff (rightProjPermMul R) 0 e).mpr
    (by simpa only [hZero.1, hZero.2] using hMP)
  exact ⟨hlA, hrA, by simpa only [hZero.1, hZero.2] using hMT⟩

end Witnesses

end PermAlgebra

end
