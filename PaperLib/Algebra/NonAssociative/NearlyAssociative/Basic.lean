module

public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nearly Associative Magmas, One-Sided Commutative Algebras, and Bicommutative Algebras

A magma or nonassociative algebra `A` is *nearly associative* if `(x * y) * z = y * (z * x)` for
all `x, y, z : A`, an *L-algebra* (left-commutative) if `x * (y * z) = y * (x * z)`, an
*R-algebra* (right-commutative) if `(x * y) * z = (x * z) * y`, and an *LR-algebra*
(bicommutative) if it is simultaneously left- and right-commutative. This module develops these
magma-level classes under standard Lean axioms, proves transfer across multiplicative equivalences
and duality under `MulOpposite`, establishes operator characterizations via `LinearMap.mulLeft`
and `LinearMap.mulRight`, and constructs concrete three- and six-dimensional separation algebras
over `ℚ`.

## Main declarations

- `NearlyAssociative.IsNearlyAssociative`, `NearlyAssociative.IsLAlgebra`,
  `NearlyAssociative.IsRAlgebra`, `NearlyAssociative.IsLRAlgebra`: magma typeclasses and `@[simp]`
  `_iff` characterizations.
- `MulEquiv.isNearlyAssociative_iff`, `MulEquiv.isLAlgebra_iff`, `MulEquiv.isRAlgebra_iff`,
  `MulEquiv.isLRAlgebra_iff`: transfer across multiplicative equivalences.
- `NearlyAssociative.instIsNearlyAssociativeMulOpposite`,
  `NearlyAssociative.instIsLAlgebraMulOpposite`, `NearlyAssociative.instIsRAlgebraMulOpposite`,
  `NearlyAssociative.instIsLRAlgebraMulOpposite`, `NearlyAssociative.isNearlyAssociative_mop_iff`,
  `NearlyAssociative.isLAlgebra_mop_iff`, `NearlyAssociative.isRAlgebra_mop_iff`,
  `NearlyAssociative.isLRAlgebra_mop_iff`: behavior on the opposite magma `Aᵐᵒᵖ`.
- `NearlyAssociative.instIsNearlyAssociativeOfSemigroupOfIsLRAlgebra`,
  `NearlyAssociative.instIsNearlyAssociativeOfCommSemigroup`,
  `NearlyAssociative.instIsLRAlgebraOfCommSemigroup`: associative and commutative instances.
- `NearlyAssociative.isNearlyAssociative_iff_mulLeft_comp`,
  `NearlyAssociative.isNearlyAssociative_iff_mulLeft_mulRight`,
  `NearlyAssociative.isNearlyAssociative_iff_mulRight_mulLeft`,
  `NearlyAssociative.isLAlgebra_iff_mulLeft_comm`,
  `NearlyAssociative.isRAlgebra_iff_mulRight_comm`: left and right multiplication operator criteria.
- `NearlyAssociative.ThreeDimBicommutative`, `NearlyAssociative.SixDimNearlyAssoc`: concrete
  `ℚ`-algebras separating `IsLRAlgebra` and `IsNearlyAssociative`.

## References

* Elisabete Barreiro, Saïd Benayadi, Carla Rizzo, *Bialgebra theory for nearly associative
  algebras and LR-algebras: Equivalence, characterization, and LR-Yang-Baxter equation*,
  arXiv:2409.00390 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NearlyAssociative

/-! ### 1. Nearly associative, L-, R-, and LR-magmas -/

section Magma

/-- A magma `A` is *nearly associative* if `(x * y) * z = y * (z * x)` for all `x, y, z : A`. -/
class IsNearlyAssociative (A : Type*) [Mul A] : Prop where
  /-- Cyclic associativity law in a nearly associative magma: `(x * y) * z = y * (z * x)`. -/
  nearly_assoc : ∀ x y z : A, x * y * z = y * (z * x)

/-- A magma `A` is an *L-algebra* (left-commutative) if `x * (y * z) = y * (x * z)` for all
`x, y, z : A`. -/
class IsLAlgebra (A : Type*) [Mul A] : Prop where
  /-- Left-commutativity law in an L-algebra: `x * (y * z) = y * (x * z)`. -/
  left_comm_mul : ∀ x y z : A, x * (y * z) = y * (x * z)

/-- A magma `A` is an *R-algebra* (right-commutative) if `(x * y) * z = (x * z) * y` for all
`x, y, z : A`. -/
class IsRAlgebra (A : Type*) [Mul A] : Prop where
  /-- Right-commutativity law in an R-algebra: `(x * y) * z = (x * z) * y`. -/
  right_comm_mul : ∀ x y z : A, x * y * z = x * z * y

/-- A magma `A` is an *LR-algebra* (bicommutative) if it is simultaneously an L-algebra and an
R-algebra. -/
class IsLRAlgebra (A : Type*) [Mul A] : Prop extends IsLAlgebra A, IsRAlgebra A

/-- Characterization of `IsNearlyAssociative A` by `(x * y) * z = y * (z * x)`. -/
theorem isNearlyAssociative_iff (A : Type*) [Mul A] :
    IsNearlyAssociative A ↔ ∀ x y z : A, x * y * z = y * (z * x) :=
  ⟨fun h ↦ h.nearly_assoc, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsLAlgebra A` by `x * (y * z) = y * (x * z)`. -/
theorem isLAlgebra_iff (A : Type*) [Mul A] :
    IsLAlgebra A ↔ ∀ x y z : A, x * (y * z) = y * (x * z) :=
  ⟨fun h ↦ h.left_comm_mul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsRAlgebra A` by `(x * y) * z = (x * z) * y`. -/
theorem isRAlgebra_iff (A : Type*) [Mul A] :
    IsRAlgebra A ↔ ∀ x y z : A, x * y * z = x * z * y :=
  ⟨fun h ↦ h.right_comm_mul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsLRAlgebra A` as `IsLAlgebra A ∧ IsRAlgebra A`. -/
theorem isLRAlgebra_iff (A : Type*) [Mul A] : IsLRAlgebra A ↔ IsLAlgebra A ∧ IsRAlgebra A :=
  ⟨fun h ↦ ⟨h.toIsLAlgebra, h.toIsRAlgebra⟩, fun ⟨hl, hr⟩ ↦ { hl, hr with }⟩

end Magma

end NearlyAssociative

section MulEquiv

open NearlyAssociative

variable {A B : Type*} [Mul A] [Mul B]

private lemma mulEquiv_forall3_iff (e : A ≃* B)
    (P : A → A → A → Prop) (Q : B → B → B → Prop)
    (hPQ : ∀ a b c : A, P a b c → Q (e a) (e b) (e c))
    (hQP : ∀ a b c : B, Q a b c → P (e.symm a) (e.symm b) (e.symm c)) :
    (∀ x y z : A, P x y z) ↔ (∀ x y z : B, Q x y z) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    exact hPQ x y z (h x y z)
  · simpa only [MulEquiv.symm_apply_apply] using hQP (e x) (e y) (e z) (h (e x) (e y) (e z))

/-- Near associativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isNearlyAssociative_iff (e : A ≃* B) :
    IsNearlyAssociative A ↔ IsNearlyAssociative B := by
  rw [NearlyAssociative.isNearlyAssociative_iff, NearlyAssociative.isNearlyAssociative_iff]
  exact mulEquiv_forall3_iff e
    (fun a b c ↦ a * b * c = b * (c * a)) (fun a b c ↦ a * b * c = b * (c * a))
    (fun _ _ _ h ↦ by simp only [← map_mul, h]) (fun _ _ _ h ↦ by simp only [← map_mul, h])

/-- The L-algebra property transfers across multiplicative equivalences. -/
theorem MulEquiv.isLAlgebra_iff (e : A ≃* B) : IsLAlgebra A ↔ IsLAlgebra B := by
  rw [NearlyAssociative.isLAlgebra_iff, NearlyAssociative.isLAlgebra_iff]
  exact mulEquiv_forall3_iff e
    (fun a b c ↦ a * (b * c) = b * (a * c)) (fun a b c ↦ a * (b * c) = b * (a * c))
    (fun _ _ _ h ↦ by simp only [← map_mul, h]) (fun _ _ _ h ↦ by simp only [← map_mul, h])

/-- The R-algebra property transfers across multiplicative equivalences. -/
theorem MulEquiv.isRAlgebra_iff (e : A ≃* B) : IsRAlgebra A ↔ IsRAlgebra B := by
  rw [NearlyAssociative.isRAlgebra_iff, NearlyAssociative.isRAlgebra_iff]
  exact mulEquiv_forall3_iff e
    (fun a b c ↦ a * b * c = a * c * b) (fun a b c ↦ a * b * c = a * c * b)
    (fun _ _ _ h ↦ by simp only [← map_mul, h]) (fun _ _ _ h ↦ by simp only [← map_mul, h])

/-- The LR-algebra property transfers across multiplicative equivalences. -/
theorem MulEquiv.isLRAlgebra_iff (e : A ≃* B) : IsLRAlgebra A ↔ IsLRAlgebra B := by
  rw [NearlyAssociative.isLRAlgebra_iff, NearlyAssociative.isLRAlgebra_iff, e.isLAlgebra_iff,
    e.isRAlgebra_iff]

end MulEquiv

namespace NearlyAssociative

section OppositeAndAssociative

open MulOpposite

/-- The opposite magma of a nearly associative magma is nearly associative. -/
instance instIsNearlyAssociativeMulOpposite {A : Type*} [Mul A] [IsNearlyAssociative A] :
    IsNearlyAssociative Aᵐᵒᵖ where
  nearly_assoc x y z :=
    unop_injective (IsNearlyAssociative.nearly_assoc (unop x) (unop z) (unop y)).symm

/-- The opposite magma of an R-algebra is an L-algebra. -/
instance instIsLAlgebraMulOpposite {A : Type*} [Mul A] [IsRAlgebra A] : IsLAlgebra Aᵐᵒᵖ where
  left_comm_mul x y z := unop_injective (IsRAlgebra.right_comm_mul (unop z) (unop y) (unop x))

/-- The opposite magma of an L-algebra is an R-algebra. -/
instance instIsRAlgebraMulOpposite {A : Type*} [Mul A] [IsLAlgebra A] : IsRAlgebra Aᵐᵒᵖ where
  right_comm_mul x y z := unop_injective (IsLAlgebra.left_comm_mul (unop z) (unop y) (unop x))

/-- The opposite magma of an LR-algebra is an LR-algebra. -/
instance instIsLRAlgebraMulOpposite {A : Type*} [Mul A] [IsLRAlgebra A] : IsLRAlgebra Aᵐᵒᵖ where

/-- `Aᵐᵒᵖ` is nearly associative if and only if `A` is nearly associative. -/
@[simp] theorem isNearlyAssociative_mop_iff {A : Type*} [Mul A] :
    IsNearlyAssociative Aᵐᵒᵖ ↔ IsNearlyAssociative A :=
  ⟨fun h ↦ ⟨fun x y z ↦ op_injective (h.nearly_assoc (op x) (op z) (op y)).symm⟩,
    fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is an L-algebra if and only if `A` is an R-algebra. -/
@[simp] theorem isLAlgebra_mop_iff {A : Type*} [Mul A] :
    IsLAlgebra Aᵐᵒᵖ ↔ IsRAlgebra A :=
  ⟨fun h ↦ ⟨fun x y z ↦ op_injective (h.left_comm_mul (op z) (op y) (op x))⟩,
    fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is an R-algebra if and only if `A` is an L-algebra. -/
@[simp] theorem isRAlgebra_mop_iff {A : Type*} [Mul A] :
    IsRAlgebra Aᵐᵒᵖ ↔ IsLAlgebra A :=
  ⟨fun h ↦ ⟨fun x y z ↦ op_injective (h.right_comm_mul (op z) (op y) (op x))⟩,
    fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is an LR-algebra if and only if `A` is an LR-algebra. -/
@[simp] theorem isLRAlgebra_mop_iff {A : Type*} [Mul A] :
    IsLRAlgebra Aᵐᵒᵖ ↔ IsLRAlgebra A := by
  rw [isLRAlgebra_iff, isLRAlgebra_iff, isLAlgebra_mop_iff, isRAlgebra_mop_iff, and_comm]

/-- Any associative LR-algebra is nearly associative. -/
instance (priority := 50) instIsNearlyAssociativeOfSemigroupOfIsLRAlgebra {A : Type*}
    [Semigroup A] [IsLRAlgebra A] : IsNearlyAssociative A where
  nearly_assoc x y z := by
    calc x * y * z = x * (y * z) := mul_assoc x y z
      _ = y * (x * z) := IsLAlgebra.left_comm_mul x y z
      _ = y * x * z := (mul_assoc y x z).symm
      _ = y * z * x := IsRAlgebra.right_comm_mul y x z
      _ = y * (z * x) := mul_assoc y z x

/-- Every commutative semigroup is nearly associative. -/
instance (priority := 100) instIsNearlyAssociativeOfCommSemigroup {A : Type*} [CommSemigroup A] :
    IsNearlyAssociative A where
  nearly_assoc x y z := by rw [mul_assoc, mul_comm x (y * z), mul_assoc]

/-- Every commutative semigroup is an LR-algebra. -/
instance (priority := 100) instIsLRAlgebraOfCommSemigroup {A : Type*} [CommSemigroup A] :
    IsLRAlgebra A where
  left_comm_mul x y z := by rw [← mul_assoc, mul_comm x y, mul_assoc]
  right_comm_mul x y z := by rw [mul_assoc, mul_comm y z, ← mul_assoc]

end OppositeAndAssociative

/-! ### 2. Left and right multiplication operator characterizations -/

section NearlyAssocOperators

variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- A nonassociative `R`-algebra is nearly associative if and only if `L_x ∘ₗ L_y = R_y ∘ₗ R_x`
for all `x, y : A`. -/
theorem isNearlyAssociative_iff_mulLeft_comp :
    IsNearlyAssociative A ↔
      ∀ x y : A,
        LinearMap.mulLeft R x ∘ₗ LinearMap.mulLeft R y =
          LinearMap.mulRight R y ∘ₗ LinearMap.mulRight R x := by
  rw [isNearlyAssociative_iff]
  refine ⟨fun h x y ↦ LinearMap.ext fun z ↦ (h z x y).symm, fun h x y z ↦ ?_⟩
  exact (LinearMap.congr_fun (h y z) x).symm

/-- A nonassociative `R`-algebra is nearly associative if and only if `L_x ∘ₗ R_y = L_{y * x}`
for all `x, y : A`. -/
theorem isNearlyAssociative_iff_mulLeft_mulRight :
    IsNearlyAssociative A ↔
      ∀ x y : A,
        LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R y = LinearMap.mulLeft R (y * x) := by
  rw [isNearlyAssociative_iff]
  refine ⟨fun h x y ↦ LinearMap.ext fun z ↦ (h y x z).symm, fun h x y z ↦ ?_⟩
  exact (LinearMap.congr_fun (h y x) z).symm

/-- A nonassociative `R`-algebra is nearly associative if and only if `R_x ∘ₗ L_y = R_{x * y}`
for all `x, y : A`. -/
theorem isNearlyAssociative_iff_mulRight_mulLeft :
    IsNearlyAssociative A ↔
      ∀ x y : A,
        LinearMap.mulRight R x ∘ₗ LinearMap.mulLeft R y = LinearMap.mulRight R (x * y) := by
  rw [isNearlyAssociative_iff]
  refine ⟨fun h x y ↦ LinearMap.ext fun z ↦ h y z x, fun h x y z ↦ ?_⟩
  exact LinearMap.congr_fun (h z x) y

end NearlyAssocOperators

section OneSidedOperators

/-- Operator characterization of L-algebras: `L_x ∘ₗ L_y = L_y ∘ₗ L_x`. -/
theorem isLAlgebra_iff_mulLeft_comm (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] :
    IsLAlgebra A ↔
      ∀ x y : A,
        LinearMap.mulLeft R x ∘ₗ LinearMap.mulLeft R y =
          LinearMap.mulLeft R y ∘ₗ LinearMap.mulLeft R x := by
  rw [isLAlgebra_iff]
  exact ⟨fun h x y ↦ LinearMap.ext fun z ↦ h x y z, fun h x y z ↦ LinearMap.congr_fun (h x y) z⟩

/-- Operator characterization of R-algebras: `R_x ∘ₗ R_y = R_y ∘ₗ R_x`. -/
theorem isRAlgebra_iff_mulRight_comm (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] :
    IsRAlgebra A ↔
      ∀ x y : A,
        LinearMap.mulRight R x ∘ₗ LinearMap.mulRight R y =
          LinearMap.mulRight R y ∘ₗ LinearMap.mulRight R x := by
  rw [isRAlgebra_iff]
  exact ⟨fun h x y ↦ LinearMap.ext fun z ↦ h z y x, fun h x y z ↦ LinearMap.congr_fun (h z y) x⟩

end OneSidedOperators

/-! ### 3. Concrete separation algebras over `ℚ` -/

/-- Three-dimensional `ℚ`-algebra (`e₂ e₁ = -e₃`, `e₂ e₂ = e₂`, `e₂ e₃ = e₃ e₂ = e₃`) that is a
bicommutative (`LR`-) algebra yet is neither nearly associative nor associative. -/
@[expose] def ThreeDimBicommutative : Type := Fin 3 → ℚ

namespace ThreeDimBicommutative

/-- Additive commutative group structure on `ThreeDimBicommutative`. -/
instance instAddCommGroup : AddCommGroup ThreeDimBicommutative :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

/-- `ℚ`-module structure on `ThreeDimBicommutative`. -/
instance instModule : Module ℚ ThreeDimBicommutative :=
  inferInstanceAs (Module ℚ (Fin 3 → ℚ))

/-- `ThreeDimBicommutative` is nontrivial. -/
instance instNontrivial : Nontrivial ThreeDimBicommutative :=
  inferInstanceAs (Nontrivial (Fin 3 → ℚ))

/-- Bilinear multiplication on `ThreeDimBicommutative`. -/
@[expose] def mulOp (x y : ThreeDimBicommutative) : ThreeDimBicommutative
  | 0 => 0
  | 1 => x 1 * y 1
  | 2 => -x 1 * y 0 + x 1 * y 2 + x 2 * y 1

/-- Multiplication instance on `ThreeDimBicommutative`. -/
instance instMul : Mul ThreeDimBicommutative := ⟨mulOp⟩

@[simp] private lemma zero_apply (i : Fin 3) : (0 : ThreeDimBicommutative) i = 0 := rfl

@[simp] private lemma add_apply (x y : ThreeDimBicommutative) (i : Fin 3) :
    (x + y) i = x i + y i := rfl

@[simp] private lemma sub_apply (x y : ThreeDimBicommutative) (i : Fin 3) :
    (x - y) i = x i - y i := rfl

@[simp] private lemma smul_apply (r : ℚ) (x : ThreeDimBicommutative) (i : Fin 3) :
    (r • x) i = r * x i := rfl

@[simp] private lemma mul_apply (x y : ThreeDimBicommutative) (i : Fin 3) :
    (x * y) i = mulOp x y i := rfl

/-- Non-unital nonassociative ring structure on `ThreeDimBicommutative`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing ThreeDimBicommutative where
  __ := instAddCommGroup
  __ := instMul
  zero_mul x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

private lemma mul_def (x y : ThreeDimBicommutative) : x * y = mulOp x y := rfl

/-- Left scalar tower compatibility on `ThreeDimBicommutative`. -/
instance instIsScalarTower :
    IsScalarTower ℚ ThreeDimBicommutative ThreeDimBicommutative where
  smul_assoc r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- Right scalar commutativity on `ThreeDimBicommutative`. -/
instance instSMulCommClass :
    SMulCommClass ℚ ThreeDimBicommutative ThreeDimBicommutative where
  smul_comm r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- `ThreeDimBicommutative` is an `LR`-algebra. -/
instance instIsLRAlgebra : IsLRAlgebra ThreeDimBicommutative where
  left_comm_mul x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_comm_mul x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- `ThreeDimBicommutative` is neither nearly associative nor associative. -/
theorem not_isNearlyAssociative_and_nonassoc :
    ¬ IsNearlyAssociative ThreeDimBicommutative ∧
      ∃ x y z : ThreeDimBicommutative, associator x y z ≠ 0 := by
  let e₁ : ThreeDimBicommutative := fun i ↦ if i = 0 then 1 else 0
  let e₂ : ThreeDimBicommutative := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, e₂, e₁, e₂, fun h ↦ ?_⟩
  · have h2 := congrFun (h.nearly_assoc e₂ e₁ e₂) 2
    change (mulOp (mulOp e₂ e₁) e₂) 2 = (mulOp e₁ (mulOp e₂ e₂)) 2 at h2
    simp [mulOp, e₁, e₂] at h2
  · have h2 := congrFun h 2
    simp only [associator_apply, mul_def, sub_apply, zero_apply] at h2
    simp [mulOp, e₁, e₂] at h2

end ThreeDimBicommutative

/-- Six-dimensional nearly associative algebra over `ℚ` that is neither an `L`-algebra, an
`R`-algebra, nor flexible. -/
@[expose] def SixDimNearlyAssoc : Type := Fin 6 → ℚ

namespace SixDimNearlyAssoc

/-- Additive commutative group structure on `SixDimNearlyAssoc`. -/
instance instAddCommGroup : AddCommGroup SixDimNearlyAssoc :=
  inferInstanceAs (AddCommGroup (Fin 6 → ℚ))

/-- `ℚ`-module structure on `SixDimNearlyAssoc`. -/
instance instModule : Module ℚ SixDimNearlyAssoc :=
  inferInstanceAs (Module ℚ (Fin 6 → ℚ))

/-- `SixDimNearlyAssoc` is nontrivial. -/
instance instNontrivial : Nontrivial SixDimNearlyAssoc :=
  inferInstanceAs (Nontrivial (Fin 6 → ℚ))

/-- Bilinear multiplication on `SixDimNearlyAssoc`. -/
@[expose] def mulOp (x y : SixDimNearlyAssoc) : SixDimNearlyAssoc
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 1
  | 3 => -x 1 * y 0
  | 4 => x 1 * y 1
  | 5 => -x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 3 * y 1 - 2 * x 1 * y 3 + 2 * x 2 * y 1

/-- Multiplication instance on `SixDimNearlyAssoc`. -/
instance instMul : Mul SixDimNearlyAssoc := ⟨mulOp⟩

@[simp] private lemma zero_apply (i : Fin 6) : (0 : SixDimNearlyAssoc) i = 0 := rfl

@[simp] private lemma add_apply (x y : SixDimNearlyAssoc) (i : Fin 6) :
    (x + y) i = x i + y i := rfl

@[simp] private lemma sub_apply (x y : SixDimNearlyAssoc) (i : Fin 6) :
    (x - y) i = x i - y i := rfl

@[simp] private lemma smul_apply (r : ℚ) (x : SixDimNearlyAssoc) (i : Fin 6) :
    (r • x) i = r * x i := rfl

@[simp] private lemma mul_apply (x y : SixDimNearlyAssoc) (i : Fin 6) :
    (x * y) i = mulOp x y i := rfl

/-- Non-unital nonassociative ring structure on `SixDimNearlyAssoc`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing SixDimNearlyAssoc where
  __ := instAddCommGroup
  __ := instMul
  zero_mul x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero x := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib x y z := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

private lemma mul_def (x y : SixDimNearlyAssoc) : x * y = mulOp x y := rfl

/-- Left scalar tower compatibility on `SixDimNearlyAssoc`. -/
instance instIsScalarTower : IsScalarTower ℚ SixDimNearlyAssoc SixDimNearlyAssoc where
  smul_assoc r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- Right scalar commutativity on `SixDimNearlyAssoc`. -/
instance instSMulCommClass : SMulCommClass ℚ SixDimNearlyAssoc SixDimNearlyAssoc where
  smul_comm r x y := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

/-- `SixDimNearlyAssoc` is nearly associative. -/
instance instIsNearlyAssociative : IsNearlyAssociative SixDimNearlyAssoc where
  nearly_assoc x y z := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring

/-- `SixDimNearlyAssoc` is nearly associative yet fails `IsLAlgebra`, `IsRAlgebra`, `IsFlexible`,
and associativity. -/
theorem separation :
    IsNearlyAssociative SixDimNearlyAssoc ∧ ¬ IsLAlgebra SixDimNearlyAssoc ∧
      ¬ IsRAlgebra SixDimNearlyAssoc ∧ ¬ IsFlexible SixDimNearlyAssoc ∧
      ∃ x y z : SixDimNearlyAssoc, associator x y z ≠ 0 := by
  let e₁ : SixDimNearlyAssoc := fun i ↦ if i = 0 then 1 else 0
  let e₂ : SixDimNearlyAssoc := fun i ↦ if i = 1 then 1 else 0
  refine ⟨inferInstance, fun hl ↦ ?_, fun hr ↦ ?_, fun hf ↦ ?_, e₂, e₁, e₂, fun ha ↦ ?_⟩
  · have h5 := congrFun (hl.left_comm_mul e₂ e₁ e₂) 5
    change (mulOp e₂ (mulOp e₁ e₂)) 5 = (mulOp e₁ (mulOp e₂ e₂)) 5 at h5
    simp [mulOp, e₁, e₂] at h5
    norm_num at h5
  · have h5 := congrFun (hr.right_comm_mul e₂ e₁ e₂) 5
    change (mulOp (mulOp e₂ e₁) e₂) 5 = (mulOp (mulOp e₂ e₂) e₁) 5 at h5
    simp [mulOp, e₁, e₂] at h5
    norm_num at h5
  · have h5 := congrFun (hf.flexible e₂ e₁) 5
    change (mulOp (mulOp e₂ e₁) e₂) 5 = (mulOp e₂ (mulOp e₁ e₂)) 5 at h5
    simp [mulOp, e₁, e₂] at h5
    norm_num at h5
  · have h5 := congrFun ha 5
    simp only [associator_apply, mul_def, sub_apply, zero_apply] at h5
    simp [mulOp, e₁, e₂] at h5
    norm_num at h5

end SixDimNearlyAssoc

end NearlyAssociative

end
