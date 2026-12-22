module

public import PaperLib.Algebra.Nearring.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Left Near Algebras, Null Elements, and Affine-Operator Models

This module establishes the algebraic theory of **left near algebras** $(V, +, \cdot)$ over a
semiring `R`—associative unital monoids on an `R`-module whose underlying additive group is
abelian, satisfying left distributivity $x (y + z) = x y + x z$ and left scalar homogeneity
$x (r \cdot y) = r \cdot (x y)$ without assuming right distributivity or right homogeneity—together
with right-absorbing null elements, null-shifted unit groups, multiplication-opposite right
nearrings, and canonical affine-product and endomorphism-pair models:

1. **Left near algebras and opposite right nearrings**:
   `LeftNearAlgebra R V`, the canonical bridge `Algebra.toLeftNearAlgebra` from associative unital
   algebras over commutative semirings, the opposite-multiplication right nearring bridge
   `LeftNearAlgebra.mulOppositeNearring` (`Nearring Vᵐᵒᵖ`), unconditional left-algebraic laws
   (`LeftNearAlgebra.mul_add`, `LeftNearAlgebra.mul_smul`, `LeftNearAlgebra.mul_zero`,
   `LeftNearAlgebra.mul_neg`, `LeftNearAlgebra.mul_sub`), and right-absorbing null elements
   `LeftNearAlgebra.IsNull` (`x * f = f` for all `x`) with closure under scalar multiplication and
   negation and non-invertibility on nontrivial carriers.
2. **Null-shifted units**:
   For any null element `f`, `1 + f` is a two-sided unit with inverse `1 - f`
   (`unitOneAddOfIsNull`), and for any unit `x: Vˣ`, `x + f` is a two-sided unit with inverse
   `(1 - f) * x⁻¹` (`unitAddOfIsNull`, `isUnit_add_of_isUnit_of_isNull`).
3. **Affine-product and endomorphism-pair models**:
   - `LeftNearAlgebra.AffineProd R V` with `(α, a) * (β, b) = (β * α, β • a + b)`, its affine
     evaluation action `AffineProd.eval`, unit/null characterizations, equivalence of
     non-invertibility and nullity over division rings, and non-right-distributivity over `ℝ`.
   - `LeftNearAlgebra.Pair L` with `(A₁, A₂) * (B₁, B₂) = (A₁ * B₁, A₂ * B₁ + B₂)`, unit/null
     characterizations, and the rank-1 projection witness `LeftNearAlgebra.projFstEnd` on
     `Fin 2 → ℝ` showing that non-invertible elements need not be null and right distributivity
     fails.

## Main declarations

- `LeftNearAlgebra`, `Algebra.toLeftNearAlgebra`, `LeftNearAlgebra.mulOppositeNearring`,
  `LeftNearAlgebra.mul_add`, `LeftNearAlgebra.mul_smul`, `LeftNearAlgebra.mul_zero`,
  `LeftNearAlgebra.mul_neg`, `LeftNearAlgebra.mul_sub`, `LeftNearAlgebra.IsNull`,
  `LeftNearAlgebra.isNull_def`, `LeftNearAlgebra.isNull_iff`, `LeftNearAlgebra.IsNull.mul_eq`,
  `LeftNearAlgebra.isNull_zero`, `LeftNearAlgebra.IsNull.smul`, `LeftNearAlgebra.IsNull.neg`,
  `LeftNearAlgebra.IsNull.not_isUnit`.
- `LeftNearAlgebra.unitOneAddOfIsNull`, `LeftNearAlgebra.coe_unitOneAddOfIsNull`,
  `LeftNearAlgebra.coe_inv_unitOneAddOfIsNull`, `LeftNearAlgebra.isUnit_one_add_of_isNull`,
  `LeftNearAlgebra.unitAddOfIsNull`, `LeftNearAlgebra.coe_unitAddOfIsNull`,
  `LeftNearAlgebra.coe_inv_unitAddOfIsNull`, `LeftNearAlgebra.isUnit_add_of_isUnit_of_isNull`,
  `LeftNearAlgebra.mul_inv_add_of_isNull`, `LeftNearAlgebra.inv_mul_add_of_isNull`,
  `LeftNearAlgebra.coe_inv_eq_of_coe_eq_add_of_isNull`.
- `LeftNearAlgebra.AffineProd`, `LeftNearAlgebra.AffineProd.equiv`,
  `LeftNearAlgebra.AffineProd.linearEquiv`, `LeftNearAlgebra.AffineProd.eval`,
  `LeftNearAlgebra.AffineProd.eval_mul`, `LeftNearAlgebra.AffineProd.unit`,
  `LeftNearAlgebra.AffineProd.isUnit_iff_isUnit_fst`,
  `LeftNearAlgebra.AffineProd.isNull_iff_fst_eq_zero`,
  `LeftNearAlgebra.AffineProd.not_isUnit_iff_isNull`,
  `LeftNearAlgebra.AffineProd.not_rightDistribClass_real`.
- `LeftNearAlgebra.Pair`, `LeftNearAlgebra.Pair.equiv`, `LeftNearAlgebra.Pair.linearEquiv`,
  `LeftNearAlgebra.Pair.unit`, `LeftNearAlgebra.Pair.isUnit_iff_isUnit_fst`,
  `LeftNearAlgebra.Pair.isNull_iff_fst_eq_zero`, `LeftNearAlgebra.projFstEnd`,
  `LeftNearAlgebra.Pair.exists_not_isUnit_not_isNull`,
  `LeftNearAlgebra.Pair.not_rightDistribClass_endFinTwo`.

## References

* Włodzimierz Bryc, Jacek Wesołowski, Agnieszka Zięba, *Flows in near algebras with applications
  to harnesses*, arXiv:2007.03082 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Left near algebras and null elements -/

/-- A *left near algebra* over a semiring `R` is a monoid `V` on an `R`-module whose underlying
additive group is abelian, satisfying left distributivity `x * (y + z) = x * y + x * z` and left
scalar homogeneity `x * r • y = r • (x * y)` for all `r : R` and `x, y, z : V`. Neither right
distributivity nor right scalar homogeneity is assumed. -/
class LeftNearAlgebra (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V]
    [Monoid V] [LeftDistribClass V] : Prop where
  /-- Multiplication commutes with scalar multiplication in the right factor:
  `x * r • y = r • (x * y)`. -/
  mul_smul_comm : ∀ (r : R) (x y : V), x * r • y = r • (x * y)

/-- Every associative unital ring algebra over a commutative semiring is canonically a left near
algebra. -/
instance (priority := 100) Algebra.toLeftNearAlgebra {R A : Type*}
    [CommSemiring R] [Ring A] [Algebra R A] : LeftNearAlgebra R A where
  mul_smul_comm := Algebra.mul_smul_comm

namespace LeftNearAlgebra

/-- The multiplicative opposite `Vᵐᵒᵖ` of any left-distributive additive group monoid (in
particular, any left near algebra) is canonically a right `Nearring`. -/
@[instance_reducible]
def mulOppositeNearring (V : Type*) [AddGroup V] [Semigroup V] [LeftDistribClass V] :
    Nearring Vᵐᵒᵖ where
  right_distrib a b c := MulOpposite.unop_injective (left_distrib c.unop a.unop b.unop)

section AlgebraicLaws

/-- Left distributivity `x * (y + z) = x * y + x * z`. -/
theorem mul_add {V : Type*} [Mul V] [Add V] [LeftDistribClass V] (x y z : V) :
    x * (y + z) = x * y + x * z :=
  _root_.mul_add x y z

/-- Left homogeneity `x * r • y = r • (x * y)` in a left near algebra. -/
@[simp, grind =]
theorem mul_smul {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [Monoid V] [LeftDistribClass V] [LeftNearAlgebra R V] (r : R) (x y : V) :
    x * r • y = r • (x * y) :=
  LeftNearAlgebra.mul_smul_comm r x y

/-- Right multiplication by `0` annihilates every element on the left: `x * 0 = 0`. -/
@[simp, grind =]
theorem mul_zero {V : Type*} [AddGroup V] [Mul V] [LeftDistribClass V] (x : V) :
    x * 0 = 0 :=
  add_left_cancel (a := x * 0) <| by rw [← _root_.mul_add, add_zero, add_zero]

/-- Negation commutes with multiplication on the right: `x * (-y) = -(x * y)`. -/
@[simp, grind =]
theorem mul_neg {V : Type*} [AddGroup V] [Mul V] [LeftDistribClass V] (x y : V) :
    x * (-y) = -(x * y) :=
  eq_neg_of_add_eq_zero_right <| by rw [← _root_.mul_add, add_neg_cancel, mul_zero]

/-- Subtraction distributes over multiplication from the left: `x * (y - z) = x * y - x * z`. -/
theorem mul_sub {V : Type*} [AddGroup V] [Mul V] [LeftDistribClass V] (x y z : V) :
    x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, _root_.mul_add, mul_neg, sub_eq_add_neg]

end AlgebraicLaws

section NullElements

/-- An element `f : V` is *null* (right-absorbing) if `x * f = f` for all `x : V`. -/
def IsNull {V : Type*} [Mul V] (f : V) : Prop :=
  ∀ x : V, x * f = f

/-- Definitional expansion of `LeftNearAlgebra.IsNull`. -/
theorem isNull_def {V : Type*} [Mul V] (f : V) :
    IsNull f = (∀ x : V, x * f = f) :=
  rfl

/-- Characterization of `LeftNearAlgebra.IsNull` as `∀ x : V, x * f = f`. -/
@[simp, grind =]
theorem isNull_iff {V : Type*} [Mul V] {f : V} :
    IsNull f ↔ ∀ x : V, x * f = f :=
  Iff.rfl

/-- Applying a null element hypothesis `hf : IsNull f` rewrites `x * f` to `f`. -/
theorem IsNull.mul_eq {V : Type*} [Mul V] {f : V} (hf : IsNull f) (x : V) :
    x * f = f :=
  hf x

/-- The zero element `0 : V` is null whenever addition is a group and multiplication is left
distributive. -/
theorem isNull_zero {V : Type*} [AddGroup V] [Mul V] [LeftDistribClass V] :
    IsNull (0 : V) :=
  fun x ↦ mul_zero x

/-- Any scalar multiple `r • f` of a null element `f` is null in a left near algebra. -/
theorem IsNull.smul {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [Monoid V] [LeftDistribClass V] [LeftNearAlgebra R V] {f : V} (hf : IsNull f) (r : R) :
    IsNull (r • f) :=
  fun x ↦ by rw [mul_smul, hf.mul_eq]

/-- The additive inverse `-f` of a null element `f` is null. -/
theorem IsNull.neg {V : Type*} [AddGroup V] [Mul V] [LeftDistribClass V] {f : V}
    (hf : IsNull f) : IsNull (-f) :=
  fun x ↦ by rw [mul_neg, hf.mul_eq]

/-- On any nontrivial monoid, no null element is invertible (`IsUnit`). -/
theorem IsNull.not_isUnit {V : Type*} [Monoid V] [Nontrivial V] {f : V} (hf : IsNull f) :
    ¬ IsUnit f := by
  rintro ⟨u, rfl⟩
  have h1 : (1 : V) = (u : V) := by
    calc (1 : V) = (↑u⁻¹ : V) * (u : V) := (Units.inv_mul u).symm
      _ = (u : V) := hf.mul_eq (↑u⁻¹ : V)
  obtain ⟨x, hx⟩ := exists_ne (1 : V)
  apply hx
  calc x = x * (1 : V) := (mul_one x).symm
    _ = x * (u : V) := by rw [← h1]
    _ = (u : V) := hf.mul_eq x
    _ = 1 := h1.symm

end NullElements

/-! ### 2. Null-shifted units and invertibility -/

section UnitShift

variable {V : Type*} [AddGroup V] [Monoid V] [LeftDistribClass V]

/-- For any null element `f : V`, `1 + f` is a two-sided unit with inverse `1 - f`. -/
def unitOneAddOfIsNull {f : V} (hf : IsNull f) : Vˣ where
  val := 1 + f
  inv := 1 - f
  val_inv := by rw [mul_sub, mul_one, hf.mul_eq, add_sub_cancel_right]
  inv_val := by rw [_root_.mul_add, mul_one, hf.mul_eq, sub_add_cancel]

@[simp, grind =] theorem coe_unitOneAddOfIsNull {f : V} (hf : IsNull f) :
    (unitOneAddOfIsNull hf : V) = 1 + f := rfl

@[simp, grind =] theorem coe_inv_unitOneAddOfIsNull {f : V} (hf : IsNull f) :
    (↑(unitOneAddOfIsNull hf)⁻¹ : V) = 1 - f := rfl

/-- For any null element `f : V`, `1 + f` is invertible (`IsUnit`). -/
theorem isUnit_one_add_of_isNull {f : V} (hf : IsNull f) : IsUnit (1 + f) :=
  ⟨unitOneAddOfIsNull hf, rfl⟩

/-- For any unit `x : Vˣ` and null element `f : V`, `x + f` is a two-sided unit with inverse
`(1 - f) * ↑x⁻¹`. -/
def unitAddOfIsNull (x : Vˣ) {f : V} (hf : IsNull f) : Vˣ where
  val := (x : V) + f
  inv := (1 - f) * (↑x⁻¹ : V)
  val_inv := by
    have hx : (x : V) + f = (x : V) * (1 + f) := by rw [_root_.mul_add, mul_one, hf.mul_eq]
    calc ((x : V) + f) * ((1 - f) * (↑x⁻¹ : V))
        = (x : V) * (((1 + f) * (1 - f)) * (↑x⁻¹ : V)) := by rw [hx, mul_assoc, mul_assoc]
      _ = (x : V) * (1 * (↑x⁻¹ : V)) := by
          rw [show (1 + f) * (1 - f) = 1 from (unitOneAddOfIsNull hf).val_inv]
      _ = 1 := by rw [one_mul, Units.mul_inv]
  inv_val := by
    have hx : (x : V) + f = (x : V) * (1 + f) := by rw [_root_.mul_add, mul_one, hf.mul_eq]
    calc ((1 - f) * (↑x⁻¹ : V)) * ((x : V) + f)
        = (1 - f) * (((↑x⁻¹ : V) * (x : V)) * (1 + f)) := by rw [hx, mul_assoc, mul_assoc]
      _ = (1 - f) * (1 + f) := by rw [Units.inv_mul, one_mul]
      _ = 1 := (unitOneAddOfIsNull hf).inv_val

/-- The underlying element of `unitAddOfIsNull x hf` is `(x : V) + f`. -/
@[simp, grind =]
theorem coe_unitAddOfIsNull (x : Vˣ) {f : V} (hf : IsNull f) :
    (unitAddOfIsNull x hf : V) = (x : V) + f :=
  rfl

/-- The underlying element of `(unitAddOfIsNull x hf)⁻¹` is `(1 - f) * (↑x⁻¹ : V)`. -/
@[simp, grind =]
theorem coe_inv_unitAddOfIsNull (x : Vˣ) {f : V} (hf : IsNull f) :
    (↑(unitAddOfIsNull x hf)⁻¹ : V) = (1 - f) * (↑x⁻¹ : V) :=
  rfl

/-- Shifting an invertible element `x : V` by a null element `f : V` yields an invertible
element `x + f`. -/
theorem isUnit_add_of_isUnit_of_isNull {x f : V} (hx : IsUnit x) (hf : IsNull f) :
    IsUnit (x + f) :=
  ⟨unitAddOfIsNull hx.unit hf, rfl⟩

/-- Explicit right inverse identity `((x : V) + f) * ((1 - f) * ↑x⁻¹) = 1` for a unit `x` and
null element `f`. -/
theorem mul_inv_add_of_isNull (x : Vˣ) {f : V} (hf : IsNull f) :
    ((x : V) + f) * ((1 - f) * (↑x⁻¹ : V)) = 1 :=
  (unitAddOfIsNull x hf).val_inv

/-- Explicit left inverse identity `((1 - f) * ↑x⁻¹) * ((x : V) + f) = 1` for a unit `x` and
null element `f`. -/
theorem inv_mul_add_of_isNull (x : Vˣ) {f : V} (hf : IsNull f) :
    ((1 - f) * (↑x⁻¹ : V)) * ((x : V) + f) = 1 :=
  (unitAddOfIsNull x hf).inv_val

/-- Any unit `u : Vˣ` equal to `(x : V) + f` for a unit `x` and null element `f` has inverse
`(1 - f) * ↑x⁻¹`. -/
theorem coe_inv_eq_of_coe_eq_add_of_isNull {x u : Vˣ} {f : V} (hf : IsNull f)
    (hu : (u : V) = (x : V) + f) :
    (↑u⁻¹ : V) = (1 - f) * (↑x⁻¹ : V) := by
  have hu_eq : u = unitAddOfIsNull x hf := Units.ext hu
  rw [hu_eq, coe_inv_unitAddOfIsNull]

end UnitShift

/-! ### 3. Affine-product left near algebra model -/

section AffineProdModel

/-- The affine-product left near algebra carrier `R × V` equipped with componentwise addition and
scalar multiplication and the affine composition multiplication
`(α, a) * (β, b) = (β * α, β • a + b)`. -/
structure AffineProd (R V : Type*) where
  /-- The scalar coordinate. -/
  fst : R
  /-- The vector coordinate. -/
  snd : V

namespace AffineProd

/-- Extensionality for `AffineProd R V`. -/
@[ext]
theorem ext {R V : Type*} {a b : AffineProd R V} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) :
    a = b := by
  cases a; cases b; simp only at h₁ h₂; subst h₁ h₂; rfl

/-- Canonical bijection between `AffineProd R V` and the product type `R × V`. -/
def equiv (R V : Type*) : AffineProd R V ≃ R × V where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `AffineProd.equiv`. -/
theorem equiv_def (R V : Type*) :
    equiv R V = ⟨fun a ↦ (a.fst, a.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =] theorem equiv_apply {R V : Type*} (a : AffineProd R V) :
    equiv R V a = (a.fst, a.snd) := rfl

@[simp, grind =] theorem equiv_symm_apply {R V : Type*} (p : R × V) :
    (equiv R V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Coordinatewise zero element in `AffineProd R V`. -/
instance instZero {R V : Type*} [Zero R] [Zero V] : Zero (AffineProd R V) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition in `AffineProd R V`. -/
instance instAdd {R V : Type*} [Add R] [Add V] : Add (AffineProd R V) :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩

/-- Coordinatewise negation in `AffineProd R V`. -/
instance instNeg {R V : Type*} [Neg R] [Neg V] : Neg (AffineProd R V) :=
  ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩

/-- Coordinatewise subtraction in `AffineProd R V`. -/
instance instSub {R V : Type*} [Sub R] [Sub V] : Sub (AffineProd R V) :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩

/-- Coordinatewise scalar multiplication in `AffineProd R V`. -/
instance instSMul {R V : Type*} [Mul R] [SMul R V] : SMul R (AffineProd R V) :=
  ⟨fun r a ↦ ⟨r * a.fst, r • a.snd⟩⟩

/-- Multiplicative identity `(1, 0)` in `AffineProd R V`. -/
instance instOne {R V : Type*} [One R] [Zero V] : One (AffineProd R V) := ⟨⟨1, 0⟩⟩

/-- Affine composition multiplication `(α, a) * (β, b) = (β * α, β • a + b)` in
`AffineProd R V`. -/
instance instMul {R V : Type*} [Mul R] [Add V] [SMul R V] : Mul (AffineProd R V) :=
  ⟨fun a b ↦ ⟨b.fst * a.fst, b.fst • a.snd + b.snd⟩⟩

@[simp, grind =] theorem zero_fst {R V : Type*} [Zero R] [Zero V] :
    (0 : AffineProd R V).fst = 0 := rfl

@[simp, grind =] theorem zero_snd {R V : Type*} [Zero R] [Zero V] :
    (0 : AffineProd R V).snd = 0 := rfl

@[simp, grind =] theorem one_fst {R V : Type*} [One R] [Zero V] :
    (1 : AffineProd R V).fst = 1 := rfl

@[simp, grind =] theorem one_snd {R V : Type*} [One R] [Zero V] :
    (1 : AffineProd R V).snd = 0 := rfl

@[simp, grind =] theorem add_fst {R V : Type*} [Add R] [Add V] (a b : AffineProd R V) :
    (a + b).fst = a.fst + b.fst := rfl

@[simp, grind =] theorem add_snd {R V : Type*} [Add R] [Add V] (a b : AffineProd R V) :
    (a + b).snd = a.snd + b.snd := rfl

@[simp, grind =] theorem neg_fst {R V : Type*} [Neg R] [Neg V] (a : AffineProd R V) :
    (-a).fst = -a.fst := rfl

@[simp, grind =] theorem neg_snd {R V : Type*} [Neg R] [Neg V] (a : AffineProd R V) :
    (-a).snd = -a.snd := rfl

@[simp, grind =] theorem sub_fst {R V : Type*} [Sub R] [Sub V] (a b : AffineProd R V) :
    (a - b).fst = a.fst - b.fst := rfl

@[simp, grind =] theorem sub_snd {R V : Type*} [Sub R] [Sub V] (a b : AffineProd R V) :
    (a - b).snd = a.snd - b.snd := rfl

@[simp, grind =] theorem smul_fst {R V : Type*} [Mul R] [SMul R V] (r : R) (a : AffineProd R V) :
    (r • a).fst = r * a.fst := rfl

@[simp, grind =] theorem smul_snd {R V : Type*} [Mul R] [SMul R V] (r : R) (a : AffineProd R V) :
    (r • a).snd = r • a.snd := rfl

@[simp, grind =] theorem mul_fst {R V : Type*} [Mul R] [Add V] [SMul R V]
    (a b : AffineProd R V) : (a * b).fst = b.fst * a.fst := rfl

@[simp, grind =] theorem mul_snd {R V : Type*} [Mul R] [Add V] [SMul R V]
    (a b : AffineProd R V) : (a * b).snd = b.fst • a.snd + b.snd := rfl

/-- Componentwise commutative additive monoid structure on `AffineProd R V`. -/
instance instAddCommMonoid {R V : Type*} [AddCommMonoid R] [AddCommMonoid V] :
    AddCommMonoid (AffineProd R V) where
  add_assoc a b c := ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := ext (add_zero a.fst) (add_zero a.snd)
  add_comm a b := ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := ext (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)

@[simp, grind =] theorem nsmul_fst {R V : Type*} [AddCommMonoid R] [AddCommMonoid V]
    (n : ℕ) (a : AffineProd R V) : (n • a).fst = n • a.fst := rfl

@[simp, grind =] theorem nsmul_snd {R V : Type*} [AddCommMonoid R] [AddCommMonoid V]
    (n : ℕ) (a : AffineProd R V) : (n • a).snd = n • a.snd := rfl

/-- Componentwise commutative additive group structure on `AffineProd R V`. -/
instance instAddCommGroup {R V : Type*} [AddCommGroup R] [AddCommGroup V] :
    AddCommGroup (AffineProd R V) where
  toAddCommMonoid := instAddCommMonoid
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul_zero' a := ext (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)

@[simp, grind =] theorem zsmul_fst {R V : Type*} [AddCommGroup R] [AddCommGroup V]
    (k : ℤ) (a : AffineProd R V) : (k • a).fst = k • a.fst := rfl

@[simp, grind =] theorem zsmul_snd {R V : Type*} [AddCommGroup R] [AddCommGroup V]
    (k : ℤ) (a : AffineProd R V) : (k • a).snd = k • a.snd := rfl

/-- Componentwise `R`-module structure on `AffineProd R V`. -/
instance instModule {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    Module R (AffineProd R V) where
  one_smul a := ext (one_mul a.fst) (one_smul R a.snd)
  mul_smul r s a := ext (mul_assoc r s a.fst) (smul_smul r s a.snd).symm
  smul_zero r := ext (MulZeroClass.mul_zero r) (smul_zero r)
  smul_add r a b := ext (_root_.mul_add r a.fst b.fst) (smul_add r a.snd b.snd)
  add_smul r s a := ext (add_mul r s a.fst) (add_smul r s a.snd)
  zero_smul a := ext (MulZeroClass.zero_mul a.fst) (zero_smul R a.snd)

/-- Canonical `R`-linear isomorphism `AffineProd R V ≃ₗ[R] R × V`. -/
def linearEquiv (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    AffineProd R V ≃ₗ[R] R × V where
  __ := equiv R V
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext (smul_eq_mul _ _).symm rfl

/-- Definitional formula for `AffineProd.linearEquiv`. -/
theorem linearEquiv_def (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    (linearEquiv R V : AffineProd R V → R × V) = equiv R V := rfl

@[simp, grind =] theorem linearEquiv_apply {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (a : AffineProd R V) : linearEquiv R V a = (a.fst, a.snd) := rfl

@[simp, grind =] theorem linearEquiv_symm_apply {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (p : R × V) : (linearEquiv R V).symm p = ⟨p.1, p.2⟩ := rfl

/-- `AffineProd R V` is nontrivial whenever `R × V` is nontrivial. -/
instance instNontrivial {R V : Type*} [Nontrivial (R × V)] :
    Nontrivial (AffineProd R V) :=
  (equiv R V).symm.injective.nontrivial

/-- Multiplicative monoid structure on `AffineProd R V` for any semiring `R`. -/
instance instMonoid {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    Monoid (AffineProd R V) where
  mul_assoc a b c := ext (mul_assoc c.fst b.fst a.fst).symm <| by
    simp only [mul_fst, mul_snd, smul_add, smul_smul, add_assoc]
  one_mul a := ext (mul_one a.fst) <| by simp only [mul_snd, one_snd, smul_zero, zero_add]
  mul_one a := ext (one_mul a.fst) <| by simp only [mul_snd, one_fst, one_smul, one_snd, add_zero]

/-- Left distributivity on `AffineProd R V` for any semiring `R`. -/
instance instLeftDistribClass {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    LeftDistribClass (AffineProd R V) where
  left_distrib a b c := ext (add_mul b.fst c.fst a.fst) <| by
    simp only [mul_snd, add_fst, add_snd, add_smul]
    rw [add_assoc (b.fst • a.snd), ← add_assoc (c.fst • a.snd),
      add_comm (c.fst • a.snd) b.snd, add_assoc b.snd, ← add_assoc]

/-- Left homogeneity `a * r • b = r • (a * b)` in `AffineProd R V` for any semiring `R`. -/
@[simp, grind =]
theorem mul_smul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (r : R) (a b : AffineProd R V) :
    a * r • b = r • (a * b) :=
  ext (mul_assoc r b.fst a.fst) <| by
    simp only [mul_snd, smul_fst, smul_snd, smul_smul, smul_add]

/-- Left near algebra structure on `AffineProd R V` over any ring `R`. -/
instance instLeftNearAlgebra {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] :
    LeftNearAlgebra R (AffineProd R V) where
  mul_smul_comm := mul_smul

/-- Affine evaluation `eval a (λ, Λ) = λ * a.fst + Λ a.snd` for `a : AffineProd R V` and
`(λ, Λ) : R × Module.Dual R V`. -/
def eval {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (a : AffineProd R V) (x : R × Module.Dual R V) : R :=
  x.1 * a.fst + x.2 a.snd

/-- Definitional formula for `AffineProd.eval`. -/
theorem eval_def {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (a : AffineProd R V) (x : R × Module.Dual R V) :
    eval a x = x.1 * a.fst + x.2 a.snd := rfl

@[simp, grind =] theorem eval_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (a : AffineProd R V) (x : R × Module.Dual R V) :
    eval a x = x.1 * a.fst + x.2 a.snd := rfl

/-- Composition of affine evaluations matches multiplication in `AffineProd R V` when `R` is
commutative: `eval b (eval a x, x.2) = eval (a * b) x`. -/
theorem eval_mul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (a b : AffineProd R V) (x : R × Module.Dual R V) :
    eval b (eval a x, x.2) = eval (a * b) x := by
  simp only [eval, mul_fst, mul_snd, map_add, map_smul, smul_eq_mul]
  ring

/-- Unit constructor for `AffineProd R V` from `u : Rˣ` and `v : V`, with inverse
`⟨↑u⁻¹, -((↑u⁻¹ : R) • v)⟩`. -/
def unit {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (u : Rˣ) (v : V) :
    (AffineProd R V)ˣ where
  val := ⟨u, v⟩
  inv := ⟨↑u⁻¹, -((↑u⁻¹ : R) • v)⟩
  val_inv := ext (Units.inv_mul u) <| by simp only [mul_snd, add_neg_cancel, one_snd]
  inv_val := ext (Units.mul_inv u) <| by
    simp only [mul_snd, smul_neg, smul_smul, Units.mul_inv, one_smul, neg_add_cancel, one_snd]

@[simp, grind =] theorem coe_unit {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (u : Rˣ) (v : V) : ((unit u v : (AffineProd R V)ˣ) : AffineProd R V) = ⟨u, v⟩ := rfl

@[simp, grind =] theorem coe_inv_unit {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (u : Rˣ) (v : V) : (↑(unit u v)⁻¹ : AffineProd R V) = ⟨↑u⁻¹, -((↑u⁻¹ : R) • v)⟩ := rfl

/-- An element of `AffineProd R V` over a ring `R` is invertible iff its scalar coordinate is
invertible. -/
theorem isUnit_iff_isUnit_fst {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {a : AffineProd R V} :
    IsUnit a ↔ IsUnit a.fst := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ ⟨unit ha.unit a.snd, rfl⟩⟩
  have h1 : u.inv.fst * a.fst = 1 := by
    have h := congrArg fst u.val_inv; simpa only [hu, mul_fst, one_fst] using h
  have h2 : a.fst * u.inv.fst = 1 := by
    have h := congrArg fst u.inv_val; simpa only [hu, mul_fst, one_fst] using h
  exact ⟨⟨a.fst, u.inv.fst, h2, h1⟩, rfl⟩

/-- An element of `AffineProd R V` over a semiring `R` is null iff its scalar coordinate is `0`. -/
theorem isNull_iff_fst_eq_zero {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {a : AffineProd R V} :
    IsNull a ↔ a.fst = 0 := by
  refine ⟨fun ha ↦ ?_, fun ha b ↦ ext (by rw [mul_fst, ha, MulZeroClass.zero_mul]) ?_⟩
  · have h := congrArg fst (ha.mul_eq 0)
    simpa only [mul_fst, zero_fst, MulZeroClass.mul_zero] using h.symm
  · simp only [mul_snd, ha, zero_smul, zero_add]

/-- Over a division ring `R`, an element of `AffineProd R V` is non-invertible iff it is null. -/
theorem not_isUnit_iff_isNull {R V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]
    {a : AffineProd R V} :
    ¬ IsUnit a ↔ IsNull a := by
  rw [isUnit_iff_isUnit_fst, isNull_iff_fst_eq_zero, isUnit_iff_ne_zero, not_not]

/-- Right distributivity fails on the nontrivial left near algebra `AffineProd ℝ ℝ`. -/
theorem not_rightDistribClass_real : ¬ RightDistribClass (AffineProd ℝ ℝ) := by
  intro h
  have hEq := congrArg snd (h.right_distrib (1 : AffineProd ℝ ℝ) 1 ⟨0, 1⟩)
  simp only [add_snd, one_snd, mul_snd, smul_eq_mul] at hEq
  norm_num at hEq

end AffineProd

end AffineProdModel

/-! ### 4. Endomorphism-pair model and rank-1 projection witness -/

section EndPairModel

/-- The endomorphism-pair left near algebra carrier `L × L` equipped with componentwise addition
and scalar multiplication and the multiplication `(A₁, A₂) * (B₁, B₂) = (A₁ * B₁, A₂ * B₁ + B₂)`. -/
structure Pair (L : Type*) where
  /-- The first operator coordinate. -/
  fst : L
  /-- The second operator coordinate. -/
  snd : L

namespace Pair

/-- Extensionality for `Pair L`. -/
@[ext]
theorem ext {L : Type*} {a b : Pair L} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a; cases b; simp only at h₁ h₂; subst h₁ h₂; rfl

/-- Canonical bijection between `Pair L` and `L × L`. -/
def equiv (L : Type*) : Pair L ≃ L × L where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Pair.equiv`. -/
theorem equiv_def (L : Type*) :
    equiv L = ⟨fun a ↦ (a.fst, a.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {L : Type*} (a : Pair L) : equiv L a = (a.fst, a.snd) := rfl

@[simp, grind =] theorem equiv_symm_apply {L : Type*} (p : L × L) :
    (equiv L).symm p = ⟨p.1, p.2⟩ := rfl

/-- Coordinatewise zero element in `Pair L`. -/
instance instZero {L : Type*} [Zero L] : Zero (Pair L) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition in `Pair L`. -/
instance instAdd {L : Type*} [Add L] : Add (Pair L) := ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩

/-- Coordinatewise negation in `Pair L`. -/
instance instNeg {L : Type*} [Neg L] : Neg (Pair L) := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩

/-- Coordinatewise subtraction in `Pair L`. -/
instance instSub {L : Type*} [Sub L] : Sub (Pair L) := ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩

/-- Coordinatewise scalar multiplication in `Pair L`. -/
instance instSMul {R L : Type*} [SMul R L] : SMul R (Pair L) := ⟨fun r a ↦ ⟨r • a.fst, r • a.snd⟩⟩

/-- Multiplicative identity `(1, 0)` in `Pair L`. -/
instance instOne {L : Type*} [One L] [Zero L] : One (Pair L) := ⟨⟨1, 0⟩⟩

/-- Semidirect multiplication `(A₁, A₂) * (B₁, B₂) = (A₁ * B₁, A₂ * B₁ + B₂)` in `Pair L`. -/
instance instMul {L : Type*} [Mul L] [Add L] : Mul (Pair L) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.snd * b.fst + b.snd⟩⟩

@[simp, grind =] theorem zero_fst {L : Type*} [Zero L] : (0 : Pair L).fst = 0 := rfl

@[simp, grind =] theorem zero_snd {L : Type*} [Zero L] : (0 : Pair L).snd = 0 := rfl

@[simp, grind =] theorem one_fst {L : Type*} [One L] [Zero L] : (1 : Pair L).fst = 1 := rfl

@[simp, grind =] theorem one_snd {L : Type*} [One L] [Zero L] : (1 : Pair L).snd = 0 := rfl

@[simp, grind =] theorem add_fst {L : Type*} [Add L] (a b : Pair L) :
    (a + b).fst = a.fst + b.fst := rfl

@[simp, grind =] theorem add_snd {L : Type*} [Add L] (a b : Pair L) :
    (a + b).snd = a.snd + b.snd := rfl

@[simp, grind =] theorem neg_fst {L : Type*} [Neg L] (a : Pair L) : (-a).fst = -a.fst := rfl

@[simp, grind =] theorem neg_snd {L : Type*} [Neg L] (a : Pair L) : (-a).snd = -a.snd := rfl

@[simp, grind =] theorem sub_fst {L : Type*} [Sub L] (a b : Pair L) :
    (a - b).fst = a.fst - b.fst := rfl

@[simp, grind =] theorem sub_snd {L : Type*} [Sub L] (a b : Pair L) :
    (a - b).snd = a.snd - b.snd := rfl

@[simp, grind =] theorem smul_fst {R L : Type*} [SMul R L] (r : R) (a : Pair L) :
    (r • a).fst = r • a.fst := rfl

@[simp, grind =] theorem smul_snd {R L : Type*} [SMul R L] (r : R) (a : Pair L) :
    (r • a).snd = r • a.snd := rfl

@[simp, grind =] theorem mul_fst {L : Type*} [Mul L] [Add L] (a b : Pair L) :
    (a * b).fst = a.fst * b.fst := rfl

@[simp, grind =] theorem mul_snd {L : Type*} [Mul L] [Add L] (a b : Pair L) :
    (a * b).snd = a.snd * b.fst + b.snd := rfl

/-- Componentwise commutative additive monoid structure on `Pair L`. -/
instance instAddCommMonoid {L : Type*} [AddCommMonoid L] : AddCommMonoid (Pair L) where
  add_assoc a b c := ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := ext (add_zero a.fst) (add_zero a.snd)
  add_comm a b := ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := ext (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)

@[simp, grind =] theorem nsmul_fst {L : Type*} [AddCommMonoid L] (n : ℕ) (a : Pair L) :
    (n • a).fst = n • a.fst := rfl

@[simp, grind =] theorem nsmul_snd {L : Type*} [AddCommMonoid L] (n : ℕ) (a : Pair L) :
    (n • a).snd = n • a.snd := rfl

/-- Componentwise commutative additive group structure on `Pair L`. -/
instance instAddCommGroup {L : Type*} [AddCommGroup L] : AddCommGroup (Pair L) where
  toAddCommMonoid := instAddCommMonoid
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul_zero' a := ext (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)

@[simp, grind =] theorem zsmul_fst {L : Type*} [AddCommGroup L] (k : ℤ) (a : Pair L) :
    (k • a).fst = k • a.fst := rfl

@[simp, grind =] theorem zsmul_snd {L : Type*} [AddCommGroup L] (k : ℤ) (a : Pair L) :
    (k • a).snd = k • a.snd := rfl

/-- Componentwise `R`-module structure on `Pair L`. -/
instance instModule {R L : Type*} [Semiring R] [AddCommMonoid L] [Module R L] :
    Module R (Pair L) where
  one_smul a := ext (one_smul R a.fst) (one_smul R a.snd)
  mul_smul r s a := ext (smul_smul r s a.fst).symm (smul_smul r s a.snd).symm
  smul_zero r := ext (smul_zero r) (smul_zero r)
  smul_add r a b := ext (smul_add r a.fst b.fst) (smul_add r a.snd b.snd)
  add_smul r s a := ext (add_smul r s a.fst) (add_smul r s a.snd)
  zero_smul a := ext (zero_smul R a.fst) (zero_smul R a.snd)

/-- Canonical `R`-linear isomorphism `Pair L ≃ₗ[R] L × L`. -/
def linearEquiv (R L : Type*) [Semiring R] [AddCommMonoid L] [Module R L] :
    Pair L ≃ₗ[R] L × L where
  __ := equiv L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `Pair.linearEquiv`. -/
theorem linearEquiv_def (R L : Type*) [Semiring R] [AddCommMonoid L] [Module R L] :
    (linearEquiv R L : Pair L → L × L) = equiv L := rfl

@[simp, grind =] theorem linearEquiv_apply {R L : Type*} [Semiring R] [AddCommMonoid L]
    [Module R L] (a : Pair L) : linearEquiv R L a = (a.fst, a.snd) := rfl

@[simp, grind =] theorem linearEquiv_symm_apply {R L : Type*} [Semiring R] [AddCommMonoid L]
    [Module R L] (p : L × L) : (linearEquiv R L).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Pair L` is nontrivial whenever `L` is nontrivial. -/
instance instNontrivial {L : Type*} [Nontrivial L] : Nontrivial (Pair L) :=
  (equiv L).symm.injective.nontrivial

/-- Multiplicative monoid structure on `Pair L` for any semiring `L`. -/
instance instMonoid {L : Type*} [Semiring L] : Monoid (Pair L) where
  mul_assoc a b c := ext (mul_assoc a.fst b.fst c.fst) <| by
    simp only [mul_fst, mul_snd, _root_.add_mul, mul_assoc, add_assoc]
  one_mul a := ext (one_mul a.fst) <| by
    simp only [mul_snd, one_snd, MulZeroClass.zero_mul, zero_add]
  mul_one a := ext (mul_one a.fst) <| by simp only [mul_snd, one_fst, mul_one, one_snd, add_zero]

/-- Left distributivity on `Pair L` for any semiring `L`. -/
instance instLeftDistribClass {L : Type*} [Semiring L] : LeftDistribClass (Pair L) where
  left_distrib a b c := ext (_root_.mul_add a.fst b.fst c.fst) <| by
    simp only [mul_snd, add_fst, add_snd, _root_.mul_add]
    rw [add_assoc (a.snd * b.fst), ← add_assoc (a.snd * c.fst),
      add_comm (a.snd * c.fst) b.snd, add_assoc b.snd, ← add_assoc]

/-- Left near algebra structure on `Pair L` over any commutative semiring `R` with an `R`-algebra
ring `L`. -/
instance instLeftNearAlgebra {R L : Type*} [CommSemiring R] [Ring L] [Algebra R L] :
    LeftNearAlgebra R (Pair L) where
  mul_smul_comm r a b := ext (Algebra.mul_smul_comm r a.fst b.fst) <| by
    simp only [mul_snd, smul_fst, smul_snd, Algebra.mul_smul_comm, smul_add]

/-- Unit constructor for `Pair L` from `u : Lˣ` and `A₂ : L`, with inverse
`⟨↑u⁻¹, -(A₂ * ↑u⁻¹)⟩`. -/
def unit {L : Type*} [Ring L] (u : Lˣ) (A₂ : L) : (Pair L)ˣ where
  val := ⟨u, A₂⟩
  inv := ⟨↑u⁻¹, -(A₂ * ↑u⁻¹)⟩
  val_inv := ext (Units.mul_inv u) <| by simp only [mul_snd, add_neg_cancel, one_snd]
  inv_val := ext (Units.inv_mul u) <| by
    simp only [mul_snd, neg_mul, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel, one_snd]

@[simp, grind =] theorem coe_unit {L : Type*} [Ring L] (u : Lˣ) (A₂ : L) :
    ((unit u A₂ : (Pair L)ˣ) : Pair L) = ⟨u, A₂⟩ := rfl

@[simp, grind =] theorem coe_inv_unit {L : Type*} [Ring L] (u : Lˣ) (A₂ : L) :
    (↑(unit u A₂)⁻¹ : Pair L) = ⟨↑u⁻¹, -(A₂ * ↑u⁻¹)⟩ := rfl

/-- An element of `Pair L` over a ring `L` is invertible iff its first coordinate is
invertible. -/
theorem isUnit_iff_isUnit_fst {L : Type*} [Ring L] {a : Pair L} :
    IsUnit a ↔ IsUnit a.fst := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ ⟨unit ha.unit a.snd, rfl⟩⟩
  have h1 : a.fst * u.inv.fst = 1 := by
    have h := congrArg fst u.val_inv; simpa only [hu, mul_fst, one_fst] using h
  have h2 : u.inv.fst * a.fst = 1 := by
    have h := congrArg fst u.inv_val; simpa only [hu, mul_fst, one_fst] using h
  exact ⟨⟨a.fst, u.inv.fst, h1, h2⟩, rfl⟩

/-- An element of `Pair L` over a semiring `L` is null iff its first coordinate is `0`. -/
theorem isNull_iff_fst_eq_zero {L : Type*} [Semiring L] {a : Pair L} :
    IsNull a ↔ a.fst = 0 := by
  refine ⟨fun ha ↦ ?_, fun ha b ↦ ext (by rw [mul_fst, ha, MulZeroClass.mul_zero]) ?_⟩
  · have h := congrArg fst (ha.mul_eq 0)
    simpa only [mul_fst, zero_fst, MulZeroClass.zero_mul] using h.symm
  · simp only [mul_snd, ha, MulZeroClass.mul_zero, zero_add]

end Pair

/-- The rank-1 coordinate projection endomorphism `v ↦ (v 0, 0)` on `Fin 2 → ℝ`. -/
def projFstEnd : Module.End ℝ (Fin 2 → ℝ) where
  toFun v i := if i = 0 then v 0 else 0
  map_add' v w := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  map_smul' r v := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]

/-- Definitional formula for `LeftNearAlgebra.projFstEnd`. -/
theorem projFstEnd_def (v : Fin 2 → ℝ) (i : Fin 2) :
    projFstEnd v i = if i = 0 then v 0 else 0 := rfl

@[simp, grind =] theorem projFstEnd_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    projFstEnd v i = if i = 0 then v 0 else 0 := rfl

/-- `LeftNearAlgebra.projFstEnd` is nonzero. -/
theorem projFstEnd_ne_zero : projFstEnd ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) ↦ f (fun _ ↦ 1) 0) h
  norm_num at h0

/-- `LeftNearAlgebra.projFstEnd` is not invertible in `Module.End ℝ (Fin 2 → ℝ)`. -/
theorem not_isUnit_projFstEnd : ¬ IsUnit projFstEnd := by
  rintro ⟨u, hu⟩
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have h1 : (projFstEnd ((↑u⁻¹ : Module.End ℝ (Fin 2 → ℝ)) e₁)) 1 = e₁ 1 := by
    have hm := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) ↦ f e₁ 1) u.mul_inv
    simpa only [hu, mul_apply_eq_comp, one_apply_eq_self] using hm
  norm_num [e₁] at h1

namespace Pair

/-- The endomorphism pair `⟨projFstEnd, 0⟩` in `Pair (Module.End ℝ (Fin 2 → ℝ))` is neither
invertible nor null, showing that null elements form a proper subclass of non-invertible
elements. -/
theorem exists_not_isUnit_not_isNull :
    ∃ a : Pair (Module.End ℝ (Fin 2 → ℝ)), ¬ IsUnit a ∧ ¬ IsNull a := by
  refine ⟨⟨projFstEnd, 0⟩, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_fst]; exact not_isUnit_projFstEnd
  · rw [isNull_iff_fst_eq_zero]; exact projFstEnd_ne_zero

/-- Right distributivity fails on the endomorphism-pair left near algebra
`Pair (Module.End ℝ (Fin 2 → ℝ))`. -/
theorem not_rightDistribClass_endFinTwo :
    ¬ RightDistribClass (Pair (Module.End ℝ (Fin 2 → ℝ))) := by
  intro h
  have hEq := congrArg (fun p : Pair (Module.End ℝ (Fin 2 → ℝ)) ↦ p.snd (fun _ ↦ 1) 0)
    (h.right_distrib (1 : Pair (Module.End ℝ (Fin 2 → ℝ))) 1 ⟨0, 1⟩)
  simp only [add_snd, one_snd, mul_snd, LinearMap.add_apply,
    one_apply_eq_self, Pi.add_apply] at hEq
  norm_num at hEq

end Pair

end EndPairModel

end LeftNearAlgebra
