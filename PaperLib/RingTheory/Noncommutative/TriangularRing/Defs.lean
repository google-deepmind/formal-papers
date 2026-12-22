module

public import PaperLib.RingTheory.Derivation.JordanDerivation.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Group.Action.Faithful

import PaperLib.RingTheory.Derivation.JordanDerivation.Centralizer
import Mathlib.Tactic.NoncommRing

/-!
# Non-Unital Formal Triangular Rings, Condition (P), and Jordan Centralizers

This module extends `_root_.FormalTriangular` from `PaperLib.RingTheory.Noetherian.FormalTriangular`
to associative rings and bimodules without assuming multiplicative identity elements, and develops
the general algebraic infrastructure needed for centralizers and Jordan centralizers on non-unital
triangular rings:

- **2-torsion-freeness (`PaperLib.IsTwoTorsionFree`)**: `Prop` mixin `∀ {x}, 2 • x = 0 → x = 0`,
  with automatic instances from `IsAddTorsionFree`, `Invertible (2 : R)`, opposite rings,
  `_root_.FormalTriangular`, and `_root_.FormalTriangular.OpBimodule`.
- **Non-unital modules and nondegenerate scalar actions (`PaperLib.IsNonUnitalModule`,
  `PaperLib.IsNondegenerateSMul`)**: `Prop` mixins for left modules over non-unital semirings and
  scalar actions satisfying `{m | ∀ a, a • m = 0} = {0}`, diamond-free with Mathlib's unital
  `Module`.
- **Non-unital triangular rings and transpose duality**:
  `PaperLib.FormalTriangular.instNonUnitalSemiring`, `PaperLib.FormalTriangular.instNonUnitalRing`,
  Peirce corner constructors `PaperLib.FormalTriangular.diagLeft`,
  `PaperLib.FormalTriangular.offDiagMk`, `PaperLib.FormalTriangular.diagRight`, non-unital
  opposite-ring transpose isomorphism `PaperLib.FormalTriangular.opNonUnitalRingEquiv`, and center
  characterizations `PaperLib.FormalTriangular.mem_center_iff_or` and
  `PaperLib.FormalTriangular.mem_center_iff`.
- **Condition (P) and non-unital semiprime rings (`PaperLib.Ring.IsConditionP`)**: elementwise
  Condition (P) (`∀ a, (∀ x, x * a * x = 0) → a = 0`), automatic instances from unital rings and
  non-unital semiprime rings, full non-unital characterization
  `PaperLib.nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero`, and Zalar's commutator-in-center
  lemma `PaperLib.Set.mem_center_of_forall_sub_mem_center`.
- **Centralizers and Jordan centralizers**: building directly on
  `PaperLib.AddMonoidHom.IsLeftCentralizer`, `PaperLib.AddMonoidHom.IsRightCentralizer`,
  `PaperLib.AddMonoidHom.IsJordanLeftCentralizer`,
  `PaperLib.AddMonoidHom.IsJordanRightCentralizer`, and `PaperLib.AddMonoidHom.conj` from
  `PaperLib.RingTheory.Derivation.JordanDerivation.Defs`, defines
  `PaperLib.Ring.IsCentralizer`, `PaperLib.Ring.IsJordanTwoSidedCentralizer`,
  `PaperLib.Ring.IsJordanCentralizer`, and `PaperLib.Ring.opAddMonoidHom`, and establishes
  opposite/isomorphism transport and Zalar's triple-product identities `T (x * y * x)`.

## Main definitions

- `PaperLib.IsTwoTorsionFree`, `PaperLib.IsNonUnitalModule`, `PaperLib.IsNondegenerateSMul`,
  `PaperLib.Ring.IsConditionP`.
- `PaperLib.FormalTriangular.instNonUnitalSemiring`, `PaperLib.FormalTriangular.instNonUnitalRing`,
  `PaperLib.FormalTriangular.diagLeft`, `PaperLib.FormalTriangular.offDiagMk`,
  `PaperLib.FormalTriangular.diagRight`, `PaperLib.FormalTriangular.opNonUnitalRingEquiv`.
- `PaperLib.Ring.IsCentralizer`, `PaperLib.Ring.IsJordanTwoSidedCentralizer`,
  `PaperLib.Ring.IsJordanCentralizer`, `PaperLib.Ring.opAddMonoidHom`.

## Main results

- `PaperLib.FormalTriangular.mem_center_iff_or`, `PaperLib.FormalTriangular.mem_center_iff`:
  center characterizations for non-unital formal triangular rings.
- `PaperLib.nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero`,
  `PaperLib.IsSemiprimeRing.toIsConditionP`, `PaperLib.Set.mem_center_of_forall_sub_mem_center`:
  elementwise semiprimality, Condition (P) for semiprime rings, and Zalar's center lemma.
- `PaperLib.Ring.isJordanCentralizer_iff_left`,
  `PaperLib.Ring.isLeftCentralizer_opAddMonoidHom_iff`,
  `PaperLib.Ring.isJordanTwoSidedCentralizer_opAddMonoidHom_iff`,
  `PaperLib.Ring.isJordanTwoSidedCentralizer_conj_iff`,
  `PaperLib.Ring.isJordanLeftCentralizer_map_mul_assoc`,
  `PaperLib.Ring.isJordanRightCentralizer_map_mul_assoc`: Jordan centralizer characterization,
  opposite-ring and ring-isomorphism transport, and Zalar's triple-product identities.

## References

- B. Zalar, *On centralizers of semiprime rings*, Comment. Math. Univ. Carolin. **32** (1991),
  609–614.
- M. Brešar, *Introduction to Noncommutative Algebra*, Springer, Cham, 2014,
  DOI: `10.1007/978-3-319-08693-4`.
- T. Y. Lam, *A First Course in Noncommutative Rings*, Springer, New York, 2001,
  DOI: `10.1007/978-1-4419-8616-0`.
- M. Brešar, *Jordan mappings of semiprime rings*, J. Algebra (1989),
  DOI: `10.1016/0021-8693(89)90285-8`.
- J. Vukman, *On $(m,n)$-Jordan centralizers in rings and algebras*, Glas. Mat. (2010),
  DOI: `10.3336/gm.45.1.04`.
- A. Jabeen, *Lie (Jordan) centralizers on generalized matrix algebras*, Comm. Algebra (2020),
  DOI: `10.1080/00927872.2020.1797759`.
* Amin Hosseini, others, *Characterization of Jordan centralizers and Jordan two-sided
  centralizers on triangular rings without assuming unity*, arXiv:2105.06450 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open MulOpposite

/-! ### 1. Two-torsion-freeness, non-unital modules, and nondegenerate actions -/

section TorsionAndModules

/-- An additive commutative monoid `M` is *2-torsion-free* if `2 • x = 0` implies `x = 0` for
all `x : M`. -/
class IsTwoTorsionFree (M : Type*) [AddCommMonoid M] : Prop where
  /-- Cancellation of `2 • x = 0`. -/
  eq_zero_of_two_nsmul_eq_zero : ∀ {x : M}, 2 • x = 0 → x = 0

/-- Characterization of `IsTwoTorsionFree M`. -/
@[grind =]
theorem isTwoTorsionFree_iff {M : Type*} [AddCommMonoid M] :
    IsTwoTorsionFree M ↔ ∀ x : M, 2 • x = 0 → x = 0 :=
  ⟨fun h _ hx ↦ h.eq_zero_of_two_nsmul_eq_zero hx, fun h ↦ ⟨@h⟩⟩

/-- In a 2-torsion-free additive commutative monoid, `2 • x = 0` implies `x = 0`. -/
theorem eq_zero_of_two_nsmul_eq_zero {M : Type*} [AddCommMonoid M] [IsTwoTorsionFree M]
    {x : M} (hx : 2 • x = 0) : x = 0 :=
  IsTwoTorsionFree.eq_zero_of_two_nsmul_eq_zero hx

/-- In a 2-torsion-free additive commutative group, `2 • x = 2 • y` implies `x = y`. -/
theorem eq_of_two_nsmul_eq {M : Type*} [AddCommGroup M] [IsTwoTorsionFree M]
    {x y : M} (h : 2 • x = 2 • y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_two_nsmul_eq_zero
  rw [nsmul_sub, h, sub_self]

/-- In a 2-torsion-free additive commutative monoid, `x + x = 0` implies `x = 0`. -/
theorem eq_zero_of_add_self_eq_zero {M : Type*} [AddCommMonoid M] [IsTwoTorsionFree M]
    {x : M} (hx : x + x = 0) : x = 0 :=
  eq_zero_of_two_nsmul_eq_zero (by rw [two_nsmul]; exact hx)

/-- Every additively torsion-free monoid is 2-torsion-free. -/
instance (priority := 100) IsTwoTorsionFree.ofIsAddTorsionFree (M : Type*) [AddCommMonoid M]
    [IsAddTorsionFree M] : IsTwoTorsionFree M where
  eq_zero_of_two_nsmul_eq_zero hx := (nsmul_eq_zero_iff.mp hx).resolve_right (by decide)

/-- Every associative semiring in which `2` is invertible is 2-torsion-free. -/
instance (priority := 100) IsTwoTorsionFree.ofInvertibleTwo (R : Type*) [Semiring R]
    [Invertible (2 : R)] : IsTwoTorsionFree R where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    have h2x : (2 : R) * x = 0 := by simpa [two_nsmul, two_mul] using hx
    calc
      x = ⅟(2 : R) * ((2 : R) * x) := (invOf_mul_cancel_left (2 : R) x).symm
      _ = 0 := by rw [h2x, mul_zero]

/-- Passing to the multiplicative opposite preserves 2-torsion-freeness. -/
instance instIsTwoTorsionFreeMulOpposite (M : Type*) [AddCommMonoid M] [IsTwoTorsionFree M] :
    IsTwoTorsionFree Mᵐᵒᵖ where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    apply unop_injective
    apply eq_zero_of_two_nsmul_eq_zero
    exact congrArg unop hx

/-- `Prop` mixin specifying a left module action of a non-unital semiring `R` on an additive
commutative monoid `M` (without assuming `1 : R`). -/
class IsNonUnitalModule (R M : Type*) [NonUnitalSemiring R] [AddCommMonoid M] [SMul R M] :
    Prop where
  /-- Distributivity over ring addition. -/
  add_smul : ∀ (r s : R) (m : M), (r + s) • m = r • m + s • m
  /-- Left annihilation by zero. -/
  zero_smul : ∀ m : M, (0 : R) • m = 0
  /-- Distributivity over module addition. -/
  smul_add : ∀ (r : R) (m n : M), r • (m + n) = r • m + r • n
  /-- Right annihilation of zero. -/
  smul_zero : ∀ r : R, r • (0 : M) = 0
  /-- Associativity of scalar multiplication. -/
  mul_smul : ∀ (r s : R) (m : M), (r * s) • m = r • (s • m)

private lemma module_mul_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (r s : R) (m : M) : (r * s) • m = r • (s • m) :=
  mul_smul r s m

/-- Every Mathlib `Module R M` over a unital semiring is an `IsNonUnitalModule R M`. -/
instance (priority := 100) IsNonUnitalModule.ofModule (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : IsNonUnitalModule R M where
  add_smul := _root_.add_smul
  zero_smul := _root_.zero_smul R
  smul_add := _root_.smul_add
  smul_zero := _root_.smul_zero
  mul_smul := module_mul_smul

section NonUnitalModuleLemmas

variable {R M : Type*} [NonUnitalRing R] [AddCommGroup M] [SMul R M] [IsNonUnitalModule R M]

/-- Negation in the scalar ring pulls out of `IsNonUnitalModule` scalar multiplication. -/
theorem neg_smul_nu (r : R) (m : M) : (-r) • m = -(r • m) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← IsNonUnitalModule.add_smul, neg_add_cancel, IsNonUnitalModule.zero_smul]

/-- Subtraction in the scalar ring distributes over `IsNonUnitalModule` scalar multiplication. -/
theorem sub_smul_nu (r s : R) (m : M) : (r - s) • m = r • m - s • m := by
  rw [sub_eq_add_neg, IsNonUnitalModule.add_smul, neg_smul_nu, sub_eq_add_neg]

/-- Negation in the module pulls out of `IsNonUnitalModule` scalar multiplication. -/
theorem smul_neg_nu (r : R) (m : M) : r • (-m) = -(r • m) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← IsNonUnitalModule.smul_add, neg_add_cancel, IsNonUnitalModule.smul_zero]

/-- For a non-unital module over a ring, `FaithfulSMul R M` holds if and only if
`(∀ m : M, r • m = 0) → r = 0`. -/
theorem faithfulSMul_iff_forall_smul_eq_zero :
    FaithfulSMul R M ↔ ∀ r : R, (∀ m : M, r • m = 0) → r = 0 := by
  refine ⟨fun h r hr ↦ ?_, fun h ↦ ⟨fun {r₁ r₂} hr ↦ ?_⟩⟩
  · apply h.eq_of_smul_eq_smul
    intro m
    rw [hr m, IsNonUnitalModule.zero_smul]
  · apply sub_eq_zero.mp
    apply h
    intro m
    rw [sub_smul_nu, hr m, sub_self]

/-- In a faithful non-unital module over a ring, `∀ m : M, r • m = 0` implies `r = 0`. -/
theorem eq_zero_of_forall_smul_eq_zero_left [FaithfulSMul R M] {r : R}
    (hr : ∀ m : M, r • m = 0) : r = 0 :=
  faithfulSMul_iff_forall_smul_eq_zero.mp inferInstance r hr

end NonUnitalModuleLemmas

/-- Nondegeneracy of a scalar action on `M`: `{m : M | ∀ a : A, a • m = 0} = {0}`. -/
class IsNondegenerateSMul (A M : Type*) [Zero M] [SMul A M] : Prop where
  /-- An element annihilated by all scalars is zero. -/
  eq_zero_of_forall_smul_eq_zero : ∀ {m : M}, (∀ a : A, a • m = 0) → m = 0

/-- Characterization of `IsNondegenerateSMul A M`. -/
@[grind =]
theorem isNondegenerateSMul_iff {A M : Type*} [Zero M] [SMul A M] :
    IsNondegenerateSMul A M ↔ ∀ m : M, (∀ a : A, a • m = 0) → m = 0 :=
  ⟨fun h _ hm ↦ h.eq_zero_of_forall_smul_eq_zero hm, fun h ↦ ⟨@h⟩⟩

/-- If `IsNondegenerateSMul A M` holds and `∀ a : A, a • m = 0`, then `m = 0`. -/
theorem eq_zero_of_forall_smul_eq_zero {A M : Type*} [Zero M] [SMul A M]
    [IsNondegenerateSMul A M] {m : M} (hm : ∀ a : A, a • m = 0) : m = 0 :=
  IsNondegenerateSMul.eq_zero_of_forall_smul_eq_zero hm

/-- Every unital module action is nondegenerate (`1 • m = m`). -/
instance (priority := 100) IsNondegenerateSMul.ofModule (A M : Type*) [Semiring A] [AddCommMonoid M]
    [Module A M] : IsNondegenerateSMul A M where
  eq_zero_of_forall_smul_eq_zero {m} hm := by rw [← one_smul A m, hm 1]

end TorsionAndModules

/-! ### 2. Non-unital formal triangular rings, Peirce corners, and centers -/

namespace FormalTriangular

open _root_.FormalTriangular

section NonUnital

variable {A B M : Type*}

/-- Componentwise 2-torsion-freeness of `_root_.FormalTriangular A B M`. -/
instance instIsTwoTorsionFree [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid M]
    [IsTwoTorsionFree A] [IsTwoTorsionFree B] [IsTwoTorsionFree M] :
    IsTwoTorsionFree (_root_.FormalTriangular A B M) where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    ext
    · exact eq_zero_of_two_nsmul_eq_zero (congrArg fst hx)
    · exact eq_zero_of_two_nsmul_eq_zero (congrArg offDiag hx)
    · exact eq_zero_of_two_nsmul_eq_zero (congrArg snd hx)

/-- Associative non-unital semiring structure on `_root_.FormalTriangular A B M` for non-unital
semirings `A`, `B` and a non-unital `(A, B)`-bimodule `M`. -/
instance instNonUnitalSemiring [NonUnitalSemiring A] [NonUnitalSemiring B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] :
    NonUnitalSemiring (_root_.FormalTriangular A B M) where
  __ := _root_.FormalTriangular.instAddCommMonoid
  mul := (· * ·)
  left_distrib x y z := by
    ext
    · exact mul_add x.fst y.fst z.fst
    · simp only [mul_offDiag, add_offDiag, add_snd, IsNonUnitalModule.smul_add, op_add,
        IsNonUnitalModule.add_smul]
      abel
    · exact mul_add x.snd y.snd z.snd
  right_distrib x y z := by
    ext
    · exact add_mul x.fst y.fst z.fst
    · simp only [mul_offDiag, add_fst, add_offDiag, IsNonUnitalModule.add_smul,
        IsNonUnitalModule.smul_add]
      abel
    · exact add_mul x.snd y.snd z.snd
  zero_mul x := by
    ext
    · exact zero_mul x.fst
    · simp only [mul_offDiag, zero_fst, zero_offDiag, IsNonUnitalModule.zero_smul,
        IsNonUnitalModule.smul_zero, add_zero]
    · exact zero_mul x.snd
  mul_zero x := by
    ext
    · exact mul_zero x.fst
    · simp only [mul_offDiag, zero_offDiag, zero_snd, IsNonUnitalModule.smul_zero, op_zero,
        IsNonUnitalModule.zero_smul, add_zero]
    · exact mul_zero x.snd
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.fst y.fst z.fst
    · simp only [mul_offDiag, mul_fst, mul_snd, IsNonUnitalModule.mul_smul,
        IsNonUnitalModule.smul_add, op_mul, smul_comm]
      abel
    · exact mul_assoc x.snd y.snd z.snd

/-- Associative non-unital ring structure on `_root_.FormalTriangular A B M` for non-unital rings
`A`, `B` and a non-unital `(A, B)`-bimodule `M`, definitionally compatible with `instRing`. -/
instance instNonUnitalRing [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
    [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] :
    NonUnitalRing (_root_.FormalTriangular A B M) where
  __ := instNonUnitalSemiring
  __ := _root_.FormalTriangular.instAddCommGroup

section PeirceCorners

variable (A B M)

/-- Top-left corner injection `a ↦ ⟨a, 0, 0⟩` into `_root_.FormalTriangular A B M`. -/
@[expose] def diagLeft [Zero B] [Zero M] (a : A) : _root_.FormalTriangular A B M :=
  ⟨a, 0, 0⟩

/-- Off-diagonal injection `m ↦ ⟨0, m, 0⟩` into `_root_.FormalTriangular A B M`. -/
@[expose] def offDiagMk [Zero A] [Zero B] (m : M) : _root_.FormalTriangular A B M :=
  ⟨0, m, 0⟩

/-- Bottom-right corner injection `b ↦ ⟨0, 0, b⟩` into `_root_.FormalTriangular A B M`. -/
@[expose] def diagRight [Zero A] [Zero M] (b : B) : _root_.FormalTriangular A B M :=
  ⟨0, 0, b⟩

variable {A B M}

@[simp, grind =] theorem diagLeft_fst [Zero B] [Zero M] (a : A) :
    (diagLeft A B M a).fst = a := rfl

@[simp, grind =] theorem diagLeft_offDiag [Zero B] [Zero M] (a : A) :
    (diagLeft A B M a).offDiag = 0 := rfl

@[simp, grind =] theorem diagLeft_snd [Zero B] [Zero M] (a : A) :
    (diagLeft A B M a).snd = 0 := rfl

@[simp, grind =] theorem offDiagMk_fst [Zero A] [Zero B] (m : M) :
    (offDiagMk A B M m).fst = 0 := rfl

@[simp, grind =] theorem offDiagMk_offDiag [Zero A] [Zero B] (m : M) :
    (offDiagMk A B M m).offDiag = m := rfl

@[simp, grind =] theorem offDiagMk_snd [Zero A] [Zero B] (m : M) :
    (offDiagMk A B M m).snd = 0 := rfl

@[simp, grind =] theorem diagRight_fst [Zero A] [Zero M] (b : B) :
    (diagRight A B M b).fst = 0 := rfl

@[simp, grind =] theorem diagRight_offDiag [Zero A] [Zero M] (b : B) :
    (diagRight A B M b).offDiag = 0 := rfl

@[simp, grind =] theorem diagRight_snd [Zero A] [Zero M] (b : B) :
    (diagRight A B M b).snd = b := rfl

@[simp] theorem diagLeft_zero [Zero A] [Zero B] [Zero M] :
    diagLeft A B M 0 = 0 := rfl

@[simp] theorem offDiagMk_zero [Zero A] [Zero B] [Zero M] :
    offDiagMk A B M 0 = 0 := rfl

@[simp] theorem diagRight_zero [Zero A] [Zero B] [Zero M] :
    diagRight A B M 0 = 0 := rfl

/-- Additivity of `diagLeft`. -/
theorem diagLeft_add [Add A] [AddZeroClass B] [AddZeroClass M] (a₁ a₂ : A) :
    diagLeft A B M (a₁ + a₂) = diagLeft A B M a₁ + diagLeft A B M a₂ := by
  ext <;> simp

/-- Additivity of `offDiagMk`. -/
theorem offDiagMk_add [AddZeroClass A] [AddZeroClass B] [Add M] (m₁ m₂ : M) :
    offDiagMk A B M (m₁ + m₂) = offDiagMk A B M m₁ + offDiagMk A B M m₂ := by
  ext <;> simp

/-- Additivity of `diagRight`. -/
theorem diagRight_add [AddZeroClass A] [Add B] [AddZeroClass M] (b₁ b₂ : B) :
    diagRight A B M (b₁ + b₂) = diagRight A B M b₁ + diagRight A B M b₂ := by
  ext <;> simp

/-- Direct-sum Peirce decomposition `x = diagLeft x.fst + offDiagMk x.offDiag + diagRight x.snd`
without requiring unity. -/
theorem eq_diagLeft_add_offDiagMk_add_diagRight [AddZeroClass A] [AddZeroClass B] [AddZeroClass M]
    (x : FormalTriangular A B M) :
    x = diagLeft A B M x.fst + offDiagMk A B M x.offDiag + diagRight A B M x.snd := by
  ext <;> simp

@[simp]
theorem diagLeft_mul_diagLeft [Mul A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ a : A, a • (0 : M) = 0)
    (hBz : ∀ m : M, (0 : Bᵐᵒᵖ) • m = 0) (a₁ a₂ : A) :
    diagLeft A B M a₁ * diagLeft A B M a₂ = diagLeft A B M (a₁ * a₂) := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem diagLeft_mul_offDiagMk [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hBz : ∀ m : M, (0 : Bᵐᵒᵖ) • m = 0) (a : A) (m : M) :
    diagLeft A B M a * offDiagMk A B M m = offDiagMk A B M (a • m) := by
  ext <;> simp [hBz]

@[simp]
theorem offDiagMk_mul_diagLeft [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ m : M, (0 : A) • m = 0)
    (hBz : ∀ m : M, (0 : Bᵐᵒᵖ) • m = 0) (m : M) (a : A) :
    offDiagMk A B M m * diagLeft A B M a = 0 := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem diagLeft_mul_diagRight [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ a : A, a • (0 : M) = 0)
    (hBz : ∀ b : Bᵐᵒᵖ, b • (0 : M) = 0) (a : A) (b : B) :
    diagLeft A B M a * diagRight A B M b = 0 := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem diagRight_mul_diagLeft [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ a : A, a • (0 : M) = 0)
    (hBz : ∀ b : Bᵐᵒᵖ, b • (0 : M) = 0) (b : B) (a : A) :
    diagRight A B M b * diagLeft A B M a = 0 := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem offDiagMk_mul_diagRight [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ m : M, (0 : A) • m = 0) (m : M) (b : B) :
    offDiagMk A B M m * diagRight A B M b = offDiagMk A B M (op b • m) := by
  ext <;> simp [hAz]

@[simp]
theorem diagRight_mul_offDiagMk [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ m : M, (0 : A) • m = 0)
    (hBz : ∀ m : M, (0 : Bᵐᵒᵖ) • m = 0) (b : B) (m : M) :
    diagRight A B M b * offDiagMk A B M m = 0 := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem offDiagMk_mul_offDiagMk [MulZeroClass A] [MulZeroClass B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ m : M, (0 : A) • m = 0)
    (hBz : ∀ m : M, (0 : Bᵐᵒᵖ) • m = 0) (m₁ m₂ : M) :
    offDiagMk A B M m₁ * offDiagMk A B M m₂ = 0 := by
  ext <;> simp [hAz, hBz]

@[simp]
theorem diagRight_mul_diagRight [MulZeroClass A] [Mul B] [AddCommMonoid M]
    [SMul A M] [SMul Bᵐᵒᵖ M] (hAz : ∀ m : M, (0 : A) • m = 0)
    (hBz : ∀ b : Bᵐᵒᵖ, b • (0 : M) = 0) (b₁ b₂ : B) :
    diagRight A B M b₁ * diagRight A B M b₂ = diagRight A B M (b₁ * b₂) := by
  ext <;> simp [hAz, hBz]

end PeirceCorners

namespace OpBimodule

open _root_.FormalTriangular.OpBimodule

/-- 2-torsion-freeness of `_root_.FormalTriangular.OpBimodule A M`. -/
instance instIsTwoTorsionFree [AddCommMonoid M] [IsTwoTorsionFree M] :
    IsTwoTorsionFree (_root_.FormalTriangular.OpBimodule A M) where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    ext
    exact eq_zero_of_two_nsmul_eq_zero (congrArg toOp hx)

/-- Left `Bᵐᵒᵖ`-scalar multiplication on `_root_.FormalTriangular.OpBimodule A M`, definitionally
agreeing with `instModuleLeft.toSMul`. -/
instance (priority := 50) instSMulLeft [SMul Bᵐᵒᵖ M] :
    SMul Bᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) :=
  ⟨fun b x ↦ ⟨b • x.toOp⟩⟩

/-- Right `(Aᵐᵒᵖ)ᵐᵒᵖ`-scalar multiplication on `_root_.FormalTriangular.OpBimodule A M`,
definitionally agreeing with `instModuleRight.toSMul`. -/
instance (priority := 50) instSMulRight [SMul A M] :
    SMul (Aᵐᵒᵖ)ᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) :=
  ⟨fun a x ↦ ⟨a.unop.unop • x.toOp⟩⟩

/-- Evaluation of left `Bᵐᵒᵖ`-scalar multiplication on `_root_.FormalTriangular.OpBimodule A M`. -/
@[simp, grind =]
theorem smul_left_toOp [SMul Bᵐᵒᵖ M] (b : Bᵐᵒᵖ) (x : _root_.FormalTriangular.OpBimodule A M) :
    (b • x).toOp = b • x.toOp := rfl

/-- Evaluation of right `(Aᵐᵒᵖ)ᵐᵒᵖ`-scalar multiplication on
`_root_.FormalTriangular.OpBimodule A M`. -/
@[simp, grind =]
theorem smul_right_toOp [SMul A M] (a : (Aᵐᵒᵖ)ᵐᵒᵖ)
    (x : _root_.FormalTriangular.OpBimodule A M) :
    (a • x).toOp = a.unop.unop • x.toOp := rfl

/-- Non-unital left `Bᵐᵒᵖ`-module structure on `_root_.FormalTriangular.OpBimodule A M`. -/
instance (priority := 50) instIsNonUnitalModuleLeft [NonUnitalSemiring B] [AddCommMonoid M]
    [SMul Bᵐᵒᵖ M] [IsNonUnitalModule Bᵐᵒᵖ M] :
    IsNonUnitalModule Bᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  add_smul b₁ b₂ x := by ext; exact IsNonUnitalModule.add_smul b₁ b₂ x.toOp
  zero_smul x := by ext; exact IsNonUnitalModule.zero_smul x.toOp
  smul_add b x y := by ext; exact IsNonUnitalModule.smul_add b x.toOp y.toOp
  smul_zero b := by ext; exact IsNonUnitalModule.smul_zero b
  mul_smul b₁ b₂ x := by ext; exact IsNonUnitalModule.mul_smul b₁ b₂ x.toOp

/-- Non-unital right `(Aᵐᵒᵖ)ᵐᵒᵖ`-module structure on `_root_.FormalTriangular.OpBimodule A M`. -/
instance (priority := 50) instIsNonUnitalModuleRight [NonUnitalSemiring A] [AddCommMonoid M]
    [SMul A M] [IsNonUnitalModule A M] :
    IsNonUnitalModule (Aᵐᵒᵖ)ᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  add_smul a₁ a₂ x := by ext; exact IsNonUnitalModule.add_smul a₁.unop.unop a₂.unop.unop x.toOp
  zero_smul x := by ext; exact IsNonUnitalModule.zero_smul x.toOp
  smul_add a x y := by ext; exact IsNonUnitalModule.smul_add a.unop.unop x.toOp y.toOp
  smul_zero a := by ext; exact IsNonUnitalModule.smul_zero a.unop.unop
  mul_smul a₁ a₂ x := by
    ext
    change (a₁ * a₂).unop.unop • x.toOp = a₁.unop.unop • a₂.unop.unop • x.toOp
    rw [unop_mul, unop_mul, IsNonUnitalModule.mul_smul]

/-- Bimodule commutativity on `_root_.FormalTriangular.OpBimodule A M` without unity assumptions. -/
instance (priority := 50) instSMulCommClassNonUnital [SMul A M] [SMul Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] :
    SMulCommClass Bᵐᵒᵖ (Aᵐᵒᵖ)ᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  smul_comm b a x := by
    ext
    exact (smul_comm a.unop.unop b x.toOp).symm

/-- Faithfulness of the left `Bᵐᵒᵖ`-action on `_root_.FormalTriangular.OpBimodule A M`. -/
instance instFaithfulSMulLeft [SMul Bᵐᵒᵖ M] [FaithfulSMul Bᵐᵒᵖ M] :
    FaithfulSMul Bᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  eq_of_smul_eq_smul h :=
    eq_of_smul_eq_smul fun m ↦ congrArg toOp (h (ofOp m))

/-- Faithfulness of the right `(Aᵐᵒᵖ)ᵐᵒᵖ`-action on `_root_.FormalTriangular.OpBimodule A M`. -/
instance instFaithfulSMulRight [SMul A M] [FaithfulSMul A M] :
    FaithfulSMul (Aᵐᵒᵖ)ᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  eq_of_smul_eq_smul h := by
    apply unop_injective
    apply unop_injective
    exact eq_of_smul_eq_smul fun m ↦ congrArg toOp (h (ofOp m))

/-- Nondegeneracy of the left `Bᵐᵒᵖ`-action on `_root_.FormalTriangular.OpBimodule A M`. -/
instance instIsNondegenerateSMulLeft [Zero M] [SMul Bᵐᵒᵖ M] [IsNondegenerateSMul Bᵐᵒᵖ M] :
    IsNondegenerateSMul Bᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  eq_zero_of_forall_smul_eq_zero {x} hx := by
    ext
    exact eq_zero_of_forall_smul_eq_zero fun b ↦ congrArg toOp (hx b)

/-- Nondegeneracy of the right `(Aᵐᵒᵖ)ᵐᵒᵖ`-action on
`_root_.FormalTriangular.OpBimodule A M`. -/
instance instIsNondegenerateSMulRight [Zero M] [SMul A M] [IsNondegenerateSMul A M] :
    IsNondegenerateSMul (Aᵐᵒᵖ)ᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  eq_zero_of_forall_smul_eq_zero {x} hx := by
    ext
    exact eq_zero_of_forall_smul_eq_zero fun a ↦ congrArg toOp (hx (op (op a)))

end OpBimodule

section OpNonUnitalRingEquiv

/-- Non-unital opposite-ring transpose isomorphism
`(_root_.FormalTriangular A B M)ᵐᵒᵖ ≃+*
_root_.FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M)`. -/
@[expose] def opNonUnitalRingEquiv (A B M : Type*) [NonUnitalSemiring A] [NonUnitalSemiring B]
    [AddCommMonoid M] [SMul A M] [SMul Bᵐᵒᵖ M] :
    (_root_.FormalTriangular A B M)ᵐᵒᵖ ≃+*
      _root_.FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M) where
  toFun x := ⟨op x.unop.snd, _root_.FormalTriangular.OpBimodule.ofOp x.unop.offDiag, op x.unop.fst⟩
  invFun y := op ⟨y.snd.unop, y.offDiag.toOp, y.fst.unop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext
    · rfl
    · simp only [unop_mul, mul_offDiag, _root_.FormalTriangular.OpBimodule.add_toOp,
        OpBimodule.smul_left_toOp, OpBimodule.smul_right_toOp, unop_op]
      exact add_comm _ _
    · rfl
  map_add' _ _ := rfl

variable [NonUnitalSemiring A] [NonUnitalSemiring B] [AddCommMonoid M]
  [SMul A M] [SMul Bᵐᵒᵖ M]

@[simp, grind =]
theorem opNonUnitalRingEquiv_apply (x : (_root_.FormalTriangular A B M)ᵐᵒᵖ) :
    opNonUnitalRingEquiv A B M x =
      ⟨op x.unop.snd, _root_.FormalTriangular.OpBimodule.ofOp x.unop.offDiag, op x.unop.fst⟩ :=
  rfl

@[simp, grind =]
theorem opNonUnitalRingEquiv_op (x : _root_.FormalTriangular A B M) :
    opNonUnitalRingEquiv A B M (op x) =
      ⟨op x.snd, _root_.FormalTriangular.OpBimodule.ofOp x.offDiag, op x.fst⟩ := rfl

@[simp, grind =]
theorem opNonUnitalRingEquiv_symm_apply
    (y : _root_.FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (_root_.FormalTriangular.OpBimodule A M)) :
    (opNonUnitalRingEquiv A B M).symm y = op ⟨y.snd.unop, y.offDiag.toOp, y.fst.unop⟩ := rfl

end OpNonUnitalRingEquiv

section Center

private lemma nonUnital_mem_center_iff {R : Type*} [NonUnitalRing R] {z : R} :
    z ∈ _root_.Set.center R ↔ ∀ y : R, z * y = y * z :=
  ⟨fun h y ↦ h.comm y, fun h ↦
    { comm := h
      left_assoc := fun _ _ ↦ (mul_assoc _ _ _).symm
      right_assoc := fun _ _ ↦ mul_assoc _ _ _ }⟩

variable [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

private lemma mem_center_aux {x : _root_.FormalTriangular A B M} :
    x ∈ _root_.Set.center (_root_.FormalTriangular A B M) ↔
      x.fst ∈ _root_.Set.center A ∧ x.snd ∈ _root_.Set.center B ∧
        (∀ (a : A) (b : B), a • x.offDiag = op b • x.offDiag) ∧
        ∀ m : M, x.fst • m = op x.snd • m := by
  rw [nonUnital_mem_center_iff]
  constructor
  · intro hx
    refine ⟨nonUnital_mem_center_iff.mpr fun a ↦ congrArg fst (hx ⟨a, 0, 0⟩),
      nonUnital_mem_center_iff.mpr fun b ↦ congrArg snd (hx ⟨0, 0, b⟩),
      fun a b ↦ ?_, fun m ↦ ?_⟩
    · have h := congrArg offDiag (hx (⟨a, 0, b⟩ : _root_.FormalTriangular A B M))
      simpa [IsNonUnitalModule.smul_zero] using h.symm
    · have h := congrArg offDiag (hx (⟨0, m, 0⟩ : _root_.FormalTriangular A B M))
      simpa [IsNonUnitalModule.zero_smul] using h
  · rintro ⟨ha, hb, hab, hm⟩ y
    ext
    · exact (nonUnital_mem_center_iff.mp ha) y.fst
    · simp only [mul_offDiag]
      rw [hab y.fst y.snd, ← hm y.offDiag, add_comm]
    · exact (nonUnital_mem_center_iff.mp hb) y.snd

/-- Characterization of the center of `_root_.FormalTriangular A B M` when either `A` or `Bᵐᵒᵖ`
acts nondegenerately on `M`. -/
theorem mem_center_iff_or (hM : IsNondegenerateSMul A M ∨ IsNondegenerateSMul Bᵐᵒᵖ M)
    {x : _root_.FormalTriangular A B M} :
    x ∈ _root_.Set.center (_root_.FormalTriangular A B M) ↔
      x.offDiag = 0 ∧ x.fst ∈ _root_.Set.center A ∧ x.snd ∈ _root_.Set.center B ∧
        ∀ m : M, x.fst • m = op x.snd • m := by
  rw [mem_center_aux]
  constructor
  · rintro ⟨ha, hb, hab, hm⟩
    have hoff : x.offDiag = 0 := by
      rcases hM with hL | hR
      · refine eq_zero_of_forall_smul_eq_zero (A := A) fun a ↦ ?_
        simpa [op_zero, IsNonUnitalModule.zero_smul] using hab a 0
      · refine eq_zero_of_forall_smul_eq_zero (A := Bᵐᵒᵖ) fun b ↦ ?_
        obtain ⟨b, rfl⟩ := op_surjective b
        simpa [IsNonUnitalModule.zero_smul] using (hab 0 b).symm
    exact ⟨hoff, ha, hb, hm⟩
  · rintro ⟨hoff, ha, hb, hm⟩
    refine ⟨ha, hb, fun a b ↦ ?_, hm⟩
    rw [hoff, IsNonUnitalModule.smul_zero, IsNonUnitalModule.smul_zero]

/-- Characterization of the center of `_root_.FormalTriangular A B M` under left nondegeneracy. -/
theorem mem_center_iff [IsNondegenerateSMul A M] {x : _root_.FormalTriangular A B M} :
    x ∈ _root_.Set.center (_root_.FormalTriangular A B M) ↔
      x.offDiag = 0 ∧ x.fst ∈ _root_.Set.center A ∧ x.snd ∈ _root_.Set.center B ∧
        ∀ m : M, x.fst • m = op x.snd • m :=
  mem_center_iff_or (Or.inl inferInstance)

end Center

end NonUnital

end FormalTriangular

/-! ### 3. Condition (P), non-unital semiprime rings, and Zalar's center lemma -/

section ConditionPAndSemiprime

/-- A (possibly non-unital) associative ring `R` satisfies *Condition (P)* if
`(∀ x : R, x * a * x = 0) → a = 0` for every `a : R`. -/
class Ring.IsConditionP (R : Type*) [NonUnitalRing R] : Prop where
  /-- Cancellation of universal sandwich vanishing `x * a * x = 0`. -/
  eq_zero_of_forall_mul_mul_eq_zero : ∀ a : R, (∀ x : R, x * a * x = 0) → a = 0

/-- Equivalence characterization of `Ring.IsConditionP R`. -/
@[grind =]
theorem Ring.isConditionP_iff {R : Type*} [NonUnitalRing R] :
    Ring.IsConditionP R ↔ ∀ a : R, (∀ x : R, x * a * x = 0) → a = 0 :=
  ⟨fun h ↦ h.eq_zero_of_forall_mul_mul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Elementwise elimination for a ring satisfying Condition (P). -/
theorem Ring.eq_zero_of_forall_mul_mul_eq_zero {R : Type*} [NonUnitalRing R] [Ring.IsConditionP R]
    {a : R} (ha : ∀ x : R, x * a * x = 0) : a = 0 :=
  Ring.IsConditionP.eq_zero_of_forall_mul_mul_eq_zero a ha

/-- Every unital associative ring satisfies Condition (P) (by instantiating `x = 1`). -/
instance (priority := 100) Ring.toIsConditionP (R : Type*) [_root_.Ring R] :
    Ring.IsConditionP R where
  eq_zero_of_forall_mul_mul_eq_zero a ha := by simpa using ha 1

private lemma span_singleton_mul_span_singleton_eq_bot_of_sq_eq_zero {R : Type*} [NonUnitalRing R]
    {x : R} (hx2 : x * x = 0) (hxrx : ∀ r : R, x * r * x = 0) :
    TwoSidedIdeal.span ({x} : Set R) * TwoSidedIdeal.span ({x} : Set R) = ⊥ := by
  let J : TwoSidedIdeal R := TwoSidedIdeal.span ({x} : Set R)
  have hleft : ∀ u ∈ J, u * x = 0 ∧ ∀ s : R, u * s * x = 0 := by
    intro u hu
    induction hu using TwoSidedIdeal.span_induction with
    | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨hx2, hxrx⟩
    | zero =>
      exact ⟨zero_mul x, fun s ↦ by rw [zero_mul, zero_mul]⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      refine ⟨by rw [add_mul, ih₁.1, ih₂.1, add_zero], fun s ↦ ?_⟩
      rw [add_mul, add_mul, ih₁.2 s, ih₂.2 s, add_zero]
    | neg u _ ih =>
      refine ⟨by rw [neg_mul, ih.1, neg_zero], fun s ↦ ?_⟩
      rw [neg_mul, neg_mul, ih.2 s, neg_zero]
    | left_absorb r u _ ih =>
      refine ⟨by rw [mul_assoc, ih.1, mul_zero], fun s ↦ ?_⟩
      simp only [mul_assoc]
      rw [← mul_assoc u s x, ih.2 s, mul_zero]
    | right_absorb r u _ ih =>
      refine ⟨ih.2 r, fun s ↦ ?_⟩
      have hass : u * r * s * x = u * (r * s) * x := by simp only [mul_assoc]
      rw [hass]
      exact ih.2 (r * s)
  have hmul : ∀ v ∈ J, ∀ u ∈ J, u * v = 0 := by
    intro v hv
    induction hv using TwoSidedIdeal.span_induction with
    | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      intro u hu
      exact (hleft u hu).1
    | zero =>
      intro u _
      exact mul_zero u
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      intro u hu
      rw [mul_add, ih₁ u hu, ih₂ u hu, add_zero]
    | neg v _ ih =>
      intro u hu
      rw [mul_neg, ih u hu, neg_zero]
    | left_absorb s v _ ih =>
      intro u hu
      rw [← mul_assoc]
      exact ih (u * s) (J.mul_mem_right u s hu)
    | right_absorb s v _ ih =>
      intro u hu
      rw [← mul_assoc, ih u hu, zero_mul]
  exact le_bot_iff.mp <| TwoSidedIdeal.mul_le.mpr fun u hu v hv ↦
    (TwoSidedIdeal.mem_bot R).mpr (hmul v hv u hu)

/-- In a (possibly non-unital) semiprime ring `R`, `(∀ r : R, a * r * a = 0) → a = 0`. -/
theorem IsSemiprimeRing.eq_zero_of_forall_right_mul_self {R : Type*} [NonUnitalRing R]
    [_root_.IsSemiprimeRing R] {a : R} (ha : ∀ r : R, a * r * a = 0) : a = 0 := by
  have hsq : a * a * (a * a) = 0 := by
    have hass : a * a * (a * a) = (a * a * a) * a := by simp only [mul_assoc]
    rw [hass, ha a, zero_mul]
  have hsand : ∀ r : R, a * a * r * (a * a) = 0 := by
    intro r
    have hass : a * a * r * (a * a) = a * (a * r * a) * a := by simp only [mul_assoc]
    rw [hass, ha r, mul_zero, zero_mul]
  have hspan2 :
      TwoSidedIdeal.span ({a * a} : Set R) * TwoSidedIdeal.span ({a * a} : Set R) = ⊥ :=
    span_singleton_mul_span_singleton_eq_bot_of_sq_eq_zero hsq hsand
  have ha2 : a * a = 0 := (TwoSidedIdeal.mem_bot R).mp <|
    (_root_.IsSemiprimeRing.isSemiprime_bot.le_of_mul_self_le hspan2.le)
      (TwoSidedIdeal.subset_span rfl)
  have hspan1 : TwoSidedIdeal.span ({a} : Set R) * TwoSidedIdeal.span ({a} : Set R) = ⊥ :=
    span_singleton_mul_span_singleton_eq_bot_of_sq_eq_zero ha2 ha
  exact (TwoSidedIdeal.mem_bot R).mp <|
    (_root_.IsSemiprimeRing.isSemiprime_bot.le_of_mul_self_le hspan1.le)
      (TwoSidedIdeal.subset_span rfl)

/-- Elementwise characterization of (possibly non-unital) semiprime rings: `R` is semiprime iff
`(∀ r : R, a * r * a = 0) → a = 0` for every `a : R`. -/
theorem nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero {R : Type*} [NonUnitalRing R] :
    _root_.IsSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  refine ⟨fun _ _ ha ↦ IsSemiprimeRing.eq_zero_of_forall_right_mul_self ha, fun h ↦ ?_⟩
  refine ⟨⟨fun {J} hJ a haJ ↦ ?_⟩⟩
  rw [TwoSidedIdeal.mem_bot]
  exact h a fun r ↦ (TwoSidedIdeal.mem_bot R).mp <|
    hJ (TwoSidedIdeal.mul_mem_mul (J.mul_mem_right a r haJ) haJ)

/-- Every (possibly non-unital) semiprime ring satisfies Condition (P). -/
instance (priority := 100) IsSemiprimeRing.toIsConditionP (R : Type*) [NonUnitalRing R]
    [_root_.IsSemiprimeRing R] : Ring.IsConditionP R where
  eq_zero_of_forall_mul_mul_eq_zero a ha := by
    have ha3 : a * a * a = 0 := ha a
    have hanti : ∀ x y : R, x * a * y = -(y * a * x) := by
      intro x y
      have hxy := ha (x + y)
      have hexp : (x + y) * a * (x + y) =
          x * a * x + x * a * y + y * a * x + y * a * y := by
        noncomm_ring
      rw [hexp, ha x, ha y, zero_add, add_zero] at hxy
      exact eq_neg_of_add_eq_zero_left hxy
    refine IsSemiprimeRing.eq_zero_of_forall_right_mul_self fun r ↦ ?_
    refine IsSemiprimeRing.eq_zero_of_forall_right_mul_self fun s ↦ ?_
    have hmid : a * s * a * (r * a) = 0 := by
      rw [hanti (a * s) (r * a)]
      have hass : r * a * a * (a * s) = r * (a * a * a) * s := by
        simp only [mul_assoc]
      rw [hass, ha3, mul_zero, zero_mul, neg_zero]
    calc
      a * r * a * s * (a * r * a) = a * r * (a * s * a * (r * a)) := by
        simp only [mul_assoc]
      _ = 0 := by rw [hmid, mul_zero]

/-- Passing to the multiplicative opposite preserves Condition (P). -/
instance Ring.instIsConditionPMulOpposite (R : Type*) [NonUnitalRing R] [Ring.IsConditionP R] :
    Ring.IsConditionP Rᵐᵒᵖ where
  eq_zero_of_forall_mul_mul_eq_zero a ha := by
    apply unop_injective
    apply Ring.eq_zero_of_forall_mul_mul_eq_zero
    intro x
    have hx : (op x * a * op x).unop = 0 := congrArg unop (ha (op x))
    simpa [mul_assoc] using hx

/-- Passing to the multiplicative opposite preserves semiprimeness. -/
instance IsSemiprimeRing.instMulOpposite (R : Type*) [NonUnitalRing R] [_root_.IsSemiprimeRing R] :
    _root_.IsSemiprimeRing Rᵐᵒᵖ := by
  rw [nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  apply unop_injective
  apply IsSemiprimeRing.eq_zero_of_forall_right_mul_self
  intro r
  have hr : (a * op r * a).unop = 0 := congrArg unop (ha (op r))
  simpa [mul_assoc] using hr

/-- **Zalar's commutator-in-center lemma** (B. Zalar, *On centralizers of semiprime rings*,
Comment. Math. Univ. Carolin. **32** (1991), 609–614, Lemma 2.1): in a (possibly non-unital)
semiprime ring `R`, if `a₀ * x - x * a₀ ∈ _root_.Set.center R` for every `x : R`, then
`a₀ ∈ _root_.Set.center R`. -/
theorem Set.mem_center_of_forall_sub_mem_center {R : Type*} [NonUnitalRing R]
    [_root_.IsSemiprimeRing R] {a₀ : R} (h : ∀ x : R, a₀ * x - x * a₀ ∈ _root_.Set.center R) :
    a₀ ∈ _root_.Set.center R := by
  rw [FormalTriangular.nonUnital_mem_center_iff]
  intro x
  rw [← sub_eq_zero]
  set c : R := a₀ * x - x * a₀
  have hc : c ∈ _root_.Set.center R := h x
  have hca : c * a₀ ∈ _root_.Set.center R := by
    have hd := h (x * a₀)
    have heq : a₀ * (x * a₀) - (x * a₀) * a₀ = c * a₀ := by
      simp only [c]
      noncomm_ring
    rwa [heq] at hd
  have hcc : c * c = 0 := by
    have hcomm1 : (c * a₀) * x = x * (c * a₀) := hca.comm x
    have hcomm2 : c * x = x * c := hc.comm x
    calc
      c * c = c * (a₀ * x - x * a₀) := rfl
      _ = (c * a₀) * x - (c * x) * a₀ := by rw [mul_sub, mul_assoc, mul_assoc]
      _ = x * (c * a₀) - (x * c) * a₀ := by rw [hcomm1, hcomm2]
      _ = 0 := by rw [mul_assoc, sub_self]
  refine IsSemiprimeRing.eq_zero_of_forall_right_mul_self fun r ↦ ?_
  have hcr : c * r = r * c := hc.comm r
  calc
    c * r * c = c * (r * c) := mul_assoc c r c
    _ = c * (c * r) := by rw [hcr]
    _ = (c * c) * r := (mul_assoc c c r).symm
    _ = 0 := by rw [hcc, zero_mul]

end ConditionPAndSemiprime

/-! ### 4. Centralizers and Jordan centralizers -/

namespace Ring

section CentralizerDefs

/-- An additive endomorphism `T : R →+ R` is a *(two-sided) centralizer* if it is both a left
centralizer (`PaperLib.AddMonoidHom.IsLeftCentralizer`) and a right centralizer
(`PaperLib.AddMonoidHom.IsRightCentralizer`). -/
@[expose] def IsCentralizer {R : Type*} [NonUnitalNonAssocSemiring R] (T : R →+ R) : Prop :=
  AddMonoidHom.IsLeftCentralizer T ∧ AddMonoidHom.IsRightCentralizer T

/-- An additive endomorphism `T : R →+ R` is a *Jordan two-sided centralizer* if it is both a
Jordan left centralizer (`PaperLib.AddMonoidHom.IsJordanLeftCentralizer`) and a Jordan right
centralizer (`PaperLib.AddMonoidHom.IsJordanRightCentralizer`). -/
@[expose] def IsJordanTwoSidedCentralizer {R : Type*} [NonUnitalNonAssocSemiring R]
    (T : R →+ R) : Prop :=
  AddMonoidHom.IsJordanLeftCentralizer T ∧ AddMonoidHom.IsJordanRightCentralizer T

/-- An additive endomorphism `T : R →+ R` is a *Jordan centralizer* if
`T (x * y + y * x) = T x * y + y * T x` and `T (x * y + y * x) = x * T y + T y * x` for all
`x, y : R`. -/
@[expose] def IsJordanCentralizer {R : Type*} [AddZeroClass R] [Mul R] (T : R →+ R) : Prop :=
  ∀ x y : R, T (x * y + y * x) = T x * y + y * T x ∧ T (x * y + y * x) = x * T y + T y * x

end CentralizerDefs

/-- Characterization of `Ring.IsJordanCentralizer` by the first Jordan anticommutator equation
(the second follows automatically by swapping `x` and `y`). -/
theorem isJordanCentralizer_iff_left {R : Type*} [AddCommMonoid R] [Mul R] {T : R →+ R} :
    IsJordanCentralizer T ↔ ∀ x y : R, T (x * y + y * x) = T x * y + y * T x :=
  ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, by rw [add_comm (x * y), h y x, add_comm]⟩⟩

section ZalarIdentities

variable {R : Type*} [NonUnitalRing R]

/-- Opposite-ring conjugation of an additive endomorphism `T : R →+ R` to `Rᵐᵒᵖ →+ Rᵐᵒᵖ`. -/
@[expose] def opAddMonoidHom (T : R →+ R) : Rᵐᵒᵖ →+ Rᵐᵒᵖ where
  toFun x := op (T x.unop)
  map_zero' := by simp
  map_add' x y := by simp

@[simp, grind =]
theorem opAddMonoidHom_apply (T : R →+ R) (x : Rᵐᵒᵖ) :
    opAddMonoidHom T x = op (T x.unop) := rfl

/-- **Zalar's triple-product identity for Jordan left centralizers** (B. Zalar,
*On centralizers of semiprime rings*, Comment. Math. Univ. Carolin. **32** (1991), 609–614,
Proposition 1.4(ii)): over a 2-torsion-free associative ring `R`, every Jordan left centralizer `T`
satisfies `T (x * y * x) = T x * y * x` for all `x, y : R`. -/
theorem isJordanLeftCentralizer_map_mul_assoc [IsTwoTorsionFree R] {T : R →+ R}
    (hT : AddMonoidHom.IsJordanLeftCentralizer T) (x y : R) : T (x * y * x) = T x * y * x :=
  hT.map_mul_self_mul (fun _ h ↦ eq_zero_of_two_nsmul_eq_zero h) x y

/-- **Zalar's triple-product identity for Jordan right centralizers** (B. Zalar,
*On centralizers of semiprime rings*, Comment. Math. Univ. Carolin. **32** (1991), 609–614,
Proposition 1.4(ii)): over a 2-torsion-free associative ring `R`, every Jordan right centralizer
`T` satisfies `T (x * y * x) = x * y * T x` for all `x, y : R`. -/
theorem isJordanRightCentralizer_map_mul_assoc [IsTwoTorsionFree R] {T : R →+ R}
    (hT : AddMonoidHom.IsJordanRightCentralizer T) (x y : R) : T (x * y * x) = x * y * T x := by
  have hop : AddMonoidHom.IsJordanLeftCentralizer (opAddMonoidHom T) := fun u ↦ by
    apply unop_injective
    simpa using hT u.unop
  have h := congrArg unop (isJordanLeftCentralizer_map_mul_assoc hop (op x) (op y))
  simpa [mul_assoc] using h

/-- `opAddMonoidHom T` is a left centralizer iff `T` is a right centralizer. -/
theorem isLeftCentralizer_opAddMonoidHom_iff {T : R →+ R} :
    AddMonoidHom.IsLeftCentralizer (opAddMonoidHom T) ↔ AddMonoidHom.IsRightCentralizer T := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := congrArg unop (h (op y) (op x))
    simpa using hxy
  · apply unop_injective
    simpa using h y.unop x.unop

/-- `opAddMonoidHom T` is a Jordan two-sided centralizer iff `T` is a Jordan two-sided
centralizer. -/
theorem isJordanTwoSidedCentralizer_opAddMonoidHom_iff {T : R →+ R} :
    IsJordanTwoSidedCentralizer (opAddMonoidHom T) ↔ IsJordanTwoSidedCentralizer T := by
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact congrArg unop (hR (op x))
  · exact congrArg unop (hL (op x))
  · apply unop_injective; simpa using hR x.unop
  · apply unop_injective; simpa using hL x.unop

end ZalarIdentities

section RingEquivTransport

variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- Conjugation along `e : R ≃+* S` preserves and reflects `IsJordanTwoSidedCentralizer`. -/
theorem isJordanTwoSidedCentralizer_conj_iff (e : R ≃+* S) {T : R →+ R} :
    IsJordanTwoSidedCentralizer (AddMonoidHom.conj e.toAddEquiv T) ↔
      IsJordanTwoSidedCentralizer T := by
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun ⟨hL, hR⟩ ↦ ⟨hL.conj e, hR.conj e⟩⟩
  have hLs := hL.conj e.symm
  have hRs := hR.conj e.symm
  have hsymm : AddMonoidHom.conj e.symm.toAddEquiv (AddMonoidHom.conj e.toAddEquiv T) = T :=
    AddMonoidHom.conj_symm_conj e.toAddEquiv T
  rw [hsymm] at hLs hRs
  exact ⟨hLs, hRs⟩

end RingEquivTransport

end Ring

/-! ### 5. Separating witness: Condition (P) without semiprimeness -/

section SeparatingWitness

/-- `_root_.FormalTriangular ℤ ℤ ℤ` satisfies Condition (P) yet is **not** a semiprime ring,
because the nonzero off-diagonal unit `⟨0, 1, 0⟩` satisfies `x * r * x = 0` for all `r`. -/
theorem FormalTriangular.not_isSemiprimeRing_int :
    ¬ _root_.IsSemiprimeRing (_root_.FormalTriangular ℤ ℤ ℤ) := by
  rw [nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro h
  have h0 : FormalTriangular.offDiagMk ℤ ℤ ℤ 1 = 0 := by
    apply h
    intro r
    ext <;> simp
  exact one_ne_zero (congrArg _root_.FormalTriangular.offDiag h0)

/-- Diamond-free compatibility between `_root_.FormalTriangular.instRing` and
`PaperLib.FormalTriangular.instNonUnitalRing`. -/
theorem FormalTriangular.toNonUnitalRing_eq_instNonUnitalRing {A B M : Type*} [_root_.Ring A]
    [_root_.Ring B] [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    (_root_.FormalTriangular.instRing :
        _root_.Ring (_root_.FormalTriangular A B M)).toNonUnitalRing =
      FormalTriangular.instNonUnitalRing := rfl

end SeparatingWitness

end PaperLib
