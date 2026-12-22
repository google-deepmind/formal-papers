/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Derivation
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.Symmetrized

/-!
# Anticommutator Algebras, Jordan-Admissibility, and Flexible Polarization

Every nonassociative ring `A` carries its commutative anticommutator ring `AntiCommutator A`
(`x • y = x * y + y * x`) and, when `2` is invertible in a base ring `R`, the normalized
symmetrized algebra `NormSymAlg R A` (`x ∘ y = ⅟(2 : R) • (x * y + y * x)`). A nonassociative ring
`A` is Jordan-admissible (`PaperLib.IsJordanAdmissible A`) when the unscaled Jordan-admissible
identity
`((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x)) =`
`x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x`
holds identically, avoiding the characteristic-`2` degeneracy where `x • x = x * x + x * x = 0`.
Consequently, `AntiCommutator A` is always a commutative Jordan ring, and the converse holds
whenever multiplication by `2` is injective on `A` (in particular, when `[Invertible (2 : R)]`
acts cleanly, where Jordan-admissibility is also equivalent to `IsCommJordan (NormSymAlg R A)`).
On flexible algebras, commutator adjoints act as derivations of `AntiCommutator A` and
`NormSymAlg R A` (yielding a Lie homomorphism into `PaperLib.NonAssocAlg.derivationLieAlgebra`
when `A` is also Lie-admissible); every alternative ring of arbitrary characteristic is
Jordan-admissible. All results are proved unconditionally under standard Lean axioms.

## Main declarations

Inside `namespace PaperLib`:

- `AntiCommutator`, `NormSymAlg`, `NormSymAlg.mulEquivSymAlg`, `NormSymAlg.ringEquivSymAlg`,
  `IsJordanAdmissible`, `IsJordanAdmissible.toIsCommJordanAntiCommutator`,
  `isJordanAdmissible_iff`, `isJordanAdmissible_of_isCommJordan_antiCommutator`,
  `isJordanAdmissible_iff_isCommJordan_antiCommutator`: anticommutator ring, normalized
  symmetrized `R`-algebra, bridge to Mathlib's `SymAlg A`, and Jordan-admissible rings.
- `two_nsmul_mul_eq_antiComm_add_commutator`, `mul_eq_normSym_add_half_commutator`,
  `isJordanAdmissible_iff_isCommJordan_normSymAlg`,
  `isJordanAdmissible_iff_symAlg_lmul_comm_rmul_rmul`: characteristic-free and normalized
  polarization identities.
- `IsFlexible.commutator_antiComm_leibniz`, `IsFlexible.adAntiCommDerivation`,
  `IsFlexible.adNormSymDerivation`, `IsFlexible.adAntiCommLieHom`, `IsFlexible.adNormSymLieHom`:
  flexible anticommutator inner derivations and Lie homomorphisms.
- `IsAlternative.antiComm_jordan_sq`, `IsAlternative.toIsJordanAdmissible`,
  `NormSymAlg.instIsCommJordanOfAlternative`: characteristic-free Jordan-admissibility of
  alternative rings.

## References

- A. A. Albert, *Power-associative rings*, Trans. Amer. Math. Soc. 64 (1948), 552–593
  (DOI `10.1090/s0002-9947-1948-0027750-7`).
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
- N. Jacobson, *Structure and Representations of Jordan Algebras*, Amer. Math. Soc. Colloq. Publ.,
  Vol. 39, 1968 (DOI `10.1090/coll/039`).
- H. C. Myung, *Malcev-Admissible Algebras*, Birkhäuser, 1986 (DOI `10.1007/978-1-4899-6661-2`).
- K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004 (DOI `10.1007/b97489`).
* Sylvain Attan, Nabil Oro Djibril, *Cohomologies and linear deformations of pre-Jacobi-Jordan
  algebras*, arXiv:2508.03076 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v

/-! ### 1. Anticommutator ring, normalized symmetrized algebra, and Jordan-admissibility -/

/-- The *anticommutator ring* `A⁺` of a not necessarily unital or associative ring `A`, equipping
the underlying additive group of `A` with the commutative multiplication `x * y + y * x`. -/
@[expose] def AntiCommutator (A : Type u) : Type u := A

namespace AntiCommutator

variable {R A : Type*}

/-- Canonical bijection from `A` to `AntiCommutator A`. -/
@[expose] def toAntiComm : A ≃ AntiCommutator A := Equiv.refl A

/-- Canonical bijection from `AntiCommutator A` to `A`. -/
@[expose] def ofAntiComm : AntiCommutator A ≃ A := Equiv.refl _

/-- Unwrapping after wrapping in `AntiCommutator A` is the identity. -/
@[simp, grind =] theorem ofAntiComm_toAntiComm (a : A) : ofAntiComm (toAntiComm a) = a := rfl

/-- Wrapping after unwrapping in `AntiCommutator A` is the identity. -/
@[simp, grind =] theorem toAntiComm_ofAntiComm (a : AntiCommutator A) :
    toAntiComm (ofAntiComm a) = a := rfl

/-- Extensionality for `AntiCommutator A` via `ofAntiComm`. -/
@[ext] theorem ext {a b : AntiCommutator A} (h : ofAntiComm a = ofAntiComm b) : a = b := h

/-- `Nontrivial` transfers to `AntiCommutator A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (AntiCommutator A) := ‹Nontrivial A›

/-- `Subsingleton` transfers to `AntiCommutator A`. -/
instance instSubsingleton [Subsingleton A] :
    Subsingleton (AntiCommutator A) := ‹Subsingleton A›

/-- Default inhabited witness on `AntiCommutator A`. -/
instance instInhabited [Inhabited A] : Inhabited (AntiCommutator A) := ‹Inhabited A›

/-- Zero element of `AntiCommutator A` inherited from `A`. -/
instance instZero [Zero A] : Zero (AntiCommutator A) := ⟨toAntiComm 0⟩

/-- Addition on `AntiCommutator A` inherited from `A`. -/
instance instAdd [Add A] : Add (AntiCommutator A) :=
  ⟨fun a b ↦ toAntiComm (ofAntiComm a + ofAntiComm b)⟩

/-- Negation on `AntiCommutator A` inherited from `A`. -/
instance instNeg [Neg A] : Neg (AntiCommutator A) :=
  ⟨fun a ↦ toAntiComm (-ofAntiComm a)⟩

/-- Subtraction on `AntiCommutator A` inherited from `A`. -/
instance instSub [Sub A] : Sub (AntiCommutator A) :=
  ⟨fun a b ↦ toAntiComm (ofAntiComm a - ofAntiComm b)⟩

/-- Scalar action on `AntiCommutator A` inherited from `A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (AntiCommutator A) :=
  ⟨fun s a ↦ toAntiComm (s • ofAntiComm a)⟩

/-- Additive commutative group structure on `AntiCommutator A` inherited from `A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (AntiCommutator A) where
  zero := 0
  add a b := a + b
  neg a := -a
  sub a b := a - b
  nsmul n a := n • a
  zsmul z a := z • a
  add_assoc a b c := ext <| add_assoc (ofAntiComm a) (ofAntiComm b) (ofAntiComm c)
  zero_add a := ext <| zero_add (ofAntiComm a)
  add_zero a := ext <| add_zero (ofAntiComm a)
  nsmul_zero a := ext <| zero_nsmul (ofAntiComm a)
  nsmul_succ n a := ext <| succ_nsmul (ofAntiComm a) n
  sub_eq_add_neg a b := ext <| sub_eq_add_neg (ofAntiComm a) (ofAntiComm b)
  zsmul_zero' a := ext <| zero_zsmul (ofAntiComm a)
  zsmul_succ' n a := ext <| by
    change ((n + 1 : ℕ) : ℤ) • ofAntiComm a = (n : ℤ) • ofAntiComm a + ofAntiComm a
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n a := ext <| by
    change Int.negSucc n • ofAntiComm a = -(((n + 1 : ℕ) : ℤ) • ofAntiComm a)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := ext <| neg_add_cancel (ofAntiComm a)
  add_comm a b := ext <| add_comm (ofAntiComm a) (ofAntiComm b)

/-- `Module` structure on `AntiCommutator A` inherited from `A`. -/
instance instModule [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (AntiCommutator A) where
  smul r a := r • a
  one_smul a := ext <| one_smul R (ofAntiComm a)
  mul_smul r s a := ext <| mul_smul r s (ofAntiComm a)
  smul_zero r := ext <| smul_zero r
  smul_add r a b := ext <| smul_add r (ofAntiComm a) (ofAntiComm b)
  add_smul r s a := ext <| add_smul r s (ofAntiComm a)
  zero_smul a := ext <| zero_smul R (ofAntiComm a)

/-- Anticommutator multiplication `x • y = x * y + y * x` on `AntiCommutator A`. -/
instance instMul [Add A] [Mul A] : Mul (AntiCommutator A) :=
  ⟨fun a b ↦ toAntiComm (ofAntiComm a * ofAntiComm b + ofAntiComm b * ofAntiComm a)⟩

/-- Wrapping `0` into `AntiCommutator A`. -/
@[simp, grind =] theorem toAntiComm_zero [Zero A] : toAntiComm (0 : A) = 0 := rfl

/-- Unwrapping `0` from `AntiCommutator A`. -/
@[simp, grind =] theorem ofAntiComm_zero [Zero A] :
    ofAntiComm (0 : AntiCommutator A) = 0 := rfl

/-- Wrapping addition into `AntiCommutator A`. -/
@[simp, grind =] theorem toAntiComm_add [Add A] (a b : A) :
    toAntiComm (a + b) = toAntiComm a + toAntiComm b := rfl

/-- Unwrapping addition from `AntiCommutator A`. -/
@[simp, grind =] theorem ofAntiComm_add [Add A] (a b : AntiCommutator A) :
    ofAntiComm (a + b) = ofAntiComm a + ofAntiComm b := rfl

/-- Wrapping negation into `AntiCommutator A`. -/
@[simp, grind =] theorem toAntiComm_neg [Neg A] (a : A) :
    toAntiComm (-a) = -toAntiComm a := rfl

/-- Unwrapping negation from `AntiCommutator A`. -/
@[simp, grind =] theorem ofAntiComm_neg [Neg A] (a : AntiCommutator A) :
    ofAntiComm (-a) = -ofAntiComm a := rfl

/-- Wrapping subtraction into `AntiCommutator A`. -/
@[simp, grind =] theorem toAntiComm_sub [Sub A] (a b : A) :
    toAntiComm (a - b) = toAntiComm a - toAntiComm b := rfl

/-- Unwrapping subtraction from `AntiCommutator A`. -/
@[simp, grind =] theorem ofAntiComm_sub [Sub A] (a b : AntiCommutator A) :
    ofAntiComm (a - b) = ofAntiComm a - ofAntiComm b := rfl

/-- Wrapping scalar multiplication into `AntiCommutator A`. -/
@[simp, grind =] theorem toAntiComm_smul [SMul R A] (r : R) (a : A) :
    toAntiComm (r • a) = r • toAntiComm a := rfl

/-- Unwrapping scalar multiplication from `AntiCommutator A`. -/
@[simp, grind =] theorem ofAntiComm_smul [SMul R A] (r : R) (a : AntiCommutator A) :
    ofAntiComm (r • a) = r • ofAntiComm a := rfl

/-- Explicit formula for the multiplication on `AntiCommutator A`. -/
theorem mul_def [Add A] [Mul A] (a b : AntiCommutator A) :
    a * b = toAntiComm (ofAntiComm a * ofAntiComm b + ofAntiComm b * ofAntiComm a) := rfl

/-- Unwrapping a product in `AntiCommutator A` into the anticommutator `a * b + b * a` in `A`. -/
@[simp, grind =] theorem ofAntiComm_mul [Add A] [Mul A] (a b : AntiCommutator A) :
    ofAntiComm (a * b) = ofAntiComm a * ofAntiComm b + ofAntiComm b * ofAntiComm a := rfl

/-- Multiplying wrapped elements in `AntiCommutator A` yields the wrapped anticommutator. -/
@[simp, grind =] theorem toAntiComm_mul_toAntiComm [Add A] [Mul A] (a b : A) :
    toAntiComm a * toAntiComm b = toAntiComm (a * b + b * a) := rfl

/-- `NonUnitalNonAssocCommRing` structure on `AntiCommutator A` with product `x * y + y * x`. -/
instance instNonUnitalNonAssocCommRing [NonUnitalNonAssocRing A] :
    NonUnitalNonAssocCommRing (AntiCommutator A) where
  zero_mul a := ext <| by simp
  mul_zero a := ext <| by simp
  left_distrib a b c := ext <| by
    simp only [ofAntiComm_mul, ofAntiComm_add, mul_add, add_mul]; abel
  right_distrib a b c := ext <| by
    simp only [ofAntiComm_mul, ofAntiComm_add, mul_add, add_mul]; abel
  mul_comm a b := ext <| by simp [add_comm]

/-- Left scalar tower compatibility on `AntiCommutator A`. -/
instance instIsScalarTower [NonUnitalNonAssocRing A] [DistribSMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarTower R (AntiCommutator A) (AntiCommutator A) where
  smul_assoc r x y := ext <| by simp [smul_mul_assoc, mul_smul_comm, smul_add]

/-- Right scalar commutativity on `AntiCommutator A`. -/
instance instSMulCommClass [NonUnitalNonAssocRing A] [DistribSMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    SMulCommClass R (AntiCommutator A) (AntiCommutator A) where
  smul_comm r x y := ext <| by simp [smul_mul_assoc, mul_smul_comm, smul_add]

/-- Additive equivalence `A ≃+ AntiCommutator A`. -/
@[expose] def addEquiv [AddCommGroup A] : A ≃+ AntiCommutator A :=
  ⟨toAntiComm, fun _ _ ↦ rfl⟩

/-- Evaluation of `AntiCommutator.addEquiv`. -/
@[simp, grind =] theorem addEquiv_apply [AddCommGroup A] (a : A) :
    addEquiv a = toAntiComm a := rfl

/-- Evaluation of the inverse of `AntiCommutator.addEquiv`. -/
@[simp, grind =] theorem addEquiv_symm_apply [AddCommGroup A] (a : AntiCommutator A) :
    addEquiv.symm a = ofAntiComm a := rfl

/-- `R`-linear equivalence `A ≃ₗ[R] AntiCommutator A`. -/
@[expose] def linearEquiv (R : Type*) [Semiring R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] AntiCommutator A :=
  { toAntiComm with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `AntiCommutator.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_apply [Semiring R] [AddCommGroup A] [Module R A] (a : A) :
    linearEquiv R a = toAntiComm a := rfl

/-- Evaluation of the inverse of `AntiCommutator.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_symm_apply [Semiring R] [AddCommGroup A] [Module R A]
    (a : AntiCommutator A) : (linearEquiv R).symm a = ofAntiComm a := rfl

end AntiCommutator

/-- The *normalized symmetrized algebra* `NormSymAlg R A` of a (not necessarily unital)
nonassociative `R`-algebra `A` when `2` is invertible in `R`, equipping the `R`-module `A` with
`x ∘ y = ⅟(2 : R) • (x * y + y * x)`. -/
@[expose] def NormSymAlg : Type u → Type v → Type v := fun _ A ↦ A

namespace NormSymAlg

variable {R A : Type*}

/-- Canonical bijection from `A` to `NormSymAlg R A`. -/
@[expose] def toNormSym (R : Type*) {A : Type*} : A ≃ NormSymAlg R A := Equiv.refl A

/-- Canonical bijection from `NormSymAlg R A` to `A`. -/
@[expose] def ofNormSym {R A : Type*} : NormSymAlg R A ≃ A := Equiv.refl _

/-- Unwrapping after wrapping in `NormSymAlg R A` is the identity. -/
@[simp, grind =] theorem ofNormSym_toNormSym (a : A) : ofNormSym (toNormSym R a) = a := rfl

/-- Wrapping after unwrapping in `NormSymAlg R A` is the identity. -/
@[simp, grind =] theorem toNormSym_ofNormSym (a : NormSymAlg R A) :
    toNormSym R (ofNormSym a) = a := rfl

/-- Extensionality for `NormSymAlg R A` via `ofNormSym`. -/
@[ext] theorem ext {a b : NormSymAlg R A} (h : ofNormSym a = ofNormSym b) : a = b := h

/-- `Nontrivial` transfers to `NormSymAlg R A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (NormSymAlg R A) := ‹Nontrivial A›

/-- `Subsingleton` transfers to `NormSymAlg R A`. -/
instance instSubsingleton [Subsingleton A] :
    Subsingleton (NormSymAlg R A) := ‹Subsingleton A›

/-- Multiplicative unit of `NormSymAlg R A` when `A` has `One`. -/
instance instOne [One A] : One (NormSymAlg R A) := ‹One A›

/-- Default inhabited witness on `NormSymAlg R A`. -/
instance instInhabited [Inhabited A] : Inhabited (NormSymAlg R A) := ‹Inhabited A›

/-- Zero element of `NormSymAlg R A` inherited from `A`. -/
instance instZero [Zero A] : Zero (NormSymAlg R A) := ⟨toNormSym R 0⟩

/-- Addition on `NormSymAlg R A` inherited from `A`. -/
instance instAdd [Add A] : Add (NormSymAlg R A) :=
  ⟨fun a b ↦ toNormSym R (ofNormSym a + ofNormSym b)⟩

/-- Negation on `NormSymAlg R A` inherited from `A`. -/
instance instNeg [Neg A] : Neg (NormSymAlg R A) := ⟨fun a ↦ toNormSym R (-ofNormSym a)⟩

/-- Subtraction on `NormSymAlg R A` inherited from `A`. -/
instance instSub [Sub A] : Sub (NormSymAlg R A) :=
  ⟨fun a b ↦ toNormSym R (ofNormSym a - ofNormSym b)⟩

/-- Scalar action on `NormSymAlg R A` inherited from `A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (NormSymAlg R A) :=
  ⟨fun s a ↦ toNormSym R (s • ofNormSym a)⟩

/-- Additive commutative group structure on `NormSymAlg R A` inherited from `A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (NormSymAlg R A) where
  zero := 0
  add a b := a + b
  neg a := -a
  sub a b := a - b
  nsmul n a := n • a
  zsmul z a := z • a
  add_assoc a b c := ext <| add_assoc (ofNormSym a) (ofNormSym b) (ofNormSym c)
  zero_add a := ext <| zero_add (ofNormSym a)
  add_zero a := ext <| add_zero (ofNormSym a)
  nsmul_zero a := ext <| zero_nsmul (ofNormSym a)
  nsmul_succ n a := ext <| succ_nsmul (ofNormSym a) n
  sub_eq_add_neg a b := ext <| sub_eq_add_neg (ofNormSym a) (ofNormSym b)
  zsmul_zero' a := ext <| zero_zsmul (ofNormSym a)
  zsmul_succ' n a := ext <| by
    change ((n + 1 : ℕ) : ℤ) • ofNormSym a = (n : ℤ) • ofNormSym a + ofNormSym a
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n a := ext <| by
    change Int.negSucc n • ofNormSym a = -(((n + 1 : ℕ) : ℤ) • ofNormSym a)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := ext <| neg_add_cancel (ofNormSym a)
  add_comm a b := ext <| add_comm (ofNormSym a) (ofNormSym b)

/-- `Module` structure on `NormSymAlg R A` inherited from `A`. -/
instance instModule {S : Type*} [Semiring S] [AddCommGroup A] [Module S A] :
    Module S (NormSymAlg R A) where
  smul s a := s • a
  one_smul a := ext <| one_smul S (ofNormSym a)
  mul_smul r s a := ext <| mul_smul r s (ofNormSym a)
  smul_zero s := ext <| smul_zero s
  smul_add s a b := ext <| smul_add s (ofNormSym a) (ofNormSym b)
  add_smul r s a := ext <| add_smul r s (ofNormSym a)
  zero_smul a := ext <| zero_smul S (ofNormSym a)

/-- Normalized symmetrized product `x ∘ y = ⅟(2 : R) • (x * y + y * x)` on `NormSymAlg R A`. -/
instance instMul [CommRing R] [Invertible (2 : R)] [Add A] [Mul A] [SMul R A] :
    Mul (NormSymAlg R A) :=
  ⟨fun a b ↦ toNormSym R (⅟(2 : R) • (ofNormSym a * ofNormSym b + ofNormSym b * ofNormSym a))⟩

/-- Wrapping `0` into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_zero [Zero A] : toNormSym R (0 : A) = 0 := rfl

/-- Unwrapping `0` from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_zero [Zero A] : ofNormSym (0 : NormSymAlg R A) = 0 :=
  rfl

/-- Wrapping `1` into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_one [One A] : toNormSym R (1 : A) = 1 := rfl

/-- Unwrapping `1` from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_one [One A] : ofNormSym (1 : NormSymAlg R A) = 1 := rfl

/-- Wrapping addition into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_add [Add A] (a b : A) :
    toNormSym R (a + b) = toNormSym R a + toNormSym R b := rfl

/-- Unwrapping addition from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_add [Add A] (a b : NormSymAlg R A) :
    ofNormSym (a + b) = ofNormSym a + ofNormSym b := rfl

/-- Wrapping negation into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_neg [Neg A] (a : A) :
    toNormSym R (-a) = -toNormSym R a := rfl

/-- Unwrapping negation from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_neg [Neg A] (a : NormSymAlg R A) :
    ofNormSym (-a) = -ofNormSym a := rfl

/-- Wrapping subtraction into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_sub [Sub A] (a b : A) :
    toNormSym R (a - b) = toNormSym R a - toNormSym R b := rfl

/-- Unwrapping subtraction from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_sub [Sub A] (a b : NormSymAlg R A) :
    ofNormSym (a - b) = ofNormSym a - ofNormSym b := rfl

/-- Wrapping scalar multiplication into `NormSymAlg R A`. -/
@[simp, grind =] theorem toNormSym_smul {S : Type*} [SMul S A] (s : S) (a : A) :
    toNormSym R (s • a) = s • toNormSym R a := rfl

/-- Unwrapping scalar multiplication from `NormSymAlg R A`. -/
@[simp, grind =] theorem ofNormSym_smul {S : Type*} [SMul S A] (s : S) (a : NormSymAlg R A) :
    ofNormSym (s • a) = s • ofNormSym a := rfl

/-- Explicit formula for the multiplication on `NormSymAlg R A`. -/
theorem mul_def [CommRing R] [Invertible (2 : R)] [Add A] [Mul A] [SMul R A]
    (a b : NormSymAlg R A) :
    a * b = toNormSym R (⅟(2 : R) • (ofNormSym a * ofNormSym b + ofNormSym b * ofNormSym a)) := rfl

/-- Unwrapping a product in `NormSymAlg R A` into the normalized symmetrized product in `A`. -/
@[simp, grind =] theorem ofNormSym_mul [CommRing R] [Invertible (2 : R)] [Add A] [Mul A] [SMul R A]
    (a b : NormSymAlg R A) :
    ofNormSym (a * b) = ⅟(2 : R) • (ofNormSym a * ofNormSym b + ofNormSym b * ofNormSym a) := rfl

/-- Multiplying wrapped elements in `NormSymAlg R A` yields the wrapped normalized symmetrized
product. -/
@[simp, grind =] theorem toNormSym_mul_toNormSym [CommRing R] [Invertible (2 : R)] [Add A] [Mul A]
    [SMul R A] (a b : A) :
    toNormSym R a * toNormSym R b = toNormSym R (⅟(2 : R) • (a * b + b * a)) := rfl

/-- `NonUnitalNonAssocCommRing` structure on `NormSymAlg R A`. -/
instance instNonUnitalNonAssocCommRing [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] : NonUnitalNonAssocCommRing (NormSymAlg R A) where
  zero_mul a := ext <| by simp
  mul_zero a := ext <| by simp
  left_distrib a b c := ext <| by
    simp only [ofNormSym_mul, ofNormSym_add, mul_add, add_mul, ← smul_add]; congr 1; abel
  right_distrib a b c := ext <| by
    simp only [ofNormSym_mul, ofNormSym_add, mul_add, add_mul, ← smul_add]; congr 1; abel
  mul_comm a b := ext <| by simp [add_comm]

/-- Left scalar tower compatibility on `NormSymAlg R A`. -/
instance instIsScalarTower [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarTower R (NormSymAlg R A) (NormSymAlg R A) where
  smul_assoc r x y := ext <| by
    change ofNormSym ((r • x) * y) = r • ofNormSym (x * y)
    simp only [ofNormSym_mul, ofNormSym_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
      smul_smul, mul_comm (⅟(2 : R)) r]

/-- Right scalar commutativity on `NormSymAlg R A`. -/
instance instSMulCommClass [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SMulCommClass R (NormSymAlg R A) (NormSymAlg R A) where
  smul_comm r x y := ext <| by
    change r • ofNormSym (x * y) = ofNormSym (x * (r • y))
    simp only [ofNormSym_mul, ofNormSym_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
      smul_smul, mul_comm (⅟(2 : R)) r]

/-- Squaring in `NormSymAlg R A` agrees with squaring in `A`. -/
theorem ofNormSym_mul_self [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (a : NormSymAlg R A) :
    ofNormSym (a * a) = ofNormSym a * ofNormSym a := by
  rw [ofNormSym_mul, ← two_smul R, invOf_smul_smul]

/-- `R`-linear equivalence `A ≃ₗ[R] NormSymAlg R A`. -/
@[expose] def linearEquiv (R : Type*) [Semiring R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] NormSymAlg R A :=
  { toNormSym R with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `NormSymAlg.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_apply [Semiring R] [AddCommGroup A] [Module R A] (a : A) :
    linearEquiv R a = toNormSym R a := rfl

/-- Evaluation of the inverse of `NormSymAlg.linearEquiv R`. -/
@[simp, grind =] theorem linearEquiv_symm_apply [Semiring R] [AddCommGroup A] [Module R A]
    (a : NormSymAlg R A) : (linearEquiv R).symm a = ofNormSym a := rfl

/-- Bridge to Mathlib's unital `SymAlg A` (`Aˢʸᵐ`): for any nonassociative unital `R`-module ring
`A` with `Invertible (2 : R)` and `Invertible (2 : A)`, the identity map is a multiplicative
equivalence `NormSymAlg R A ≃* Aˢʸᵐ` (upgraded to `RingEquiv` by `ringEquivSymAlg`). -/
@[expose] def mulEquivSymAlg (R : Type*) [CommRing R] [Invertible (2 : R)] [NonAssocRing A]
    [Invertible (2 : A)] [Module R A] : NormSymAlg R A ≃* Aˢʸᵐ where
  toFun x := SymAlg.sym (ofNormSym x)
  invFun x := toNormSym R (SymAlg.unsym x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := SymAlg.unsym_injective <| by
    rw [SymAlg.unsym_sym, SymAlg.unsym_mul, SymAlg.unsym_sym, SymAlg.unsym_sym, ofNormSym_mul]
    set s := ofNormSym x * ofNormSym y + ofNormSym y * ofNormSym x
    set h := (⅟(2 : A) : A)
    have hinv : h * (2 : A) = 1 := invOf_mul_self (2 : A)
    have h2 : (2 : A) * (⅟(2 : R) • s) = s := by
      rw [← one_add_one_eq_two, add_mul, one_mul, ← two_smul R (⅟(2 : R) • s), smul_invOf_smul]
    calc ⅟(2 : R) • s = (h * (2 : A)) * (⅟(2 : R) • s) := by rw [hinv, one_mul]
      _ = h * ((2 : A) * (⅟(2 : R) • s)) := by
        rw [← one_add_one_eq_two, mul_add, mul_one, add_mul, add_mul, one_mul, ← mul_add]
      _ = h * s := by rw [h2]

/-- Evaluation of `NormSymAlg.mulEquivSymAlg R`. -/
@[simp, grind =] theorem mulEquivSymAlg_apply [CommRing R] [Invertible (2 : R)] [NonAssocRing A]
    [Invertible (2 : A)] [Module R A] (x : NormSymAlg R A) :
    mulEquivSymAlg R x = SymAlg.sym (ofNormSym x) := rfl

/-- Evaluation of the inverse of `NormSymAlg.mulEquivSymAlg R`. -/
@[simp, grind =] theorem mulEquivSymAlg_symm_apply [CommRing R] [Invertible (2 : R)]
    [NonAssocRing A] [Invertible (2 : A)] [Module R A] (x : Aˢʸᵐ) :
    (mulEquivSymAlg R).symm x = toNormSym R (SymAlg.unsym x) := rfl

/-- Ring equivalence `NormSymAlg R A ≃+* Aˢʸᵐ` when `[NonAssocRing A]`. -/
@[expose] def ringEquivSymAlg (R : Type*) [CommRing R] [Invertible (2 : R)] [NonAssocRing A]
    [Invertible (2 : A)] [Module R A] : NormSymAlg R A ≃+* Aˢʸᵐ :=
  { mulEquivSymAlg R with map_add' := fun _ _ ↦ rfl }

/-- Evaluation of `NormSymAlg.ringEquivSymAlg R`. -/
@[simp, grind =] theorem ringEquivSymAlg_apply [CommRing R] [Invertible (2 : R)] [NonAssocRing A]
    [Invertible (2 : A)] [Module R A] (x : NormSymAlg R A) :
    ringEquivSymAlg R x = SymAlg.sym (ofNormSym x) := rfl

/-- Evaluation of the inverse of `NormSymAlg.ringEquivSymAlg R`. -/
@[simp, grind =] theorem ringEquivSymAlg_symm_apply [CommRing R] [Invertible (2 : R)]
    [NonAssocRing A] [Invertible (2 : A)] [Module R A] (x : Aˢʸᵐ) :
    (ringEquivSymAlg R).symm x = toNormSym R (SymAlg.unsym x) := rfl

end NormSymAlg

/-- A not necessarily unital or associative ring `A` is *Jordan-admissible* if it satisfies the
characteristic-free unscaled Jordan identity `(x • y) • x² = x • (y • x²)`, where
`u • v = u * v + v * u` and `x² = x * x`. -/
class IsJordanAdmissible (A : Type u) [NonUnitalNonAssocRing A] : Prop where
  /-- Characteristic-free unscaled Jordan-admissible identity `(x • y) • x² = x • (y • x²)`. -/
  antiComm_sq_assoc : ∀ x y : A,
    (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) =
      x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x

/-- Every Jordan-admissible ring has a commutative Jordan anticommutator ring `AntiCommutator A`. -/
instance IsJordanAdmissible.toIsCommJordanAntiCommutator {A : Type*} [NonUnitalNonAssocRing A]
    [IsJordanAdmissible A] : IsCommJordan (AntiCommutator A) where
  lmul_comm_rmul_rmul a b := AntiCommutator.ext <| by
    have hxy := IsJordanAdmissible.antiComm_sq_assoc
      (AntiCommutator.ofAntiComm a) (AntiCommutator.ofAntiComm b)
    simp only [AntiCommutator.ofAntiComm_mul]
    calc
      (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
          AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a) *
        (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
          AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
        (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
          AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
          (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
            AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a) =
        ((AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
            AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a) *
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
          (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
              AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a)) +
        ((AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
            AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a) *
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
          (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm b +
              AntiCommutator.ofAntiComm b * AntiCommutator.ofAntiComm a)) := by
          simp only [mul_add, add_mul]; abel
      _ = (AntiCommutator.ofAntiComm a *
            (AntiCommutator.ofAntiComm b *
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
                AntiCommutator.ofAntiComm b) +
            (AntiCommutator.ofAntiComm b *
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
                AntiCommutator.ofAntiComm b) *
              AntiCommutator.ofAntiComm a) +
          (AntiCommutator.ofAntiComm a *
            (AntiCommutator.ofAntiComm b *
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
                AntiCommutator.ofAntiComm b) +
            (AntiCommutator.ofAntiComm b *
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
                AntiCommutator.ofAntiComm b) *
              AntiCommutator.ofAntiComm a) := by rw [hxy]
      _ = AntiCommutator.ofAntiComm a *
            (AntiCommutator.ofAntiComm b *
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
                AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
              (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
                AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
                AntiCommutator.ofAntiComm b) +
          (AntiCommutator.ofAntiComm b *
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
              AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) +
            (AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a +
              AntiCommutator.ofAntiComm a * AntiCommutator.ofAntiComm a) *
              AntiCommutator.ofAntiComm b) *
            AntiCommutator.ofAntiComm a := by simp only [mul_add, add_mul]; abel

/-- Explicit unscaled anticommutator characterization of `PaperLib.IsJordanAdmissible A`:
`(x • y) • x² = x • (y • x²)` where `u • v = u * v + v * u`. -/
theorem isJordanAdmissible_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsJordanAdmissible A ↔
      ∀ x y : A,
        (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) =
          x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x :=
  ⟨fun h ↦ h.antiComm_sq_assoc, fun h ↦ ⟨h⟩⟩

/-- When `A` is `2`-torsion-free (`IsSMulRegular A 2`), `IsCommJordan (AntiCommutator A)` implies
`PaperLib.IsJordanAdmissible A`. -/
theorem isJordanAdmissible_of_isCommJordan_antiCommutator (A : Type*) [NonUnitalNonAssocRing A]
    (hreg : IsSMulRegular A (2 : ℕ)) [IsCommJordan (AntiCommutator A)] :
    IsJordanAdmissible A := by
  refine ⟨fun x y ↦ hreg ?_⟩
  have h := congrArg AntiCommutator.ofAntiComm
    (IsCommJordan.lmul_comm_rmul_rmul (AntiCommutator.toAntiComm x) (AntiCommutator.toAntiComm y))
  simp only [AntiCommutator.ofAntiComm_mul, AntiCommutator.ofAntiComm_toAntiComm] at h
  dsimp only
  rw [two_nsmul, two_nsmul]
  calc
    ((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x)) +
        ((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x)) =
      (x * y + y * x) * (x * x + x * x) + (x * x + x * x) * (x * y + y * x) := by
        simp only [mul_add, add_mul]; abel
    _ = x * (y * (x * x + x * x) + (x * x + x * x) * y) +
        (y * (x * x + x * x) + (x * x + x * x) * y) * x := h
    _ = (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x) +
        (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x) := by
        simp only [mul_add, add_mul]; abel

/-- When `A` is `2`-torsion-free (`IsSMulRegular A 2`), `IsJordanAdmissible A` is equivalent to
`IsCommJordan (AntiCommutator A)`. -/
theorem isJordanAdmissible_iff_isCommJordan_antiCommutator (A : Type*) [NonUnitalNonAssocRing A]
    (hreg : IsSMulRegular A (2 : ℕ)) :
    IsJordanAdmissible A ↔ IsCommJordan (AntiCommutator A) :=
  ⟨fun _ ↦ inferInstance, fun h ↦ @isJordanAdmissible_of_isCommJordan_antiCommutator A _ hreg h⟩

/-! ### 2. Flexible polarization, anticommutator derivations, and Jordan-admissibility -/

section Polarization

variable {R A : Type*}

/-- Characteristic-free polarization of a nonassociative ring product into anticommutator and
commutator: `2 • (x * y) = (x * y + y * x) + (x * y - y * x)`. -/
theorem two_nsmul_mul_eq_antiComm_add_commutator [NonUnitalNonAssocRing A] (x y : A) :
    (2 : ℕ) • (x * y) = (x * y + y * x) + (x * y - y * x) := by rw [two_nsmul]; abel

/-- Normalized polarization when `2` is invertible in `R`:
`x * y = ⅟(2 : R) • (x * y + y * x) + ⅟(2 : R) • (x * y - y * x)`. -/
theorem mul_eq_normSym_add_half_commutator [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x y : A) :
    x * y = ⅟(2 : R) • (x * y + y * x) + ⅟(2 : R) • (x * y - y * x) := by
  have h := congrArg (⅟(2 : R) • ·) (two_nsmul_mul_eq_antiComm_add_commutator x y)
  rwa [← Nat.cast_smul_eq_nsmul R 2 (x * y), Nat.cast_ofNat, invOf_smul_smul, smul_add] at h

/-- Over a commutative ring `R` with `Invertible (2 : R)`, a nonassociative `R`-algebra `A` is
Jordan-admissible if and only if its normalized symmetrized algebra `NormSymAlg R A` is a
commutative Jordan `R`-algebra. -/
theorem isJordanAdmissible_iff_isCommJordan_normSymAlg (R : Type*) [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] : IsJordanAdmissible A ↔ IsCommJordan (NormSymAlg R A) := by
  rw [isJordanAdmissible_iff]
  have hrel : ∀ x y : A,
      (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) -
        (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x) =
      (4 : R) •
        (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y *
            (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R x)) -
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x *
            (NormSymAlg.toNormSym R y *
              (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R x)))) := by
    intro x y
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul_self,
      NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul_self]
    simp only [NormSymAlg.ofNormSym_toNormSym, smul_mul_assoc, mul_smul_comm, ← smul_add,
      smul_sub, smul_smul]
    have h4 : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
      calc (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
        _ = 1 := by rw [mul_invOf_self, one_mul]
    rw [h4, one_smul, one_smul]
  have hinv4 : Invertible (4 : R) := ⟨⅟(2 : R) * ⅟(2 : R),
    by calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self, one_mul],
    by calc (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
      _ = 1 := by rw [mul_invOf_self, one_mul]⟩
  refine ⟨fun h ↦ ⟨fun a b ↦ NormSymAlg.ext ?_⟩, fun h x y ↦ ?_⟩
  · apply sub_eq_zero.mp
    have hxy := sub_eq_zero.mpr (h (NormSymAlg.ofNormSym a) (NormSymAlg.ofNormSym b))
    rw [hrel] at hxy
    simpa [NormSymAlg.toNormSym_ofNormSym, invOf_smul_smul] using congrArg (⅟(4 : R) • ·) hxy
  · apply sub_eq_zero.mp
    rw [hrel, sub_eq_zero.mpr (congrArg NormSymAlg.ofNormSym
      (IsCommJordan.lmul_comm_rmul_rmul (NormSymAlg.toNormSym R x)
        (NormSymAlg.toNormSym R y))), smul_zero]

/-- Unital `SymAlg` bridge: for a unital ring `A` (`[NonAssocRing A]`) with `Invertible (2 : A)`,
`A` is Jordan-admissible if and only if `Aˢʸᵐ` satisfies the commutative Jordan law
`(a * b) * (a * a) = a * (b * (a * a))`. -/
theorem isJordanAdmissible_iff_symAlg_lmul_comm_rmul_rmul [NonAssocRing A] [Invertible (2 : A)] :
    IsJordanAdmissible A ↔ ∀ a b : Aˢʸᵐ, a * b * (a * a) = a * (b * (a * a)) := by
  rw [isJordanAdmissible_iff]
  have h1 : (⅟(2 : A) : A) + (⅟(2 : A) : A) = 1 := by
    have hinv : (⅟(2 : A) : A) * (1 + 1 : A) = 1 := by
      simpa only [one_add_one_eq_two] using invOf_mul_self (2 : A)
    simpa only [mul_add, mul_one] using hinv
  have hhalf_add : ∀ z : A, (⅟(2 : A) : A) * (z + z) = z := fun z ↦ by
    calc (⅟(2 : A) : A) * (z + z) = (⅟(2 : A) : A) * z + (⅟(2 : A) : A) * z := mul_add _ _ _
      _ = ((⅟(2 : A) : A) + (⅟(2 : A) : A)) * z := (add_mul _ _ _).symm
      _ = 1 * z := by rw [h1]
      _ = z := one_mul z
  have hhalf_dbl : ∀ z : A, (⅟(2 : A) : A) * z + (⅟(2 : A) : A) * z = z := fun z ↦ by
    rw [← add_mul, h1, one_mul]
  have hid : ∀ x y : A,
      (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) -
          (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x) =
        ((SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) -
            SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)))) +
          (SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) -
            SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x))))) +
          ((SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) -
            SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)))) +
          (SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) -
            SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x))))) := by
    intro x y
    have hsq : SymAlg.unsym (SymAlg.sym x * SymAlg.sym x) = x * x := by
      rw [SymAlg.unsym_mul, SymAlg.unsym_sym, hhalf_add]
    set u := SymAlg.unsym (SymAlg.sym x * SymAlg.sym y)
    have hu : u + u = x * y + y * x := by
      change (⅟(2 : A) : A) * (x * y + y * x) + (⅟(2 : A) : A) * (x * y + y * x) = _
      exact hhalf_dbl (x * y + y * x)
    set v := SymAlg.unsym (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x))
    have hv : v + v = y * (x * x) + (x * x) * y := by
      change (⅟(2 : A) : A) * (y * SymAlg.unsym (SymAlg.sym x * SymAlg.sym x) +
        SymAlg.unsym (SymAlg.sym x * SymAlg.sym x) * y) +
        (⅟(2 : A) : A) * (y * SymAlg.unsym (SymAlg.sym x * SymAlg.sym x) +
        SymAlg.unsym (SymAlg.sym x * SymAlg.sym x) * y) = _
      rw [hsq]
      exact hhalf_dbl (y * (x * x) + (x * x) * y)
    have hlhs : (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) =
        (u * (x * x) + (x * x) * u) + (u * (x * x) + (x * x) * u) := by
      rw [← hu]; simp only [add_mul, mul_add]; abel
    have hrhs : x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x =
        (x * v + v * x) + (x * v + v * x) := by
      rw [← hv]; simp only [add_mul, mul_add]; abel
    have hL : SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) +
        SymAlg.unsym (SymAlg.sym x * SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x)) =
        u * (x * x) + (x * x) * u := by
      rw [SymAlg.unsym_mul, hsq]; exact hhalf_dbl (u * (x * x) + (x * x) * u)
    have hR : SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x))) +
        SymAlg.unsym (SymAlg.sym x * (SymAlg.sym y * (SymAlg.sym x * SymAlg.sym x))) =
        x * v + v * x := by
      rw [SymAlg.unsym_mul, SymAlg.unsym_sym]; exact hhalf_dbl (x * v + v * x)
    rw [hlhs, hrhs, ← hL, ← hR]; abel
  refine ⟨fun h a b ↦ SymAlg.unsym_injective (sub_eq_zero.mp ?_), fun h x y ↦ sub_eq_zero.mp ?_⟩
  · have hxy := sub_eq_zero.mpr (h (SymAlg.unsym a) (SymAlg.unsym b))
    rw [hid] at hxy
    have ha : SymAlg.sym (SymAlg.unsym a) = a := rfl
    have hb : SymAlg.sym (SymAlg.unsym b) = b := rfl
    rw [ha, hb] at hxy
    set d := SymAlg.unsym (a * b * (a * a)) - SymAlg.unsym (a * (b * (a * a)))
    have h2 : d + d = 0 := by rw [← hhalf_add (d + d), hxy, mul_zero]
    rw [← hhalf_add d, h2, mul_zero]
  · rw [hid, sub_eq_zero.mpr (congrArg SymAlg.unsym (h (SymAlg.sym x) (SymAlg.sym y)))]
    abel

end Polarization

namespace IsFlexible

section Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- In any flexible nonassociative ring `A`, the commutator bracket acts as a derivation on the
anticommutator product: `[x, y • z] = [x, y] • z + y • [x, z]`. -/
theorem commutator_antiComm_leibniz [_root_.IsFlexible A] (x y z : A) :
    x * (y * z + z * y) - (y * z + z * y) * x =
      ((x * y - y * x) * z + z * (x * y - y * x)) +
        (y * (x * z - z * x) + (x * z - z * x) * y) := by
  have h1 := associator_add_swap_outer z x y
  have h2 := associator_add_swap_outer x z y
  have h3 := associator_add_swap_outer x y z
  simp only [associator_apply] at h1 h2 h3
  rw [← sub_eq_zero]
  calc
    x * (y * z + z * y) - (y * z + z * y) * x -
        (((x * y - y * x) * z + z * (x * y - y * x)) +
          (y * (x * z - z * x) + (x * z - z * x) * y)) =
      (z * x * y - z * (x * y) + (y * x * z - y * (x * z))) -
        (x * z * y - x * (z * y) + (y * z * x - y * (z * x))) -
        (x * y * z - x * (y * z) + (z * y * x - z * (y * x))) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul]; abel
    _ = 0 := by rw [h1, h2, h3, sub_zero, sub_self]

/-- Bundled derivation `ad_x ∈ Der_R(A⁺)` on the anticommutator algebra of a flexible
`R`-algebra `A`. -/
def adAntiCommDerivation (R : Type*) [CommRing R] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [_root_.IsFlexible A] (x : A) :
    NonAssocAlg.derivationLieAlgebra R (AntiCommutator A) :=
  ⟨{ toFun := fun w ↦ AntiCommutator.toAntiComm
       (x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x)
     map_add' := fun u v ↦ AntiCommutator.ext <| by
       simp only [AntiCommutator.ofAntiComm_add, AntiCommutator.ofAntiComm_toAntiComm,
         mul_add, add_mul]; abel
     map_smul' := fun r u ↦ AntiCommutator.ext <| by
       simp [mul_smul_comm, smul_mul_assoc, smul_sub] },
    NonAssocAlg.mem_derivationLieAlgebra.mpr fun y z ↦
      AntiCommutator.ext (commutator_antiComm_leibniz x (AntiCommutator.ofAntiComm y)
        (AntiCommutator.ofAntiComm z))⟩

/-- Evaluation of `PaperLib.IsFlexible.adAntiCommDerivation R x` after unwrapping via
`ofAntiComm`. -/
@[simp, grind =] theorem ofAntiComm_adAntiCommDerivation_apply {R : Type*} [CommRing R]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [_root_.IsFlexible A] (x : A)
    (w : AntiCommutator A) :
    AntiCommutator.ofAntiComm ((adAntiCommDerivation R x : Module.End R (AntiCommutator A)) w) =
      x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x := by rfl

/-- Bundled derivation `ad_x ∈ Der_R(NormSymAlg R A)` when `A` is flexible and `2` is invertible
in `R`. -/
def adNormSymDerivation (R : Type*) [CommRing R] [Invertible (2 : R)] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [_root_.IsFlexible A] (x : A) :
    NonAssocAlg.derivationLieAlgebra R (NormSymAlg R A) :=
  ⟨{ toFun := fun w ↦ NormSymAlg.toNormSym R
       (x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x)
     map_add' := fun u v ↦ NormSymAlg.ext <| by
       simp only [NormSymAlg.ofNormSym_add, NormSymAlg.ofNormSym_toNormSym, mul_add, add_mul]; abel
     map_smul' := fun r u ↦ NormSymAlg.ext <| by
       simp [mul_smul_comm, smul_mul_assoc, smul_sub] },
    NonAssocAlg.mem_derivationLieAlgebra.mpr fun y z ↦ NormSymAlg.ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, NormSymAlg.ofNormSym_toNormSym,
        NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_add, mul_smul_comm, smul_mul_assoc,
        ← smul_sub, ← smul_add]
      exact congrArg (⅟(2 : R) • ·) (commutator_antiComm_leibniz x (NormSymAlg.ofNormSym y)
        (NormSymAlg.ofNormSym z))⟩

/-- Evaluation of `PaperLib.IsFlexible.adNormSymDerivation R x` after unwrapping via
`ofNormSym`. -/
@[simp, grind =] theorem ofNormSym_adNormSymDerivation_apply {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [_root_.IsFlexible A] (x : A) (w : NormSymAlg R A) :
    NormSymAlg.ofNormSym ((adNormSymDerivation R x : Module.End R (NormSymAlg R A)) w) =
      x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x := by rfl

end Derivation

section LieAdmissibleHom

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) {A : Type*} [CommRing R] [LieAdmissibleRing A] [LieAdmissibleAlgebra R A]
  [_root_.IsFlexible A]

/-- If `A` is both flexible and Lie-admissible, `x ↦ ad_x` is a Lie algebra homomorphism from
`(A, ⁅·, ·⁆)` into `PaperLib.NonAssocAlg.derivationLieAlgebra R (AntiCommutator A)`. -/
def adAntiCommLieHom : A →ₗ⁅R⁆ NonAssocAlg.derivationLieAlgebra R (AntiCommutator A) where
  toFun x := adAntiCommDerivation R x
  map_add' x y := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ AntiCommutator.ext <| by
    change (x + y) * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * (x + y) =
      (x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x) +
      (y * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * y)
    simp only [add_mul, mul_add]; abel
  map_smul' r x := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ AntiCommutator.ext <| by
    change (r • x) * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * (r • x) =
      r • (x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x)
    simp [smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {x y} := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ AntiCommutator.ext <| by
    have hlei := leibniz_lie x y (AntiCommutator.ofAntiComm w)
    simp only [Ring.lie_def] at hlei
    change (x * y - y * x) * AntiCommutator.ofAntiComm w -
        AntiCommutator.ofAntiComm w * (x * y - y * x) =
      (x * (y * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * y) -
        (y * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * y) * x) -
      (y * (x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x) -
        (x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x) * y)
    rw [hlei]; abel

/-- Evaluation of `PaperLib.IsFlexible.adAntiCommLieHom R x` after unwrapping via
`ofAntiComm`. -/
@[simp, grind =] theorem ofAntiComm_adAntiCommLieHom_apply (x : A) (w : AntiCommutator A) :
    AntiCommutator.ofAntiComm ((adAntiCommLieHom (A := A) R x :
        Module.End R (AntiCommutator A)) w) =
      x * AntiCommutator.ofAntiComm w - AntiCommutator.ofAntiComm w * x := by rfl

/-- If `A` is both flexible and Lie-admissible and `2` is invertible in `R`, `x ↦ ad_x` is a Lie
algebra homomorphism from `(A, ⁅·, ·⁆)` into
`PaperLib.NonAssocAlg.derivationLieAlgebra R (NormSymAlg R A)`. -/
def adNormSymLieHom [Invertible (2 : R)] :
    A →ₗ⁅R⁆ NonAssocAlg.derivationLieAlgebra R (NormSymAlg R A) where
  toFun x := adNormSymDerivation R x
  map_add' x y := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ NormSymAlg.ext <| by
    change (x + y) * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * (x + y) =
      (x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x) +
      (y * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * y)
    simp only [add_mul, mul_add]; abel
  map_smul' r x := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ NormSymAlg.ext <| by
    change (r • x) * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * (r • x) =
      r • (x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x)
    simp [smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {x y} := NonAssocAlg.derivationLieAlgebra.ext fun w ↦ NormSymAlg.ext <| by
    have hlei := leibniz_lie x y (NormSymAlg.ofNormSym w); simp only [Ring.lie_def] at hlei
    change (x * y - y * x) * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * (x * y - y * x) =
      (x * (y * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * y) -
        (y * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * y) * x) -
      (y * (x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x) -
        (x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x) * y)
    rw [hlei]; abel

/-- Evaluation of `PaperLib.IsFlexible.adNormSymLieHom R x` after unwrapping via
`ofNormSym`. -/
@[simp, grind =] theorem ofNormSym_adNormSymLieHom_apply [Invertible (2 : R)] (x : A)
    (w : NormSymAlg R A) :
    NormSymAlg.ofNormSym ((adNormSymLieHom (A := A) R x : Module.End R (NormSymAlg R A)) w) =
      x * NormSymAlg.ofNormSym w - NormSymAlg.ofNormSym w * x := by rfl

end LieAdmissibleHom

end IsFlexible

section AlternativeJordanAdmissible

variable {R A : Type*} [NonUnitalNonAssocRing A] [_root_.IsAlternative A]

namespace IsAlternative

/-- Characteristic-free unscaled Jordan-admissibility identity in any alternative ring `A`:
`(x • y) • x² = x • (y • x²)` where `u • v = u * v + v * u` and `x² = x * x`. -/
theorem antiComm_jordan_sq (x y : A) :
    (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) =
      x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x := by
  have h1 : associator (x * x) y x = 0 := by
    simpa only [associator_self_outer, associator_self_left, mul_zero, zero_mul, add_zero, sub_zero,
      zero_sub, neg_eq_zero] using associator_cocycle x x y x
  have h2 : associator x y (x * x) = 0 := by rw [associator_swap_outer, h1, neg_zero]
  have h3 : associator y x (x * x) = 0 := by rw [associator_swap_left x y (x * x), h2, neg_zero]
  have h4 : associator (x * x) x y = 0 := by rw [associator_cycle_right x y (x * x), h2]
  have h5 : associator y (x * x) x = 0 := by rw [associator_swap_right y x (x * x), h3, neg_zero]
  have h6 : associator x (x * x) y = 0 := by rw [associator_swap_left (x * x) x y, h4, neg_zero]
  have hyxx : y * x * (x * x) = y * ((x * x) * x) := by
    rw [sub_eq_zero.mp h3, IsLeftAlternative.left_alt x x]
  have hxxy : (x * x) * (x * y) = x * (x * x) * y := by
    rw [← sub_eq_zero.mp h4, IsLeftAlternative.left_alt x x]
  rw [← sub_eq_zero]
  calc
    (x * y + y * x) * (x * x) + (x * x) * (x * y + y * x) -
        (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x) =
      (x * y * (x * x) - x * (y * (x * x))) - ((x * x) * y * x - (x * x) * (y * x)) +
        (y * x * (x * x) - y * (x * x) * x) + ((x * x) * (x * y) - x * ((x * x) * y)) := by
      simp only [add_mul, mul_add]; abel
    _ = associator x y (x * x) - associator (x * x) y x -
        associator y (x * x) x + associator x (x * x) y := by
      rw [hyxx, hxxy, associator_apply, associator_apply, associator_apply, associator_apply]; abel
    _ = 0 := by rw [h2, h1, h5, h6]; abel

/-- Every (not necessarily unital) alternative ring of arbitrary characteristic is
Jordan-admissible. -/
instance (priority := 100) toIsJordanAdmissible : IsJordanAdmissible A :=
  ⟨antiComm_jordan_sq⟩

end IsAlternative

namespace NormSymAlg

/-- Whenever `A` is an alternative `R`-algebra with `Invertible (2 : R)`, its normalized
symmetrized algebra `NormSymAlg R A` is a commutative Jordan `R`-algebra. -/
instance instIsCommJordanOfAlternative [CommRing R] [Invertible (2 : R)] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : IsCommJordan (NormSymAlg R A) :=
  (isJordanAdmissible_iff_isCommJordan_normSymAlg R).mp inferInstance

end NormSymAlg

end AlternativeJordanAdmissible

end PaperLib

end
