module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

import Mathlib.FieldTheory.Finite.Basic

/-!
# Foundations and Guzzo–Benh Linearizations of $4$-Algebras

Foundational theory of commutative non-associative algebras satisfying `(a * a) * (a * a) = 0`
(`4`-algebras), arising as barideals of Bernstein algebras and admissible cubic algebras of zero
norm: bilinear models (`AbelianAlg`, `LinearMap.BilinAlg`, `mulBilin`), exact integral and
Guzzo–Benh linearization identities, the sharp cubic unit criterion for `a² (a b) = 0`, and the
`5`-dimensional characteristic-`3` sharpness counterexample over `ZMod 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FourAlgebra.IsFourAlgebra`, `FourAlgebra.isFourAlgebra_def`, `FourAlgebra.isFourAlgebra_iff`,
  `FourAlgebra.IsFourAlgebra.plenaryPow_three`, `FourAlgebra.IsFourAlgebra.isPlenaryNil`,
  `FourAlgebra.isFourAlgebra_congr`, `FourAlgebra.NonUnitalSubalgebra.instIsFourAlgebra`
- `FourAlgebra.IsFourAlgMul`, `FourAlgebra.AbelianAlg`, `FourAlgebra.toAbelianAlg`,
  `FourAlgebra.isFourAlgebra_bilinAlg_iff`, `FourAlgebra.mulBilin`,
  `FourAlgebra.bilinAlgMulBilinEquiv`, `FourAlgebra.isFourAlgMul_mulBilin`
- `FourAlgebra.sq_add_sq_eq`, `FourAlgebra.sq_sub_sq_eq`, `FourAlgebra.sq_sq_add_sub_eq_zero`,
  `FourAlgebra.eight_nsmul_sq_mul_add_sq_mul_eq_zero`, `FourAlgebra.sq_mul_sq_add_two_mul_sq`,
  `FourAlgebra.mul_sq_add_mul_eq_zero_of_invertible`,
  `FourAlgebra.sq_mul_mul_add_two_mul_eq_zero`, `FourAlgebra.four_mul_cyclic_eq_zero`,
  `FourAlgebra.sq_mul_mul_eq_zero_of_isUnit_cube_sub`, `FourAlgebra.sq_mul_mul_eq_zero`
- `FourAlgebra.char3GuzzoCounterexampleMul`, `FourAlgebra.isFourAlgebra_char3GuzzoCounterexample`,
  `FourAlgebra.char3GuzzoCounterexample_witness_ne_zero`

## References

* G. Militaru, *Crossed products of 4-algebras. Applications*, arXiv:2204.09474 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace FourAlgebra

/-! ### 1. Definition, bilinear models, and abelian `4`-algebras -/

section CoreClass

/-- A non-unital non-associative semiring `A` is a *`4`-algebra* if multiplication is commutative
and `(a * a) * (a * a) = 0` for all `a : A`. -/
class IsFourAlgebra (A : Type*) [NonUnitalNonAssocSemiring A] : Prop where
  /-- Multiplication in a `4`-algebra is commutative. -/
  mul_comm : ∀ a b : A, a * b = b * a
  /-- Every element `a` satisfies `(a * a) * (a * a) = 0`. -/
  sq_sq_zero : ∀ a : A, (a * a) * (a * a) = 0

/-- Construct an `IsFourAlgebra` instance from commutativity and `(a * a) * (a * a) = 0`. -/
theorem IsFourAlgebra.of_comm_sq_sq_zero {A : Type*} [NonUnitalNonAssocSemiring A]
    (hcomm : ∀ a b : A, a * b = b * a) (hsq : ∀ a : A, (a * a) * (a * a) = 0) :
    IsFourAlgebra A := ⟨hcomm, hsq⟩

/-- Definitional characterization of `IsFourAlgebra`. -/
theorem isFourAlgebra_def (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsFourAlgebra A ↔ (∀ a b : A, a * b = b * a) ∧ (∀ a : A, (a * a) * (a * a) = 0) :=
  ⟨fun h ↦ ⟨h.mul_comm, h.sq_sq_zero⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `IsFourAlgebra` as commutativity together with `(a * a) * (a * a) = 0`. -/
theorem isFourAlgebra_iff (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsFourAlgebra A ↔ (∀ a b : A, a * b = b * a) ∧ (∀ a : A, (a * a) * (a * a) = 0) :=
  isFourAlgebra_def A

/-- In a `4`-algebra, the third plenary power `a^[3] = (a * a) * (a * a)` vanishes. -/
theorem IsFourAlgebra.plenaryPow_three {A : Type*} [NonUnitalNonAssocSemiring A]
    [IsFourAlgebra A] (a : A) : NonAssocAlgebra.plenaryPow a 3 = 0 := by
  rw [NonAssocAlgebra.plenaryPow_three, IsFourAlgebra.sq_sq_zero]

/-- Every `4`-algebra is plenary-nil of index `≤ 3`. -/
theorem IsFourAlgebra.isPlenaryNil {A : Type*} [NonUnitalNonAssocSemiring A] [IsFourAlgebra A] :
    NonAssocAlgebra.IsPlenaryNil A :=
  fun a ↦ ⟨3, by norm_num, IsFourAlgebra.plenaryPow_three a⟩

/-- Being a `4`-algebra is invariant under non-unital algebra equivalence. -/
theorem isFourAlgebra_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    IsFourAlgebra A ↔ IsFourAlgebra B := by
  simp only [isFourAlgebra_iff]
  refine ⟨fun ⟨hcomm, hsq⟩ ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hcomm, hsq⟩ ↦ ⟨fun x y ↦ e.injective ?_, fun x ↦ e.injective ?_⟩⟩
  · simpa [map_mul, e.apply_symm_apply] using congrArg e (hcomm (e.symm x) (e.symm y))
  · simpa [map_mul, map_zero, e.apply_symm_apply] using congrArg e (hsq (e.symm x))
  · simpa [map_mul] using hcomm (e x) (e y)
  · simpa [map_mul, map_zero] using hsq (e x)

/-- Every non-unital subalgebra of a `4`-algebra is a `4`-algebra. -/
instance NonUnitalSubalgebra.instIsFourAlgebra {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsFourAlgebra A]
    (S : NonUnitalSubalgebra R A) : IsFourAlgebra S where
  mul_comm a b := Subtype.ext (IsFourAlgebra.mul_comm a.val b.val)
  sq_sq_zero a := Subtype.ext (IsFourAlgebra.sq_sq_zero a.val)

end CoreClass

section BilinearPredicates

/-- An `R`-bilinear multiplication `mulV : V →ₗ[R] V →ₗ[R] V` defines a `4`-algebra iff it is
symmetric and satisfies `mulV (mulV x x) (mulV x x) = 0` for all `x : V`. -/
def IsFourAlgMul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V) : Prop :=
  (∀ x y : V, mulV x y = mulV y x) ∧ (∀ x : V, mulV (mulV x x) (mulV x x) = 0)

/-- Definitional unfolding of `IsFourAlgMul`. -/
theorem isFourAlgMul_def {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgMul mulV =
      ((∀ x y : V, mulV x y = mulV y x) ∧ (∀ x : V, mulV (mulV x x) (mulV x x) = 0)) := by rfl

/-- Characterization of `IsFourAlgMul` as symmetry and `mulV (mulV x x) (mulV x x) = 0`. -/
theorem isFourAlgMul_iff {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [SMulCommClass R R V] (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgMul mulV ↔
      (∀ x y : V, mulV x y = mulV y x) ∧ (∀ x : V, mulV (mulV x x) (mulV x x) = 0) := Iff.rfl

end BilinearPredicates

section AbelianAlgebra

/-- The abelian `4`-algebra on an additive monoid/module `V`, with zero multiplication. -/
@[expose] def AbelianAlg (V : Type*) : Type _ := V

namespace AbelianAlg

/-- Additive commutative monoid structure on `AbelianAlg V` inherited from `V`. -/
instance instAddCommMonoid (V : Type*) [AddCommMonoid V] : AddCommMonoid (AbelianAlg V) :=
  inferInstanceAs (AddCommMonoid V)

/-- Additive commutative group structure on `AbelianAlg V` inherited from `V`. -/
instance instAddCommGroup (V : Type*) [AddCommGroup V] : AddCommGroup (AbelianAlg V) :=
  inferInstanceAs (AddCommGroup V)

/-- `R`-module structure on `AbelianAlg V` inherited from `V`. -/
instance instModule (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    Module R (AbelianAlg V) := inferInstanceAs (Module R V)

/-- `AbelianAlg V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial (V : Type*) [Nontrivial V] : Nontrivial (AbelianAlg V) :=
  inferInstanceAs (Nontrivial V)

/-- Zero multiplication on `AbelianAlg V`. -/
instance instMul (V : Type*) [Zero V] : Mul (AbelianAlg V) := ⟨fun _ _ ↦ (0 : V)⟩

/-- Zero-multiplication `NonUnitalNonAssocSemiring` structure on `AbelianAlg V`. -/
instance instNonUnitalNonAssocSemiring (V : Type*) [AddCommMonoid V] :
    NonUnitalNonAssocSemiring (AbelianAlg V) :=
  { instAddCommMonoid V with
    mul := (· * ·)
    left_distrib := fun _ _ _ ↦ (add_zero (0 : V)).symm
    right_distrib := fun _ _ _ ↦ (add_zero (0 : V)).symm
    zero_mul := fun _ ↦ rfl
    mul_zero := fun _ ↦ rfl }

/-- Zero-multiplication `NonUnitalNonAssocRing` structure on `AbelianAlg V`. -/
instance instNonUnitalNonAssocRing (V : Type*) [AddCommGroup V] :
    NonUnitalNonAssocRing (AbelianAlg V) :=
  { instAddCommGroup V, instNonUnitalNonAssocSemiring V with }

/-- Left `R`-scalar compatibility for zero multiplication on `AbelianAlg V`. -/
instance instIsScalarTower (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    IsScalarTower R (AbelianAlg V) (AbelianAlg V) :=
  ⟨fun r _ _ ↦ by change (0 : V) = r • (0 : V); rw [smul_zero]⟩

/-- Right `R`-scalar compatibility for zero multiplication on `AbelianAlg V`. -/
instance instSMulCommClass (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    SMulCommClass R (AbelianAlg V) (AbelianAlg V) :=
  ⟨fun r _ _ ↦ by change r • (0 : V) = (0 : V); rw [smul_zero]⟩

/-- Every abelian algebra `AbelianAlg V` is a `4`-algebra. -/
instance instIsFourAlgebra (V : Type*) [AddCommMonoid V] : IsFourAlgebra (AbelianAlg V) where
  mul_comm _ _ := rfl
  sq_sq_zero _ := rfl

@[simp, grind =] theorem mul_eq_zero {V : Type*} [AddCommMonoid V] (x y : AbelianAlg V) :
    x * y = 0 := rfl

end AbelianAlg

/-- Canonical `R`-linear equivalence `V ≃ₗ[R] AbelianAlg V`. -/
def toAbelianAlg (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    V ≃ₗ[R] AbelianAlg V where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toAbelianAlg_apply {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (x : V) : toAbelianAlg R V x = x := by rfl

@[simp, grind =] theorem toAbelianAlg_symm_apply {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (x : AbelianAlg V) : (toAbelianAlg R V).symm x = x := by rfl

end AbelianAlgebra

section BilinAlgBridges

/-- `LinearMap.BilinAlg mulV` is a `4`-algebra if and only if `mulV` satisfies
`IsFourAlgMul mulV`. -/
theorem isFourAlgebra_bilinAlg_iff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (LinearMap.BilinAlg mulV) ↔ IsFourAlgMul mulV := by
  rw [isFourAlgebra_iff, isFourAlgMul_iff]
  exact ⟨fun ⟨hcomm, hsq⟩ ↦ ⟨fun x y ↦ congrArg LinearMap.BilinAlg.val (hcomm ⟨x⟩ ⟨y⟩),
      fun x ↦ congrArg LinearMap.BilinAlg.val (hsq ⟨x⟩)⟩,
    fun ⟨hcomm, hsq⟩ ↦ ⟨fun x y ↦ LinearMap.BilinAlg.ext (hcomm x.val y.val),
      fun x ↦ LinearMap.BilinAlg.ext (hsq x.val)⟩⟩

end BilinAlgBridges

/-- Bundled `R`-bilinear multiplication `A →ₗ[R] A →ₗ[R] A` of a non-unital non-associative
`R`-algebra `A`. -/
def mulBilin (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R R A] [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] A →ₗ[R] A where
  toFun a :=
    { toFun := fun b ↦ a * b
      map_add' := mul_add a
      map_smul' := fun r b ↦ mul_smul_comm r a b }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ add_mul a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b ↦ smul_mul_assoc r a b

section MulBilinBridges
variable (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Definitional unfolding of `mulBilin`. -/
theorem mulBilin_def :
    mulBilin R A =
      { toFun := fun a ↦
          { toFun := fun b ↦ a * b
            map_add' := mul_add a
            map_smul' := fun r b ↦ mul_smul_comm r a b }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ add_mul a₁ a₂ b
        map_smul' := fun r a ↦ LinearMap.ext fun b ↦ smul_mul_assoc r a b } := by rfl

@[simp, grind =] theorem mulBilin_apply (a b : A) : mulBilin R A a b = a * b := by rfl

/-- The bilinear multiplication map `mulBilin R A` of a `4`-algebra satisfies `IsFourAlgMul`. -/
theorem isFourAlgMul_mulBilin [IsFourAlgebra A] : IsFourAlgMul (mulBilin R A) :=
  (isFourAlgMul_iff (mulBilin R A)).mpr ⟨IsFourAlgebra.mul_comm, IsFourAlgebra.sq_sq_zero⟩

end MulBilinBridges

section BilinAlgMulBilinEquiv
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Canonical non-unital `R`-algebra equivalence `LinearMap.BilinAlg (mulBilin R A) ≃ₙₐ[R] A`. -/
def bilinAlgMulBilinEquiv : LinearMap.BilinAlg (mulBilin R A) ≃ₙₐ[R] A where
  toFun x := x.val; invFun a := ⟨a⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem bilinAlgMulBilinEquiv_apply (x : LinearMap.BilinAlg (mulBilin R A)) :
    bilinAlgMulBilinEquiv R A x = x.val := by rfl

@[simp, grind =] theorem bilinAlgMulBilinEquiv_symm_apply (a : A) :
    (bilinAlgMulBilinEquiv R A).symm a = ⟨a⟩ := by rfl

end BilinAlgMulBilinEquiv

/-! ### 2. Guzzo–Benh linearizations and characteristic-`3` counterexample -/

section Linearizations

section Integral
variable {A : Type*}

/-- Expansion of `(a + b) * (a + b)` in a `4`-algebra. -/
theorem sq_add_sq_eq [NonUnitalNonAssocSemiring A] [IsFourAlgebra A] (a b : A) :
    (a + b) * (a + b) = a * a + 2 • (a * b) + b * b := by
  rw [add_mul, mul_add, mul_add, IsFourAlgebra.mul_comm b a, two_nsmul]; abel

/-- Expansion of `(a - b) * (a - b)` in a `4`-algebra ring. -/
theorem sq_sub_sq_eq [NonUnitalNonAssocRing A] [IsFourAlgebra A] (a b : A) :
    (a - b) * (a - b) = a * a - 2 • (a * b) + b * b := by
  rw [sub_mul, mul_sub, mul_sub, IsFourAlgebra.mul_comm b a, two_nsmul]; abel

private theorem sq_add_sq_sq_eq [NonUnitalNonAssocRing A] [IsFourAlgebra A] (a b : A) :
    ((a + b) * (a + b)) * ((a + b) * (a + b)) =
      4 • ((a * a) * (a * b)) + 2 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b))) +
        4 • ((b * b) * (a * b)) := by
  rw [sq_add_sq_eq, two_nsmul]
  have hc1 : (a * b) * (a * a) = (a * a) * (a * b) := IsFourAlgebra.mul_comm _ _
  have hc2 : (b * b) * (a * a) = (a * a) * (b * b) := IsFourAlgebra.mul_comm _ _
  have hc3 : (b * b) * (a * b) = (a * b) * (b * b) := IsFourAlgebra.mul_comm _ _
  simp only [add_mul, mul_add, IsFourAlgebra.sq_sq_zero, zero_add, add_zero, hc1, hc2, ← hc3]
  simp only [two_nsmul, show (4 : ℕ) = 2 + 2 from rfl, add_nsmul]; abel

private theorem sq_sub_sq_sq_eq [NonUnitalNonAssocRing A] [IsFourAlgebra A] (a b : A) :
    ((a - b) * (a - b)) * ((a - b) * (a - b)) =
      -(4 • ((a * a) * (a * b))) + 2 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b))) -
        4 • ((b * b) * (a * b)) := by
  simpa [sub_eq_add_neg, neg_mul, mul_neg, nsmul_neg, smul_neg] using sq_add_sq_sq_eq a (-b)

/-- Exact integral linearization in any `4`-algebra without characteristic assumptions:
`4 • (a² b² + 2 • (ab)²) = 0`. -/
theorem sq_sq_add_sub_eq_zero [NonUnitalNonAssocRing A] [IsFourAlgebra A] (a b : A) :
    4 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b))) = 0 := by
  have hadd := sq_add_sq_sq_eq a b
  have hsub := sq_sub_sq_sq_eq a b
  rw [IsFourAlgebra.sq_sq_zero] at hadd hsub
  have hsum := congrArg₂ (· + ·) hadd hsub
  rw [zero_add] at hsum
  set X : A := 4 • ((a * a) * (a * b))
  set Y : A := 2 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b)))
  set Z : A := 4 • ((b * b) * (a * b))
  have hcancel : (X + Y + Z) + (-X + Y - Z) = Y + Y := by abel
  have h4 : 4 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b))) = Y + Y := by
    rw [← two_nsmul Y, ← mul_nsmul]
  exact h4.trans (hcancel.symm.trans hsum.symm)

/-- Exact integral odd-degree linearization in any `4`-algebra:
`8 • (a²(ab) + b²(ab)) = 0`. -/
theorem eight_nsmul_sq_mul_add_sq_mul_eq_zero [NonUnitalNonAssocRing A] [IsFourAlgebra A]
    (a b : A) : 8 • ((a * a) * (a * b) + (b * b) * (a * b)) = 0 := by
  have hadd := sq_add_sq_sq_eq a b
  have hsub := sq_sub_sq_sq_eq a b
  rw [IsFourAlgebra.sq_sq_zero] at hadd hsub
  have hdiff := congrArg₂ (· - ·) hadd hsub
  rw [sub_zero] at hdiff
  set P : A := (a * a) * (a * b)
  set Q : A := (b * b) * (a * b)
  set Y : A := 2 • ((a * a) * (b * b) + 2 • ((a * b) * (a * b)))
  have hcancel : (4 • P + Y + 4 • Q) - (-(4 • P) + Y - 4 • Q) =
      (4 • P + 4 • P) + (4 • Q + 4 • Q) := by abel
  have h8 : 8 • (P + Q) = (4 • P + 4 • P) + (4 • Q + 4 • Q) := by
    rw [smul_add, ← two_nsmul (4 • P), ← two_nsmul (4 • Q), ← mul_nsmul, ← mul_nsmul]
  exact h8.trans (hcancel.symm.trans hdiff.symm)

end Integral

section InvTwo

private theorem cancel_two_smul {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommMonoid A] [Module R A] {x : A} (hx : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, hx, smul_zero]

/-- Guzzo–Benh degree-`(2,2)` linearization when `2` is invertible:
`a² b² + (2 : R) • (ab)² = 0`. -/
theorem sq_mul_sq_add_two_mul_sq {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b : A) :
    (a * a) * (b * b) + (2 : R) • ((a * b) * (a * b)) = 0 := by
  have h4 := sq_sq_add_sub_eq_zero a b
  rw [← Nat.cast_smul_eq_nsmul R 4, show ((4 : ℕ) : R) = 2 * 2 by norm_num, mul_smul] at h4
  have h2 := cancel_two_smul (R := R) (cancel_two_smul (R := R) h4)
  rw [two_smul, ← two_nsmul]
  exact h2

/-- Skew-symmetry between `a²(ab)` and `b²(ab)` when `2` is invertible:
`a²(ab) + b²(ab) = 0`. -/
theorem mul_sq_add_mul_eq_zero_of_invertible (R : Type*) {A : Type*} [Semiring R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b : A) :
    (a * a) * (a * b) + (b * b) * (a * b) = 0 := by
  have h8 := eight_nsmul_sq_mul_add_sq_mul_eq_zero a b
  rw [← Nat.cast_smul_eq_nsmul R 8, show ((8 : ℕ) : R) = 2 * (2 * 2) by norm_num,
    mul_smul, mul_smul] at h8
  exact cancel_two_smul (R := R) (cancel_two_smul (R := R) (cancel_two_smul (R := R) h8))

/-- Guzzo–Benh mixed degree-`(2,1,1)` linearization when `2` is invertible:
`a²(bc) + (2 : R) • ((ab)(ac)) = 0`. -/
theorem sq_mul_mul_add_two_mul_eq_zero {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b c : A) :
    (a * a) * (b * c) + (2 : R) • ((a * b) * (a * c)) = 0 := by
  have hbc := sq_mul_sq_add_two_mul_sq (R := R) a (b + c)
  have hb := sq_mul_sq_add_two_mul_sq (R := R) a b
  have hc := sq_mul_sq_add_two_mul_sq (R := R) a c
  have hsq : (b + c) * (b + c) = b * b + (b * c + b * c) + c * c := by
    rw [sq_add_sq_eq, two_nsmul]
  have hlin : (a * (b + c)) * (a * (b + c)) =
      (a * b) * (a * b) + ((a * b) * (a * c) + (a * b) * (a * c)) + (a * c) * (a * c) := by
    rw [mul_add, sq_add_sq_eq, two_nsmul]
  rw [hsq, hlin, mul_add, mul_add] at hbc
  have h2 : (2 : R) • ((a * a) * (b * c) + (2 : R) • ((a * b) * (a * c))) = 0 := by
    have hsum : (a * a) * (b * b) + (a * a) * (b * c + b * c) + (a * a) * (c * c) +
          (2 : R) • ((a * b) * (a * b) + ((a * b) * (a * c) + (a * b) * (a * c)) +
            (a * c) * (a * c)) -
        ((a * a) * (b * b) + (2 : R) • ((a * b) * (a * b))) -
        ((a * a) * (c * c) + (2 : R) • ((a * c) * (a * c))) =
        (2 : R) • ((a * a) * (b * c) + (2 : R) • ((a * b) * (a * c))) := by
      simp only [mul_add, two_smul]; abel
    rw [← hsum, hbc, hb, hc, sub_zero, sub_zero]
  exact cancel_two_smul (R := R) h2

/-- Full 4-variable linearization of `(a²)² = 0` when `2` is invertible:
`(ab)(cd) + (ac)(bd) + (ad)(bc) = 0`. -/
theorem four_mul_cyclic_eq_zero (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b c d : A) :
    (a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c) = 0 := by
  have had := sq_mul_mul_add_two_mul_eq_zero (R := R) (a + d) b c
  have ha := sq_mul_mul_add_two_mul_eq_zero (R := R) a b c
  have hd := sq_mul_mul_add_two_mul_eq_zero (R := R) d b c
  have hdb : d * b = b * d := IsFourAlgebra.mul_comm d b
  have hdc : d * c = c * d := IsFourAlgebra.mul_comm d c
  have hcd : (a * b) * (c * d) = (c * d) * (a * b) := IsFourAlgebra.mul_comm _ _
  have hbd : (b * d) * (a * c) = (a * c) * (b * d) := IsFourAlgebra.mul_comm _ _
  simp only [add_mul, mul_add, hdb, hdc] at had
  have h2 : (2 : R) • ((a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c)) = 0 := by
    have hsum : (a * a * (b * c) + d * a * (b * c) + (a * d * (b * c) + d * d * (b * c)) +
          (2 : R) • (a * b * (a * c) + b * d * (a * c) + (a * b * (c * d) + b * d * (c * d)))) -
        ((a * a) * (b * c) + (2 : R) • ((a * b) * (a * c))) -
        ((d * d) * (b * c) + (2 : R) • ((d * b) * (d * c))) =
        (2 : R) • ((a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c)) := by
      simp only [IsFourAlgebra.mul_comm d a, hdb, hdc, hcd, hbd, two_smul]; abel
    rw [← hsum, had, ha, hd, sub_zero, sub_zero]
  exact cancel_two_smul (R := R) h2

end InvTwo

section OddDegree
variable {R A : Type*} [Ring R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsFourAlgebra A]

private theorem smul_sq_mul_add_cube_smul_eq_zero (c : R) (a b : A) :
    c • ((a * a) * (a * b)) + c ^ 3 • ((b * b) * (a * b)) = 0 := by
  have h := mul_sq_add_mul_eq_zero_of_invertible R a (c • b)
  have h1 : (a * a) * (a * (c • b)) = c • ((a * a) * (a * b)) := by
    rw [mul_smul_comm, mul_smul_comm]
  have hsq : (c • b) * (c • b) = (c * c) • (b * b) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : ((c • b) * (c • b)) * (a * (c • b)) = c ^ 3 • ((b * b) * (a * b)) := by
    rw [hsq, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
      show c * c * c = c ^ 3 by rw [pow_succ, pow_two]]
  rwa [h1, h2] at h

/-- Guzzo–Benh degree-`(3,1)` identity `a²(ab) = 0` holds whenever `2` is invertible and some
element `c : R` satisfies `IsUnit (c ^ 3 - c)`. -/
theorem sq_mul_mul_eq_zero_of_isUnit_cube_sub {c : R} (hc : IsUnit (c ^ 3 - c)) (a b : A) :
    (a * a) * (a * b) = 0 := by
  have hc1 := smul_sq_mul_add_cube_smul_eq_zero c a b
  have hc3 : c ^ 3 • ((a * a) * (a * b) + (b * b) * (a * b)) = 0 := by
    rw [mul_sq_add_mul_eq_zero_of_invertible R a b, smul_zero]
  rw [smul_add] at hc3
  have hdiff : (c ^ 3 - c) • ((a * a) * (a * b)) = 0 := by
    rw [sub_smul]
    calc c ^ 3 • ((a * a) * (a * b)) - c • ((a * a) * (a * b))
        = (c ^ 3 • ((a * a) * (a * b)) + c ^ 3 • ((b * b) * (a * b))) -
            (c • ((a * a) * (a * b)) + c ^ 3 • ((b * b) * (a * b))) := by abel
      _ = 0 - 0 := by rw [hc3, hc1]
      _ = 0 := sub_zero 0
  obtain ⟨u, hu⟩ := hc
  rw [← hu] at hdiff
  have hu0 := congrArg (fun x : A ↦ u⁻¹ • x) hdiff
  simpa [Units.smul_def, ← mul_smul] using hu0

/-- Guzzo–Benh degree-`(3,1)` identity `a²(ab) = 0` when both `2` and `3` are invertible in `R`. -/
theorem sq_mul_mul_eq_zero [Invertible (3 : R)] (a b : A) : (a * a) * (a * b) = 0 := by
  have h6 : IsUnit ((2 : R) ^ 3 - 2) := by
    rw [show (2 : R) ^ 3 - 2 = (2 : R) * 3 by norm_num]
    exact (isUnit_of_invertible (2 : R)).mul (isUnit_of_invertible (3 : R))
  exact sq_mul_mul_eq_zero_of_isUnit_cube_sub h6 a b

end OddDegree

section Char3Counterexample

/-- Multiplication map for a `5`-dimensional `4`-algebra over `ZMod 3` violating `a²(ab) = 0`:
`e₀² = e₂`, `e₁² = -e₂`, `e₀ e₁ = e₁ e₀ = e₃`, and `e₂ e₃ = e₃ e₂ = e₄`. -/
def char3GuzzoCounterexampleMul :
    (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 5 → ZMod 3) where
  toFun x :=
    { toFun := fun y ↦
        ![0, 0, x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0, x 2 * y 3 + x 3 * y 2]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem char3GuzzoCounterexampleMul_apply (x y : Fin 5 → ZMod 3) :
    char3GuzzoCounterexampleMul x y =
      ![0, 0, x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0, x 2 * y 3 + x 3 * y 2] := by rfl

/-- The `5`-dimensional algebra `LinearMap.BilinAlg char3GuzzoCounterexampleMul` over `ZMod 3` is
a `4`-algebra. -/
theorem isFourAlgebra_char3GuzzoCounterexample :
    IsFourAlgebra (LinearMap.BilinAlg char3GuzzoCounterexampleMul) := by
  rw [isFourAlgebra_bilinAlg_iff, isFourAlgMul_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp only [char3GuzzoCounterexampleMul_apply, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply, mul_zero, sub_self, add_zero]
    have hx0 : x 0 ^ 3 = x 0 := ZMod.pow_card (x 0)
    have hx1 : x 1 ^ 3 = x 1 := ZMod.pow_card (x 1)
    calc (x 0 * x 0 - x 1 * x 1) * (x 0 * x 1 + x 1 * x 0) +
          (x 0 * x 1 + x 1 * x 0) * (x 0 * x 0 - x 1 * x 1)
        = 4 * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3) := by ring
      _ = 4 * (x 0 * x 1 - x 0 * x 1) := by rw [hx0, hx1]
      _ = 0 := by ring

/-- Witness that `a²(ab) = 0` fails in `LinearMap.BilinAlg char3GuzzoCounterexampleMul` over
`ZMod 3`. -/
theorem char3GuzzoCounterexample_witness_ne_zero :
    ∃ a b : LinearMap.BilinAlg char3GuzzoCounterexampleMul, (a * a) * (a * b) ≠ 0 := by
  refine ⟨⟨![1, 0, 0, 0, 0]⟩, ⟨![0, 1, 0, 0, 0]⟩, fun h ↦ ?_⟩
  have h4 := congrFun (congrArg LinearMap.BilinAlg.val h) 4
  simp at h4

end Char3Counterexample

end Linearizations

/-! ### 3. Basic examples and non-examples -/

section Examples

/-- The abelian algebra `AbelianAlg ℚ` is a `4`-algebra. -/
theorem isFourAlgebra_abelianAlg_rat : IsFourAlgebra (AbelianAlg ℚ) := inferInstance

/-- The rational numbers `ℚ` with their usual multiplication do not form a `4`-algebra. -/
theorem not_isFourAlgebra_rat : ¬ IsFourAlgebra ℚ := fun h ↦ by
  have h1 := h.sq_sq_zero 1; norm_num at h1

/-- The bilinear multiplication `char3GuzzoCounterexampleMul` satisfies `IsFourAlgMul`. -/
theorem isFourAlgMul_char3GuzzoCounterexample : IsFourAlgMul char3GuzzoCounterexampleMul :=
  (isFourAlgebra_bilinAlg_iff char3GuzzoCounterexampleMul).mp
    isFourAlgebra_char3GuzzoCounterexample

/-- Ordinary multiplication on `ℚ` does not satisfy `IsFourAlgMul`. -/
theorem not_isFourAlgMul_mulBilin_rat : ¬ IsFourAlgMul (mulBilin ℚ ℚ) := fun h ↦
  not_isFourAlgebra_rat ((isFourAlgebra_congr (bilinAlgMulBilinEquiv ℚ ℚ)).mp
    ((isFourAlgebra_bilinAlg_iff (mulBilin ℚ ℚ)).mpr h))

end Examples

end FourAlgebra
