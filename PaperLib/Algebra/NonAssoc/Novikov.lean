module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Lie.OfAssociative

/-!
# Novikov Algebras, Operator Commutators, Unital Rigidity, and Gel'fand–Dorfman Constructions

This module develops left and right Novikov rings and `R`-algebras over arbitrary commutative
rings without characteristic or unitality hypotheses:

1. **Left and right Novikov rings and algebras** (`LeftNovikovRing`, `LeftNovikovAlgebra`,
   `RightNovikovRing`, `RightNovikovAlgebra`): left pre-Lie rings satisfying right-commutativity
   `(x * y) * z = (x * z) * y`, their `R`-bilinear algebra counterparts, dual right Novikov
   structures satisfying `x * (y * z) = y * (x * z)`, direct-product instances on `A × B`, and
   inheritance by `NonUnitalSubring` and `NonUnitalSubalgebra`.
2. **Opposite duality, commutative bridges, and multiplication operators**: opposite-ring
   bijection between left and right Novikov structures on `Aᵐᵒᵖ`, `abbrev` bridges from
   `NonUnitalCommRing`, `CommRing`, and commutative `Algebra R A`, pairwise commutativity of right
   multiplications, left-multiplication Lie representation, mixed operator commutator identities
   `⁅L_x, R_y⁆ = R_{x * y} - R_x ∘ R_y = R_{x * y} - R_y ∘ R_x` in `AddMonoid.End A` and
   `Module.End R A`, and the associator-commutator law `associator x z y - associator x y z =
   x * ⁅y, z⁆`.
3. **Zelmanov's unital rigidity theorem** (`LeftNovikovRing.commRingOfLeftId`,
   `RightNovikovRing.commRingOfRightId`): any left Novikov ring admitting a left identity `e`
   (`∀ x, e * x = x`), and dually any right Novikov ring admitting a right identity, is both
   commutative and associative, assembling into a `CommRing`.
4. **Gel'fand–Dorfman–Filipov differential construction** (`GelfandDorfman D c`): on any
   commutative `R`-algebra `A` with `D : Derivation R A A` and translation scalar `c : A`, the
   deformed product `x * y = x * D y + c * x * y` has associator `-x * y * (D (D z) + D (c * z))`,
   forming a `LeftNovikovAlgebra R`, with `c`-independent Wronskian Lie bracket isomorphic to
   `GelfandDorfman D 0` (`GelfandDorfman.wronskianLieEquiv`) and functoriality under intertwining
   algebra homomorphisms (`GelfandDorfman.map`).
5. **Witt-type polynomial models and pre-Lie separation**: univariate polynomial Witt multiplication
   and Lie bracket formulas on `GelfandDorfman (Polynomial.derivative' (R := R)) 0`, a
   characteristic-free noncommutative and nonassociative bivariate polynomial left Novikov algebra
   `GelfandDorfman.bivariateSepDerivation R`, and the `2 × 2` matrix separation witness over any
   nontrivial commutative ring.

## Main declarations

- `LeftNovikovRing`, `LeftNovikovAlgebra`, `RightNovikovRing`, `RightNovikovAlgebra`,
  `NonUnitalCommRing.instLeftNovikovRing`, `NonUnitalCommRing.instRightNovikovRing`,
  `CommRing.instLeftNovikovRing`, `CommRing.instRightNovikovRing`, `Algebra.instLeftNovikovAlgebra`,
  `Algebra.instRightNovikovAlgebra`.
- `LeftNovikovRing.mulRight_commute`, `LeftNovikovRing.lie_mulRight_mulRight`,
  `LeftNovikovRing.lie_mulLeft_mulLeft`, `LeftNovikovRing.lie_mulLeft_mulRight`,
  `LeftNovikovRing.lie_mulLeft_mulRight'`, `LeftNovikovRing.associator_swap_right_sub`,
  `LeftNovikovRing.associator_swap_right_of_comm`, `LeftNovikovAlgebra.mulRight_commute`,
  `LeftNovikovAlgebra.lie_mulRight_mulRight`, `LeftNovikovAlgebra.lie_mulLeft_mulLeft`,
  `LeftNovikovAlgebra.lie_mulLeft_mulRight`, `LeftNovikovAlgebra.lie_mulLeft_mulRight'`.
- `LeftNovikovRing.mul_comm_of_left_id`, `LeftNovikovRing.mul_right_id_of_left_id`,
  `LeftNovikovRing.mul_assoc_of_left_id`, `LeftNovikovRing.commRingOfLeftId`,
  `RightNovikovRing.mul_comm_of_right_id`, `RightNovikovRing.mul_left_id_of_right_id`,
  `RightNovikovRing.mul_assoc_of_right_id`, `RightNovikovRing.commRingOfRightId`.
- `GelfandDorfman`, `GelfandDorfman.ofGelfandDorfman`, `GelfandDorfman.toGelfandDorfman`,
  `GelfandDorfman.toGelfandDorfman_associator`, `GelfandDorfman.toGelfandDorfman_lie`,
  `GelfandDorfman.wronskianLieEquiv`, `GelfandDorfman.map`.
- `GelfandDorfman.witt_mul_X_pow_succ`, `GelfandDorfman.witt_lie_X_pow_succ`,
  `GelfandDorfman.bivariateSepDerivation`, `GelfandDorfman.exists_mul_ne_comm_bivariateSep`,
  `GelfandDorfman.exists_mul_assoc_ne_bivariateSep`, `Matrix.exists_mul_right_comm_ne_fin_two`,
  `Matrix.not_exists_leftNovikovRing_fin_two`.

## References

* Ivan Kaygorodov, *On The Kantor Product*, arXiv:1506.00736 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Left and right Novikov rings and algebras -/

/-- A *left Novikov ring* is a left pre-Lie ring (`associator x y z = associator y x z`) whose
multiplication satisfies right-commutativity `(x * y) * z = (x * z) * y`. -/
@[ext]
class LeftNovikovRing (A : Type*) extends LeftPreLieRing A where
  /-- Right-commutativity of multiplication `(x * y) * z = (x * z) * y` in a left Novikov ring. -/
  mul_right_comm' (x y z : A) : (x * y) * z = (x * z) * y

/-- A *right Novikov ring* is a right pre-Lie ring (`associator x y z = associator x z y`) whose
multiplication satisfies left-commutativity `x * (y * z) = y * (x * z)`. -/
@[ext]
class RightNovikovRing (A : Type*) extends RightPreLieRing A where
  /-- Left-commutativity of multiplication `x * (y * z) = y * (x * z)` in a right Novikov ring. -/
  mul_left_comm' (x y z : A) : x * (y * z) = y * (x * z)

/-- A *left Novikov `R`-algebra* over a commutative ring `R` is a left Novikov ring carrying an
`R`-bilinear scalar action. -/
@[ext]
class LeftNovikovAlgebra (R A : Type*) [CommRing R] [LeftNovikovRing A]
    extends LeftPreLieAlgebra R A

/-- A *right Novikov `R`-algebra* over a commutative ring `R` is a right Novikov ring carrying an
`R`-bilinear scalar action. -/
@[ext]
class RightNovikovAlgebra (R A : Type*) [CommRing R] [RightNovikovRing A]
    extends RightPreLieAlgebra R A

namespace LeftNovikovRing

section Basic
variable {A : Type*} [LeftNovikovRing A]

/-- Right multiplication operators commute in a left Novikov ring: `(x * y) * z = (x * z) * y`. -/
theorem mul_right_comm (x y z : A) : (x * y) * z = (x * z) * y :=
  LeftNovikovRing.mul_right_comm' x y z

/-- Every left Novikov ring is canonically a left Novikov `ℤ`-algebra. -/
instance instLeftNovikovAlgebraInt : LeftNovikovAlgebra ℤ A where
  smul_assoc n x y := (AddMonoidHom.mulRight y).map_zsmul n x
  smul_comm n x y := ((AddMonoidHom.mulLeft x).map_zsmul n y).symm

/-- Opposite duality: `Aᵐᵒᵖ` of a left Novikov ring `A` is a right Novikov ring. -/
instance instRightNovikovRingMulOpposite : RightNovikovRing Aᵐᵒᵖ where
  mul_left_comm' x y z := MulOpposite.unop_injective <|
    mul_right_comm (MulOpposite.unop z) (MulOpposite.unop y) (MulOpposite.unop x)

/-- Restriction of a left Novikov ring structure to a `NonUnitalSubring`. -/
instance instNonUnitalSubring (S : NonUnitalSubring A) : LeftNovikovRing S where
  assoc_symm' x y z := Subtype.ext <| LeftPreLieRing.assoc_symm (x : A) (y : A) (z : A)
  mul_right_comm' x y z := Subtype.ext <| mul_right_comm (x : A) (y : A) (z : A)
end Basic

section Prod
variable {A B : Type*}

/-- Direct product of two left pre-Lie rings is a left pre-Lie ring. -/
instance instLeftPreLieRingProd [LeftPreLieRing A] [LeftPreLieRing B] :
    LeftPreLieRing (A × B) where
  assoc_symm' x y z := Prod.ext (LeftPreLieRing.assoc_symm x.1 y.1 z.1)
    (LeftPreLieRing.assoc_symm x.2 y.2 z.2)

/-- Direct product of two left Novikov rings is a left Novikov ring. -/
instance instProd [LeftNovikovRing A] [LeftNovikovRing B] : LeftNovikovRing (A × B) where
  mul_right_comm' x y z := Prod.ext (mul_right_comm x.1 y.1 z.1) (mul_right_comm x.2 y.2 z.2)
end Prod

section Subalgebra
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [Module R A]

/-- Restriction of a left Novikov ring structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : LeftNovikovRing S where
  assoc_symm' x y z := Subtype.ext <| LeftPreLieRing.assoc_symm (x : A) (y : A) (z : A)
  mul_right_comm' x y z := Subtype.ext <| mul_right_comm (x : A) (y : A) (z : A)
end Subalgebra

end LeftNovikovRing

namespace RightNovikovRing

section Basic
variable {A : Type*} [RightNovikovRing A]

/-- Left multiplication operators commute in a right Novikov ring: `x * (y * z) = y * (x * z)`. -/
theorem mul_left_comm (x y z : A) : x * (y * z) = y * (x * z) :=
  RightNovikovRing.mul_left_comm' x y z

/-- Every right Novikov ring is canonically a right Novikov `ℤ`-algebra. -/
instance instRightNovikovAlgebraInt : RightNovikovAlgebra ℤ A where
  smul_assoc n x y := (AddMonoidHom.mulRight y).map_zsmul n x
  smul_comm n x y := ((AddMonoidHom.mulLeft x).map_zsmul n y).symm

/-- Opposite duality: `Aᵐᵒᵖ` of a right Novikov ring `A` is a left Novikov ring. -/
instance instLeftNovikovRingMulOpposite : LeftNovikovRing Aᵐᵒᵖ where
  mul_right_comm' x y z := MulOpposite.unop_injective <|
    mul_left_comm (MulOpposite.unop z) (MulOpposite.unop y) (MulOpposite.unop x)

/-- Restriction of a right Novikov ring structure to a `NonUnitalSubring`. -/
instance instNonUnitalSubring (S : NonUnitalSubring A) : RightNovikovRing S where
  assoc_symm' x y z := Subtype.ext <| RightPreLieRing.assoc_symm (x : A) (y : A) (z : A)
  mul_left_comm' x y z := Subtype.ext <| mul_left_comm (x : A) (y : A) (z : A)
end Basic

section Prod
variable {A B : Type*}

/-- Direct product of two right pre-Lie rings is a right pre-Lie ring. -/
instance instRightPreLieRingProd [RightPreLieRing A] [RightPreLieRing B] :
    RightPreLieRing (A × B) where
  assoc_symm' x y z := Prod.ext (RightPreLieRing.assoc_symm x.1 y.1 z.1)
    (RightPreLieRing.assoc_symm x.2 y.2 z.2)

/-- Direct product of two right Novikov rings is a right Novikov ring. -/
instance instProd [RightNovikovRing A] [RightNovikovRing B] : RightNovikovRing (A × B) where
  mul_left_comm' x y z := Prod.ext (mul_left_comm x.1 y.1 z.1) (mul_left_comm x.2 y.2 z.2)
end Prod

section Subalgebra
variable {R A : Type*} [CommRing R] [RightNovikovRing A] [Module R A]

/-- Restriction of a right Novikov ring structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : RightNovikovRing S where
  assoc_symm' x y z := Subtype.ext <| RightPreLieRing.assoc_symm (x : A) (y : A) (z : A)
  mul_left_comm' x y z := Subtype.ext <| mul_left_comm (x : A) (y : A) (z : A)
end Subalgebra

end RightNovikovRing

namespace LeftNovikovAlgebra

section Opposite
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- Opposite duality: `Aᵐᵒᵖ` of a left Novikov `R`-algebra is a right Novikov `R`-algebra. -/
instance instRightNovikovAlgebraMulOpposite : RightNovikovAlgebra R Aᵐᵒᵖ where

/-- Restriction of a left Novikov `R`-algebra structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : LeftNovikovAlgebra R S where
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm
end Opposite

section Prod
variable {R A B : Type*} [CommRing R]

/-- Direct product of two left pre-Lie `R`-algebras is a left pre-Lie `R`-algebra. -/
instance instLeftPreLieAlgebraProd [LeftPreLieRing A] [LeftPreLieRing B]
    [LeftPreLieAlgebra R A] [LeftPreLieAlgebra R B] : LeftPreLieAlgebra R (A × B) where
  smul_assoc r x y := Prod.ext (smul_mul_assoc r x.1 y.1) (smul_mul_assoc r x.2 y.2)
  smul_comm r x y := Prod.ext (mul_smul_comm r x.1 y.1).symm (mul_smul_comm r x.2 y.2).symm

/-- Direct product of two left Novikov `R`-algebras is a left Novikov `R`-algebra. -/
instance instProd [LeftNovikovRing A] [LeftNovikovRing B]
    [LeftNovikovAlgebra R A] [LeftNovikovAlgebra R B] : LeftNovikovAlgebra R (A × B) where
end Prod

end LeftNovikovAlgebra

namespace RightNovikovAlgebra

section Opposite
variable {R A : Type*} [CommRing R] [RightNovikovRing A] [RightNovikovAlgebra R A]

/-- Opposite duality: `Aᵐᵒᵖ` of a right Novikov `R`-algebra is a left Novikov `R`-algebra. -/
instance instLeftNovikovAlgebraMulOpposite : LeftNovikovAlgebra R Aᵐᵒᵖ where

/-- Restriction of a right Novikov `R`-algebra structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : RightNovikovAlgebra R S where
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm
end Opposite

section Prod
variable {R A B : Type*} [CommRing R]

/-- Direct product of two right pre-Lie `R`-algebras is a right pre-Lie `R`-algebra. -/
instance instRightPreLieAlgebraProd [RightPreLieRing A] [RightPreLieRing B]
    [RightPreLieAlgebra R A] [RightPreLieAlgebra R B] : RightPreLieAlgebra R (A × B) where
  smul_assoc r x y := Prod.ext (smul_mul_assoc r x.1 y.1) (smul_mul_assoc r x.2 y.2)
  smul_comm r x y := Prod.ext (mul_smul_comm r x.1 y.1).symm (mul_smul_comm r x.2 y.2).symm

/-- Direct product of two right Novikov `R`-algebras is a right Novikov `R`-algebra. -/
instance instProd [RightNovikovRing A] [RightNovikovRing B]
    [RightNovikovAlgebra R A] [RightNovikovAlgebra R B] : RightNovikovAlgebra R (A × B) where
end Prod

end RightNovikovAlgebra

/-! ### 2. Commutative associative bridges and multiplication operator identities -/

namespace NonUnitalCommRing
variable {A : Type*} [NonUnitalCommRing A]

/-- Every non-unital commutative associative ring is a left Novikov ring.
See note [reducible non-instances]. -/
abbrev instLeftNovikovRing : LeftNovikovRing A where
  assoc_symm' x y z := by simp
  mul_right_comm' x y z := mul_right_comm x y z

/-- Every non-unital commutative associative ring is a right Novikov ring.
See note [reducible non-instances]. -/
abbrev instRightNovikovRing : RightNovikovRing A where
  assoc_symm' x y z := by simp
  mul_left_comm' x y z := mul_left_comm x y z
end NonUnitalCommRing

namespace CommRing
variable {A : Type*} [CommRing A]

/-- Every commutative associative ring is a left Novikov ring.
See note [reducible non-instances]. -/
abbrev instLeftNovikovRing : LeftNovikovRing A := NonUnitalCommRing.instLeftNovikovRing

/-- Every commutative associative ring is a right Novikov ring.
See note [reducible non-instances]. -/
abbrev instRightNovikovRing : RightNovikovRing A := NonUnitalCommRing.instRightNovikovRing
end CommRing

namespace Algebra
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Left
attribute [local instance] CommRing.instLeftNovikovRing

/-- Every commutative associative `R`-algebra is a left Novikov `R`-algebra.
See note [reducible non-instances]. -/
abbrev instLeftNovikovAlgebra : LeftNovikovAlgebra R A where
  smul_comm := by simp
end Left

section Right
attribute [local instance] CommRing.instRightNovikovRing

/-- Every commutative associative `R`-algebra is a right Novikov `R`-algebra.
See note [reducible non-instances]. -/
abbrev instRightNovikovAlgebra : RightNovikovAlgebra R A where
  smul_comm := by simp
end Right
end Algebra

namespace LeftNovikovRing

section Operators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [LeftNovikovRing A]

/-- In a left Novikov ring, right multiplication endomorphisms in `AddMonoid.End A` commute. -/
theorem mulRight_commute (y z : A) :
    Commute (AddMonoid.End.mulRight y) (AddMonoid.End.mulRight z) :=
  AddMonoidHom.ext fun x ↦ mul_right_comm x z y

/-- In a left Novikov ring, the commutator of any two right multiplication endomorphisms in
`AddMonoid.End A` vanishes. -/
@[simp, grind =] theorem lie_mulRight_mulRight (y z : A) :
    ⁅AddMonoid.End.mulRight y, AddMonoid.End.mulRight z⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, (mulRight_commute y z).eq, sub_self]

/-- In a left Novikov ring, left multiplication preserves the commutator bracket in
`AddMonoid.End A`. -/
theorem lie_mulLeft_mulLeft (x y : A) :
    ⁅AddMonoid.End.mulLeft x, AddMonoid.End.mulLeft y⁆ = AddMonoid.End.mulLeft ⁅x, y⁆ := by
  ext z; change x * (y * z) - y * (x * z) = (x * y - y * x) * z
  have h := LeftPreLieRing.assoc_symm x y z; simp only [associator_apply] at h; grind [sub_mul]

/-- Mixed commutator identity `⁅L_x, R_y⁆ = R_{x * y} - R_x * R_y` in `AddMonoid.End A`. -/
theorem lie_mulLeft_mulRight (x y : A) :
    ⁅AddMonoid.End.mulLeft x, AddMonoid.End.mulRight y⁆ =
      AddMonoid.End.mulRight (x * y) - AddMonoid.End.mulRight x * AddMonoid.End.mulRight y := by
  ext z; change x * (z * y) - (x * z) * y = z * (x * y) - (z * y) * x
  have h1 := LeftPreLieRing.assoc_symm x z y; have h2 := mul_right_comm z x y
  simp only [associator_apply] at h1; grind

/-- Second form of the mixed commutator identity `⁅L_x, R_y⁆ = R_{x * y} - R_y * R_x` in
`AddMonoid.End A`. -/
theorem lie_mulLeft_mulRight' (x y : A) :
    ⁅AddMonoid.End.mulLeft x, AddMonoid.End.mulRight y⁆ =
      AddMonoid.End.mulRight (x * y) - AddMonoid.End.mulRight y * AddMonoid.End.mulRight x := by
  rw [lie_mulLeft_mulRight, (mulRight_commute x y).eq]

/-- In a left Novikov ring, swapping the last two arguments of the associator yields left
multiplication by the commutator `⁅y, z⁆ = y * z - z * y`. -/
theorem associator_swap_right_sub (x y z : A) :
    associator x z y - associator x y z = x * ⁅y, z⁆ := by
  have h := mul_right_comm x z y; simp only [associator_apply, Ring.lie_def, mul_sub]; grind

/-- In a left Novikov ring, if `y` and `z` commute (`y * z = z * y`), then
`associator x y z = associator x z y`. -/
theorem associator_swap_right_of_comm {y z : A} (x : A) (hyz : y * z = z * y) :
    associator x y z = associator x z y := by
  have h := associator_swap_right_sub x y z
  rw [Ring.lie_def, hyz, sub_self, mul_zero, sub_eq_zero] at h; exact h.symm
end Operators

/-! ### 3. Zelmanov's unital rigidity theorem -/

section Zelmanov
variable {A : Type*} [LeftNovikovRing A]

/-- In a left Novikov ring admitting a left multiplicative identity `e` (`∀ x, e * x = x`),
multiplication is commutative. -/
theorem mul_comm_of_left_id {e : A} (he : ∀ x : A, e * x = x) (y z : A) : y * z = z * y := by
  calc
    y * z = (e * y) * z := by rw [he y]
    _ = (e * z) * y := mul_right_comm e y z
    _ = z * y := by rw [he z]

/-- In a left Novikov ring, any left multiplicative identity `e` is also a right identity. -/
theorem mul_right_id_of_left_id {e : A} (he : ∀ x : A, e * x = x) (x : A) : x * e = x := by
  rw [mul_comm_of_left_id he x e, he x]

/-- In a left Novikov ring admitting a left multiplicative identity `e`, multiplication is
associative. -/
theorem mul_assoc_of_left_id {e : A} (he : ∀ x : A, e * x = x) (x y z : A) :
    (x * y) * z = x * (y * z) := by
  calc
    (x * y) * z = (y * x) * z := by rw [mul_comm_of_left_id he x y]
    _ = (y * z) * x := mul_right_comm y x z
    _ = x * (y * z) := mul_comm_of_left_id he (y * z) x

/-- **Zelmanov's unital rigidity theorem (left Novikov form)**: a left Novikov ring `A` equipped
with a left multiplicative identity `e` (`∀ x, e * x = x`) is a unital commutative associative
ring with identity `1 = e`. -/
@[instance_reducible]
def commRingOfLeftId (e : A) (he : ∀ x : A, e * x = x) : CommRing A where
  __ := (inferInstance : NonUnitalNonAssocRing A)
  one := e
  mul_assoc := mul_assoc_of_left_id he
  one_mul := he
  mul_one := mul_right_id_of_left_id he
  mul_comm := mul_comm_of_left_id he
  natCast n := n • e
  natCast_zero := zero_nsmul e
  natCast_succ n := succ_nsmul e n
  intCast n := n • e
  intCast_ofNat n := natCast_zsmul e n
  intCast_negSucc n := negSucc_zsmul e n

/-- The underlying `NonUnitalNonAssocRing` of `LeftNovikovRing.commRingOfLeftId e he` agrees
definitionally with the ambient `NonUnitalNonAssocRing A`. -/
theorem commRingOfLeftId_toNonUnitalNonAssocRing (e : A) (he : ∀ x : A, e * x = x) :
    (commRingOfLeftId e he).toRing.toNonUnitalRing.toNonUnitalNonAssocRing =
      (inferInstance : NonUnitalNonAssocRing A) := rfl

/-- The multiplicative identity of `LeftNovikovRing.commRingOfLeftId e he` is `e`. -/
theorem commRingOfLeftId_one (e : A) (he : ∀ x : A, e * x = x) :
    @One.one A (commRingOfLeftId e he).toOne = e := rfl
end Zelmanov

end LeftNovikovRing

namespace LeftNovikovAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R : Type*) {A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- In a left Novikov `R`-algebra, right multiplication operators in `Module.End R A` commute. -/
theorem mulRight_commute (y z : A) :
    Commute (LinearMap.mulRight R y) (LinearMap.mulRight R z) :=
  LinearMap.ext fun x ↦ LeftNovikovRing.mul_right_comm x z y

/-- In a left Novikov `R`-algebra, the Lie commutator of any two right multiplication operators in
`Module.End R A` vanishes. -/
@[simp, grind =] theorem lie_mulRight_mulRight (y z : A) :
    ⁅LinearMap.mulRight R y, LinearMap.mulRight R z⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, (mulRight_commute R y z).eq, sub_self]

/-- In a left Novikov `R`-algebra, left multiplication preserves the Lie bracket in
`Module.End R A`. -/
theorem lie_mulLeft_mulLeft (x y : A) :
    ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ = LinearMap.mulLeft R ⁅x, y⁆ := by
  ext z; have h := LeftPreLieRing.assoc_symm x y z; simp only [associator_apply] at h
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Ring.lie_def, sub_mul]; grind

/-- Mixed commutator identity `⁅L_x, R_y⁆ = R_{x * y} - R_x ∘ₗ R_y` in `Module.End R A`. -/
theorem lie_mulLeft_mulRight (x y : A) :
    ⁅LinearMap.mulLeft R x, LinearMap.mulRight R y⁆ =
      LinearMap.mulRight R (x * y) - LinearMap.mulRight R x ∘ₗ LinearMap.mulRight R y := by
  ext z; have h1 := LeftPreLieRing.assoc_symm x z y; have h2 := LeftNovikovRing.mul_right_comm z x y
  simp only [associator_apply] at h1
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  grind

/-- Second form of the mixed commutator identity `⁅L_x, R_y⁆ = R_{x * y} - R_y ∘ₗ R_x` in
`Module.End R A`. -/
theorem lie_mulLeft_mulRight' (x y : A) :
    ⁅LinearMap.mulLeft R x, LinearMap.mulRight R y⁆ =
      LinearMap.mulRight R (x * y) - LinearMap.mulRight R y ∘ₗ LinearMap.mulRight R x := by
  rw [lie_mulLeft_mulRight, ← Module.End.mul_eq_comp, (mulRight_commute R x y).eq,
    Module.End.mul_eq_comp]
end LeftNovikovAlgebra

namespace RightNovikovRing

section Zelmanov
variable {A : Type*} [RightNovikovRing A]

/-- In a right Novikov ring admitting a right multiplicative identity `e` (`∀ x, x * e = x`),
multiplication is commutative. -/
theorem mul_comm_of_right_id {e : A} (he : ∀ x : A, x * e = x) (y z : A) : y * z = z * y := by
  have he' : ∀ x : Aᵐᵒᵖ, MulOpposite.op e * x = x := fun x ↦
    MulOpposite.unop_injective (he (MulOpposite.unop x))
  exact congrArg MulOpposite.unop
    (LeftNovikovRing.mul_comm_of_left_id he' (MulOpposite.op z) (MulOpposite.op y))

/-- In a right Novikov ring, any right multiplicative identity `e` is also a left identity. -/
theorem mul_left_id_of_right_id {e : A} (he : ∀ x : A, x * e = x) (x : A) : e * x = x := by
  rw [mul_comm_of_right_id he e x, he x]

/-- In a right Novikov ring admitting a right multiplicative identity `e`, multiplication is
associative. -/
theorem mul_assoc_of_right_id {e : A} (he : ∀ x : A, x * e = x) (x y z : A) :
    (x * y) * z = x * (y * z) := by
  have he' : ∀ w : Aᵐᵒᵖ, MulOpposite.op e * w = w := fun w ↦
    MulOpposite.unop_injective (he (MulOpposite.unop w))
  exact (congrArg MulOpposite.unop <|
    LeftNovikovRing.mul_assoc_of_left_id he'
      (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x)).symm

/-- **Zelmanov's unital rigidity theorem (right Novikov form)**: a right Novikov ring `A` equipped
with a right multiplicative identity `e` (`∀ x, x * e = x`) is a unital commutative associative
ring with identity `1 = e`. -/
@[instance_reducible]
def commRingOfRightId (e : A) (he : ∀ x : A, x * e = x) : CommRing A where
  __ := (inferInstance : NonUnitalNonAssocRing A)
  one := e
  mul_assoc := mul_assoc_of_right_id he
  one_mul := mul_left_id_of_right_id he
  mul_one := he
  mul_comm := mul_comm_of_right_id he
  natCast n := n • e
  natCast_zero := zero_nsmul e
  natCast_succ n := succ_nsmul e n
  intCast n := n • e
  intCast_ofNat n := natCast_zsmul e n
  intCast_negSucc n := negSucc_zsmul e n

/-- The underlying `NonUnitalNonAssocRing` of `RightNovikovRing.commRingOfRightId e he` agrees
definitionally with the ambient `NonUnitalNonAssocRing A`. -/
theorem commRingOfRightId_toNonUnitalNonAssocRing (e : A) (he : ∀ x : A, x * e = x) :
    (commRingOfRightId e he).toRing.toNonUnitalRing.toNonUnitalNonAssocRing =
      (inferInstance : NonUnitalNonAssocRing A) := rfl

/-- The multiplicative identity of `RightNovikovRing.commRingOfRightId e he` is `e`. -/
theorem commRingOfRightId_one (e : A) (he : ∀ x : A, x * e = x) :
    @One.one A (commRingOfRightId e he).toOne = e := rfl
end Zelmanov

end RightNovikovRing

/-! ### 4. Gel'fand–Dorfman–Filipov differential construction -/

/-- **Gel'fand–Dorfman–Filipov differential Novikov algebra** $\mathcal{N}(A, D, c)$ associated to
an `R`-linear derivation `D : Derivation R A A` on a commutative `R`-algebra `A` and a translation
element `c : A`, equipping `A` with the deformed binary product `x * y = x * D y + c * x * y`. -/
@[ext]
structure GelfandDorfman {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (c : A) where
  /-- Wraps an element of `A` into `GelfandDorfman D c`. -/
  raw ::
  /-- Underlying element of `A`. -/
  val : A

namespace GelfandDorfman

section Structure
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A} {c : A}

/-- Zero element of `GelfandDorfman D c`. -/
instance instZero : Zero (GelfandDorfman D c) := ⟨⟨0⟩⟩

/-- Inhabited instance on `GelfandDorfman D c` given by zero. -/
instance instInhabited : Inhabited (GelfandDorfman D c) := ⟨0⟩

/-- Addition on `GelfandDorfman D c` inherited from `A`. -/
instance instAdd : Add (GelfandDorfman D c) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `GelfandDorfman D c` inherited from `A`. -/
instance instNeg : Neg (GelfandDorfman D c) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `GelfandDorfman D c` inherited from `A`. -/
instance instSub : Sub (GelfandDorfman D c) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `GelfandDorfman D c` inherited from `A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (GelfandDorfman D c) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Deformed Gel'fand–Dorfman–Filipov multiplication `x * y = x * D y + c * x * y`. -/
instance instMul : Mul (GelfandDorfman D c) :=
  ⟨fun x y ↦ ⟨x.val * D y.val + c * x.val * y.val⟩⟩

/-- Underlying value of `0` in `GelfandDorfman D c`. -/
@[simp, grind =] theorem zero_val : (0 : GelfandDorfman D c).val = 0 := rfl

/-- Underlying value of a sum in `GelfandDorfman D c`. -/
@[simp, grind =] theorem add_val (x y : GelfandDorfman D c) : (x + y).val = x.val + y.val := rfl

/-- Underlying value of a negation in `GelfandDorfman D c`. -/
@[simp, grind =] theorem neg_val (x : GelfandDorfman D c) : (-x).val = -x.val := rfl

/-- Underlying value of a difference in `GelfandDorfman D c`. -/
@[simp, grind =] theorem sub_val (x y : GelfandDorfman D c) : (x - y).val = x.val - y.val := rfl

/-- Underlying value of a scalar multiple in `GelfandDorfman D c`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S A] (s : S) (x : GelfandDorfman D c) :
    (s • x).val = s • x.val := rfl

/-- Underlying value of a product in `GelfandDorfman D c`. -/
@[simp, grind =] theorem mul_val (x y : GelfandDorfman D c) :
    (x * y).val = x.val * D y.val + c * x.val * y.val := rfl

/-- Additive commutative group structure on `GelfandDorfman D c` inherited from `A`. -/
instance instAddCommGroup : AddCommGroup (GelfandDorfman D c) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ GelfandDorfman.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `GelfandDorfman D c` inherited from `A`. -/
instance instModule : Module R (GelfandDorfman D c) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ GelfandDorfman.ext) (fun _ _ ↦ rfl)

/-- `GelfandDorfman D c` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (GelfandDorfman D c) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg val h)⟩⟩

/-- Canonical `R`-linear equivalence wrapping `A` into `GelfandDorfman D c`. -/
def ofGelfandDorfman : A ≃ₗ[R] GelfandDorfman D c where
  toFun a := ⟨a⟩
  invFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `R`-linear equivalence unwrapping `GelfandDorfman D c` to `A`. -/
def toGelfandDorfman : GelfandDorfman D c ≃ₗ[R] A := ofGelfandDorfman.symm

/-- `toGelfandDorfman` is the inverse of `ofGelfandDorfman`. -/
theorem toGelfandDorfman_def :
    (toGelfandDorfman : GelfandDorfman D c ≃ₗ[R] A) = ofGelfandDorfman.symm := rfl

/-- Unwrapping after wrapping in `GelfandDorfman D c` is the identity. -/
@[simp, grind =] theorem toGelfandDorfman_ofGelfandDorfman (a : A) :
    toGelfandDorfman (ofGelfandDorfman (D := D) (c := c) a) = a := rfl

/-- Wrapping after unwrapping in `GelfandDorfman D c` is the identity. -/
@[simp, grind =] theorem ofGelfandDorfman_toGelfandDorfman (x : GelfandDorfman D c) :
    ofGelfandDorfman (toGelfandDorfman x) = x := rfl

/-- The inverse of `ofGelfandDorfman` is `toGelfandDorfman`. -/
@[simp] theorem ofGelfandDorfman_symm :
    (ofGelfandDorfman (D := D) (c := c)).symm = toGelfandDorfman := rfl

/-- The inverse of `toGelfandDorfman` is `ofGelfandDorfman`. -/
@[simp] theorem toGelfandDorfman_symm :
    (toGelfandDorfman (D := D) (c := c)).symm = ofGelfandDorfman := rfl

/-- Underlying `val` of a wrapped element `ofGelfandDorfman a`. -/
@[simp, grind =] theorem val_ofGelfandDorfman (a : A) :
    (ofGelfandDorfman (D := D) (c := c) a).val = a := rfl

/-- The field projection `val` agrees with `toGelfandDorfman`. -/
theorem val_eq_toGelfandDorfman (x : GelfandDorfman D c) : x.val = toGelfandDorfman x := rfl

/-- Evaluation of the Gel'fand–Dorfman–Filipov product in `A`. -/
@[simp, grind =] theorem toGelfandDorfman_mul (x y : GelfandDorfman D c) :
    toGelfandDorfman (x * y) =
      toGelfandDorfman x * D (toGelfandDorfman y) +
        c * toGelfandDorfman x * toGelfandDorfman y := rfl

/-- Evaluation of the Gel'fand–Dorfman–Filipov product on wrapped elements of `A`. -/
theorem ofGelfandDorfman_mul (a b : A) :
    (ofGelfandDorfman (D := D) (c := c) a) * (ofGelfandDorfman b) =
      ofGelfandDorfman (a * D b + c * a * b) := rfl

/-- Distributive non-unital nonassociative ring structure on `GelfandDorfman D c`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (GelfandDorfman D c) where
  __ := (inferInstance : AddCommGroup (GelfandDorfman D c))
  left_distrib x y z := GelfandDorfman.ext <| by simp only [mul_val, add_val, map_add]; ring
  right_distrib x y z := GelfandDorfman.ext <| by simp only [mul_val, add_val]; ring
  zero_mul x := GelfandDorfman.ext <| by simp
  mul_zero x := GelfandDorfman.ext <| by simp

/-- Explicit associator formula for `GelfandDorfman D c`:
`[x, y, z] = -x * y * (D (D z) + D (c * z))` in the underlying commutative `R`-algebra `A`. -/
theorem toGelfandDorfman_associator (x y z : GelfandDorfman D c) :
    toGelfandDorfman (associator x y z) =
      -(toGelfandDorfman x * toGelfandDorfman y *
        (D (D (toGelfandDorfman z)) + D (c * toGelfandDorfman z))) := by
  let a := toGelfandDorfman x; let b := toGelfandDorfman y; let w := toGelfandDorfman z
  change toGelfandDorfman ((x * y) * z - x * (y * z)) = -(a * b * (D (D w) + D (c * w)))
  rw [map_sub, toGelfandDorfman_mul, toGelfandDorfman_mul, toGelfandDorfman_mul,
    toGelfandDorfman_mul]
  change (a * D b + c * a * b) * D w + c * (a * D b + c * a * b) * w -
      (a * D (b * D w + c * b * w) + c * a * (b * D w + c * b * w)) =
    -(a * b * (D (D w) + D (c * w)))
  have h1 : D (b * D w) = b * D (D w) + D w * D b := by
    simpa only [smul_eq_mul] using D.leibniz b (D w)
  have h2 : c * b * w = (c * w) * b := by ring
  have h3 : D (c * b * w) = c * w * D b + b * D (c * w) := by
    rw [h2]; simpa only [smul_eq_mul] using D.leibniz (c * w) b
  rw [map_add, h1, h3]; ring

/-- **Gel'fand–Dorfman–Filipov theorem (ring structure)**: `GelfandDorfman D c` is a left Novikov
ring. -/
instance instLeftNovikovRing : LeftNovikovRing (GelfandDorfman D c) where
  assoc_symm' x y z := toGelfandDorfman.injective <| by
    rw [toGelfandDorfman_associator, toGelfandDorfman_associator,
      mul_comm (toGelfandDorfman x) (toGelfandDorfman y)]
  mul_right_comm' x y z := toGelfandDorfman.injective <| by simp only [toGelfandDorfman_mul]; ring

/-- **Gel'fand–Dorfman–Filipov theorem (`R`-algebra structure)**: `GelfandDorfman D c` is a left
Novikov `R`-algebra. -/
instance instLeftNovikovAlgebra : LeftNovikovAlgebra R (GelfandDorfman D c) where
  smul_assoc r x y := GelfandDorfman.ext <| by
    change (r • x.val) * D y.val + c * (r • x.val) * y.val =
      r • (x.val * D y.val + c * x.val * y.val)
    simp only [smul_add, smul_mul_assoc, mul_smul_comm]
  smul_comm r x y := GelfandDorfman.ext <| by
    change r • (x.val * D y.val + c * x.val * y.val) =
      x.val * D (r • y.val) + c * x.val * (r • y.val)
    simp only [Derivation.map_smul, smul_add, mul_smul_comm]

/-- Sub-adjacent Wronskian Lie bracket formula `[x, y]_{D, c} = x * D y - y * D x`, independent of
the translation parameter `c : A`. -/
@[simp, grind =] theorem toGelfandDorfman_lie (x y : GelfandDorfman D c) :
    toGelfandDorfman ⁅x, y⁆ =
      toGelfandDorfman x * D (toGelfandDorfman y) -
        toGelfandDorfman y * D (toGelfandDorfman x) := by
  change toGelfandDorfman (x * y - y * x) =
    toGelfandDorfman x * D (toGelfandDorfman y) - toGelfandDorfman y * D (toGelfandDorfman x)
  rw [map_sub, toGelfandDorfman_mul, toGelfandDorfman_mul]; ring
end Structure

section WronskianAndFunctoriality
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Explicit Lie `R`-algebra isomorphism between `GelfandDorfman D c` and `GelfandDorfman D 0`
acting as the identity on the underlying `R`-module `A`. -/
def wronskianLieEquiv (D : Derivation R A A) (c : A) :
    GelfandDorfman D c ≃ₗ⁅R⁆ GelfandDorfman D 0 where
  toFun x := ofGelfandDorfman (toGelfandDorfman x)
  invFun x := ofGelfandDorfman (toGelfandDorfman x)
  map_add' x y := by simp
  map_smul' r x := by simp
  map_lie' {x y} := toGelfandDorfman.injective <| by simp
  left_inv x := by simp
  right_inv x := by simp

/-- Pointwise evaluation of `GelfandDorfman.wronskianLieEquiv`. -/
@[simp, grind =] theorem wronskianLieEquiv_apply (D : Derivation R A A) (c : A)
    (x : GelfandDorfman D c) :
    wronskianLieEquiv D c x = ofGelfandDorfman (toGelfandDorfman x) := rfl

/-- Pointwise evaluation of the inverse of `GelfandDorfman.wronskianLieEquiv`. -/
@[simp, grind =] theorem wronskianLieEquiv_symm_apply (D : Derivation R A A) (c : A)
    (x : GelfandDorfman D 0) :
    (wronskianLieEquiv D c).symm x = ofGelfandDorfman (toGelfandDorfman x) := rfl

/-- At `c = 0`, `wronskianLieEquiv D 0` is the identity Lie equivalence. -/
@[simp] theorem wronskianLieEquiv_zero (D : Derivation R A A) :
    wronskianLieEquiv D 0 = LieEquiv.refl := by ext x; simp

/-- Functoriality of the Gel'fand–Dorfman–Filipov construction: an `R`-algebra homomorphism
`φ : A₁ →ₐ[R] A₂` intertwining derivations `∀ x, φ (D₁ x) = D₂ (φ x)` and mapping `φ c₁ = c₂`
induces a non-unital `R`-algebra homomorphism `GelfandDorfman D₁ c₁ →ₙₐ[R] GelfandDorfman D₂ c₂`. -/
def map {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
    {D₁ : Derivation R A₁ A₁} {D₂ : Derivation R A₂ A₂} {c₁ : A₁} {c₂ : A₂}
    (φ : A₁ →ₐ[R] A₂) (hD : ∀ x : A₁, φ (D₁ x) = D₂ (φ x)) (hc : φ c₁ = c₂) :
    GelfandDorfman D₁ c₁ →ₙₐ[R] GelfandDorfman D₂ c₂ where
  toFun x := ofGelfandDorfman (φ (toGelfandDorfman x))
  map_smul' r x := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := toGelfandDorfman.injective <| by
    simp only [toGelfandDorfman_ofGelfandDorfman, toGelfandDorfman_mul, map_add, map_mul, hD, hc]

/-- Pointwise evaluation of `GelfandDorfman.map`. -/
@[simp, grind =] theorem map_apply {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    [Algebra R A₁] [Algebra R A₂]
    {D₁ : Derivation R A₁ A₁} {D₂ : Derivation R A₂ A₂} {c₁ : A₁} {c₂ : A₂}
    (φ : A₁ →ₐ[R] A₂) (hD : ∀ x : A₁, φ (D₁ x) = D₂ (φ x)) (hc : φ c₁ = c₂)
    (x : GelfandDorfman D₁ c₁) :
    map φ hD hc x = ofGelfandDorfman (φ (toGelfandDorfman x)) := rfl

/-- `GelfandDorfman.map` sends the identity `R`-algebra homomorphism to `NonUnitalAlgHom.id`. -/
@[simp] theorem map_id (D : Derivation R A A) (c : A) :
    map (AlgHom.id R A) (fun _ ↦ rfl) (rfl : AlgHom.id R A c = c) =
      NonUnitalAlgHom.id R (GelfandDorfman D c) := NonUnitalAlgHom.ext fun _ ↦ rfl

/-- `GelfandDorfman.map` respects composition of intertwining `R`-algebra homomorphisms. -/
theorem map_comp {A₁ A₂ A₃ : Type*} [CommRing A₁] [CommRing A₂] [CommRing A₃]
    [Algebra R A₁] [Algebra R A₂] [Algebra R A₃]
    {D₁ : Derivation R A₁ A₁} {D₂ : Derivation R A₂ A₂} {D₃ : Derivation R A₃ A₃}
    {c₁ : A₁} {c₂ : A₂} {c₃ : A₃}
    (ψ : A₂ →ₐ[R] A₃) (φ : A₁ →ₐ[R] A₂)
    (hDψ : ∀ x : A₂, ψ (D₂ x) = D₃ (ψ x)) (hDφ : ∀ x : A₁, φ (D₁ x) = D₂ (φ x))
    (hcψ : ψ c₂ = c₃) (hcφ : φ c₁ = c₂) :
    (map ψ hDψ hcψ).comp (map φ hDφ hcφ) =
      map (ψ.comp φ) (fun x ↦ by rw [AlgHom.comp_apply, hDφ, hDψ, AlgHom.comp_apply])
        (by rw [AlgHom.comp_apply, hcφ, hcψ]) := by
  apply NonUnitalAlgHom.ext; intro x; simp
end WronskianAndFunctoriality

/-! ### 5. Witt-type polynomial models and pre-Lie separation -/

section WittModel
open Polynomial
variable {R : Type*} [CommRing R]

/-- On `GelfandDorfman (Polynomial.derivative' (R := R)) 0`, the Witt monomials `X ^ (m + 1)` and
`X ^ (n + 1)` multiply as `X ^ (m + 1) * X ^ (n + 1) = (n + 1) • X ^ (m + n + 1)`. -/
theorem witt_mul_X_pow_succ (m n : ℕ) :
    (ofGelfandDorfman (R := R) (D := Polynomial.derivative' (R := R)) (c := 0) (X ^ (m + 1))) *
      (ofGelfandDorfman (R := R) (X ^ (n + 1))) =
      (n + 1) • ofGelfandDorfman (R := R) (X ^ (m + n + 1)) := by
  apply toGelfandDorfman.injective
  rw [toGelfandDorfman_mul, map_nsmul, toGelfandDorfman_ofGelfandDorfman,
    toGelfandDorfman_ofGelfandDorfman, toGelfandDorfman_ofGelfandDorfman]
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X_pow_succ, zero_mul, add_zero,
    C_add, C_1, C_eq_natCast, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    (X : R[X]) ^ (m + 1) * (((n : R[X]) + 1) * X ^ n) =
        ((n : R[X]) + 1) * (X ^ (m + 1) * X ^ n) := by ring
    _ = ((n : R[X]) + 1) * X ^ (m + n + 1) := by
      rw [← pow_add, show m + 1 + n = m + n + 1 by omega]

/-- On `GelfandDorfman (Polynomial.derivative' (R := R)) 0`, the sub-adjacent Witt Lie bracket on
monomials `X ^ (m + 1)` and `X ^ (n + 1)` is `((n : ℤ) - (m : ℤ)) • X ^ (m + n + 1)`. -/
theorem witt_lie_X_pow_succ (m n : ℕ) :
    ⁅ofGelfandDorfman (R := R) (D := Polynomial.derivative' (R := R)) (c := 0) (X ^ (m + 1)),
      ofGelfandDorfman (R := R) (D := Polynomial.derivative' (R := R)) (c := 0) (X ^ (n + 1))⁆ =
      ((n : ℤ) - (m : ℤ)) •
        ofGelfandDorfman (R := R) (D := Polynomial.derivative' (R := R)) (c := 0)
          (X ^ (m + n + 1)) := by
  let u : GelfandDorfman (Polynomial.derivative' (R := R)) 0 :=
    ofGelfandDorfman (R := R) (X ^ (m + 1))
  let v : GelfandDorfman (Polynomial.derivative' (R := R)) 0 :=
    ofGelfandDorfman (R := R) (X ^ (n + 1))
  let w : GelfandDorfman (Polynomial.derivative' (R := R)) 0 :=
    ofGelfandDorfman (R := R) (X ^ (m + n + 1))
  change u * v - v * u = ((n : ℤ) - (m : ℤ)) • w
  have huv : u * v = (n + 1) • w := witt_mul_X_pow_succ m n
  have hvu : v * u = (m + 1) • w := by
    simpa only [Nat.add_comm n m] using witt_mul_X_pow_succ (R := R) n m
  rw [huv, hvu, ← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  have hsub : ((n + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
  rw [hsub]
end WittModel

section BivariateSeparation
variable (R : Type*) [CommRing R]

/-- The unique `R`-derivation `D` on `MvPolynomial (Fin 2) R` satisfying `D (X 0) = X 1` and
`D (X 1) = 1`. -/
noncomputable def bivariateSepDerivation :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  MvPolynomial.mkDerivation R ![MvPolynomial.X 1, 1]

/-- Explicit definition of `GelfandDorfman.bivariateSepDerivation`. -/
theorem bivariateSepDerivation_def :
    bivariateSepDerivation R = MvPolynomial.mkDerivation R ![MvPolynomial.X 1, 1] := rfl

/-- Evaluation of `GelfandDorfman.bivariateSepDerivation R` on the first indeterminate `X 0`. -/
@[simp, grind =] theorem bivariateSepDerivation_X_zero :
    bivariateSepDerivation R (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [bivariateSepDerivation]

/-- Evaluation of `GelfandDorfman.bivariateSepDerivation R` on the second indeterminate `X 1`. -/
@[simp, grind =] theorem bivariateSepDerivation_X_one :
    bivariateSepDerivation R (MvPolynomial.X 1) = 1 := by simp [bivariateSepDerivation]

section Nontrivial
variable {R} [Nontrivial R]

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), the Gel'fand–Dorfman
left Novikov `R`-algebra `GelfandDorfman (bivariateSepDerivation R) 0` is noncommutative. -/
theorem exists_mul_ne_comm_bivariateSep :
    ∃ x y : GelfandDorfman (bivariateSepDerivation R) 0, x * y ≠ y * x := by
  refine ⟨ofGelfandDorfman 1, ofGelfandDorfman (MvPolynomial.X 1), fun h ↦ ?_⟩
  have hval := congrArg toGelfandDorfman h
  simp only [toGelfandDorfman_mul, toGelfandDorfman_ofGelfandDorfman, bivariateSepDerivation_X_one,
    Derivation.map_one_eq_zero, mul_one, mul_zero, zero_mul, add_zero] at hval
  exact one_ne_zero hval

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), the Gel'fand–Dorfman
left Novikov `R`-algebra `GelfandDorfman (bivariateSepDerivation R) 0` is nonassociative. -/
theorem exists_mul_assoc_ne_bivariateSep :
    ∃ x y z : GelfandDorfman (bivariateSepDerivation R) 0, (x * y) * z ≠ x * (y * z) := by
  refine ⟨ofGelfandDorfman 1, ofGelfandDorfman 1, ofGelfandDorfman (MvPolynomial.X 0), fun h ↦ ?_⟩
  have hassoc :
      associator (ofGelfandDorfman (D := bivariateSepDerivation R) (c := 0) 1)
        (ofGelfandDorfman 1) (ofGelfandDorfman (MvPolynomial.X 0)) = 0 := sub_eq_zero.mpr h
  have hval := congrArg toGelfandDorfman hassoc
  rw [toGelfandDorfman_associator, map_zero] at hval
  simp only [toGelfandDorfman_ofGelfandDorfman, bivariateSepDerivation_X_zero,
    bivariateSepDerivation_X_one, zero_mul, map_zero, add_zero, mul_one, neg_eq_zero] at hval
  exact one_ne_zero hval
end Nontrivial
end BivariateSeparation

end GelfandDorfman

namespace Ring

/-- Every associative ring is a left pre-Lie ring.
See note [reducible non-instances]. -/
abbrev instLeftPreLieRing {A : Type*} [Ring A] : LeftPreLieRing A where
  assoc_symm' x y z := by simp

end Ring

namespace Algebra

section PreLie
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
attribute [local instance] Ring.instLeftPreLieRing

/-- Every associative `R`-algebra is a left pre-Lie `R`-algebra.
See note [reducible non-instances]. -/
abbrev instLeftPreLieAlgebra : LeftPreLieAlgebra R A where
  smul_comm := by simp
end PreLie

end Algebra

namespace Matrix

section PreLieSeparation
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, the associative matrix algebra
`Matrix (Fin 2) (Fin 2) R` fails right-commutativity `(x * y) * z = (x * z) * y`. -/
theorem exists_mul_right_comm_ne_fin_two :
    ∃ x y z : Matrix (Fin 2) (Fin 2) R, (x * y) * z ≠ (x * z) * y := by
  let e00 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨e00, e01, e10, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [e00, e01, e10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Over any nontrivial commutative ring `R`, no `LeftNovikovRing` structure on
`Matrix (Fin 2) (Fin 2) R` can extend its standard `NonUnitalNonAssocRing` structure. -/
theorem not_exists_leftNovikovRing_fin_two :
    ¬∃ inst : LeftNovikovRing (Matrix (Fin 2) (Fin 2) R),
      inst.toLeftPreLieRing.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (Matrix (Fin 2) (Fin 2) R)) := by
  rintro ⟨inst, hinst⟩
  obtain ⟨x, y, z, hne⟩ := exists_mul_right_comm_ne_fin_two (R := R)
  have hmul :
      @HMul.hMul _ _ _ (@instHMul _ inst.toLeftPreLieRing.toNonUnitalNonAssocRing.toMul) =
        @HMul.hMul _ _ _
          (@instHMul _ (inferInstance : NonUnitalNonAssocRing (Matrix (Fin 2) (Fin 2) R)).toMul) :=
    congrArg (fun r ↦ @HMul.hMul _ _ _ (@instHMul _ r.toMul)) hinst
  have hrc := @LeftNovikovRing.mul_right_comm _ inst x y z
  rw [hmul] at hrc
  exact hne hrc
end PreLieSeparation

end Matrix
