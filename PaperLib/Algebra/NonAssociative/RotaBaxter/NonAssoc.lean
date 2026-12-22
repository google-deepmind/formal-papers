/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import PaperLib.RingTheory.RotaBaxter.Basic

/-!
# Weighted Rota–Baxter Operators on Nonassociative Algebras

This module develops weighted Rota–Baxter operators on arbitrary nonassociative `R`-algebras
`[NonUnitalNonAssocRing A] [Module R A]` over a commutative ring `R`, without requiring
associativity of multiplication, factored onto the canonical carriers in
`PaperLib.RingTheory.RotaBaxter.Basic`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Predicates, bundled operators, and morphisms**: `NonAssocRotaBaxter.IsOperator`,
   `NonAssocRotaBaxter.Operator`, `NonAssocRotaBaxter.IsHom`, and `NonAssocRotaBaxter.Hom`
   (factored onto `IsRotaBaxterOperator`, `RotaBaxterOperator`, `IsRotaBaxterHom`, and
   `RotaBaxterHom`).
2. **Symmetries**: zero operator of arbitrary weight `w`, identity operator of weight `-1`, scalar
   scaling `c • P` of weight `c * w`, automorphism conjugation `ψ⁻¹ ∘ P ∘ ψ` of weight `w`, and
   affine conjugate `-w • id - P` (`NonAssocRotaBaxter.conjOp`, factored onto `RotaBaxter.conj`).
3. **Rota–Baxter twisted algebra `NonAssocRotaBaxter.TwistedMul w P`**: equipping `A` with the
   twisted product `x *_{P} y = P x * y + x * P y + w • (x * y)` via `RotaBaxter.Double w P`,
   showing that `TwistedMul w P` inherits a Jacobi–Jordan structure from `A` whenever
   `IsOperator w P`, and that `P` becomes a Rota–Baxter homomorphism from `TwistedMul w P` into
   `A`.

## Main definitions

- `NonAssocRotaBaxter.IsOperator`, `NonAssocRotaBaxter.Operator`: predicate and bundled structure
  for weighted Rota–Baxter operators on a nonassociative `R`-algebra.
- `NonAssocRotaBaxter.IsHom`, `NonAssocRotaBaxter.Hom`: predicate and bundled structure for
  morphisms of nonassociative Rota–Baxter `R`-algebras.
- `NonAssocRotaBaxter.conjOp`: affine conjugate operator `-w • id - P`.
- `NonAssocRotaBaxter.TwistedMul`, `NonAssocRotaBaxter.TwistedMul.ofBase`,
  `NonAssocRotaBaxter.TwistedMul.twistedEnd`, `NonAssocRotaBaxter.TwistedMul.toTargetLinearMap`:
  Rota–Baxter twisted product algebra and induced operators.

## Main results

- `NonAssocRotaBaxter.isOperator_def`, `NonAssocRotaBaxter.isOperator_iff`,
  `NonAssocRotaBaxter.IsOperator.map_mul_eq`, `NonAssocRotaBaxter.Operator.ext`,
  `NonAssocRotaBaxter.Operator.isOperator`, `NonAssocRotaBaxter.isHom_iff`,
  `NonAssocRotaBaxter.Hom.ext`: basic characterizations and extensionality.
- `NonAssocRotaBaxter.isOperator_zero`, `NonAssocRotaBaxter.isOperator_id`,
  `NonAssocRotaBaxter.IsOperator.smul`, `NonAssocRotaBaxter.IsOperator.conjEquiv`,
  `NonAssocRotaBaxter.isOperator_conjOp`: elementary symmetries of weighted Rota–Baxter operators.
- `NonAssocRotaBaxter.TwistedMul.isJacobiJordan`,
  `NonAssocRotaBaxter.TwistedMul.isOperator_twistedEnd`,
  `NonAssocRotaBaxter.TwistedMul.isHom_toTarget`: Jacobi–Jordan inheritance and twisted morphism
  theorem.

## References

- L. Guo, *An Introduction to Rota–Baxter Algebra*, Surveys of Modern Mathematics, International
  Press, Somerville, MA, 2012, ISBN 978-1-57146-253-4.
- K. Ebrahimi-Fard, *Loday-type algebras and the Rota–Baxter relation*, Letters in Mathematical
  Physics **61** (2002), 139–147, `doi:10.1023/a:1020712215075`.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  Academic Press, New York, 1966.
* Jules Anitchéou, Sylvain Attan, *Representations of weighted Rota-Baxter Jacobi-Jordan
  algebras*, arXiv:2508.09394 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NonAssocRotaBaxter

section Predicates

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- An `R`-linear endomorphism `P : A →ₗ[R] A` of a nonassociative `R`-algebra `A` is a
*Rota–Baxter operator of weight `w`* if `P x * P y = P (P x * y + x * P y + w • (x * y))`,
factored onto `IsRotaBaxterOperator`. -/
@[expose] def IsOperator (w : R) (P : A →ₗ[R] A) : Prop :=
  IsRotaBaxterOperator w P

/-- Characterizing equivalence for `NonAssocRotaBaxter.IsOperator`. -/
theorem isOperator_def (w : R) (P : A →ₗ[R] A) :
    IsOperator w P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  Iff.rfl

/-- Characterization of `NonAssocRotaBaxter.IsOperator`. -/
theorem isOperator_iff (w : R) (P : A →ₗ[R] A) :
    IsOperator w P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  Iff.rfl

/-- Evaluation of the Rota–Baxter identity for `IsOperator w P`. -/
theorem IsOperator.map_mul_eq {w : R} {P : A →ₗ[R] A} (hP : IsOperator w P) (x y : A) :
    P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  hP x y

end Predicates

/-- A bundled Rota–Baxter operator of weight `w` on a nonassociative `R`-algebra `A`, factored onto
`RotaBaxterOperator`. -/
abbrev Operator (R : Type*) (w : R) (A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : Type _ :=
  RotaBaxterOperator w A

section OperatorAPI

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Non-instance `FunLike` compatibility alias for `NonAssocRotaBaxter.Operator`. -/
@[expose, instance_reducible] def instFunLikeOperator {w : R} : FunLike (Operator R w A) A A :=
  RotaBaxterOperator.instFunLike

/-- Non-instance `LinearMapClass` compatibility alias for `NonAssocRotaBaxter.Operator`. -/
theorem instLinearMapClassOperator {w : R} :
    LinearMapClass (Operator R w A) R A A :=
  RotaBaxterOperator.instLinearMapClass

/-- Underlying `R`-linear endomorphism of `NonAssocRotaBaxter.Operator`. -/
@[expose] def Operator.toLinearMap {R : Type*} {w : R} {A : Type*}
    [CommRing R] [NonUnitalNonAssocRing A] [Module R A] (P : Operator R w A) : A →ₗ[R] A :=
  RotaBaxterOperator.toLinearMap P

/-- Rota–Baxter identity field accessor for `NonAssocRotaBaxter.Operator`. -/
theorem Operator.map_mul_op' {R : Type*} {w : R} {A : Type*}
    [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (P : Operator R w A) (x y : A) :
    P.toFun x * P.toFun y = P.toFun (P.toFun x * y + x * P.toFun y + w • (x * y)) :=
  RotaBaxterOperator.map_mul_map' P x y

/-- Extensionality for `NonAssocRotaBaxter.Operator`. -/
theorem Operator.ext {w : R} {P Q : Operator R w A} (h : ∀ x : A, P x = Q x) : P = Q :=
  RotaBaxterOperator.ext h

/-- Pointwise extensionality equivalence for `NonAssocRotaBaxter.Operator`. -/
theorem Operator.ext_iff {w : R} {P Q : Operator R w A} :
    P = Q ↔ ∀ x : A, P x = Q x :=
  DFunLike.ext_iff

/-- Pointwise evaluation of the underlying linear map of `NonAssocRotaBaxter.Operator`. -/
@[simp, grind =]
theorem Operator.toLinearMap_apply {w : R} (P : Operator R w A) (x : A) :
    P.toLinearMap x = P x :=
  RotaBaxterOperator.toLinearMap_apply P x

/-- The underlying linear endomorphism of a bundled `Operator` satisfies `IsOperator`. -/
theorem Operator.isOperator {w : R} (P : Operator R w A) : IsOperator w P.toLinearMap :=
  P.isRotaBaxterOperator

end OperatorAPI

section HomPredicates

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Predicate that an `R`-linear map `f : A →ₗ[R] B` is a morphism of Rota–Baxter algebras
`(A, P) → (B, Q)`, factored onto `IsRotaBaxterHom`. -/
@[expose] def IsHom (P : A →ₗ[R] A) (Q : B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  IsRotaBaxterHom P Q f

/-- Characterization of `NonAssocRotaBaxter.IsHom`. -/
theorem isHom_iff (P : A →ₗ[R] A) (Q : B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsHom P Q f ↔ (∀ x y : A, f (x * y) = f x * f y) ∧ ∀ x : A, f (P x) = Q (f x) :=
  Iff.rfl

end HomPredicates

/-- A bundled morphism of nonassociative Rota–Baxter `R`-algebras `(A, P) → (B, Q)`, factored
onto `RotaBaxterHom`. -/
abbrev Hom {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] (P : A →ₗ[R] A) (Q : B →ₗ[R] B) : Type _ :=
  RotaBaxterHom P Q

section HomAPI

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Non-instance `FunLike` compatibility alias for `NonAssocRotaBaxter.Hom`. -/
@[expose, instance_reducible] def instFunLikeHom {P : A →ₗ[R] A} {Q : B →ₗ[R] B} :
    FunLike (Hom P Q) A B :=
  RotaBaxterHom.instFunLike

/-- Non-instance `LinearMapClass` compatibility alias for `NonAssocRotaBaxter.Hom`. -/
theorem instLinearMapClassHom {P : A →ₗ[R] A} {Q : B →ₗ[R] B} :
    LinearMapClass (Hom P Q) R A B :=
  RotaBaxterHom.instLinearMapClass

/-- Non-instance `MulHomClass` compatibility alias for `NonAssocRotaBaxter.Hom`. -/
theorem instMulHomClassHom {P : A →ₗ[R] A} {Q : B →ₗ[R] B} :
    MulHomClass (Hom P Q) A B :=
  RotaBaxterHom.instMulHomClass

/-- Underlying `R`-linear map of `NonAssocRotaBaxter.Hom`. -/
@[expose] def Hom.toLinearMap {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [NonUnitalNonAssocRing B] [Module R B] {P : A →ₗ[R] A} {Q : B →ₗ[R] B}
    (f : Hom P Q) : A →ₗ[R] B :=
  RotaBaxterHom.toLinearMap f

/-- Multiplicativity accessor for `NonAssocRotaBaxter.Hom`. -/
theorem Hom.map_mul' {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] {P : A →ₗ[R] A} {Q : B →ₗ[R] B}
    (f : Hom P Q) (x y : A) : f.toFun (x * y) = f.toFun x * f.toFun y :=
  RotaBaxterHom.map_mul' f x y

/-- Operator-intertwining accessor for `NonAssocRotaBaxter.Hom`. -/
theorem Hom.map_op' {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] {P : A →ₗ[R] A} {Q : B →ₗ[R] B}
    (f : Hom P Q) (x : A) : f.toFun (P x) = Q (f.toFun x) :=
  RotaBaxterHom.map_op' f x

/-- Extensionality for `NonAssocRotaBaxter.Hom`. -/
theorem Hom.ext {P : A →ₗ[R] A} {Q : B →ₗ[R] B} {f g : Hom P Q} (h : ∀ x : A, f x = g x) :
    f = g :=
  RotaBaxterHom.ext h

/-- Pointwise extensionality equivalence for `NonAssocRotaBaxter.Hom`. -/
theorem Hom.ext_iff {P : A →ₗ[R] A} {Q : B →ₗ[R] B} {f g : Hom P Q} :
    f = g ↔ ∀ x : A, f x = g x :=
  DFunLike.ext_iff

end HomAPI

/-! ### 2. Symmetries of weighted Rota–Baxter operators -/

section Symmetries

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The zero map is a Rota–Baxter operator of arbitrary weight `w`. -/
theorem isOperator_zero (w : R) : IsOperator w (0 : A →ₗ[R] A) :=
  isRotaBaxterOperator_zero w

/-- The identity map on `A` is a Rota–Baxter operator of weight `-1`. -/
theorem isOperator_id : IsOperator (-1 : R) (LinearMap.id : A →ₗ[R] A) :=
  isRotaBaxterOperator_neg_one_of_idempotent_mul _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Scaling a `w`-weighted Rota–Baxter operator `P` by `c ∈ R` yields a `(c * w)`-weighted
Rota–Baxter operator `c • P`. -/
theorem IsOperator.smul [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {P : A →ₗ[R] A} (hP : IsOperator w P) (c : R) :
    IsOperator (c * w) (c • P) :=
  IsRotaBaxterOperator.smul hP c

/-- The affine conjugate operator `conjOp w P = -w • id - P`, factored onto `RotaBaxter.conj`. -/
def conjOp (w : R) (P : A →ₗ[R] A) : A →ₗ[R] A :=
  RotaBaxter.conj w P

/-- Pointwise evaluation of the affine conjugate operator `conjOp`. -/
@[simp, grind =]
theorem conjOp_apply (w : R) (P : A →ₗ[R] A) (x : A) :
    conjOp w P x = -w • x - P x := by
  rw [conjOp, RotaBaxter.conj_apply, neg_smul]

/-- If `P` is a `w`-weighted Rota–Baxter operator, then `-w • id - P` is also a `w`-weighted
Rota–Baxter operator. -/
theorem isOperator_conjOp [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {P : A →ₗ[R] A} (hP : IsOperator w P) :
    IsOperator w (conjOp w P) :=
  IsRotaBaxterOperator.conj hP

end Symmetries

section CommSymmetries

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]

/-- Conjugating a `w`-weighted Rota–Baxter operator `P` by an algebra automorphism `ψ` yields a
`w`-weighted Rota–Baxter operator `ψ⁻¹ ∘ P ∘ ψ`. -/
theorem IsOperator.conjEquiv
    {w : R} {P : A →ₗ[R] A} (hP : IsOperator w P) (ψ : JacobiJordanEquiv R A A) :
    IsOperator w (ψ.symm.toLinearEquiv.toLinearMap.comp
      (P.comp ψ.toLinearEquiv.toLinearMap)) := by
  intro x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  apply EquivLike.injective ψ
  have happly (z : A) : ψ (ψ.symm.toLinearEquiv z) = z := ψ.apply_symm_apply z
  have hcoe (z : A) : ψ.toLinearEquiv z = ψ z := rfl
  rw [map_mul, happly, happly, happly, hcoe, hcoe, hP (ψ x) (ψ y)]
  congr 1
  simp only [hcoe, map_add, map_mul, map_smul, happly]

end CommSymmetries

/-! ### 3. Rota–Baxter twisted algebra `A_P` -/

/-- Type synonym equipping `A` with the Rota–Baxter twisted product
`x *_{P} y = P x * y + x * P y + w • (x * y)`, factored onto `RotaBaxter.Double`. -/
@[expose] def TwistedMul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (w : R) (P : A →ₗ[R] A) : Type _ :=
  RotaBaxter.Double w P

namespace TwistedMul

section Basic

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

/-- Canonical equivalence between `A` and `TwistedMul w P`. -/
@[expose] def ofBase (w : R) (P : A →ₗ[R] A) : A ≃ TwistedMul w P :=
  RotaBaxter.Double.ofDouble w P

/-- Additive group structure on `TwistedMul w P` inherited from `RotaBaxter.Double`. -/
instance instAddCommGroup : AddCommGroup (TwistedMul w P) :=
  inferInstanceAs (AddCommGroup (RotaBaxter.Double w P))

/-- `R`-module structure on `TwistedMul w P` inherited from `RotaBaxter.Double`. -/
instance instModule : Module R (TwistedMul w P) :=
  inferInstanceAs (Module R (RotaBaxter.Double w P))

/-- The Rota–Baxter twisted product on `TwistedMul w P`. -/
instance instMul : Mul (TwistedMul w P) :=
  inferInstanceAs (Mul (RotaBaxter.Double w P))

/-- `(ofBase w P).symm` sends `0` to `0`. -/
@[simp, grind =]
theorem symm_zero : (ofBase w P).symm 0 = 0 :=
  rfl

/-- `(ofBase w P).symm` preserves addition. -/
@[simp, grind =]
theorem symm_add (x y : TwistedMul w P) :
    (ofBase w P).symm (x + y) = (ofBase w P).symm x + (ofBase w P).symm y :=
  rfl

/-- `(ofBase w P).symm` preserves scalar multiplication. -/
@[simp, grind =]
theorem symm_smul (r : R) (x : TwistedMul w P) :
    (ofBase w P).symm (r • x) = r • (ofBase w P).symm x :=
  rfl

/-- Evaluation formula for multiplication in `TwistedMul w P` under `(ofBase w P).symm`. -/
@[simp, grind =]
theorem symm_mul (x y : TwistedMul w P) :
    (ofBase w P).symm (x * y) =
      P ((ofBase w P).symm x) * (ofBase w P).symm y +
        (ofBase w P).symm x * P ((ofBase w P).symm y) +
        w • ((ofBase w P).symm x * (ofBase w P).symm y) :=
  rfl

/-- Distributive non-unital ring structure on `TwistedMul w P` inherited from
`RotaBaxter.Double`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (TwistedMul w P) :=
  inferInstanceAs (NonUnitalNonAssocRing (RotaBaxter.Double w P))

/-- Left scalar compatibility on `TwistedMul w P` inherited from `RotaBaxter.Double`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (TwistedMul w P) (TwistedMul w P) :=
  inferInstanceAs (IsScalarTower R (RotaBaxter.Double w P) (RotaBaxter.Double w P))

/-- Right scalar compatibility on `TwistedMul w P` inherited from `RotaBaxter.Double`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (TwistedMul w P) (TwistedMul w P) :=
  inferInstanceAs (SMulCommClass R (RotaBaxter.Double w P) (RotaBaxter.Double w P))

/-- The operator `P` viewed as an `R`-linear endomorphism of `TwistedMul w P`. -/
@[expose] def twistedEnd : TwistedMul w P →ₗ[R] TwistedMul w P :=
  RotaBaxter.Double.doubleEnd

/-- Applying `twistedEnd` under `(ofBase w P).symm` evaluates `P`. -/
@[simp, grind =]
theorem symm_twistedEnd (x : TwistedMul w P) :
    (ofBase w P).symm (twistedEnd (w := w) (P := P) x) = P ((ofBase w P).symm x) :=
  RotaBaxter.Double.symm_doubleEnd x

/-- The operator `P` viewed as an `R`-linear map `TwistedMul w P →ₗ[R] A`. -/
@[expose] def toTargetLinearMap : TwistedMul w P →ₗ[R] A :=
  RotaBaxter.Double.toTargetLinearMap

/-- Pointwise evaluation of `toTargetLinearMap`. -/
@[simp, grind =]
theorem toTargetLinearMap_apply (x : TwistedMul w P) :
    toTargetLinearMap (w := w) (P := P) x = P ((ofBase w P).symm x) :=
  RotaBaxter.Double.toTargetLinearMap_apply x

/-- `twistedEnd` is a `w`-weighted Rota–Baxter operator on `TwistedMul w P`. -/
theorem isOperator_twistedEnd (hP : IsOperator w P) :
    IsOperator w (twistedEnd (w := w) (P := P)) :=
  RotaBaxter.Double.isRotaBaxterOperator_doubleEnd hP

/-- `toTargetLinearMap` is a morphism of `w`-weighted Rota–Baxter algebras from
`TwistedMul w P` to `A`. -/
theorem isHom_toTarget (hP : IsOperator w P) :
    IsHom (twistedEnd (w := w) (P := P)) P (toTargetLinearMap (w := w) (P := P)) :=
  RotaBaxter.Double.isRotaBaxterHom_toTargetLinearMap hP

end Basic

section CommTwisted

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

/-- Commutative distributive non-unital ring structure on `TwistedMul w P` inherited from
`RotaBaxter.Double`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (TwistedMul w P) :=
  inferInstanceAs (NonUnitalNonAssocCommRing (RotaBaxter.Double w P))

private lemma jacobi_twisted_aux [IsJacobiJordan A] [IsScalarTower R A A]
    (hP : IsOperator w P) (a b c : A) :
    let m (u v : A) : A := P u * v + u * P v + w • (u * v)
    m (m a b) c + m (m b c) a + m (m c a) b = 0 := by
  intro m
  -- Step 1: Collapse `P (m u v)` to `P u * P v` via the Rota–Baxter identity.
  dsimp only [m]
  rw [← hP a b, ← hP b c, ← hP c a]
  -- Step 2: Group the expanded terms into seven cyclic Jacobiators in `A`.
  have hsum :
      ((P a * P b) * c + (P b * c) * P a + (c * P a) * P b) +
      ((P a * b) * P c + (b * P c) * P a + (P c * P a) * b) +
      ((a * P b) * P c + (P b * P c) * a + (P c * a) * P b) +
      w • ((a * b) * P c + (b * P c) * a + (P c * a) * b) +
      w • ((P a * b) * c + (b * c) * P a + (c * P a) * b) +
      w • ((a * P b) * c + (P b * c) * a + (c * a) * P b) +
      (w * w) • ((a * b) * c + (b * c) * a + (c * a) * b) = 0 := by
    rw [IsJacobiJordan.jacobi (P a) (P b) c, IsJacobiJordan.jacobi (P a) b (P c),
      IsJacobiJordan.jacobi a (P b) (P c), IsJacobiJordan.jacobi a b (P c),
      IsJacobiJordan.jacobi (P a) b c, IsJacobiJordan.jacobi a (P b) c,
      IsJacobiJordan.jacobi a b c]
    simp only [smul_zero, add_zero]
  simp only [add_mul, smul_mul_assoc, smul_add, smul_smul] at hsum ⊢
  rw [← hsum]
  abel

/-- If `A` is a Jacobi–Jordan algebra and `P` is a `w`-weighted Rota–Baxter operator on `A`,
then `TwistedMul w P` is a Jacobi–Jordan algebra. -/
theorem isJacobiJordan [IsJacobiJordan A] [IsScalarTower R A A]
    (hP : IsOperator w P) :
    IsJacobiJordan (TwistedMul w P) where
  jacobi x y z := (ofBase w P).symm.injective <| by
    simp only [symm_add, symm_mul, symm_zero]
    exact jacobi_twisted_aux hP ((ofBase w P).symm x) ((ofBase w P).symm y)
      ((ofBase w P).symm z)

end CommTwisted

end TwistedMul

end NonAssocRotaBaxter
