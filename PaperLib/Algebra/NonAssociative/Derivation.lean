/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Derivation Lie Algebras of Nonassociative Algebras

Compatibility interface aliasing the Lie algebra of `R`-linear derivations of a (not necessarily
unital or associative) nonassociative algebra `A` over a commutative ring `R` onto
`TauCeti.derivationLieAlgebra` from `TauCeti.Algebra.Lie.Derivation.Basic`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.NonAssocAlg.derivationLieAlgebra`: alias for `TauCeti.derivationLieAlgebra`, the Lie
  subalgebra `Der_R(A)` of `Module.End R A` consisting of `R`-linear endomorphisms satisfying
  `D (x * y) = D x * y + x * D y`.
- `PaperLib.NonAssocAlg.mem_derivationLieAlgebra`: membership characterization for
  `PaperLib.NonAssocAlg.derivationLieAlgebra`.
- `PaperLib.NonAssocAlg.derivationLieAlgebra.leibniz`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.ext`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.ext_iff`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.coe_bracket_apply`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.apply_one_eq_zero`: Leibniz rule, pointwise
  extensionality, commutator bracket evaluation, and annihilation of `1` in unital nonassociative
  algebras.

## References

- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  DOI `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.NonAssocAlg

universe u v

section DerivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `Der_R(A)` of `R`-linear derivations of a (not necessarily unital or
associative) ring `A`, realized as a Lie subalgebra of `Module.End R A` under the commutator
bracket. Aliases `TauCeti.derivationLieAlgebra`. -/
abbrev derivationLieAlgebra (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LieSubalgebra R (Module.End R A) :=
  TauCeti.derivationLieAlgebra R A

/-- Membership characterization for `PaperLib.NonAssocAlg.derivationLieAlgebra R A`. -/
theorem mem_derivationLieAlgebra {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {D : Module.End R A} :
    D ∈ derivationLieAlgebra R A ↔ ∀ x y : A, D (x * y) = D x * y + x * D y :=
  TauCeti.mem_derivationLieAlgebra

namespace derivationLieAlgebra

/-- Every derivation `D : derivationLieAlgebra R A` satisfies the Leibniz rule
`D (x * y) = D x * y + x * D y`. -/
theorem leibniz {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (D : derivationLieAlgebra R A) (x y : A) :
    (D : Module.End R A) (x * y) = (D : Module.End R A) x * y + x * (D : Module.End R A) y :=
  TauCeti.derivationLieAlgebra.leibniz D x y

/-- Pointwise extensionality for derivations in `PaperLib.NonAssocAlg.derivationLieAlgebra R A`. -/
theorem ext {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {D E : derivationLieAlgebra R A}
    (h : ∀ x : A, (D : Module.End R A) x = (E : Module.End R A) x) : D = E :=
  TauCeti.derivationLieAlgebra.ext h

/-- Pointwise extensionality characterization for derivations in
`PaperLib.NonAssocAlg.derivationLieAlgebra R A`. -/
theorem ext_iff {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {D E : derivationLieAlgebra R A} :
    D = E ↔ ∀ x : A, (D : Module.End R A) x = (E : Module.End R A) x :=
  TauCeti.derivationLieAlgebra.ext_iff

/-- Pointwise evaluation of the Lie bracket `⁅D, E⁆` in `derivationLieAlgebra R A`. -/
theorem coe_bracket_apply {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (D E : derivationLieAlgebra R A) (x : A) :
    ((⁅D, E⁆ : derivationLieAlgebra R A) : Module.End R A) x =
      (D : Module.End R A) ((E : Module.End R A) x) -
        (E : Module.End R A) ((D : Module.End R A) x) :=
  rfl

/-- Every `R`-linear derivation of a unital nonassociative algebra vanishes at `1`. -/
theorem apply_one_eq_zero {R : Type u} {A : Type v} [CommRing R] [NonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (D : derivationLieAlgebra R A) :
    (D : Module.End R A) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero D

end derivationLieAlgebra

end DerivationLieAlgebra

end PaperLib.NonAssocAlg

end
