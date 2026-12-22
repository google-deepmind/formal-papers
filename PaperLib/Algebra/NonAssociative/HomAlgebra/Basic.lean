module

public import PaperLib.Algebra.HomAlgebra.BilinearHomAlgebra
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.Tactic.Ring

/-!
# Hom-Algebras, Hom-Lie Algebras, Hom-Leibniz Algebras, and Multiplicativity

This module develops the foundational coordinate-free theory of Hom-algebras over arbitrary
commutative rings. A Hom-algebra structure on an `R`-module `A` consists of an `R`-bilinear
multiplication `B : A →ₗ[R] A →ₗ[R] A` together with a linear twisting endomorphism
`α : Module.End R A`. Within this framework we formalize skew-symmetric, alternating, Hom-Lie,
(left) Hom-Leibniz, and multiplicative Hom-algebras (factoring the underlying bilinear predicates
onto `HomAlgebra.IsSkewBilin`, `HomAlgebra.IsHomLie`, and `HomAlgebra.IsMultiplicative`), the
multiplicativity locus `multPairs`, bridges with classical `LieAlgebra` and `LeftLeibnizAlgebra`
structures at `α = LinearMap.id`, Yau twisting along Lie and left-Leibniz endomorphisms,
Hom-subalgebras, two-sided Hom-ideals, quotient Hom-algebras and the First Isomorphism Theorem,
bundled Hom-algebra morphisms and equivalences, and concrete non-vacuity and class-separation
witnesses.

## Main declarations

- `HomBracket.IsSkewSymmetric`, `HomBracket.IsAlternating`, `HomBracket.IsHomLie`,
  `HomBracket.IsHomLeibniz`, `HomBracket.IsMultiplicative`, `HomBracket.multPairs`: typeclass
  predicates and multiplicativity locus on `B : A →ₗ[R] A →ₗ[R] A` and `α : Module.End R A`,
  together with `_def`, `@[simp, grind =] _iff`, and `HomAlgebra.*` bridge characterizations.
- `HomBracket.IsHomLie.toIsHomLeibniz`, `HomBracket.isHomLie_iff_skew_and_hom_leibniz`,
  `HomBracket.isHomLie_iff_isSkewSymmetric_and_isHomLeibniz`: equivalence between Hom-Lie algebras
  and skew-symmetric Hom-Leibniz algebras.
- `HomBracket.lieBracketBil`, `HomBracket.isAlternating_lieBracketBil`,
  `HomBracket.isHomLie_lieBracketBil_id`, `HomBracket.isMultiplicative_lieBracketBil_id`,
  `HomBracket.isHomLeibniz_bracketBil_id`, `HomBracket.OfBracket`: bidirectional bridges between
  Hom-Lie / Hom-Leibniz algebras with identity twist and classical Lie / left Leibniz algebras.
- `HomBracket.yauTwistBracket`, `HomBracket.isHomLeibniz_yauTwistBracket`,
  `HomBracket.isMultiplicative_yauTwistBracket`, `HomBracket.lieYauTwistBracket`,
  `HomBracket.isAlternating_lieYauTwistBracket`, `HomBracket.isHomLie_lieYauTwistBracket`,
  `HomBracket.isMultiplicative_lieYauTwistBracket`: Yau twisting along algebra endomorphisms.
- `HomBracket.IsHomSubalgebra`, `HomBracket.restrictBracket`, `HomBracket.restrictTwist`,
  `HomBracket.IsTwoSidedHomIdeal`, `HomBracket.quotientBracket`, `HomBracket.quotientTwist`:
  Hom-subalgebras, two-sided Hom-ideals, quotient Hom-algebras, uniqueness, and inheritance.
- `HomBracket.Hom`, `HomBracket.Equiv`, `HomBracket.Hom.mkQ`,
  `HomBracket.Hom.quotKerEquivRange`, `HomBracket.Hom.equivOfBijective`: bundled `R`-linear
  morphisms, quotient projections, the First Isomorphism Theorem, and bijective inversion.
- `HomBracket.hemiBracket`, `HomBracket.hemiTwist`, `HomBracket.not_isHomLie_hemiBracket`,
  `HomBracket.rankThreeBracket`, `HomBracket.rankThreeTwist`,
  `HomBracket.isHomLie_rankThreeBracket_rankThreeTwist`: concrete rank-2 non-skew multiplicative
  Hom-Leibniz and rank-3 alternating non-multiplicative non-Lie Hom-Lie separation witnesses.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and $q$-deformed
  $W(2,2)$ algebras*, arXiv:2304.00662 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁

namespace HomBracket

/-! ### Core Hom-algebra predicate classes and characterizations -/

section CoreClasses

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear product `B : A →ₗ[R] A →ₗ[R] A` is skew-symmetric if `B x y = -B y x` for all
`x, y : A`. -/
class IsSkewSymmetric (B : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Skew-symmetry identity `B x y = -B y x` (delegating to `HomAlgebra.IsSkewBilin`). -/
  skew : HomAlgebra.IsSkewBilin B

/-- Underlying `HomAlgebra.IsSkewBilin` proof for `[HomBracket.IsSkewSymmetric B]`. -/
theorem IsSkewSymmetric.toIsSkewBilin {B : A →ₗ[R] A →ₗ[R] A} [h : IsSkewSymmetric B] :
    HomAlgebra.IsSkewBilin B := h.skew
/-- Equivalence between `HomBracket.IsSkewSymmetric` and `HomAlgebra.IsSkewBilin`. -/
theorem isSkewSymmetric_iff_isSkewBilin {B : A →ₗ[R] A →ₗ[R] A} :
    IsSkewSymmetric B ↔ HomAlgebra.IsSkewBilin B := ⟨fun h ↦ h.skew, fun h ↦ ⟨h⟩⟩
/-- Characterization of `HomBracket.IsSkewSymmetric`. -/
@[simp, grind =] theorem isSkewSymmetric_iff {B : A →ₗ[R] A →ₗ[R] A} :
    IsSkewSymmetric B ↔ ∀ x y : A, B x y = -B y x := ⟨fun h ↦ h.skew, fun h ↦ ⟨h⟩⟩
/-- Propositional equality unfolding `HomBracket.IsSkewSymmetric`. -/
theorem isSkewSymmetric_def (B : A →ₗ[R] A →ₗ[R] A) :
    IsSkewSymmetric B = ∀ x y : A, B x y = -B y x := propext isSkewSymmetric_iff
/-- Pointwise skew-symmetry `B x y = -B y x` for `[IsSkewSymmetric B]`. -/
theorem IsSkewSymmetric.skew_apply {B : A →ₗ[R] A →ₗ[R] A} [hB : IsSkewSymmetric B] (x y : A) :
    B x y = -B y x := hB.skew x y
/-- In a skew-symmetric Hom-algebra, `B x y + B y x = 0` for all `x, y : A`. -/
theorem IsSkewSymmetric.add_self_eq_zero {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B] (x y : A) :
    B x y + B y x = 0 := by rw [IsSkewSymmetric.skew_apply (B := B) x y, neg_add_cancel]

/-- In a skew-symmetric Hom-algebra whose underlying additive group is torsion-free, every
diagonal product `B x x` vanishes. -/
theorem IsSkewSymmetric.self_eq_zero [IsAddTorsionFree A] {B : A →ₗ[R] A →ₗ[R] A}
    [IsSkewSymmetric B] (x : A) : B x x = 0 := by
  have htwo : (2 : ℕ) • B x x = 0 := by
    rw [two_nsmul]; exact IsSkewSymmetric.add_self_eq_zero (B := B) x x
  exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp htwo

/-- In a skew-symmetric Hom-algebra over a base ring `R` in which `2` is invertible, every
diagonal product `B x x` vanishes. -/
theorem IsSkewSymmetric.self_eq_zero_of_invertible_two [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} [hB : IsSkewSymmetric B] (x : A) : B x x = 0 :=
  hB.skew.apply_self_eq_zero inferInstance x

/-- The zero `R`-bilinear map is skew-symmetric. -/
instance instIsSkewSymmetricZero : IsSkewSymmetric (0 : A →ₗ[R] A →ₗ[R] A) := ⟨fun _ _ ↦ by simp⟩

/-- An `R`-bilinear product `B : A →ₗ[R] A →ₗ[R] A` is alternating if `B x x = 0` for all
`x : A`. -/
class IsAlternating (B : A →ₗ[R] A →ₗ[R] A) : Prop where
  /-- Alternatingness identity `B x x = 0`. -/
  self_eq_zero : ∀ x : A, B x x = 0

/-- Characterization of `HomBracket.IsAlternating`. -/
@[simp, grind =] theorem isAlternating_iff {B : A →ₗ[R] A →ₗ[R] A} :
    IsAlternating B ↔ ∀ x : A, B x x = 0 := ⟨fun h ↦ h.self_eq_zero, fun h ↦ ⟨h⟩⟩
/-- Propositional equality unfolding `HomBracket.IsAlternating`. -/
theorem isAlternating_def (B : A →ₗ[R] A →ₗ[R] A) :
    IsAlternating B = ∀ x : A, B x x = 0 := propext isAlternating_iff
/-- Pointwise alternatingness `B x x = 0` for `[IsAlternating B]`. -/
theorem IsAlternating.self_eq_zero_apply {B : A →ₗ[R] A →ₗ[R] A} [hB : IsAlternating B] (x : A) :
    B x x = 0 := hB.self_eq_zero x

/-- Every alternating bilinear bracket is skew-symmetric, obtained by polarizing
`B (x + y) (x + y) = 0`. -/
instance IsAlternating.toIsSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A} [hB : IsAlternating B] :
    IsSkewSymmetric B :=
  ⟨HomAlgebra.isSkewBilin_of_apply_self_eq_zero hB.self_eq_zero⟩

/-- The zero `R`-bilinear map is alternating. -/
instance instIsAlternatingZero : IsAlternating (0 : A →ₗ[R] A →ₗ[R] A) := ⟨fun _ ↦ by simp⟩

/-- Any skew-symmetric bracket on a module with no `2`-torsion is alternating. -/
theorem IsSkewSymmetric.self_eq_zero_of_noTwoTorsion {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B]
    (h2 : ∀ z : A, (2 : ℕ) • z = 0 → z = 0) (x : A) : B x x = 0 :=
  h2 (B x x) (by rw [two_nsmul]; exact IsSkewSymmetric.add_self_eq_zero (B := B) x x)

/-- A skew-symmetric bracket on a module with no `2`-torsion satisfies `IsAlternating`. -/
theorem isAlternating_of_noTwoTorsion {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B]
    (h2 : ∀ z : A, (2 : ℕ) • z = 0 → z = 0) : IsAlternating B :=
  ⟨IsSkewSymmetric.self_eq_zero_of_noTwoTorsion h2⟩

/-- A skew-symmetric bracket on an additively torsion-free module satisfies `IsAlternating`. -/
theorem isAlternating_of_isAddTorsionFree [IsAddTorsionFree A] {B : A →ₗ[R] A →ₗ[R] A}
    [IsSkewSymmetric B] : IsAlternating B :=
  ⟨fun x ↦ IsSkewSymmetric.self_eq_zero (B := B) x⟩

/-- A skew-symmetric bracket over a commutative ring with invertible `2` satisfies
`IsAlternating`. -/
theorem isAlternating_of_invertible_two [Invertible (2 : R)] {B : A →ₗ[R] A →ₗ[R] A}
    [IsSkewSymmetric B] : IsAlternating B :=
  ⟨fun x ↦ IsSkewSymmetric.self_eq_zero_of_invertible_two (B := B) x⟩

/-- A Hom-Lie algebra structure on `(A, B, α)` consists of a skew-symmetric `R`-bilinear bracket
`B` together with a twisting endomorphism `α` satisfying the cyclic Hom-Jacobi identity
`B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0`. -/
class IsHomLie (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop
    extends IsSkewSymmetric B where
  /-- Cyclic Hom-Jacobi identity `B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0`. -/
  hom_jacobi : ∀ x y z : A, B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0

/-- Characterization of `HomBracket.IsHomLie` in terms of skew-symmetry and Hom-Jacobi. -/
@[simp, grind =] theorem isHomLie_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLie B α ↔
      (∀ x y : A, B x y = -B y x) ∧
        ∀ x y z : A, B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0 :=
  ⟨fun h ↦ ⟨h.skew, h.hom_jacobi⟩, fun ⟨hs, hj⟩ ↦ { skew := hs, hom_jacobi := hj }⟩
/-- Propositional equality unfolding `HomBracket.IsHomLie`. -/
theorem isHomLie_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLie B α =
      ((∀ x y : A, B x y = -B y x) ∧
        ∀ x y z : A, B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0) :=
  propext isHomLie_iff
/-- Pointwise cyclic Hom-Jacobi identity for `[IsHomLie B α]`. -/
theorem IsHomLie.hom_jacobi_apply {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [h : IsHomLie B α] (x y z : A) :
    B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y) = 0 := h.hom_jacobi x y z
/-- The zero bilinear bracket forms a Hom-Lie algebra with any twisting endomorphism `α`. -/
instance instIsHomLieZero (α : Module.End R A) : IsHomLie (0 : A →ₗ[R] A →ₗ[R] A) α where
  hom_jacobi _ _ _ := by simp
/-- Any skew-symmetric bilinear bracket forms a Hom-Lie algebra with the zero twisting map. -/
instance instIsHomLieZeroTwist (B : A →ₗ[R] A →ₗ[R] A) [IsSkewSymmetric B] :
    IsHomLie B (0 : Module.End R A) where
  hom_jacobi _ _ _ := by simp

/-- Underlying `HomAlgebra.IsHomLie` proof for `[HomBracket.IsHomLie B α]`. -/
theorem IsHomLie.toHomAlgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} [h : IsHomLie B α] :
    HomAlgebra.IsHomLie B α := HomAlgebra.isHomLie_iff_right.mpr ⟨h.skew, h.hom_jacobi⟩
/-- Construct a `HomBracket.IsHomLie` instance from `HomAlgebra.IsHomLie`. -/
theorem IsHomLie.ofHomAlgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsHomLie B α) : IsHomLie B α where
  skew := h.1
  hom_jacobi := h.homJacobi_right
/-- Equivalence between `HomBracket.IsHomLie` and `HomAlgebra.IsHomLie`. -/
theorem isHomLie_iff_homAlgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLie B α ↔ HomAlgebra.IsHomLie B α :=
  ⟨fun h ↦ h.toHomAlgebra, fun h ↦ IsHomLie.ofHomAlgebra h⟩

/-- A (left) Hom-Leibniz algebra structure on `(A, B, α)` satisfies the twisted derivation
identity `B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z)` for all `x, y, z : A`. -/
class IsHomLeibniz (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop where
  /-- Left Hom-Leibniz identity `B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z)`. -/
  hom_leibniz : ∀ x y z : A, B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z)

/-- Characterization of `HomBracket.IsHomLeibniz`. -/
@[simp, grind =] theorem isHomLeibniz_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLeibniz B α ↔ ∀ x y z : A, B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z) :=
  ⟨fun h ↦ h.hom_leibniz, fun h ↦ ⟨h⟩⟩
/-- Propositional equality unfolding `HomBracket.IsHomLeibniz`. -/
theorem isHomLeibniz_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLeibniz B α = ∀ x y z : A, B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z) :=
  propext isHomLeibniz_iff
/-- Pointwise left Hom-Leibniz identity for `[IsHomLeibniz B α]`. -/
theorem IsHomLeibniz.hom_leibniz_apply {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [h : IsHomLeibniz B α] (x y z : A) :
    B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z) := h.hom_leibniz x y z
/-- The zero bilinear bracket forms a Hom-Leibniz algebra with any twisting endomorphism `α`. -/
instance instIsHomLeibnizZero (α : Module.End R A) : IsHomLeibniz (0 : A →ₗ[R] A →ₗ[R] A) α :=
  ⟨fun _ _ _ ↦ by simp⟩

/-- A Hom-algebra `(A, B, α)` is multiplicative if `α` is an endomorphism of the bilinear product
`B`, i.e., `α (B x y) = B (α x) (α y)` for all `x, y : A`. -/
class IsMultiplicative (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop where
  /-- Multiplicativity identity `α (B x y) = B (α x) (α y)` (delegating to
  `HomAlgebra.IsMultiplicative`). -/
  map_bracket : HomAlgebra.IsMultiplicative B α

/-- Underlying `HomAlgebra.IsMultiplicative` proof for `[HomBracket.IsMultiplicative B α]`. -/
theorem IsMultiplicative.toHomAlgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [h : IsMultiplicative B α] : HomAlgebra.IsMultiplicative B α := h.map_bracket
/-- Equivalence between `HomBracket.IsMultiplicative` and `HomAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_iff_homAlgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔ HomAlgebra.IsMultiplicative B α :=
  ⟨fun h ↦ h.map_bracket, fun h ↦ ⟨h⟩⟩
/-- Characterization of `HomBracket.IsMultiplicative`. -/
@[simp, grind =] theorem isMultiplicative_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔ ∀ x y : A, α (B x y) = B (α x) (α y) :=
  ⟨fun h ↦ h.map_bracket, fun h ↦ ⟨h⟩⟩
/-- Propositional equality unfolding `HomBracket.IsMultiplicative`. -/
theorem isMultiplicative_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsMultiplicative B α = ∀ x y : A, α (B x y) = B (α x) (α y) := propext isMultiplicative_iff
/-- Pointwise multiplicativity `α (B x y) = B (α x) (α y)` for `[IsMultiplicative B α]`. -/
theorem IsMultiplicative.map_bracket_apply {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [h : IsMultiplicative B α] (x y : A) : α (B x y) = B (α x) (α y) := h.map_bracket x y
/-- Every bilinear product `B` is multiplicative with respect to the identity twisting map. -/
instance instIsMultiplicativeId (B : A →ₗ[R] A →ₗ[R] A) :
    IsMultiplicative B (LinearMap.id : Module.End R A) := ⟨HomAlgebra.isMultiplicative_id B⟩
/-- Every bilinear product `B` is multiplicative with respect to the zero twisting map. -/
instance instIsMultiplicativeZeroTwist (B : A →ₗ[R] A →ₗ[R] A) :
    IsMultiplicative B (0 : Module.End R A) := ⟨fun _ _ ↦ by simp⟩
/-- The zero bilinear product is multiplicative with respect to every twisting endomorphism `α`. -/
instance instIsMultiplicativeZeroBracket (α : Module.End R A) :
    IsMultiplicative (0 : A →ₗ[R] A →ₗ[R] A) α := ⟨fun _ _ ↦ by simp⟩

/-- The multiplicativity locus `{p : A × A | B (α p.1) (α p.2) = α (B p.1 p.2)}` of a Hom-algebra
`(A, B, α)`. -/
@[expose] def multPairs (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Set (A × A) :=
  {p | B (α p.1) (α p.2) = α (B p.1 p.2)}

/-- Definitional equality for `HomBracket.multPairs`. -/
theorem multPairs_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    multPairs B α = {p | B (α p.1) (α p.2) = α (B p.1 p.2)} := rfl

/-- Membership in `HomBracket.multPairs`. -/
@[simp, grind =]
theorem mem_multPairs {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {p : A × A} :
    p ∈ multPairs B α ↔ B (α p.1) (α p.2) = α (B p.1 p.2) := Iff.rfl

/-- A Hom-algebra `(A, B, α)` is multiplicative if and only if its multiplicativity locus
`multPairs B α` is all of `A × A`. -/
theorem isMultiplicative_iff_multPairs_eq_univ {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsMultiplicative B α ↔ multPairs B α = Set.univ := by
  rw [isMultiplicative_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h ⟨x, y⟩ ↦ (h x y).symm, fun h x y ↦ (h (x, y)).symm⟩

/-- Every Hom-Lie algebra is a Hom-Leibniz algebra: skew-symmetry converts the cyclic Hom-Jacobi
identity into the left Hom-Leibniz derivation identity. -/
instance IsHomLie.toIsHomLeibniz {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [h : IsHomLie B α] : IsHomLeibniz B α where
  hom_leibniz x y z := by
    have hj := h.hom_jacobi x y z
    rw [h.skew z x, map_neg, h.skew (α z) (B x y)] at hj
    exact eq_of_sub_eq_zero (by
      calc B (α x) (B y z) - (B (B x y) (α z) + B (α y) (B x z))
          = B (α x) (B y z) + -B (α y) (B x z) + -B (B x y) (α z) := by abel
        _ = 0 := hj)

/-- Conversely, any skew-symmetric Hom-Leibniz algebra satisfies the cyclic Hom-Jacobi identity
and hence is a Hom-Lie algebra. -/
theorem IsHomLie.of_isSkewSymmetric_and_isHomLeibniz {B : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hs : IsSkewSymmetric B) (hl : IsHomLeibniz B α) : IsHomLie B α where
  toIsSkewSymmetric := hs
  hom_jacobi x y z := by
    rw [hl.hom_leibniz x y z, hs.skew z x, map_neg, hs.skew (α z) (B x y)]; abel

/-- Any alternating Hom-Leibniz algebra is in particular a Hom-Lie algebra. -/
theorem IsHomLie.of_isAlternating_and_isHomLeibniz {B : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (ha : IsAlternating B) (hl : IsHomLeibniz B α) : IsHomLie B α :=
  IsHomLie.of_isSkewSymmetric_and_isHomLeibniz (@IsAlternating.toIsSkewSymmetric R A _ _ _ B ha) hl

/-- The class of Hom-Lie algebras coincides with the intersection of skew-symmetric Hom-algebras
and Hom-Leibniz algebras (stated directly on the defining identities). -/
theorem isHomLie_iff_skew_and_hom_leibniz {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    ((∀ x y : A, B x y = -B y x) ∧
      ∀ x y z : A, B (α x) (B y z) = B (B x y) (α z) + B (α y) (B x z)) ↔ IsHomLie B α :=
  ⟨fun ⟨hs, hl⟩ ↦ IsHomLie.of_isSkewSymmetric_and_isHomLeibniz ⟨hs⟩ ⟨hl⟩,
    fun h ↦ ⟨h.skew, (IsHomLie.toIsHomLeibniz (B := B) (α := α)).hom_leibniz⟩⟩

/-- Typeclass-level equivalence `IsHomLie B α ↔ IsSkewSymmetric B ∧ IsHomLeibniz B α`. -/
theorem isHomLie_iff_isSkewSymmetric_and_isHomLeibniz
    {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLie B α ↔ IsSkewSymmetric B ∧ IsHomLeibniz B α :=
  ⟨fun h ↦ ⟨h.toIsSkewSymmetric, IsHomLie.toIsHomLeibniz⟩,
    fun ⟨hs, hl⟩ ↦ IsHomLie.of_isSkewSymmetric_and_isHomLeibniz hs hl⟩

end CoreClasses

/-! ### Bridges with classical `LieAlgebra` and `LeftLeibnizAlgebra` structures -/

section Bridges

/-- The Lie bracket of a Mathlib `LieAlgebra R L` bundled as an `R`-bilinear map
`L →ₗ[R] L →ₗ[R] L`. -/
@[expose]
def lieBracketBil (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ[R] L →ₗ[R] L := HomAlgebra.lieBilin R L

/-- Evaluating `lieBracketBil R L` on `x` and `y` yields the Lie bracket `⁅x, y⁆`. -/
@[simp, grind =]
theorem lieBracketBil_apply {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : lieBracketBil R L x y = ⁅x, y⁆ := rfl

/-- `HomBracket.lieBracketBil` coincides definitionally with `HomAlgebra.lieBilin`. -/
theorem lieBracketBil_eq_lieBilin (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : lieBracketBil R L = HomAlgebra.lieBilin R L := rfl

/-- On any `LieAlgebra R L`, `lieBracketBil R L` agrees definitionally with
`LeftLeibnizAlgebra.bracketBil R L`. -/
theorem lieBracketBil_eq_bracketBil (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : lieBracketBil R L = LeftLeibnizAlgebra.bracketBil R L := rfl

/-- The bilinear Lie bracket of any `LieAlgebra R L` is skew-symmetric. -/
theorem isSkewSymmetric_lieBracketBil (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsSkewSymmetric (lieBracketBil R L) :=
  ⟨HomAlgebra.isSkewBilin_lieBilin⟩

attribute [instance] isSkewSymmetric_lieBracketBil

/-- The bilinear Lie bracket of any `LieAlgebra R L` is alternating. -/
theorem isAlternating_lieBracketBil (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsAlternating (lieBracketBil R L) :=
  ⟨fun x ↦ lie_self x⟩

attribute [instance] isAlternating_lieBracketBil

/-- Every `LieAlgebra R L` is a Hom-Lie algebra with twisting endomorphism `LinearMap.id`. -/
theorem isHomLie_lieBracketBil_id (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsHomLie (lieBracketBil R L) (LinearMap.id : Module.End R L) :=
  IsHomLie.ofHomAlgebra HomAlgebra.isHomLie_lieBilin_id

attribute [instance] isHomLie_lieBracketBil_id

/-- Every `LieAlgebra R L` is multiplicative as a Hom-Lie algebra at `α = LinearMap.id`. -/
theorem isMultiplicative_lieBracketBil_id (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsMultiplicative (lieBracketBil R L) (LinearMap.id : Module.End R L) :=
  instIsMultiplicativeId (lieBracketBil R L)

/-- Every `LeftLeibnizAlgebra R L` is a Hom-Leibniz algebra with bilinear bracket
`LeftLeibnizAlgebra.bracketBil R L` and identity twisting map `LinearMap.id`. -/
theorem isHomLeibniz_bracketBil_id (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] :
    IsHomLeibniz (LeftLeibnizAlgebra.bracketBil R L) (LinearMap.id : Module.End R L) :=
  ⟨fun x y z ↦ LeftLeibnizRing.leibniz_lie x y z⟩

attribute [instance] isHomLeibniz_bracketBil_id

/-- Every `LeftLeibnizAlgebra R L` is multiplicative as a Hom-Leibniz algebra at
`α = LinearMap.id`. -/
theorem isMultiplicative_bracketBil_id (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsMultiplicative (LeftLeibnizAlgebra.bracketBil R L) (LinearMap.id : Module.End R L) :=
  instIsMultiplicativeId (LeftLeibnizAlgebra.bracketBil R L)

/-- Wrapper type equipping an `R`-module `A` and bilinear map `B : A →ₗ[R] A →ₗ[R] A` with
classical `Bracket`, `LeftLeibnizRing`/`LeftLeibnizAlgebra`, and `LieRing`/`LieAlgebra` instances
when `α = LinearMap.id`, avoiding typeclass diamonds on `A`. -/
@[ext]
structure OfBracket (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    (B : A →ₗ[R] A →ₗ[R] A) where
  /-- Underlying element of `A`. -/
  val : A

namespace OfBracket

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
variable (B : A →ₗ[R] A →ₗ[R] A)

/-- Injectivity of `OfBracket.val`. -/
theorem val_injective : Function.Injective (OfBracket.val (R := R) (A := A) (B := B)) :=
  fun _ _ ↦ OfBracket.ext

/-- Zero element of `OfBracket R A B`. -/
instance instZero : Zero (OfBracket R A B) := ⟨⟨0⟩⟩
/-- Addition on `OfBracket R A B`. -/
instance instAdd : Add (OfBracket R A B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `OfBracket R A B`. -/
instance instNeg : Neg (OfBracket R A B) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `OfBracket R A B`. -/
instance instSub : Sub (OfBracket R A B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Natural-number scalar multiplication on `OfBracket R A B`. -/
instance instSMulNat : SMul ℕ (OfBracket R A B) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Integer scalar multiplication on `OfBracket R A B`. -/
instance instSMulInt : SMul ℤ (OfBracket R A B) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
/-- `R`-scalar multiplication on `OfBracket R A B`. -/
instance instSMul : SMul R (OfBracket R A B) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Additive commutative group structure on `OfBracket R A B` inherited from `A`. -/
instance instAddCommGroup : AddCommGroup (OfBracket R A B) :=
  (val_injective B).addCommGroup OfBracket.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `OfBracket R A B` inherited from `A`. -/
instance instModule : Module R (OfBracket R A B) :=
  (val_injective B).module R ⟨⟨OfBracket.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Additive torsion-freeness transfers from `A` to `OfBracket R A B`. -/
instance instIsAddTorsionFree [IsAddTorsionFree A] : IsAddTorsionFree (OfBracket R A B) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn x y _ hxy := by
    apply OfBracket.ext
    have hsub : n • (x.val - y.val) = 0 := by
      rw [nsmul_sub, sub_eq_zero]
      exact congrArg OfBracket.val hxy
    exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right hn).mp hsub)

/-- Bracket operation `⁅x, y⁆ = ⟨B x.val y.val⟩` on `OfBracket R A B`. -/
instance instBracket : Bracket (OfBracket R A B) (OfBracket R A B) where
  bracket x y := ⟨B x.val y.val⟩

variable {B}

@[simp, grind =] theorem val_zero : (0 : OfBracket R A B).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : OfBracket R A B) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : OfBracket R A B) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : OfBracket R A B) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul (r : R) (x : OfBracket R A B) : (r • x).val = r • x.val := rfl
@[simp, grind =] theorem val_bracket (x y : OfBracket R A B) : ⁅x, y⁆.val = B x.val y.val := rfl

variable (R A B) in
/-- Canonical `R`-linear equivalence `A ≃ₗ[R] OfBracket R A B`. -/
@[expose] def linearEquiv : A ≃ₗ[R] OfBracket R A B where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply (x : A) : (linearEquiv R A B x).val = x := rfl
@[simp, grind =]
theorem linearEquiv_symm_apply (x : OfBracket R A B) : (linearEquiv R A B).symm x = x.val := rfl

variable (B)

/-- Any Hom-Leibniz structure `(B, LinearMap.id)` induces a `LeftLeibnizRing` structure on
`OfBracket R A B`. -/
@[expose, instance_reducible]
def toLeftLeibnizRingOfIsHomLeibnizId [h : IsHomLeibniz B (LinearMap.id : Module.End R A)] :
    LeftLeibnizRing (OfBracket R A B) where
  add_lie x y z := OfBracket.ext (LinearMap.map_add₂ B x.val y.val z.val)
  lie_add x y z := OfBracket.ext (map_add (B x.val) y.val z.val)
  leibniz_lie x y z := OfBracket.ext (h.hom_leibniz x.val y.val z.val)

attribute [instance] toLeftLeibnizRingOfIsHomLeibnizId

/-- Any Hom-Leibniz structure `(B, LinearMap.id)` induces a `LeftLeibnizAlgebra R` structure on
`OfBracket R A B`. -/
instance instLeftLeibnizAlgebraOfIsHomLeibnizId
    [IsHomLeibniz B (LinearMap.id : Module.End R A)] :
    LeftLeibnizAlgebra R (OfBracket R A B) where
  smul_lie r x y := OfBracket.ext (LinearMap.map_smul₂ B r x.val y.val)
  lie_smul r x y := OfBracket.ext (map_smul (B x.val) r y.val)

/-- Any Hom-Lie structure `(B, LinearMap.id)` whose diagonal brackets vanish induces a `LieRing`
structure on `OfBracket R A B` in arbitrary characteristic. -/
@[expose, instance_reducible]
def lieRingOfSelfEqZero [IsHomLie B (LinearMap.id : Module.End R A)]
    (h_self : ∀ x : A, B x x = 0) : LieRing (OfBracket R A B) :=
  LeftLeibnizRing.toLieRingOfLieSelf fun x ↦ OfBracket.ext (h_self x.val)

/-- Any Hom-Lie structure `(B, LinearMap.id)` whose diagonal brackets vanish induces a
`LieAlgebra R` structure on `OfBracket R A B` (using the `LieRing` instance from
`lieRingOfSelfEqZero`). -/
@[expose, instance_reducible]
def lieAlgebraOfSelfEqZero [IsHomLie B (LinearMap.id : Module.End R A)]
    (h_self : ∀ x : A, B x x = 0) :
    @LieAlgebra R (OfBracket R A B) _ (lieRingOfSelfEqZero B h_self) :=
  @LieAlgebra.mk R (OfBracket R A B) _ (lieRingOfSelfEqZero B h_self) (instModule B)
    fun r x y ↦ OfBracket.ext (map_smul (B x.val) r y.val)

/-- Any alternating Hom-Lie structure `(B, LinearMap.id)` induces a `LieRing` structure on
`OfBracket R A B` in arbitrary characteristic. -/
@[expose, instance_reducible]
def lieRingOfIsAlternating [IsAlternating B] [IsHomLie B (LinearMap.id : Module.End R A)] :
    LieRing (OfBracket R A B) :=
  lieRingOfSelfEqZero B fun x ↦ IsAlternating.self_eq_zero_apply (B := B) x

/-- Any alternating Hom-Lie structure `(B, LinearMap.id)` induces a `LieAlgebra R` structure on
`OfBracket R A B`. -/
@[expose, instance_reducible]
def lieAlgebraOfIsAlternating [IsAlternating B] [IsHomLie B (LinearMap.id : Module.End R A)] :
    @LieAlgebra R (OfBracket R A B) _ (lieRingOfIsAlternating B) :=
  lieAlgebraOfSelfEqZero B fun x ↦ IsAlternating.self_eq_zero_apply (B := B) x

/-- Any Hom-Lie structure `(B, LinearMap.id)` on an additively torsion-free module `A` induces a
`LieRing` structure on `OfBracket R A B`. -/
@[expose, instance_reducible]
def toLieRingOfIsHomLieId [IsAddTorsionFree A] [IsHomLie B (LinearMap.id : Module.End R A)] :
    LieRing (OfBracket R A B) :=
  lieRingOfSelfEqZero B fun x ↦ IsSkewSymmetric.self_eq_zero (B := B) x

attribute [instance] toLieRingOfIsHomLieId

/-- `LieAlgebra R` structure on `OfBracket R A B` for `[IsAddTorsionFree A]` and
`[IsHomLie B LinearMap.id]`. -/
instance instLieAlgebraOfIsHomLieId [IsAddTorsionFree A]
    [IsHomLie B (LinearMap.id : Module.End R A)] :
    LieAlgebra R (OfBracket R A B) where
  lie_smul r x y := OfBracket.ext (map_smul (B x.val) r y.val)

/-- Any Hom-Lie structure `(B, LinearMap.id)` over a ring where `2` is invertible induces a
`LieRing` structure on `OfBracket R A B`. -/
@[expose, instance_reducible]
def lieRingOfInvertibleTwo [Invertible (2 : R)] [IsHomLie B (LinearMap.id : Module.End R A)] :
    LieRing (OfBracket R A B) :=
  lieRingOfSelfEqZero B fun x ↦ IsSkewSymmetric.self_eq_zero_of_invertible_two (B := B) x

/-- Any Hom-Lie structure `(B, LinearMap.id)` over a ring where `2` is invertible induces a
`LieAlgebra R` structure on `OfBracket R A B`. -/
@[expose, instance_reducible]
def lieAlgebraOfInvertibleTwo [Invertible (2 : R)] [IsHomLie B (LinearMap.id : Module.End R A)] :
    @LieAlgebra R (OfBracket R A B) _ (lieRingOfInvertibleTwo B) :=
  lieAlgebraOfSelfEqZero B fun x ↦ IsSkewSymmetric.self_eq_zero_of_invertible_two (B := B) x

/-- Any Hom-Lie structure `(B, LinearMap.id)` on a module without `2`-torsion induces a `LieRing`
structure on `OfBracket R A B`. -/
@[expose, instance_reducible]
def lieRingOfNoTwoTorsion [IsHomLie B (LinearMap.id : Module.End R A)]
    (h2 : ∀ z : A, (2 : ℕ) • z = 0 → z = 0) : LieRing (OfBracket R A B) :=
  lieRingOfSelfEqZero B (IsSkewSymmetric.self_eq_zero_of_noTwoTorsion h2)

/-- Any Hom-Lie structure `(B, LinearMap.id)` on a module without `2`-torsion induces a
`LieAlgebra R` structure on `OfBracket R A B`. -/
@[expose, instance_reducible]
def lieAlgebraOfNoTwoTorsion [IsHomLie B (LinearMap.id : Module.End R A)]
    (h2 : ∀ z : A, (2 : ℕ) • z = 0 → z = 0) :
    @LieAlgebra R (OfBracket R A B) _ (lieRingOfNoTwoTorsion B h2) :=
  lieAlgebraOfSelfEqZero B (IsSkewSymmetric.self_eq_zero_of_noTwoTorsion h2)

end OfBracket

section YauTwisting

/-- Yau-twisted bilinear bracket `B_α(x, y) = ⁅α x, α y⁆` on a left Leibniz algebra `L`. -/
@[expose] def yauTwistBracket (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (α : Module.End R L) : L →ₗ[R] L →ₗ[R] L :=
  (LeftLeibnizAlgebra.bracketBil R L).compl₁₂ α α

/-- Evaluating `yauTwistBracket R L α` on `x, y : L` gives `⁅α x, α y⁆`. -/
@[simp, grind =]
theorem yauTwistBracket_apply {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (α : Module.End R L) (x y : L) :
    yauTwistBracket R L α x y = ⁅α x, α y⁆ := rfl

/-- Yau twisting a left Leibniz algebra along a left Leibniz algebra endomorphism produces a
Hom-Leibniz algebra `(L, yauTwistBracket R L α, α)`. -/
theorem isHomLeibniz_yauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (α : Module.End R L) (hα : ∀ x y : L, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    IsHomLeibniz (yauTwistBracket R L α) α where
  hom_leibniz x y z := by
    simp only [yauTwistBracket_apply, hα]
    exact LeftLeibnizRing.leibniz_lie (α (α x)) (α (α y)) (α (α z))

/-- Yau twisting a left Leibniz algebra along a left Leibniz algebra endomorphism produces a
multiplicative Hom-algebra `(L, yauTwistBracket R L α, α)`. -/
theorem isMultiplicative_yauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] (α : Module.End R L) (hα : ∀ x y : L, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    IsMultiplicative (yauTwistBracket R L α) α where
  map_bracket x y := by simp only [yauTwistBracket_apply, hα]

/-- Yau-twisted bilinear bracket `B_α(x, y) = ⁅α x, α y⁆` on a Lie algebra `L`. -/
@[expose] def lieYauTwistBracket (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (α : Module.End R L) : L →ₗ[R] L →ₗ[R] L :=
  (lieBracketBil R L).compl₁₂ α α

/-- Evaluating `lieYauTwistBracket R L α` on `x, y : L` gives `⁅α x, α y⁆`. -/
@[simp, grind =]
theorem lieYauTwistBracket_apply {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : Module.End R L) (x y : L) :
    lieYauTwistBracket R L α x y = ⁅α x, α y⁆ := rfl

/-- For every `R`-linear endomorphism `α`, `lieYauTwistBracket R L α` is alternating. -/
theorem isAlternating_lieYauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : Module.End R L) : IsAlternating (lieYauTwistBracket R L α) :=
  ⟨fun x ↦ by simp⟩

/-- For every `R`-linear endomorphism `α`, `lieYauTwistBracket R L α` is skew-symmetric. -/
theorem isSkewSymmetric_lieYauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : Module.End R L) : IsSkewSymmetric (lieYauTwistBracket R L α) :=
  @IsAlternating.toIsSkewSymmetric R L _ _ _ _ (isAlternating_lieYauTwistBracket α)

/-- Yau twisting a Lie algebra along a Lie endomorphism `α` produces an alternating Hom-Lie
algebra `(L, lieYauTwistBracket R L α, α)`. -/
theorem isHomLie_lieYauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : Module.End R L) (hα : ∀ x y : L, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    IsHomLie (lieYauTwistBracket R L α) α :=
  IsHomLie.of_isAlternating_and_isHomLeibniz
    (isAlternating_lieYauTwistBracket α)
    (isHomLeibniz_yauTwistBracket α hα)

/-- Yau twisting a Lie algebra along a Lie endomorphism `α` is multiplicative. -/
theorem isMultiplicative_lieYauTwistBracket {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : Module.End R L) (hα : ∀ x y : L, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    IsMultiplicative (lieYauTwistBracket R L α) α :=
  isMultiplicative_yauTwistBracket α hα

/-- Yau twisting a Lie algebra along a bundled `LieHom` endomorphism `α : L →ₗ⁅R⁆ L` yields an
alternating Hom-Lie algebra. -/
theorem isHomLie_lieYauTwistBracket_lieHom {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (α : L →ₗ⁅R⁆ L) :
    IsHomLie (lieYauTwistBracket R L (α : L →ₗ[R] L)) (α : L →ₗ[R] L) :=
  isHomLie_lieYauTwistBracket (α : L →ₗ[R] L) fun x y ↦ α.map_lie x y

/-- Yau twisting a Lie algebra along a bundled `LieHom` endomorphism `α : L →ₗ⁅R⁆ L` is
multiplicative. -/
theorem isMultiplicative_lieYauTwistBracket_lieHom {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (α : L →ₗ⁅R⁆ L) :
    IsMultiplicative (lieYauTwistBracket R L (α : L →ₗ[R] L)) (α : L →ₗ[R] L) :=
  isMultiplicative_lieYauTwistBracket (α : L →ₗ[R] L) fun x y ↦ α.map_lie x y

end YauTwisting

end Bridges

/-! ### Hom-subalgebras and two-sided Hom-ideals -/

section SubalgebrasAndIdeals

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-submodule `S` of `A` is a Hom-subalgebra of `(A, B, α)` if `S` is closed under both
the bilinear product `B` and the twisting endomorphism `α`. -/
class IsHomSubalgebra (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A) : Prop where
  /-- Closure of `S` under the bilinear bracket `B`. -/
  bracket_mem : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S
  /-- Closure of `S` under the twisting map `α`. -/
  twist_mem : ∀ x ∈ S, α x ∈ S

/-- Characterization of `HomBracket.IsHomSubalgebra`. -/
@[simp, grind =] theorem isHomSubalgebra_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {S : Submodule R A} :
    IsHomSubalgebra B α S ↔ (∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) ∧ ∀ x ∈ S, α x ∈ S :=
  ⟨fun h ↦ ⟨h.bracket_mem, h.twist_mem⟩, fun ⟨hb, ht⟩ ↦ ⟨hb, ht⟩⟩
/-- Propositional equality unfolding `HomBracket.IsHomSubalgebra`. -/
theorem isHomSubalgebra_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A) :
    IsHomSubalgebra B α S = ((∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) ∧ ∀ x ∈ S, α x ∈ S) :=
  propext isHomSubalgebra_iff
/-- The zero submodule `⊥` is a Hom-subalgebra of every Hom-algebra `(A, B, α)`. -/
instance instIsHomSubalgebraBot (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomSubalgebra B α (⊥ : Submodule R A) := ⟨by simp, by simp⟩
/-- The full submodule `⊤` is a Hom-subalgebra of every Hom-algebra `(A, B, α)`. -/
instance instIsHomSubalgebraTop (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomSubalgebra B α (⊤ : Submodule R A) :=
  ⟨fun _ _ _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩

/-- Restriction of the `R`-bilinear product `B` to a Hom-subalgebra `S`. -/
@[expose] def restrictBracket (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [hS : IsHomSubalgebra B α S] : S →ₗ[R] S →ₗ[R] S :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨B x.val y.val, hS.bracket_mem x.val x.property y.val y.property⟩)
    (fun x y z ↦ Subtype.ext (LinearMap.map_add₂ B x.val y.val z.val))
    (fun r x y ↦ Subtype.ext (LinearMap.map_smul₂ B r x.val y.val))
    (fun x y z ↦ Subtype.ext (map_add (B x.val) y.val z.val))
    (fun r x y ↦ Subtype.ext (map_smul (B x.val) r y.val))

/-- Coercing `restrictBracket B α S x y` to `A` evaluates `B` on the underlying elements. -/
@[simp, grind =] theorem coe_restrictBracket_apply (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (S : Submodule R A) [IsHomSubalgebra B α S] (x y : S) :
    (restrictBracket B α S x y : A) = B x y := rfl
/-- Subtype representation of `restrictBracket B α S x y`. -/
theorem restrictBracket_apply (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [hS : IsHomSubalgebra B α S] (x y : S) :
    restrictBracket B α S x y =
        ⟨B x.val y.val, hS.bracket_mem x.val x.property y.val y.property⟩ := rfl

/-- Restriction of the twisting endomorphism `α` to a Hom-subalgebra `S`. -/
@[expose] def restrictTwist (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [hS : IsHomSubalgebra B α S] : Module.End R S where
  toFun x := ⟨α x.val, hS.twist_mem x.val x.property⟩
  map_add' x y := Subtype.ext (map_add α x.val y.val)
  map_smul' r x := Subtype.ext (map_smul α r x.val)

/-- Coercing `restrictTwist B α S x` to `A` evaluates `α` on `x`. -/
@[simp, grind =] theorem coe_restrictTwist_apply (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (S : Submodule R A) [IsHomSubalgebra B α S] (x : S) :
    (restrictTwist B α S x : A) = α x := rfl
/-- Subtype representation of `restrictTwist B α S x`. -/
theorem restrictTwist_apply (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [hS : IsHomSubalgebra B α S] (x : S) :
    restrictTwist B α S x = ⟨α x.val, hS.twist_mem x.val x.property⟩ := rfl

/-- Skew-symmetry restricts to any Hom-subalgebra `S`. -/
theorem restrict_isSkewSymmetric (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [IsHomSubalgebra B α S] [IsSkewSymmetric B] :
    IsSkewSymmetric (restrictBracket B α S) :=
  ⟨fun x y ↦ Subtype.ext (IsSkewSymmetric.skew_apply (B := B) (x : A) (y : A))⟩
attribute [instance] restrict_isSkewSymmetric

/-- Alternatingness restricts to any Hom-subalgebra `S`. -/
theorem restrict_isAlternating (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [IsHomSubalgebra B α S] [IsAlternating B] :
    IsAlternating (restrictBracket B α S) :=
  ⟨fun x ↦ Subtype.ext (IsAlternating.self_eq_zero_apply (B := B) (x : A))⟩
attribute [instance] restrict_isAlternating

/-- The Hom-Lie algebra axioms restrict to any Hom-subalgebra `S`. -/
theorem restrict_isHomLie (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [IsHomSubalgebra B α S] [IsHomLie B α] :
    IsHomLie (restrictBracket B α S) (restrictTwist B α S) where
  toIsSkewSymmetric := restrict_isSkewSymmetric B α S
  hom_jacobi x y z := Subtype.ext <| by
    simpa using IsHomLie.hom_jacobi_apply (B := B) (α := α) (x : A) (y : A) (z : A)
attribute [instance] restrict_isHomLie

/-- The Hom-Leibniz identity restricts to any Hom-subalgebra `S`. -/
theorem restrict_isHomLeibniz (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [IsHomSubalgebra B α S] [IsHomLeibniz B α] :
    IsHomLeibniz (restrictBracket B α S) (restrictTwist B α S) :=
  ⟨fun x y z ↦ Subtype.ext <| by
    simpa using IsHomLeibniz.hom_leibniz_apply (B := B) (α := α) (x : A) (y : A) (z : A)⟩
attribute [instance] restrict_isHomLeibniz

/-- Multiplicativity restricts to any Hom-subalgebra `S`. -/
theorem restrict_isMultiplicative (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (S : Submodule R A)
    [IsHomSubalgebra B α S] [IsMultiplicative B α] :
    IsMultiplicative (restrictBracket B α S) (restrictTwist B α S) :=
  ⟨fun x y ↦ Subtype.ext <| by
    simpa using IsMultiplicative.map_bracket_apply (B := B) (α := α) (x : A) (y : A)⟩
attribute [instance] restrict_isMultiplicative

/-- An `R`-submodule `I` of `A` is a two-sided Hom-ideal of `(A, B, α)` if `[A, I] ⊆ I`,
`[I, A] ⊆ I`, and `α(I) ⊆ I`. -/
class IsTwoSidedHomIdeal (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A) :
    Prop where
  /-- Left absorption: `B x y ∈ I` whenever `y ∈ I`. -/
  bracket_mem_left : ∀ (x : A), ∀ y ∈ I, B x y ∈ I
  /-- Right absorption: `B x y ∈ I` whenever `x ∈ I`. -/
  bracket_mem_right : ∀ x ∈ I, ∀ (y : A), B x y ∈ I
  /-- Twist invariance: `α x ∈ I` whenever `x ∈ I`. -/
  twist_mem : ∀ x ∈ I, α x ∈ I

/-- Characterization of `HomBracket.IsTwoSidedHomIdeal`. -/
@[simp, grind =] theorem isTwoSidedHomIdeal_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {I : Submodule R A} :
    IsTwoSidedHomIdeal B α I ↔
      (∀ (x : A), ∀ y ∈ I, B x y ∈ I) ∧
        (∀ x ∈ I, ∀ (y : A), B x y ∈ I) ∧ ∀ x ∈ I, α x ∈ I :=
  ⟨fun h ↦ ⟨h.bracket_mem_left, h.bracket_mem_right, h.twist_mem⟩,
    fun ⟨hl, hr, ht⟩ ↦ ⟨hl, hr, ht⟩⟩
/-- Propositional equality unfolding `HomBracket.IsTwoSidedHomIdeal`. -/
theorem isTwoSidedHomIdeal_def (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A) :
    IsTwoSidedHomIdeal B α I =
      ((∀ (x : A), ∀ y ∈ I, B x y ∈ I) ∧
        (∀ x ∈ I, ∀ (y : A), B x y ∈ I) ∧ ∀ x ∈ I, α x ∈ I) :=
  propext isTwoSidedHomIdeal_iff
/-- Every two-sided Hom-ideal is in particular a Hom-subalgebra. -/
instance IsTwoSidedHomIdeal.isHomSubalgebra {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {I : Submodule R A} [hI : IsTwoSidedHomIdeal B α I] : IsHomSubalgebra B α I :=
  ⟨fun x _ y hy ↦ hI.bracket_mem_left x y hy, hI.twist_mem⟩

/-- In a skew-symmetric Hom-algebra, left absorption and `α`-invariance suffice for a submodule to
be a two-sided Hom-ideal. -/
theorem IsTwoSidedHomIdeal.of_isSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {I : Submodule R A} [IsSkewSymmetric B]
    (hleft : ∀ (x : A), ∀ y ∈ I, B x y ∈ I) (htwist : ∀ x ∈ I, α x ∈ I) :
    IsTwoSidedHomIdeal B α I where
  bracket_mem_left := hleft
  bracket_mem_right x hx y := by
    rw [IsSkewSymmetric.skew_apply (B := B) x y]; exact I.neg_mem (hleft y x hx)
  twist_mem := htwist

/-- The zero submodule `⊥` is a two-sided Hom-ideal of every Hom-algebra. -/
instance instIsTwoSidedHomIdealBot (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsTwoSidedHomIdeal B α (⊥ : Submodule R A) := ⟨by simp, by simp, by simp⟩
/-- The full submodule `⊤` is a two-sided Hom-ideal of every Hom-algebra. -/
instance instIsTwoSidedHomIdealTop (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsTwoSidedHomIdeal B α (⊤ : Submodule R A) :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩

/-- The induced `R`-bilinear product on the quotient module `A ⧸ I` along a two-sided Hom-ideal
`I`. -/
@[expose] def quotientBracket (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [hI : IsTwoSidedHomIdeal B α I] : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ
    ({ toFun := fun x ↦ I.liftQ (I.mkQ.comp (B x)) fun y hy ↦ by
         rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
           Submodule.Quotient.mk_eq_zero]
         exact hI.bracket_mem_left x y hy
       map_add' := fun x₁ x₂ ↦ LinearMap.ext fun qy ↦
         Submodule.Quotient.induction_on I qy fun y ↦ by
           simp only [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
             LinearMap.map_add₂, LinearMap.add_apply, Submodule.Quotient.mk_add]
       map_smul' := fun r x ↦ LinearMap.ext fun qy ↦
         Submodule.Quotient.induction_on I qy fun y ↦ by
           simp only [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
             LinearMap.map_smul₂, RingHom.id_apply, LinearMap.smul_apply,
             Submodule.Quotient.mk_smul] } :
      A →ₗ[R] (A ⧸ I →ₗ[R] A ⧸ I))
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun qy ↦
      Submodule.Quotient.induction_on I qy fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact hI.bracket_mem_right x hx y

/-- Evaluating `quotientBracket B α I` on cosets of `x` and `y` yields the coset of `B x y`. -/
@[simp, grind =] theorem quotientBracket_mk (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (I : Submodule R A) [IsTwoSidedHomIdeal B α I] (x y : A) :
    quotientBracket B α I (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (B x y) := by
  dsimp only [quotientBracket]
  rw [Submodule.liftQ_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply]

/-- The induced `R`-linear twisting endomorphism on the quotient module `A ⧸ I` along a two-sided
Hom-ideal `I`. -/
@[expose] def quotientTwist (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [hI : IsTwoSidedHomIdeal B α I] : Module.End R (A ⧸ I) :=
  I.mapQ I α fun x hx ↦ by
    simpa [Submodule.mem_comap] using hI.twist_mem x hx

/-- Evaluating `quotientTwist B α I` on the coset of `x` yields the coset of `α x`. -/
@[simp, grind =] theorem quotientTwist_mk (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (I : Submodule R A) [IsTwoSidedHomIdeal B α I] (x : A) :
    quotientTwist B α I (Submodule.Quotient.mk x) = Submodule.Quotient.mk (α x) := by
  simp only [quotientTwist, Submodule.mapQ_apply]

/-- Uniqueness of the quotient bracket making `I.mkQ` preserve brackets. -/
theorem quotientBracket_unique (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] (B' : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I))
    (hB' : ∀ x y : A, I.mkQ (B x y) = B' (I.mkQ x) (I.mkQ y)) :
    B' = quotientBracket B α I := by
  ext x y
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, quotientBracket_mk] using (hB' x y).symm

/-- Uniqueness of the quotient twisting map intertwining `I.mkQ`. -/
theorem quotientTwist_unique (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] (α' : Module.End R (A ⧸ I))
    (hα' : ∀ x : A, I.mkQ (α x) = α' (I.mkQ x)) :
    α' = quotientTwist B α I := by
  ext x
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, quotientTwist_mk] using (hα' x).symm

/-- Skew-symmetry descends to every quotient Hom-algebra `A ⧸ I`. -/
theorem quotient_isSkewSymmetric (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] [IsSkewSymmetric B] :
    IsSkewSymmetric (quotientBracket B α I) where
  skew qx qy := by
    rcases Submodule.Quotient.mk_surjective I qx with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective I qy with ⟨y, rfl⟩
    simp only [quotientBracket_mk, IsSkewSymmetric.skew_apply (B := B) x y,
      Submodule.Quotient.mk_neg]
attribute [instance] quotient_isSkewSymmetric

/-- Alternatingness descends to every quotient Hom-algebra `A ⧸ I`. -/
theorem quotient_isAlternating (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] [IsAlternating B] :
    IsAlternating (quotientBracket B α I) where
  self_eq_zero qx := by
    rcases Submodule.Quotient.mk_surjective I qx with ⟨x, rfl⟩
    simp only [quotientBracket_mk, IsAlternating.self_eq_zero_apply (B := B) x,
      Submodule.Quotient.mk_zero]
attribute [instance] quotient_isAlternating

/-- The Hom-Leibniz identity descends to every quotient Hom-algebra `A ⧸ I`. -/
theorem quotient_isHomLeibniz (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] [IsHomLeibniz B α] :
    IsHomLeibniz (quotientBracket B α I) (quotientTwist B α I) where
  hom_leibniz qx qy qz := by
    rcases Submodule.Quotient.mk_surjective I qx with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective I qy with ⟨y, rfl⟩
    rcases Submodule.Quotient.mk_surjective I qz with ⟨z, rfl⟩
    simpa only [quotientBracket_mk, quotientTwist_mk, ← Submodule.Quotient.mk_add] using
      congrArg (Submodule.Quotient.mk (p := I)) (IsHomLeibniz.hom_leibniz_apply (B := B) x y z)
attribute [instance] quotient_isHomLeibniz

/-- The Hom-Lie axioms descend to every quotient Hom-algebra `A ⧸ I`. -/
theorem quotient_isHomLie (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] [IsHomLie B α] :
    IsHomLie (quotientBracket B α I) (quotientTwist B α I) :=
  IsHomLie.of_isSkewSymmetric_and_isHomLeibniz
    (quotient_isSkewSymmetric B α I) (quotient_isHomLeibniz B α I)
attribute [instance] quotient_isHomLie

/-- Multiplicativity descends to every quotient Hom-algebra `A ⧸ I`. -/
theorem quotient_isMultiplicative (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (I : Submodule R A)
    [IsTwoSidedHomIdeal B α I] [IsMultiplicative B α] :
    IsMultiplicative (quotientBracket B α I) (quotientTwist B α I) where
  map_bracket qx qy := by
    rcases Submodule.Quotient.mk_surjective I qx with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective I qy with ⟨y, rfl⟩
    simpa only [quotientBracket_mk, quotientTwist_mk] using
      congrArg (Submodule.Quotient.mk (p := I)) (IsMultiplicative.map_bracket_apply (B := B) x y)
attribute [instance] quotient_isMultiplicative

end SubalgebrasAndIdeals

/-! ### Bundled Hom-algebra morphisms, equivalences, and structure transport -/

/-- A bundled `R`-linear homomorphism of Hom-algebras from `(A₁, B₁, α₁)` to `(A₂, B₂, α₂)`,
preserving the bilinear multiplication and intertwining the twisting endomorphisms. -/
structure Hom {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) extends A₁ →ₗ[R] A₂ where
  /-- Compatibility with the bilinear products: `f (B₁ x y) = B₂ (f x) (f y)`. -/
  map_bracket' : ∀ x y : A₁, toFun (B₁ x y) = B₂ (toFun x) (toFun y)
  /-- Commutation with the twisting maps: `f (α₁ x) = α₂ (f x)`. -/
  comm_twist' : ∀ x : A₁, toFun (α₁ x) = α₂ (toFun x)

namespace Hom

section Basic

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂]
variable [AddCommGroup A₃] [Module R A₃]
variable {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
variable {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
variable {B₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {α₃ : Module.End R A₃}

attribute [coe] Hom.toLinearMap

/-- Coercion from a Hom-algebra morphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (Hom B₁ α₁ B₂ α₂) (A₁ →ₗ[R] A₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `HomBracket.Hom`. -/
instance instFunLike : FunLike (Hom B₁ α₁ B₂ α₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `HomBracket.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom B₁ α₁ B₂ α₂) R A₁ A₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : Hom B₁ α₁ B₂ α₂) : f.toFun = ⇑f := rfl
@[simp, norm_cast] theorem coe_toLinearMap (f : Hom B₁ α₁ B₂ α₂) : ⇑(f : A₁ →ₗ[R] A₂) = f := rfl
@[simp] theorem mk_apply (f : A₁ →ₗ[R] A₂) (hb) (ht) (x : A₁) :
    (⟨f, hb, ht⟩ : Hom B₁ α₁ B₂ α₂) x = f x := rfl
@[simp] theorem toLinearMap_mk (f : A₁ →ₗ[R] A₂) (hb) (ht) :
    ((⟨f, hb, ht⟩ : Hom B₁ α₁ B₂ α₂) : A₁ →ₗ[R] A₂) = f := rfl

/-- A Hom-algebra morphism preserves bilinear brackets. -/
@[simp, grind =]
theorem map_bracket (f : Hom B₁ α₁ B₂ α₂) (x y : A₁) : f (B₁ x y) = B₂ (f x) (f y) :=
  f.map_bracket' x y

/-- A Hom-algebra morphism intertwines the twisting endomorphisms. -/
@[simp, grind =]
theorem comm_twist (f : Hom B₁ α₁ B₂ α₂) (x : A₁) : f (α₁ x) = α₂ (f x) :=
  f.comm_twist' x

/-- Two Hom-algebra morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom B₁ α₁ B₂ α₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The zero `R`-linear map is a Hom-algebra morphism between any two Hom-algebras. -/
instance instZero : Zero (Hom B₁ α₁ B₂ α₂) :=
  ⟨{ toLinearMap := 0, map_bracket' := fun _ _ ↦ by simp, comm_twist' := fun _ ↦ by simp }⟩

@[simp] theorem zero_apply (x : A₁) : (0 : Hom B₁ α₁ B₂ α₂) x = 0 := rfl
/-- `Hom B₁ α₁ B₂ α₂` is inhabited by the zero morphism. -/
instance instInhabited : Inhabited (Hom B₁ α₁ B₂ α₂) := ⟨0⟩

variable (B₁ α₁) in
/-- Identity Hom-algebra morphism on `(A₁, B₁, α₁)`. -/
@[expose] def id : Hom B₁ α₁ B₁ α₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, norm_cast] theorem coe_id : ⇑(id B₁ α₁) = _root_.id := rfl
theorem id_apply (x : A₁) : id B₁ α₁ x = x := rfl
@[simp] theorem toLinearMap_id : (id B₁ α₁ : A₁ →ₗ[R] A₁) = LinearMap.id := rfl

/-- Composition of Hom-algebra morphisms. -/
@[expose] def comp (f : Hom B₂ α₂ B₃ α₃) (g : Hom B₁ α₁ B₂ α₂) : Hom B₁ α₁ B₃ α₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_bracket' _ _ := by simp
  comm_twist' _ := by simp

@[simp, norm_cast]
theorem coe_comp (f : Hom B₂ α₂ B₃ α₃) (g : Hom B₁ α₁ B₂ α₂) : ⇑(f.comp g) = f ∘ g := rfl
theorem comp_apply (f : Hom B₂ α₂ B₃ α₃) (g : Hom B₁ α₁ B₂ α₂) (x : A₁) :
    f.comp g x = f (g x) := rfl
@[simp] theorem toLinearMap_comp (f : Hom B₂ α₂ B₃ α₃) (g : Hom B₁ α₁ B₂ α₂) :
    (f.comp g : A₁ →ₗ[R] A₃) = (f : A₂ →ₗ[R] A₃).comp (g : A₁ →ₗ[R] A₂) := rfl
@[simp] theorem comp_id (f : Hom B₁ α₁ B₂ α₂) : f.comp (id B₁ α₁) = f := rfl
@[simp] theorem id_comp (f : Hom B₁ α₁ B₂ α₂) : (id B₂ α₂).comp f = f := rfl

/-- Associativity of composition of Hom-algebra morphisms. -/
theorem comp_assoc {A₄ : Type*} [AddCommGroup A₄] [Module R A₄]
    {B₄ : A₄ →ₗ[R] A₄ →ₗ[R] A₄} {α₄ : Module.End R A₄}
    (f : Hom B₃ α₃ B₄ α₄) (g : Hom B₂ α₂ B₃ α₃) (h : Hom B₁ α₁ B₂ α₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- Canonical inclusion of a Hom-subalgebra `S` into `(A₁, B₁, α₁)` as a bundled `Hom`. -/
@[expose] def subtypeHom (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁) (S : Submodule R A₁)
    [IsHomSubalgebra B α S] : Hom (restrictBracket B α S) (restrictTwist B α S) B α :=
  ⟨S.subtype, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem subtypeHom_apply (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁)
    (S : Submodule R A₁) [IsHomSubalgebra B α S] (x : S) : subtypeHom B α S x = (x : A₁) := rfl

/-- In a multiplicative Hom-algebra `(A₁, B₁, α₁)`, the twisting map `α₁` is itself an endomorphism
in `Hom B₁ α₁ B₁ α₁`. -/
@[expose] def ofIsMultiplicative (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁)
    [h : IsMultiplicative B α] : Hom B α B α :=
  ⟨α, h.map_bracket, fun _ ↦ rfl⟩

@[simp] theorem ofIsMultiplicative_apply (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁)
    [IsMultiplicative B α] (x : A₁) : ofIsMultiplicative B α x = α x := rfl

/-- The linear range of any Hom-algebra morphism `f` is a Hom-subalgebra of the codomain. -/
theorem isHomSubalgebra_range (f : Hom B₁ α₁ B₂ α₂) :
    IsHomSubalgebra B₂ α₂ (LinearMap.range f.toLinearMap) where
  bracket_mem := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨B₁ x y, f.map_bracket x y⟩
  twist_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨α₁ x, f.comm_twist x⟩

attribute [instance] isHomSubalgebra_range

/-- The linear kernel of any Hom-algebra morphism `f` is a two-sided Hom-ideal of the domain. -/
theorem isTwoSidedHomIdeal_ker (f : Hom B₁ α₁ B₂ α₂) :
    IsTwoSidedHomIdeal B₁ α₁ (LinearMap.ker f.toLinearMap) where
  bracket_mem_left x y hy := by
    rw [LinearMap.mem_ker, coe_toLinearMap] at hy ⊢
    rw [f.map_bracket, hy, map_zero]
  bracket_mem_right x hx y := by
    rw [LinearMap.mem_ker, coe_toLinearMap] at hx ⊢
    rw [f.map_bracket, hx, map_zero, LinearMap.zero_apply]
  twist_mem x hx := by
    rw [LinearMap.mem_ker, coe_toLinearMap] at hx ⊢
    rw [f.comm_twist, hx, map_zero]

attribute [instance] isTwoSidedHomIdeal_ker

/-- Canonical quotient projection `A₁ → A₁ ⧸ I` as a bundled Hom-algebra homomorphism. -/
@[expose] def mkQ (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁) (I : Submodule R A₁)
    [IsTwoSidedHomIdeal B α I] : Hom B α (quotientBracket B α I) (quotientTwist B α I) :=
  ⟨I.mkQ,
    fun x y ↦ by simp only [LinearMap.toFun_eq_coe, Submodule.mkQ_apply, quotientBracket_mk],
    fun x ↦ by simp only [LinearMap.toFun_eq_coe, Submodule.mkQ_apply, quotientTwist_mk]⟩

@[simp] theorem mkQ_apply (B : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁) (I : Submodule R A₁)
    [IsTwoSidedHomIdeal B α I] (x : A₁) : mkQ B α I x = Submodule.Quotient.mk x := rfl

/-- Pushforward of `IsSkewSymmetric` along a surjective Hom-algebra morphism. -/
theorem isSkewSymmetric_of_surjective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Surjective f)
    [IsSkewSymmetric B₁] : IsSkewSymmetric B₂ where
  skew y₁ y₂ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rw [← f.map_bracket, IsSkewSymmetric.skew_apply (B := B₁) x₁ x₂, map_neg, f.map_bracket]

/-- Pushforward of `IsAlternating` along a surjective Hom-algebra morphism. -/
theorem isAlternating_of_surjective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Surjective f)
    [IsAlternating B₁] : IsAlternating B₂ where
  self_eq_zero y := by
    rcases hf y with ⟨x, rfl⟩
    rw [← f.map_bracket, IsAlternating.self_eq_zero_apply (B := B₁) x, map_zero]

/-- Pushforward of `IsHomLie` along a surjective Hom-algebra morphism. -/
theorem isHomLie_of_surjective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Surjective f)
    [IsHomLie B₁ α₁] : IsHomLie B₂ α₂ where
  toIsSkewSymmetric := f.isSkewSymmetric_of_surjective hf
  hom_jacobi y₁ y₂ y₃ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rcases hf y₃ with ⟨x₃, rfl⟩
    have hj := congrArg f (IsHomLie.hom_jacobi_apply (B := B₁) (α := α₁) x₁ x₂ x₃)
    simpa only [map_add, map_zero, f.map_bracket, f.comm_twist] using hj

/-- Pushforward of `IsHomLeibniz` along a surjective Hom-algebra morphism. -/
theorem isHomLeibniz_of_surjective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Surjective f)
    [IsHomLeibniz B₁ α₁] : IsHomLeibniz B₂ α₂ where
  hom_leibniz y₁ y₂ y₃ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    rcases hf y₃ with ⟨x₃, rfl⟩
    have hl := congrArg f (IsHomLeibniz.hom_leibniz_apply (B := B₁) (α := α₁) x₁ x₂ x₃)
    simpa only [map_add, f.map_bracket, f.comm_twist] using hl

/-- Pushforward of `IsMultiplicative` along a surjective Hom-algebra morphism. -/
theorem isMultiplicative_of_surjective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Surjective f)
    [IsMultiplicative B₁ α₁] : IsMultiplicative B₂ α₂ where
  map_bracket y₁ y₂ := by
    rcases hf y₁ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨x₂, rfl⟩
    have hm := congrArg f (IsMultiplicative.map_bracket_apply (B := B₁) (α := α₁) x₁ x₂)
    simpa only [f.map_bracket, f.comm_twist] using hm

end Basic

end Hom

/-- A bundled `R`-linear equivalence of Hom-algebras between `(A₁, B₁, α₁)` and `(A₂, B₂, α₂)`,
preserving the bilinear multiplication and intertwining the twisting endomorphisms. -/
structure Equiv {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) extends A₁ ≃ₗ[R] A₂ where
  /-- Compatibility with the bilinear products: `e (B₁ x y) = B₂ (e x) (e y)`. -/
  map_bracket' : ∀ x y : A₁, toFun (B₁ x y) = B₂ (toFun x) (toFun y)
  /-- Commutation with the twisting maps: `e (α₁ x) = α₂ (e x)`. -/
  comm_twist' : ∀ x : A₁, toFun (α₁ x) = α₂ (toFun x)

namespace Equiv

section Basic

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂]
variable [AddCommGroup A₃] [Module R A₃]
variable {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
variable {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
variable {B₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {α₃ : Module.End R A₃}

/-- Underlying `HomBracket.Hom` of a `HomBracket.Equiv`. -/
@[expose] def toHom (e : Equiv B₁ α₁ B₂ α₂) : Hom B₁ α₁ B₂ α₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  comm_twist' := e.comm_twist'

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a Hom-algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (Equiv B₁ α₁ B₂ α₂) (A₁ ≃ₗ[R] A₂) :=
  ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `HomBracket.Equiv`. -/
instance instEquivLike : EquivLike (Equiv B₁ α₁ B₂ α₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `HomBracket.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv B₁ α₁ B₂ α₂) R A₁ A₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : Equiv B₁ α₁ B₂ α₂) : e.toFun = ⇑e := rfl
@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv B₁ α₁ B₂ α₂) : ⇑(e : A₁ ≃ₗ[R] A₂) = e := rfl
@[simp] theorem coe_toHom (e : Equiv B₁ α₁ B₂ α₂) : ⇑e.toHom = e := rfl
theorem toHom_apply (e : Equiv B₁ α₁ B₂ α₂) (x : A₁) : e.toHom x = e x := rfl
@[simp] theorem mk_apply (e : A₁ ≃ₗ[R] A₂) (hb) (ht) (x : A₁) :
    (⟨e, hb, ht⟩ : Equiv B₁ α₁ B₂ α₂) x = e x := rfl

/-- A Hom-algebra equivalence preserves bilinear brackets. -/
@[simp, grind =]
theorem map_bracket (e : Equiv B₁ α₁ B₂ α₂) (x y : A₁) : e (B₁ x y) = B₂ (e x) (e y) :=
  e.map_bracket' x y

/-- A Hom-algebra equivalence intertwines the twisting endomorphisms. -/
@[simp, grind =]
theorem comm_twist (e : Equiv B₁ α₁ B₂ α₂) (x : A₁) : e (α₁ x) = α₂ (e x) :=
  e.comm_twist' x

/-- Two Hom-algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv B₁ α₁ B₂ α₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (B₁ α₁) in
/-- Identity Hom-algebra equivalence on `(A₁, B₁, α₁)`. -/
@[expose] def refl : Equiv B₁ α₁ B₁ α₁ := ⟨LinearEquiv.refl R A₁, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem refl_apply (x : A₁) : refl B₁ α₁ x = x := rfl
/-- `Equiv B₁ α₁ B₁ α₁` is inhabited by `Equiv.refl`. -/
instance instInhabited : Inhabited (Equiv B₁ α₁ B₁ α₁) := ⟨refl B₁ α₁⟩

/-- Inverse of a Hom-algebra equivalence. -/
@[expose, symm]
def symm (e : Equiv B₁ α₁ B₂ α₂) : Equiv B₂ α₂ B₁ α₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm (B₂ x y)) = B₂ x y :=
      e.toLinearEquiv.apply_symm_apply (B₂ x y)
    change e (e.toLinearEquiv.symm (B₂ x y)) =
      e (B₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hxy, map_bracket, hx, hy]
  comm_twist' x := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hax : e (e.toLinearEquiv.symm (α₂ x)) = α₂ x :=
      e.toLinearEquiv.apply_symm_apply (α₂ x)
    change e (e.toLinearEquiv.symm (α₂ x)) = e (α₁ (e.toLinearEquiv.symm x))
    rw [hax, comm_twist, hx]

@[simp] theorem symm_apply_apply (e : Equiv B₁ α₁ B₂ α₂) (x : A₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x
@[simp] theorem apply_symm_apply (e : Equiv B₁ α₁ B₂ α₂) (x : A₂) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x
@[simp] theorem toLinearEquiv_symm (e : Equiv B₁ α₁ B₂ α₂) :
    (e.symm : A₂ ≃ₗ[R] A₁) = (e : A₁ ≃ₗ[R] A₂).symm := rfl
@[simp] theorem symm_symm (e : Equiv B₁ α₁ B₂ α₂) : e.symm.symm = e := rfl
@[simp] theorem symm_refl : (refl B₁ α₁).symm = refl B₁ α₁ := rfl

/-- Composition of Hom-algebra equivalences. -/
@[expose, trans]
def trans (e₁ : Equiv B₁ α₁ B₂ α₂) (e₂ : Equiv B₂ α₂ B₃ α₃) : Equiv B₁ α₁ B₃ α₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' _ _ := by simp
  comm_twist' _ := by simp

@[simp] theorem trans_apply (e₁ : Equiv B₁ α₁ B₂ α₂) (e₂ : Equiv B₂ α₂ B₃ α₃) (x : A₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl
@[simp] theorem refl_trans (e : Equiv B₁ α₁ B₂ α₂) : (refl B₁ α₁).trans e = e := rfl
@[simp] theorem trans_refl (e : Equiv B₁ α₁ B₂ α₂) : e.trans (refl B₂ α₂) = e := rfl
@[simp] theorem self_trans_symm (e : Equiv B₁ α₁ B₂ α₂) : e.trans e.symm = refl B₁ α₁ :=
  ext e.symm_apply_apply
@[simp] theorem symm_trans_self (e : Equiv B₁ α₁ B₂ α₂) : e.symm.trans e = refl B₂ α₂ :=
  ext e.apply_symm_apply

/-- Forward transport of `IsSkewSymmetric` along a `HomBracket.Equiv`. -/
theorem isSkewSymmetric (e : Equiv B₁ α₁ B₂ α₂) [IsSkewSymmetric B₁] : IsSkewSymmetric B₂ :=
  e.toHom.isSkewSymmetric_of_surjective e.toLinearEquiv.surjective
/-- Equivalence invariance of `IsSkewSymmetric` along a `HomBracket.Equiv`. -/
theorem isSkewSymmetric_iff_of_equiv (e : Equiv B₁ α₁ B₂ α₂) :
    IsSkewSymmetric B₁ ↔ IsSkewSymmetric B₂ :=
  ⟨fun _ ↦ e.isSkewSymmetric, fun _ ↦ e.symm.isSkewSymmetric⟩

/-- Forward transport of `IsAlternating` along a `HomBracket.Equiv`. -/
theorem isAlternating (e : Equiv B₁ α₁ B₂ α₂) [IsAlternating B₁] : IsAlternating B₂ :=
  e.toHom.isAlternating_of_surjective e.toLinearEquiv.surjective
/-- Equivalence invariance of `IsAlternating` along a `HomBracket.Equiv`. -/
theorem isAlternating_iff_of_equiv (e : Equiv B₁ α₁ B₂ α₂) :
    IsAlternating B₁ ↔ IsAlternating B₂ :=
  ⟨fun _ ↦ e.isAlternating, fun _ ↦ e.symm.isAlternating⟩

/-- Forward transport of `IsHomLie` along a `HomBracket.Equiv`. -/
theorem isHomLie (e : Equiv B₁ α₁ B₂ α₂) [IsHomLie B₁ α₁] : IsHomLie B₂ α₂ :=
  e.toHom.isHomLie_of_surjective e.toLinearEquiv.surjective
/-- Equivalence invariance of `IsHomLie` along a `HomBracket.Equiv`. -/
theorem isHomLie_iff_of_equiv (e : Equiv B₁ α₁ B₂ α₂) :
    IsHomLie B₁ α₁ ↔ IsHomLie B₂ α₂ :=
  ⟨fun _ ↦ e.isHomLie, fun _ ↦ e.symm.isHomLie⟩

/-- Forward transport of `IsHomLeibniz` along a `HomBracket.Equiv`. -/
theorem isHomLeibniz (e : Equiv B₁ α₁ B₂ α₂) [IsHomLeibniz B₁ α₁] : IsHomLeibniz B₂ α₂ :=
  e.toHom.isHomLeibniz_of_surjective e.toLinearEquiv.surjective
/-- Equivalence invariance of `IsHomLeibniz` along a `HomBracket.Equiv`. -/
theorem isHomLeibniz_iff_of_equiv (e : Equiv B₁ α₁ B₂ α₂) :
    IsHomLeibniz B₁ α₁ ↔ IsHomLeibniz B₂ α₂ :=
  ⟨fun _ ↦ e.isHomLeibniz, fun _ ↦ e.symm.isHomLeibniz⟩

/-- Forward transport of `IsMultiplicative` along a `HomBracket.Equiv`. -/
theorem isMultiplicative (e : Equiv B₁ α₁ B₂ α₂) [IsMultiplicative B₁ α₁] :
    IsMultiplicative B₂ α₂ :=
  e.toHom.isMultiplicative_of_surjective e.toLinearEquiv.surjective
/-- Equivalence invariance of `IsMultiplicative` along a `HomBracket.Equiv`. -/
theorem isMultiplicative_iff_of_equiv (e : Equiv B₁ α₁ B₂ α₂) :
    IsMultiplicative B₁ α₁ ↔ IsMultiplicative B₂ α₂ :=
  ⟨fun _ ↦ e.isMultiplicative, fun _ ↦ e.symm.isMultiplicative⟩

end Basic

end Equiv

namespace Hom

section Isomorphisms

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
variable {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
variable {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}

/-- First Isomorphism Theorem for Hom-algebras: any `Hom B₁ α₁ B₂ α₂` induces an equivalence
`A₁ ⧸ ker f ≃ im f` between the quotient Hom-algebra and the Hom-subalgebra range. -/
@[expose] noncomputable def quotKerEquivRange (f : Hom B₁ α₁ B₂ α₂) :
    Equiv (quotientBracket B₁ α₁ (LinearMap.ker f.toLinearMap))
      (quotientTwist B₁ α₁ (LinearMap.ker f.toLinearMap))
      (restrictBracket B₂ α₂ (LinearMap.range f.toLinearMap))
      (restrictTwist B₂ α₂ (LinearMap.range f.toLinearMap)) where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange
  map_bracket' qx qy := by
    rcases Submodule.Quotient.mk_surjective (LinearMap.ker f.toLinearMap) qx with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective (LinearMap.ker f.toLinearMap) qy with ⟨y, rfl⟩
    apply Subtype.ext
    change (f.toLinearMap.quotKerEquivRange _ : A₂) =
      (restrictBracket B₂ α₂ _ (f.toLinearMap.quotKerEquivRange _)
        (f.toLinearMap.quotKerEquivRange _) : A₂)
    simp only [quotientBracket_mk, coe_restrictBracket_apply, LinearMap.quotKerEquivRange_apply_mk,
      coe_toLinearMap, f.map_bracket]
  comm_twist' qx := by
    rcases Submodule.Quotient.mk_surjective (LinearMap.ker f.toLinearMap) qx with ⟨x, rfl⟩
    apply Subtype.ext
    change (f.toLinearMap.quotKerEquivRange _ : A₂) =
      (restrictTwist B₂ α₂ _ (f.toLinearMap.quotKerEquivRange _) : A₂)
    simp only [quotientTwist_mk, coe_restrictTwist_apply, LinearMap.quotKerEquivRange_apply_mk,
      coe_toLinearMap, f.comm_twist]

@[simp] theorem quotKerEquivRange_mk (f : Hom B₁ α₁ B₂ α₂) (x : A₁) :
    (quotKerEquivRange f (Submodule.Quotient.mk x) : A₂) = f x :=
  LinearMap.quotKerEquivRange_apply_mk f.toLinearMap x

/-- Any bijective Hom-algebra morphism promotes to a bundled `HomBracket.Equiv`, whose `.symm`
provides its Hom-algebra inverse morphism. -/
@[expose] noncomputable def equivOfBijective (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Bijective f) :
    Equiv B₁ α₁ B₂ α₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_bracket' x y := f.map_bracket x y
  comm_twist' x := f.comm_twist x

@[simp] theorem equivOfBijective_apply (f : Hom B₁ α₁ B₂ α₂) (hf : Function.Bijective f)
    (x : A₁) : equivOfBijective f hf x = f x := rfl

end Isomorphisms

end Hom

/-! ### Concrete non-vacuity and class-separation witnesses -/

section Witnesses

variable (R : Type u) [CommRing R]

/-- Rank-3 alternating Hom-Lie bracket on `R × R × R` determined on the standard basis by
`B e₁ e₂ = e₂`, `B e₂ e₃ = e₃`, and `B e₁ e₃ = 0`. -/
@[expose] def rankThreeBracket : (R × R × R) →ₗ[R] (R × R × R) →ₗ[R] (R × R × R) :=
  LinearMap.mk₂ R
    (fun x y ↦ (0, x.1 * y.2.1 - x.2.1 * y.1, x.2.1 * y.2.2 - x.2.2 * y.2.1))
    (fun x y z ↦ Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp; ring)))
    (fun r x y ↦ Prod.ext (by simp)
      (Prod.ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring)))
    (fun x y z ↦ Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp; ring)))
    (fun r x y ↦ Prod.ext (by simp)
      (Prod.ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring)))

@[simp, grind =]
theorem rankThreeBracket_apply (x y : R × R × R) :
    rankThreeBracket R x y =
      (0, x.1 * y.2.1 - x.2.1 * y.1, x.2.1 * y.2.2 - x.2.2 * y.2.1) := rfl

/-- Linear twisting endomorphism `rankThreeTwist R (x₁, x₂, x₃) = (x₁, 0, x₂)` on `R × R × R`. -/
@[expose] def rankThreeTwist : Module.End R (R × R × R) where
  toFun x := (x.1, 0, x.2.1)
  map_add' _ _ := Prod.ext rfl (Prod.ext (by simp) rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (by simp) rfl)

@[simp, grind =]
theorem rankThreeTwist_apply (x : R × R × R) :
    rankThreeTwist R x = (x.1, 0, x.2.1) := rfl

/-- `rankThreeBracket R` is alternating (`B x x = 0`) over every commutative ring `R`. -/
theorem isAlternating_rankThreeBracket : IsAlternating (rankThreeBracket R) where
  self_eq_zero x := Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp; ring))

attribute [instance] isAlternating_rankThreeBracket

/-- `(R × R × R, rankThreeBracket R, rankThreeTwist R)` is an alternating Hom-Lie algebra over
every commutative ring `R`. -/
theorem isHomLie_rankThreeBracket_rankThreeTwist :
    IsHomLie (rankThreeBracket R) (rankThreeTwist R) where
  toIsSkewSymmetric := @IsAlternating.toIsSkewSymmetric R (R × R × R) _ _ _ _
    (isAlternating_rankThreeBracket R)
  hom_jacobi x y z := Prod.ext
    (by simp only [rankThreeBracket_apply, Prod.fst_add, Prod.fst_zero, add_zero])
    (Prod.ext
      (by
        simp only [rankThreeBracket_apply, rankThreeTwist_apply, Prod.snd_add, Prod.fst_add,
          Prod.fst_zero, Prod.snd_zero]
        ring)
      (by
        simp only [rankThreeBracket_apply, rankThreeTwist_apply, Prod.snd_add, Prod.snd_zero]
        ring))

attribute [instance] isHomLie_rankThreeBracket_rankThreeTwist

/-- Over every nontrivial commutative ring `R`, `(R × R × R, rankThreeBracket R, rankThreeTwist R)`
is not multiplicative. -/
theorem not_isMultiplicative_rankThreeBracket [Nontrivial R] :
    ¬ IsMultiplicative (rankThreeBracket R) (rankThreeTwist R) := by
  intro h
  have hval := congrArg (fun x : R × R × R ↦ x.2.2)
    (h.map_bracket ((1 : R), 0, 0) (0, (1 : R), 0))
  simp at hval

/-- Over every nontrivial commutative ring `R`, `(R × R × R, rankThreeBracket R)` fails the
untwisted Jacobi identity and hence is not an untwisted Lie algebra. -/
theorem not_isHomLie_rankThreeBracket_id [Nontrivial R] :
    ¬ IsHomLie (rankThreeBracket R) (LinearMap.id : Module.End R (R × R × R)) := by
  intro h
  have hval := congrArg (fun x : R × R × R ↦ x.2.2)
    (h.hom_jacobi ((1 : R), 0, 0) (0, (1 : R), 0) (0, 0, (1 : R)))
  simp at hval

/-- The non-skew-symmetric hemisemidirect bilinear bracket `hemiBracket R (x₁, x₂) (y₁, y₂) =
(0, x₁ y₂)` on `R × R`. -/
@[expose] def hemiBracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R
    (fun x y ↦ (0, x.1 * y.2))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_mk, smul_eq_mul]; ring))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.snd_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ring))

@[simp, grind =]
theorem hemiBracket_apply (x y : R × R) :
    hemiBracket R x y = (0, x.1 * y.2) := rfl

/-- Two-parameter diagonal twisting map `hemiTwist R r s (x₁, x₂) = (r * x₁, s * x₂)` on
`R × R`. -/
@[expose] def hemiTwist (r s : R) : Module.End R (R × R) where
  toFun x := (r * x.1, s * x.2)
  map_add' x y := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' c x := Prod.ext
    (by simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul]; ring)
    (by simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)

@[simp, grind =]
theorem hemiTwist_apply (r s : R) (x : R × R) :
    hemiTwist R r s x = (r * x.1, s * x.2) := rfl

/-- For all scalars `r, s : R`, `(R × R, hemiBracket R, hemiTwist R r s)` is a Hom-Leibniz
algebra. -/
theorem isHomLeibniz_hemiBracket_hemiTwist (r s : R) :
    IsHomLeibniz (hemiBracket R) (hemiTwist R r s) where
  hom_leibniz x y z := Prod.ext (by simp)
    (by simp only [hemiBracket_apply, hemiTwist_apply, Prod.snd_add]; ring)

attribute [instance] isHomLeibniz_hemiBracket_hemiTwist

/-- Whenever `r = 1`, `(R × R, hemiBracket R, hemiTwist R 1 s)` is multiplicative. -/
theorem isMultiplicative_hemiBracket_hemiTwist_one (s : R) :
    IsMultiplicative (hemiBracket R) (hemiTwist R 1 s) where
  map_bracket x y := Prod.ext (by simp) (by simp only [hemiBracket_apply, hemiTwist_apply]; ring)

/-- Over any nontrivial commutative ring `R`, `hemiBracket R` is not skew-symmetric (even in
characteristic `2`). -/
theorem not_isSkewSymmetric_hemiBracket [Nontrivial R] :
    ¬ IsSkewSymmetric (hemiBracket R) := by
  intro h
  have hval := congrArg Prod.snd (h.skew ((1 : R), 0) (0, (1 : R)))
  simp at hval

/-- Explicit separation witness: over any nontrivial commutative ring `R`, `(R × R, hemiBracket R,
hemiTwist R 1 s)` is a multiplicative Hom-Leibniz algebra that is not a Hom-Lie algebra. -/
theorem not_isHomLie_hemiBracket [Nontrivial R] (s : R) :
    IsHomLeibniz (hemiBracket R) (hemiTwist R 1 s) ∧
      IsMultiplicative (hemiBracket R) (hemiTwist R 1 s) ∧
        ¬ IsHomLie (hemiBracket R) (hemiTwist R 1 s) :=
  ⟨isHomLeibniz_hemiBracket_hemiTwist R 1 s,
    isMultiplicative_hemiBracket_hemiTwist_one R s,
    fun h ↦ not_isSkewSymmetric_hemiBracket R h.toIsSkewSymmetric⟩

end Witnesses

end HomBracket
