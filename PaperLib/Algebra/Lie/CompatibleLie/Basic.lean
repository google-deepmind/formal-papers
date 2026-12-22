module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient

import Mathlib.Tactic.Abel

/-!
# Compatible Lie Algebras, Morphisms, Ideals, and Nilpotency

This module develops the foundational theory of compatible Lie algebras over a commutative ring
`R`: pairs of compatible Lie brackets on an `R`-module, characterization via linear combinations,
type synonyms bridging to Mathlib's `LieAlgebra`, homomorphisms and skew-homomorphisms,
subalgebras, ideals, centers, quotients, lower and upper central series, and equivalent
characterizations of nilpotency.

## Main declarations

* `CompatibleLie.CompatibleLieRing`, `CompatibleLie.CompatibleLieAlgebra`: typeclasses equipping an
  abelian group / `R`-module `L` with two compatible Lie brackets.
* `CompatibleLie.CompatibleLieAlgebra.compatible_iff_add_lieAlgebra`,
  `CompatibleLie.CompatibleLieAlgebra.compatible_iff_forall_linearComb_lieAlgebra`: linear-comb
  characterizations of `MixedJacobi`.
* `CompatibleLie.CompatibleLieAlgebra.{FirstLie, SecondLie, LinearCombLie, Switched}`: canonical
  type synonyms exposing `LieAlgebra` instances and the bracket-swapped compatible Lie algebra.
* `CompatibleLie.{CompatibleLieHom, CompatibleLieEquiv, CompatibleLieSkewHom}` and
  `CompatibleLie.{CompatibleLieSkewEquiv}` (`IsSkewIsomorphic`, `IsAmbiIsomorphic`): morphisms,
  skew-morphisms, and isomorphism relations.
* `CompatibleLie.{CompatibleLieSubalgebra, CompatibleLieIdeal}`, `CompatibleLieAlgebra.center`,
  `CompatibleLieAlgebra.IsAbelian`: subalgebras, ideals, centers, abelianness, and quotients.
* `CompatibleLie.CompatibleLieAlgebra.{commutator, lowerCentralSeries, upperCentralSeries}`,
  `CompatibleLie.CompatibleLieAlgebra.{IsNilpotent, isNilpotent_iff_upperCentralSeries}`,
  `CompatibleLie.CompatibleLieAlgebra.{isNilpotent_iff_exists_ideal_chain}`,
  `CompatibleLie.CompatibleLieAlgebra.{isNilpotent_iff_nested_brackets}`,
  `CompatibleLie.CompatibleLieAlgebra.{center_ne_bot_of_isNilpotent}`,
  `CompatibleLie.CompatibleLieAlgebra.{isNilpotent_iff_quotient_center}`,
  `CompatibleLie.CompatibleLieAlgebra.IsNilpotent.{firstLie, secondLie, linearComb, switched_iff}`:
  central series and nilpotency criteria.

## References

* Manuel Ladra, Bernardo Leite da Cunha, Samuel A. Lopes, *A classification of nilpotent
  compatible Lie algebras*, arXiv:2406.04036 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace CompatibleLie

/-- A compatible Lie ring is an additive commutative group `L` equipped with two bi-additive
alternating Lie brackets `bracket₁` and `bracket₂` satisfying the mixed Jacobi identity. -/
class CompatibleLieRing (L : Type v) [AddCommGroup L] where
  /-- The first Lie bracket. -/
  bracket₁ : L →+ L →+ L
  /-- The second Lie bracket. -/
  bracket₂ : L →+ L →+ L
  /-- Alternativity of the first bracket. -/
  bracket₁_self : ∀ x : L, bracket₁ x x = 0
  /-- Jacobi identity (in Leibniz form) for the first bracket. -/
  leibniz₁ : ∀ x y z : L,
    bracket₁ x (bracket₁ y z) = bracket₁ (bracket₁ x y) z + bracket₁ y (bracket₁ x z)
  /-- Alternativity of the second bracket. -/
  bracket₂_self : ∀ x : L, bracket₂ x x = 0
  /-- Jacobi identity (in Leibniz form) for the second bracket. -/
  leibniz₂ : ∀ x y z : L,
    bracket₂ x (bracket₂ y z) = bracket₂ (bracket₂ x y) z + bracket₂ y (bracket₂ x z)
  /-- The mixed Jacobi identity coupling the two Lie brackets. -/
  mixed_jacobi : ∀ x y z : L,
    bracket₂ (bracket₁ x y) z + bracket₂ (bracket₁ y z) x + bracket₂ (bracket₁ z x) y +
    bracket₁ (bracket₂ x y) z + bracket₁ (bracket₂ y z) x + bracket₁ (bracket₂ z x) y = 0

/-- A compatible Lie algebra over a commutative ring `R` is a compatible Lie ring `L` that is also
an `R`-module such that both brackets are `R`-bilinear. -/
class CompatibleLieAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L]
    [Module R L] [CompatibleLieRing L] where
  /-- `R`-linearity of the first bracket in the second argument. -/
  lie₁_smul : ∀ (r : R) (x y : L),
    CompatibleLieRing.bracket₁ x (r • y) = r • CompatibleLieRing.bracket₁ x y
  /-- `R`-linearity of the second bracket in the second argument. -/
  lie₂_smul : ∀ (r : R) (x y : L),
    CompatibleLieRing.bracket₂ x (r • y) = r • CompatibleLieRing.bracket₂ x y

/-- Scoped notation `⁅x, y⁆₁` for the first bracket of a compatible Lie ring. -/
scoped notation "⁅" x ", " y "⁆₁" => CompatibleLieRing.bracket₁ x y

/-- Scoped notation `⁅x, y⁆₂` for the second bracket of a compatible Lie ring. -/
scoped notation "⁅" x ", " y "⁆₂" => CompatibleLieRing.bracket₂ x y

namespace CompatibleLieAlgebra

section BasicLemmas

variable {L : Type v} [AddCommGroup L] [CompatibleLieRing L]

@[simp]
theorem bracket₁_self_apply (x : L) : (⁅x, x⁆₁ : L) = 0 :=
  CompatibleLieRing.bracket₁_self x

@[simp]
theorem bracket₂_self_apply (x : L) : (⁅x, x⁆₂ : L) = 0 :=
  CompatibleLieRing.bracket₂_self x

theorem bracket₁_skew (x y : L) : (⁅x, y⁆₁ : L) = -⁅y, x⁆₁ := by
  have h : (⁅x + y, x + y⁆₁ : L) = 0 := bracket₁_self_apply (x + y)
  simp only [map_add, AddMonoidHom.add_apply, bracket₁_self_apply, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem bracket₂_skew (x y : L) : (⁅x, y⁆₂ : L) = -⁅y, x⁆₂ := by
  have h : (⁅x + y, x + y⁆₂ : L) = 0 := bracket₂_self_apply (x + y)
  simp only [map_add, AddMonoidHom.add_apply, bracket₂_self_apply, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem jacobi₁ (x y z : L) :
    (⁅⁅x, y⁆₁, z⁆₁ : L) + ⁅⁅y, z⁆₁, x⁆₁ + ⁅⁅z, x⁆₁, y⁆₁ = 0 := by
  have h1 := CompatibleLieRing.leibniz₁ x y z
  have h2 : (⁅x, ⁅y, z⁆₁⁆₁ : L) = -⁅⁅y, z⁆₁, x⁆₁ := bracket₁_skew x ⁅y, z⁆₁
  have h3 : (⁅y, ⁅x, z⁆₁⁆₁ : L) = ⁅⁅z, x⁆₁, y⁆₁ := by
    rw [bracket₁_skew x z, map_neg, bracket₁_skew y ⁅z, x⁆₁, neg_neg]
  rw [h2, h3] at h1
  calc
    (⁅⁅x, y⁆₁, z⁆₁ : L) + ⁅⁅y, z⁆₁, x⁆₁ + ⁅⁅z, x⁆₁, y⁆₁
      = (⁅⁅x, y⁆₁, z⁆₁ + ⁅⁅z, x⁆₁, y⁆₁) + ⁅⁅y, z⁆₁, x⁆₁ := by abel
    _ = -⁅⁅y, z⁆₁, x⁆₁ + ⁅⁅y, z⁆₁, x⁆₁ := by rw [← h1]
    _ = 0 := neg_add_cancel _

theorem jacobi₂ (x y z : L) :
    (⁅⁅x, y⁆₂, z⁆₂ : L) + ⁅⁅y, z⁆₂, x⁆₂ + ⁅⁅z, x⁆₂, y⁆₂ = 0 := by
  have h1 := CompatibleLieRing.leibniz₂ x y z
  have h2 : (⁅x, ⁅y, z⁆₂⁆₂ : L) = -⁅⁅y, z⁆₂, x⁆₂ := bracket₂_skew x ⁅y, z⁆₂
  have h3 : (⁅y, ⁅x, z⁆₂⁆₂ : L) = ⁅⁅z, x⁆₂, y⁆₂ := by
    rw [bracket₂_skew x z, map_neg, bracket₂_skew y ⁅z, x⁆₂, neg_neg]
  rw [h2, h3] at h1
  calc
    (⁅⁅x, y⁆₂, z⁆₂ : L) + ⁅⁅y, z⁆₂, x⁆₂ + ⁅⁅z, x⁆₂, y⁆₂
      = (⁅⁅x, y⁆₂, z⁆₂ + ⁅⁅z, x⁆₂, y⁆₂) + ⁅⁅y, z⁆₂, x⁆₂ := by abel
    _ = -⁅⁅y, z⁆₂, x⁆₂ + ⁅⁅y, z⁆₂, x⁆₂ := by rw [← h1]
    _ = 0 := neg_add_cancel _

@[simp]
theorem smul_bracket₁ {R : Type u} [CommRing R] [Module R L] [CompatibleLieAlgebra R L]
    (r : R) (x y : L) : (⁅r • x, y⁆₁ : L) = r • ⁅x, y⁆₁ := by
  rw [bracket₁_skew (r • x) y, CompatibleLieAlgebra.lie₁_smul, ← smul_neg, ← bracket₁_skew x y]

@[simp]
theorem bracket₁_smul {R : Type u} [CommRing R] [Module R L] [CompatibleLieAlgebra R L]
    (r : R) (x y : L) : (⁅x, r • y⁆₁ : L) = r • ⁅x, y⁆₁ :=
  CompatibleLieAlgebra.lie₁_smul r x y

@[simp]
theorem smul_bracket₂ {R : Type u} [CommRing R] [Module R L] [CompatibleLieAlgebra R L]
    (r : R) (x y : L) : (⁅r • x, y⁆₂ : L) = r • ⁅x, y⁆₂ := by
  rw [bracket₂_skew (r • x) y, CompatibleLieAlgebra.lie₂_smul, ← smul_neg, ← bracket₂_skew x y]

@[simp]
theorem bracket₂_smul {R : Type u} [CommRing R] [Module R L] [CompatibleLieAlgebra R L]
    (r : R) (x y : L) : (⁅x, r • y⁆₂ : L) = r • ⁅x, y⁆₂ :=
  CompatibleLieAlgebra.lie₂_smul r x y

end BasicLemmas

section Characterization

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The mixed Jacobi identity for two `R`-bilinear maps `b₁, b₂`. -/
def MixedJacobi (b₁ b₂ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    b₂ (b₁ x y) z + b₂ (b₁ y z) x + b₂ (b₁ z x) y +
    b₁ (b₂ x y) z + b₁ (b₂ y z) x + b₁ (b₂ z x) y = 0

private lemma bilin_skew_of_self {b : L →ₗ[R] L →ₗ[R] L} (hself : ∀ x, b x x = 0) (u v : L) :
    b u v = -b v u := by
  have h := hself (u + v)
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma mixedJacobi_iff_leibniz {b₁ b₂ : L →ₗ[R] L →ₗ[R] L}
    (hself₁ : ∀ x, b₁ x x = 0) (hself₂ : ∀ x, b₂ x x = 0) (x y z : L) :
    (b₂ (b₁ x y) z + b₂ (b₁ y z) x + b₂ (b₁ z x) y +
      b₁ (b₂ x y) z + b₁ (b₂ y z) x + b₁ (b₂ z x) y = 0) ↔
      (b₂ x (b₁ y z) + b₁ x (b₂ y z) =
        b₂ (b₁ x y) z + b₂ y (b₁ x z) + b₁ (b₂ x y) z + b₁ y (b₂ x z)) := by
  have e1 : b₂ (b₁ y z) x = -b₂ x (b₁ y z) := bilin_skew_of_self hself₂ _ _
  have e2 : b₁ (b₂ y z) x = -b₁ x (b₂ y z) := bilin_skew_of_self hself₁ _ _
  have e3 : b₂ (b₁ z x) y = b₂ y (b₁ x z) := by
    rw [bilin_skew_of_self hself₁ z x, map_neg, LinearMap.neg_apply,
      bilin_skew_of_self hself₂ _ y, neg_neg]
  have e4 : b₁ (b₂ z x) y = b₁ y (b₂ x z) := by
    rw [bilin_skew_of_self hself₂ z x, map_neg, LinearMap.neg_apply,
      bilin_skew_of_self hself₁ _ y, neg_neg]
  rw [e1, e2, e3, e4]
  constructor
  · intro h
    have h1 : (b₂ x (b₁ y z) + b₁ x (b₂ y z)) -
        (b₂ (b₁ x y) z + b₂ y (b₁ x z) + b₁ (b₂ x y) z + b₁ y (b₂ x z)) =
        -(b₂ (b₁ x y) z + -b₂ x (b₁ y z) + b₂ y (b₁ x z) +
          b₁ (b₂ x y) z + -b₁ x (b₂ y z) + b₁ y (b₂ x z)) := by abel
    rw [h, neg_zero] at h1
    exact eq_of_sub_eq_zero h1
  · intro h
    have h1 : b₂ (b₁ x y) z + -b₂ x (b₁ y z) + b₂ y (b₁ x z) +
        b₁ (b₂ x y) z + -b₁ x (b₂ y z) + b₁ y (b₂ x z) =
        (b₂ (b₁ x y) z + b₂ y (b₁ x z) + b₁ (b₂ x y) z + b₁ y (b₂ x z)) -
          (b₂ x (b₁ y z) + b₁ x (b₂ y z)) := by abel
    rw [h1, h, sub_self]

/-- Given two `R`-bilinear Lie brackets `b₁, b₂` satisfying `MixedJacobi b₁ b₂`, any linear
combination `a • b₁ + c • b₂` satisfies the Jacobi identity in Leibniz form. -/
theorem linearComb_leibniz_of_mixedJacobi {b₁ b₂ : L →ₗ[R] L →ₗ[R] L}
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hmix : MixedJacobi b₁ b₂) (a c : R) (x y z : L) :
    let b := a • b₁ + c • b₂
    b x (b y z) = b (b x y) z + b y (b x z) := by
  intro b
  have hm' := (mixedJacobi_iff_leibniz hself₁ hself₂ x y z).mp (hmix x y z)
  simp only [b, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  calc
    a • (a • b₁ x (b₁ y z) + c • b₂ x (b₁ y z)) + c • (a • b₁ x (b₂ y z) + c • b₂ x (b₂ y z))
      = (a * a) • b₁ x (b₁ y z) + (c * c) • b₂ x (b₂ y z) +
          (a * c) • (b₂ x (b₁ y z) + b₁ x (b₂ y z)) := by
        simp only [smul_add, smul_smul, mul_comm c a]; abel
    _ = (a * a) • (b₁ (b₁ x y) z + b₁ y (b₁ x z)) + (c * c) • (b₂ (b₂ x y) z + b₂ y (b₂ x z)) +
          (a * c) • (b₂ (b₁ x y) z + b₂ y (b₁ x z) + b₁ (b₂ x y) z + b₁ y (b₂ x z)) := by
        rw [hleib₁ x y z, hleib₂ x y z, hm']
    _ = (a • (a • b₁ (b₁ x y) z + c • b₂ (b₁ x y) z) +
          c • (a • b₁ (b₂ x y) z + c • b₂ (b₂ x y) z)) +
        (a • (a • b₁ y (b₁ x z) + c • b₂ y (b₁ x z)) +
          c • (a • b₁ y (b₂ x z) + c • b₂ y (b₂ x z))) := by
        simp only [smul_add, smul_smul, mul_comm c a]; abel

/-- Given two Lie brackets `b₁, b₂`, if `b₁ + b₂` satisfies the Jacobi identity in Leibniz form,
then `MixedJacobi b₁ b₂` holds. -/
theorem mixedJacobi_of_add_leibniz {b₁ b₂ : L →ₗ[R] L →ₗ[R] L}
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hadd : ∀ x y z,
      (b₁ + b₂) x ((b₁ + b₂) y z) = (b₁ + b₂) ((b₁ + b₂) x y) z + (b₁ + b₂) y ((b₁ + b₂) x z)) :
    MixedJacobi b₁ b₂ := by
  intro x y z
  refine (mixedJacobi_iff_leibniz hself₁ hself₂ x y z).mpr ?_
  have ha := hadd x y z
  simp only [LinearMap.add_apply, map_add] at ha
  rw [hleib₁ x y z, hleib₂ x y z] at ha
  have h2 : (b₁ (b₁ x y) z + b₂ (b₂ x y) z + b₁ y (b₁ x z) + b₂ y (b₂ x z)) +
      (b₂ x (b₁ y z) + b₁ x (b₂ y z)) =
      (b₁ (b₁ x y) z + b₂ (b₂ x y) z + b₁ y (b₁ x z) + b₂ y (b₂ x z)) +
      (b₂ (b₁ x y) z + b₂ y (b₁ x z) + b₁ (b₂ x y) z + b₁ y (b₂ x z)) := by
    calc _ = (b₁ (b₁ x y) z + b₁ y (b₁ x z)) + b₂ x (b₁ y z) +
            (b₁ x (b₂ y z) + (b₂ (b₂ x y) z + b₂ y (b₂ x z))) := by abel
      _ = _ := by rw [ha]; abel
  exact add_left_cancel h2

/-- Two bilinear Lie brackets satisfy `MixedJacobi` if and only if their sum `b₁ + b₂` satisfies
the Leibniz identity (and thus defines a Lie algebra). -/
theorem compatible_iff_add_lieAlgebra {b₁ b₂ : L →ₗ[R] L →ₗ[R] L}
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z)) :
    MixedJacobi b₁ b₂ ↔
      ∀ x y z : L,
        (b₁ + b₂) x ((b₁ + b₂) y z) =
          (b₁ + b₂) ((b₁ + b₂) x y) z + (b₁ + b₂) y ((b₁ + b₂) x z) :=
  ⟨fun hmix x y z ↦ by
    simpa using linearComb_leibniz_of_mixedJacobi hself₁ hleib₁ hself₂ hleib₂ hmix 1 1 x y z,
   mixedJacobi_of_add_leibniz hself₁ hleib₁ hself₂ hleib₂⟩

/-- Two bilinear Lie brackets satisfy `MixedJacobi` if and only if every linear combination
`a • b₁ + c • b₂` satisfies the Leibniz identity. -/
theorem compatible_iff_forall_linearComb_lieAlgebra {b₁ b₂ : L →ₗ[R] L →ₗ[R] L}
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z)) :
    MixedJacobi b₁ b₂ ↔
      ∀ (a c : R) (x y z : L),
        let b := a • b₁ + c • b₂
        b x (b y z) = b (b x y) z + b y (b x z) :=
  ⟨fun hmix a c x y z ↦
    linearComb_leibniz_of_mixedJacobi hself₁ hleib₁ hself₂ hleib₂ hmix a c x y z,
   fun h ↦ mixedJacobi_of_add_leibniz hself₁ hleib₁ hself₂ hleib₂ fun x y z ↦ by
    simpa using h 1 1 x y z⟩

/-- Construct a `CompatibleLieRing` from two `R`-bilinear Lie brackets satisfying
`MixedJacobi`. -/
@[instance_reducible]
def ringOfBilin (b₁ b₂ : L →ₗ[R] L →ₗ[R] L)
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hmix : MixedJacobi b₁ b₂) : CompatibleLieRing L where
  bracket₁ :=
    { toFun := fun x ↦ (b₁ x).toAddMonoidHom
      map_add' := fun x y ↦ by ext z; exact LinearMap.congr_fun (map_add b₁ x y) z
      map_zero' := by ext z; simp }
  bracket₂ :=
    { toFun := fun x ↦ (b₂ x).toAddMonoidHom
      map_add' := fun x y ↦ by ext z; exact LinearMap.congr_fun (map_add b₂ x y) z
      map_zero' := by ext z; simp }
  bracket₁_self := hself₁
  leibniz₁ := hleib₁
  bracket₂_self := hself₂
  leibniz₂ := hleib₂
  mixed_jacobi := hmix

/-- Construct a `CompatibleLieAlgebra` from two `R`-bilinear Lie brackets satisfying
`MixedJacobi`. -/
theorem ofLieAlgebras (b₁ b₂ : L →ₗ[R] L →ₗ[R] L)
    (hself₁ : ∀ x, b₁ x x = 0) (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0) (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hmix : MixedJacobi b₁ b₂) :
    @CompatibleLieAlgebra R L _ _ _ (ringOfBilin b₁ b₂ hself₁ hleib₁ hself₂ hleib₂ hmix) :=
  @CompatibleLieAlgebra.mk R L _ _ _ (ringOfBilin b₁ b₂ hself₁ hleib₁ hself₂ hleib₂ hmix)
    (fun r x y ↦ map_smul (b₁ x) r y)
    (fun r x y ↦ map_smul (b₂ x) r y)

end Characterization

private def bilin₁ (L : Type v) [AddCommGroup L] [CompatibleLieRing L] {R : Type u} [CommRing R]
    [Module R L] [CompatibleLieAlgebra R L] : L →ₗ[R] L →ₗ[R] L where
  toFun u :=
    { toFun := fun v ↦ ⁅u, v⁆₁
      map_add' := fun v w ↦ map_add (CompatibleLieRing.bracket₁ u) v w
      map_smul' := fun r v ↦ CompatibleLieAlgebra.lie₁_smul r u v }
  map_add' u w := by
    ext v; exact DFunLike.congr_fun (map_add (CompatibleLieRing.bracket₁ (L := L)) u w) v
  map_smul' r u := by ext v; exact smul_bracket₁ r u v

private def bilin₂ (L : Type v) [AddCommGroup L] [CompatibleLieRing L] {R : Type u} [CommRing R]
    [Module R L] [CompatibleLieAlgebra R L] : L →ₗ[R] L →ₗ[R] L where
  toFun u :=
    { toFun := fun v ↦ ⁅u, v⁆₂
      map_add' := fun v w ↦ map_add (CompatibleLieRing.bracket₂ u) v w
      map_smul' := fun r v ↦ CompatibleLieAlgebra.lie₂_smul r u v }
  map_add' u w := by
    ext v; exact DFunLike.congr_fun (map_add (CompatibleLieRing.bracket₂ (L := L)) u w) v
  map_smul' r u := by ext v; exact smul_bracket₂ r u v

section TypeSynonyms

variable (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
  [CompatibleLieRing L] [CompatibleLieAlgebra R L]

/-- Type synonym exposing the first Lie algebra structure of a compatible Lie algebra. -/
@[ext]
structure FirstLie where
  /-- The underlying element. -/
  val : L

/-- Type synonym exposing the second Lie algebra structure of a compatible Lie algebra. -/
@[ext]
structure SecondLie where
  /-- The underlying element. -/
  val : L

/-- Type synonym exposing the linear-combination Lie algebra `a • ⁅·,·⁆₁ + b • ⁅·,·⁆₂`. -/
@[ext]
structure LinearCombLie (a b : R) where
  /-- The underlying element. -/
  val : L

/-- Type synonym swapping the first and second brackets of a compatible Lie algebra. -/
@[ext]
structure Switched where
  /-- The underlying element. -/
  val : L

namespace FirstLie

variable {R L}

instance : AddCommGroup (FirstLie L) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (FirstLie L) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRing (FirstLie L) where
  bracket x y := ⟨⁅x.val, y.val⁆₁⟩
  add_lie x y z := by
    ext; exact DFunLike.congr_fun (map_add (CompatibleLieRing.bracket₁ (L := L)) x.val y.val) z.val
  lie_add x _ _ := by ext; exact map_add (CompatibleLieRing.bracket₁ x.val) _ _
  lie_self x := by ext; exact CompatibleLieRing.bracket₁_self x.val
  leibniz_lie x y z := by ext; exact CompatibleLieRing.leibniz₁ x.val y.val z.val

instance (priority := 900) : LieAlgebra R (FirstLie L) where
  lie_smul r x y := by
    ext; change (⁅x.val, r • y.val⁆₁ : L) = r • ⁅x.val, y.val⁆₁
    exact CompatibleLieAlgebra.lie₁_smul r x.val y.val

/-- The canonical `R`-linear equivalence between `FirstLie L` and `L`. -/
@[expose]
def linearEquiv : FirstLie L ≃ₗ[R] L where
  toFun := FirstLie.val; invFun := FirstLie.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (x : FirstLie L) : linearEquiv (R := R) x = x.val := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (x : L) : (linearEquiv (R := R)).symm x = ⟨x⟩ := rfl

end FirstLie

namespace SecondLie

variable {R L}

instance : AddCommGroup (SecondLie L) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (SecondLie L) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRing (SecondLie L) where
  bracket x y := ⟨⁅x.val, y.val⁆₂⟩
  add_lie x y z := by
    ext; exact DFunLike.congr_fun (map_add (CompatibleLieRing.bracket₂ (L := L)) x.val y.val) z.val
  lie_add x _ _ := by ext; exact map_add (CompatibleLieRing.bracket₂ x.val) _ _
  lie_self x := by ext; exact CompatibleLieRing.bracket₂_self x.val
  leibniz_lie x y z := by ext; exact CompatibleLieRing.leibniz₂ x.val y.val z.val

instance (priority := 900) : LieAlgebra R (SecondLie L) where
  lie_smul r x y := by
    ext; change (⁅x.val, r • y.val⁆₂ : L) = r • ⁅x.val, y.val⁆₂
    exact CompatibleLieAlgebra.lie₂_smul r x.val y.val

/-- The canonical `R`-linear equivalence between `SecondLie L` and `L`. -/
@[expose]
def linearEquiv : SecondLie L ≃ₗ[R] L where
  toFun := SecondLie.val; invFun := SecondLie.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (x : SecondLie L) : linearEquiv (R := R) x = x.val := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (x : L) : (linearEquiv (R := R)).symm x = ⟨x⟩ := rfl

end SecondLie

namespace LinearCombLie

variable {R L} {a b : R}

instance : AddCommGroup (LinearCombLie R L a b) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (LinearCombLie R L a b) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRing (LinearCombLie R L a b) where
  bracket x y := ⟨a • ⁅x.val, y.val⁆₁ + b • ⁅x.val, y.val⁆₂⟩
  add_lie x y z := by
    ext
    change a • ⁅x.val + y.val, z.val⁆₁ + b • ⁅x.val + y.val, z.val⁆₂ =
      (a • ⁅x.val, z.val⁆₁ + b • ⁅x.val, z.val⁆₂) + (a • ⁅y.val, z.val⁆₁ + b • ⁅y.val, z.val⁆₂)
    simp only [map_add, AddMonoidHom.add_apply, smul_add]; abel
  lie_add x y z := by
    ext
    change a • ⁅x.val, y.val + z.val⁆₁ + b • ⁅x.val, y.val + z.val⁆₂ =
      (a • ⁅x.val, y.val⁆₁ + b • ⁅x.val, y.val⁆₂) + (a • ⁅x.val, z.val⁆₁ + b • ⁅x.val, z.val⁆₂)
    simp only [map_add, smul_add]; abel
  lie_self x := by
    ext; change a • ⁅x.val, x.val⁆₁ + b • ⁅x.val, x.val⁆₂ = 0; simp
  leibniz_lie x y z := by
    ext
    exact linearComb_leibniz_of_mixedJacobi (b₁ := bilin₁ L) (b₂ := bilin₂ L)
      CompatibleLieRing.bracket₁_self CompatibleLieRing.leibniz₁
      CompatibleLieRing.bracket₂_self CompatibleLieRing.leibniz₂
      CompatibleLieRing.mixed_jacobi a b x.val y.val z.val

instance : LieAlgebra R (LinearCombLie R L a b) where
  lie_smul r x y := by
    ext
    change a • ⁅x.val, r • y.val⁆₁ + b • ⁅x.val, r • y.val⁆₂ =
      r • (a • ⁅x.val, y.val⁆₁ + b • ⁅x.val, y.val⁆₂)
    simp only [bracket₁_smul, bracket₂_smul, smul_add, smul_comm r]

/-- The canonical `R`-linear equivalence between `LinearCombLie R L a b` and `L`. -/
@[expose]
def linearEquiv : LinearCombLie R L a b ≃ₗ[R] L where
  toFun := LinearCombLie.val; invFun := LinearCombLie.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (x : LinearCombLie R L a b) : linearEquiv x = x.val := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp]
theorem linearEquiv_symm_apply (x : L) : (linearEquiv (R := R) (a := a) (b := b)).symm x = ⟨x⟩ :=
  rfl

end LinearCombLie

namespace Switched

variable {R L}

instance : AddCommGroup (Switched L) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (Switched L) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : CompatibleLieRing (Switched L) where
  bracket₁ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅x.val, y.val⁆₂⟩
          map_add' := fun _ _ ↦ by ext; exact map_add (CompatibleLieRing.bracket₂ x.val) _ _
          map_zero' := by ext; exact map_zero (CompatibleLieRing.bracket₂ x.val) }
      map_add' := fun x y ↦ by
        ext z; exact DFunLike.congr_fun (map_add CompatibleLieRing.bracket₂ x.val y.val) z.val
      map_zero' := by
        ext z; exact DFunLike.congr_fun (map_zero (CompatibleLieRing.bracket₂ (L := L))) z.val }
  bracket₂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅x.val, y.val⁆₁⟩
          map_add' := fun _ _ ↦ by ext; exact map_add (CompatibleLieRing.bracket₁ x.val) _ _
          map_zero' := by ext; exact map_zero (CompatibleLieRing.bracket₁ x.val) }
      map_add' := fun x y ↦ by
        ext z; exact DFunLike.congr_fun (map_add CompatibleLieRing.bracket₁ x.val y.val) z.val
      map_zero' := by
        ext z; exact DFunLike.congr_fun (map_zero (CompatibleLieRing.bracket₁ (L := L))) z.val }
  bracket₁_self x := by ext; exact CompatibleLieRing.bracket₂_self x.val
  leibniz₁ x y z := by ext; exact CompatibleLieRing.leibniz₂ x.val y.val z.val
  bracket₂_self x := by ext; exact CompatibleLieRing.bracket₁_self x.val
  leibniz₂ x y z := by ext; exact CompatibleLieRing.leibniz₁ x.val y.val z.val
  mixed_jacobi x y z := by
    ext
    have hm := CompatibleLieRing.mixed_jacobi x.val y.val z.val
    change (⁅⁅x.val, y.val⁆₂, z.val⁆₁ : L) + ⁅⁅y.val, z.val⁆₂, x.val⁆₁ +
        ⁅⁅z.val, x.val⁆₂, y.val⁆₁ + ⁅⁅x.val, y.val⁆₁, z.val⁆₂ +
        ⁅⁅y.val, z.val⁆₁, x.val⁆₂ + ⁅⁅z.val, x.val⁆₁, y.val⁆₂ = 0
    calc _ = ⁅⁅x.val, y.val⁆₁, z.val⁆₂ + ⁅⁅y.val, z.val⁆₁, x.val⁆₂ +
        ⁅⁅z.val, x.val⁆₁, y.val⁆₂ + ⁅⁅x.val, y.val⁆₂, z.val⁆₁ +
        ⁅⁅y.val, z.val⁆₂, x.val⁆₁ + ⁅⁅z.val, x.val⁆₂, y.val⁆₁ := by abel
      _ = 0 := hm

instance : CompatibleLieAlgebra R (Switched L) where
  lie₁_smul r x y := by ext; exact CompatibleLieAlgebra.lie₂_smul r x.val y.val
  lie₂_smul r x y := by ext; exact CompatibleLieAlgebra.lie₁_smul r x.val y.val

/-- The canonical `R`-linear equivalence between `Switched L` and `L`. -/
@[expose]
def linearEquiv : Switched L ≃ₗ[R] L where
  toFun := Switched.val; invFun := Switched.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (x : Switched L) : linearEquiv (R := R) x = x.val := rfl

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (x : L) : (linearEquiv (R := R)).symm x = ⟨x⟩ := rfl

end Switched

end TypeSynonyms

end CompatibleLieAlgebra

section Morphisms

variable (R : Type u) (L : Type v) (L' : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']

/-- A homomorphism of compatible Lie algebras over `R` is an `R`-linear map preserving both
brackets. -/
@[ext]
structure CompatibleLieHom extends L →ₗ[R] L' where
  /-- Preservation of the first bracket. -/
  map_bracket₁' : ∀ x y : L, toLinearMap ⁅x, y⁆₁ = ⁅toLinearMap x, toLinearMap y⁆₁
  /-- Preservation of the second bracket. -/
  map_bracket₂' : ∀ x y : L, toLinearMap ⁅x, y⁆₂ = ⁅toLinearMap x, toLinearMap y⁆₂

/-- An isomorphism of compatible Lie algebras over `R`. -/
@[ext]
structure CompatibleLieEquiv extends L ≃ₗ[R] L' where
  /-- Preservation of the first bracket. -/
  map_bracket₁' : ∀ x y : L, toLinearEquiv ⁅x, y⁆₁ = ⁅toLinearEquiv x, toLinearEquiv y⁆₁
  /-- Preservation of the second bracket. -/
  map_bracket₂' : ∀ x y : L, toLinearEquiv ⁅x, y⁆₂ = ⁅toLinearEquiv x, toLinearEquiv y⁆₂

/-- A skew-homomorphism of compatible Lie algebras sends `⁅·,·⁆₁` to `⁅·,·⁆₂` and `⁅·,·⁆₂` to
`⁅·,·⁆₁`. -/
@[ext]
structure CompatibleLieSkewHom extends L →ₗ[R] L' where
  /-- Sends the first bracket to the second bracket. -/
  map_bracket₁₂' : ∀ x y : L, toLinearMap ⁅x, y⁆₁ = ⁅toLinearMap x, toLinearMap y⁆₂
  /-- Sends the second bracket to the first bracket. -/
  map_bracket₂₁' : ∀ x y : L, toLinearMap ⁅x, y⁆₂ = ⁅toLinearMap x, toLinearMap y⁆₁

/-- A skew-isomorphism of compatible Lie algebras over `R`. -/
@[ext]
structure CompatibleLieSkewEquiv extends L ≃ₗ[R] L' where
  /-- Sends the first bracket to the second bracket. -/
  map_bracket₁₂' : ∀ x y : L, toLinearEquiv ⁅x, y⁆₁ = ⁅toLinearEquiv x, toLinearEquiv y⁆₂
  /-- Sends the second bracket to the first bracket. -/
  map_bracket₂₁' : ∀ x y : L, toLinearEquiv ⁅x, y⁆₂ = ⁅toLinearEquiv x, toLinearEquiv y⁆₁

namespace CompatibleLieHom

variable {R L L'}

instance : FunLike (CompatibleLieHom R L L') L L' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (CompatibleLieHom R L L') R L L' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₁ (f : CompatibleLieHom R L L') (x y : L) :
    f ⁅x, y⁆₁ = ⁅f x, f y⁆₁ :=
  f.map_bracket₁' x y

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₂ (f : CompatibleLieHom R L L') (x y : L) :
    f ⁅x, y⁆₂ = ⁅f x, f y⁆₂ :=
  f.map_bracket₂' x y

/-- The identity homomorphism of compatible Lie algebras. -/
def id : CompatibleLieHom R L L where
  toLinearMap := LinearMap.id
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

/-- Composition of compatible Lie algebra homomorphisms. -/
def comp {L'' : Type*} [AddCommGroup L''] [Module R L''] [CompatibleLieRing L'']
    (g : CompatibleLieHom R L' L'') (f : CompatibleLieHom R L L') : CompatibleLieHom R L L'' where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket₁' x y := by
    change g (f ⁅x, y⁆₁) = ⁅g (f x), g (f y)⁆₁
    rw [f.map_bracket₁, g.map_bracket₁]
  map_bracket₂' x y := by
    change g (f ⁅x, y⁆₂) = ⁅g (f x), g (f y)⁆₂
    rw [f.map_bracket₂, g.map_bracket₂]

end CompatibleLieHom

namespace CompatibleLieEquiv

variable {R L L'}

instance : EquivLike (CompatibleLieEquiv R L L') L L' where
  coe f := f.toLinearEquiv
  inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv
  right_inv f := f.toLinearEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance : LinearEquivClass (CompatibleLieEquiv R L L') R L L' where
  map_add f := f.toLinearEquiv.map_add
  map_smulₛₗ f := f.toLinearEquiv.map_smul

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₁ (f : CompatibleLieEquiv R L L') (x y : L) :
    f ⁅x, y⁆₁ = ⁅f x, f y⁆₁ :=
  f.map_bracket₁' x y

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₂ (f : CompatibleLieEquiv R L L') (x y : L) :
    f ⁅x, y⁆₂ = ⁅f x, f y⁆₂ :=
  f.map_bracket₂' x y

/-- View a compatible Lie isomorphism as a compatible Lie homomorphism. -/
def toCompatibleLieHom (f : CompatibleLieEquiv R L L') : CompatibleLieHom R L L' where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_bracket₁' := f.map_bracket₁'
  map_bracket₂' := f.map_bracket₂'

/-- Identity isomorphism of compatible Lie algebras. -/
@[expose]
def refl : CompatibleLieEquiv R L L where
  toLinearEquiv := LinearEquiv.refl R L
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

/-- Inverse of a compatible Lie isomorphism. -/
def symm (f : CompatibleLieEquiv R L L') : CompatibleLieEquiv R L' L where
  toLinearEquiv := f.toLinearEquiv.symm
  map_bracket₁' x y := f.toLinearEquiv.injective (by
    change f.toLinearEquiv (f.toLinearEquiv.symm ⁅x, y⁆₁) =
      f.toLinearEquiv ⁅f.toLinearEquiv.symm x, f.toLinearEquiv.symm y⁆₁
    rw [f.toLinearEquiv.apply_symm_apply, f.map_bracket₁',
      f.toLinearEquiv.apply_symm_apply, f.toLinearEquiv.apply_symm_apply])
  map_bracket₂' x y := f.toLinearEquiv.injective (by
    change f.toLinearEquiv (f.toLinearEquiv.symm ⁅x, y⁆₂) =
      f.toLinearEquiv ⁅f.toLinearEquiv.symm x, f.toLinearEquiv.symm y⁆₂
    rw [f.toLinearEquiv.apply_symm_apply, f.map_bracket₂',
      f.toLinearEquiv.apply_symm_apply, f.toLinearEquiv.apply_symm_apply])

/-- Composition of compatible Lie isomorphisms. -/
@[expose]
def trans {L'' : Type*} [AddCommGroup L''] [Module R L''] [CompatibleLieRing L'']
    (f : CompatibleLieEquiv R L L') (g : CompatibleLieEquiv R L' L'') :
    CompatibleLieEquiv R L L'' where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_bracket₁' x y := by
    change g (f ⁅x, y⁆₁) = ⁅g (f x), g (f y)⁆₁
    rw [f.map_bracket₁, g.map_bracket₁]
  map_bracket₂' x y := by
    change g (f ⁅x, y⁆₂) = ⁅g (f x), g (f y)⁆₂
    rw [f.map_bracket₂, g.map_bracket₂]

omit [CompatibleLieAlgebra R L] in
@[simp] theorem refl_apply (x : L) : (refl (R := R) (L := L)) x = x := rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp] theorem symm_apply_apply (f : CompatibleLieEquiv R L L') (x : L) : f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp] theorem apply_symm_apply (f : CompatibleLieEquiv R L L') (y : L') : f (f.symm y) = y :=
  f.toLinearEquiv.apply_symm_apply y

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp] theorem trans_apply {L'' : Type*} [AddCommGroup L''] [Module R L''] [CompatibleLieRing L'']
    (f : CompatibleLieEquiv R L L') (g : CompatibleLieEquiv R L' L'') (x : L) :
    (f.trans g) x = g (f x) := rfl

end CompatibleLieEquiv

namespace CompatibleLieSkewEquiv

variable {R L L'}

instance : EquivLike (CompatibleLieSkewEquiv R L L') L L' where
  coe f := f.toLinearEquiv
  inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv
  right_inv f := f.toLinearEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance : LinearEquivClass (CompatibleLieSkewEquiv R L L') R L L' where
  map_add f := f.toLinearEquiv.map_add
  map_smulₛₗ f := f.toLinearEquiv.map_smul

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₁₂ (f : CompatibleLieSkewEquiv R L L') (x y : L) :
    f ⁅x, y⁆₁ = ⁅f x, f y⁆₂ :=
  f.map_bracket₁₂' x y

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem map_bracket₂₁ (f : CompatibleLieSkewEquiv R L L') (x y : L) :
    f ⁅x, y⁆₂ = ⁅f x, f y⁆₁ :=
  f.map_bracket₂₁' x y

/-- Inverse of a skew-isomorphism of compatible Lie algebras. -/
def symm (f : CompatibleLieSkewEquiv R L L') : CompatibleLieSkewEquiv R L' L where
  toLinearEquiv := f.toLinearEquiv.symm
  map_bracket₁₂' x y := f.toLinearEquiv.injective (by
    change f.toLinearEquiv (f.toLinearEquiv.symm ⁅x, y⁆₁) =
      f.toLinearEquiv ⁅f.toLinearEquiv.symm x, f.toLinearEquiv.symm y⁆₂
    rw [f.toLinearEquiv.apply_symm_apply, f.map_bracket₂₁',
      f.toLinearEquiv.apply_symm_apply, f.toLinearEquiv.apply_symm_apply])
  map_bracket₂₁' x y := f.toLinearEquiv.injective (by
    change f.toLinearEquiv (f.toLinearEquiv.symm ⁅x, y⁆₂) =
      f.toLinearEquiv ⁅f.toLinearEquiv.symm x, f.toLinearEquiv.symm y⁆₁
    rw [f.toLinearEquiv.apply_symm_apply, f.map_bracket₁₂',
      f.toLinearEquiv.apply_symm_apply, f.toLinearEquiv.apply_symm_apply])

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem symm_apply_apply (f : CompatibleLieSkewEquiv R L L') (x : L) : f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem apply_symm_apply (f : CompatibleLieSkewEquiv R L L') (y : L') : f (f.symm y) = y :=
  f.toLinearEquiv.apply_symm_apply y

/-- The canonical skew-isomorphism between `L` and `Switched L`. -/
def switchEquiv : CompatibleLieSkewEquiv R L (CompatibleLieAlgebra.Switched L) where
  toLinearEquiv :=
    { toFun := CompatibleLieAlgebra.Switched.mk
      invFun := CompatibleLieAlgebra.Switched.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket₁₂' _ _ := by ext; dsimp; rfl
  map_bracket₂₁' _ _ := by ext; dsimp; rfl

end CompatibleLieSkewEquiv

/-- Two compatible Lie algebras are skew-isomorphic if there exists a skew-isomorphism between
them. -/
@[expose] def CompatibleLieAlgebra.IsSkewIsomorphic : Prop :=
  Nonempty (CompatibleLieSkewEquiv R L L')

/-- Two compatible Lie algebras are ambi-isomorphic if they are both isomorphic and
skew-isomorphic. -/
@[expose] def CompatibleLieAlgebra.IsAmbiIsomorphic : Prop :=
  Nonempty (CompatibleLieEquiv R L L') ∧ CompatibleLieAlgebra.IsSkewIsomorphic R L L'

end Morphisms

section SubalgebrasIdealsCenter

variable (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
  [CompatibleLieRing L] [CompatibleLieAlgebra R L]

/-- A subalgebra of a compatible Lie algebra `L` is an `R`-submodule closed under both brackets. -/
@[ext]
structure CompatibleLieSubalgebra extends Submodule R L where
  /-- Closure under the first bracket. -/
  bracket₁_mem' : ∀ {x y : L}, x ∈ toSubmodule → y ∈ toSubmodule → ⁅x, y⁆₁ ∈ toSubmodule
  /-- Closure under the second bracket. -/
  bracket₂_mem' : ∀ {x y : L}, x ∈ toSubmodule → y ∈ toSubmodule → ⁅x, y⁆₂ ∈ toSubmodule

/-- An ideal of a compatible Lie algebra `L` is an `R`-submodule closed under left bracketing by `L`
for both brackets. -/
@[ext]
structure CompatibleLieIdeal extends Submodule R L where
  /-- Left-ideal closure under the first bracket. -/
  bracket₁_mem_left' : ∀ (x : L) {y : L}, y ∈ toSubmodule → ⁅x, y⁆₁ ∈ toSubmodule
  /-- Left-ideal closure under the second bracket. -/
  bracket₂_mem_left' : ∀ (x : L) {y : L}, y ∈ toSubmodule → ⁅x, y⁆₂ ∈ toSubmodule

namespace CompatibleLieIdeal

variable {R L}

/-- View an ideal of a compatible Lie algebra as a subalgebra. -/
def toSubalgebra (I : CompatibleLieIdeal R L) : CompatibleLieSubalgebra R L where
  toSubmodule := I.toSubmodule
  bracket₁_mem' _ hy := I.bracket₁_mem_left' _ hy
  bracket₂_mem' _ hy := I.bracket₂_mem_left' _ hy

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem toSubalgebra_toSubmodule (I : CompatibleLieIdeal R L) :
    I.toSubalgebra.toSubmodule = I.toSubmodule := by
  unfold toSubalgebra; rfl

omit [CompatibleLieAlgebra R L] in
theorem bracket₁_mem_right (I : CompatibleLieIdeal R L) {x : L} (hx : x ∈ I.toSubmodule) (y : L) :
    ⁅x, y⁆₁ ∈ I.toSubmodule := by
  rw [CompatibleLieAlgebra.bracket₁_skew]
  exact I.toSubmodule.neg_mem (I.bracket₁_mem_left' y hx)

omit [CompatibleLieAlgebra R L] in
theorem bracket₂_mem_right (I : CompatibleLieIdeal R L) {x : L} (hx : x ∈ I.toSubmodule) (y : L) :
    ⁅x, y⁆₂ ∈ I.toSubmodule := by
  rw [CompatibleLieAlgebra.bracket₂_skew]
  exact I.toSubmodule.neg_mem (I.bracket₂_mem_left' y hx)

end CompatibleLieIdeal

/-- The center `Z(L)` of a compatible Lie algebra `L`, consisting of elements commuting with all of
`L` under both brackets. -/
def CompatibleLieAlgebra.center : CompatibleLieIdeal R L where
  toSubmodule :=
    { carrier := {x : L | (∀ y : L, ⁅x, y⁆₁ = 0) ∧ (∀ y : L, ⁅x, y⁆₂ = 0)}
      add_mem' := fun {a b} ha hb ↦
        ⟨fun y ↦ by simp [ha.1 y, hb.1 y], fun y ↦ by simp [ha.2 y, hb.2 y]⟩
      zero_mem' := ⟨fun y ↦ by simp, fun y ↦ by simp⟩
      smul_mem' := fun r {a} ha ↦
        ⟨fun y ↦ by simp [ha.1 y], fun y ↦ by simp [ha.2 y]⟩ }
  bracket₁_mem_left' x {y} hy := by
    rw [CompatibleLieAlgebra.bracket₁_skew, hy.1 x, neg_zero]
    exact ⟨fun z ↦ by simp, fun z ↦ by simp⟩
  bracket₂_mem_left' x {y} hy := by
    rw [CompatibleLieAlgebra.bracket₂_skew, hy.2 x, neg_zero]
    exact ⟨fun z ↦ by simp, fun z ↦ by simp⟩

@[simp]
theorem CompatibleLieAlgebra.mem_center_iff (x : L) :
    x ∈ (CompatibleLieAlgebra.center R L).toSubmodule ↔
      (∀ y : L, ⁅x, y⁆₁ = 0) ∧ (∀ y : L, ⁅x, y⁆₂ = 0) :=
  Iff.rfl

/-- A compatible Lie algebra is abelian if both of its brackets are identically zero. -/
@[expose] def CompatibleLieAlgebra.IsAbelian : Prop :=
  (∀ x y : L, (⁅x, y⁆₁ : L) = 0) ∧ (∀ x y : L, (⁅x, y⁆₂ : L) = 0)

theorem CompatibleLieAlgebra.isAbelian_iff_center_eq_top :
    CompatibleLieAlgebra.IsAbelian L ↔ (CompatibleLieAlgebra.center R L).toSubmodule = ⊤ := by
  constructor
  · intro h
    ext x
    simp [CompatibleLieAlgebra.mem_center_iff, h.1 x, h.2 x]
  · intro h
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hx : x ∈ (CompatibleLieAlgebra.center R L).toSubmodule := by rw [h]; trivial
      exact hx.1 y
    · have hx : x ∈ (CompatibleLieAlgebra.center R L).toSubmodule := by rw [h]; trivial
      exact hx.2 y

theorem CompatibleLieEquiv.map_center {L' : Type w} [AddCommGroup L'] [Module R L']
    [CompatibleLieRing L'] [CompatibleLieAlgebra R L'] (f : CompatibleLieEquiv R L L') :
    (CompatibleLieAlgebra.center R L).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (CompatibleLieAlgebra.center R L').toSubmodule := by
  ext y
  simp only [Submodule.mem_map, CompatibleLieAlgebra.mem_center_iff]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨f.symm y, ⟨fun z ↦ ?_, fun z ↦ ?_⟩, f.apply_symm_apply y⟩⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · change ⁅f x, z⁆₁ = 0; rw [← f.apply_symm_apply z, ← f.map_bracket₁, hx1, map_zero]
    · change ⁅f x, z⁆₂ = 0; rw [← f.apply_symm_apply z, ← f.map_bracket₂, hx2, map_zero]
  · apply f.toLinearEquiv.injective; change f ⁅f.symm y, z⁆₁ = f 0
    rw [f.map_bracket₁, f.apply_symm_apply, hy1, map_zero]
  · apply f.toLinearEquiv.injective; change f ⁅f.symm y, z⁆₂ = f 0
    rw [f.map_bracket₂, f.apply_symm_apply, hy2, map_zero]

theorem CompatibleLieSkewEquiv.map_center {L' : Type w} [AddCommGroup L'] [Module R L']
    [CompatibleLieRing L'] [CompatibleLieAlgebra R L'] (f : CompatibleLieSkewEquiv R L L') :
    (CompatibleLieAlgebra.center R L).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (CompatibleLieAlgebra.center R L').toSubmodule := by
  ext y
  simp only [Submodule.mem_map, CompatibleLieAlgebra.mem_center_iff]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨f.symm y, ⟨fun z ↦ ?_, fun z ↦ ?_⟩, f.apply_symm_apply y⟩⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · change ⁅f x, z⁆₁ = 0; rw [← f.apply_symm_apply z, ← f.map_bracket₂₁, hx2, map_zero]
    · change ⁅f x, z⁆₂ = 0; rw [← f.apply_symm_apply z, ← f.map_bracket₁₂, hx1, map_zero]
  · apply f.toLinearEquiv.injective; change f ⁅f.symm y, z⁆₁ = f 0
    rw [f.map_bracket₁₂, f.apply_symm_apply, hy2, map_zero]
  · apply f.toLinearEquiv.injective; change f ⁅f.symm y, z⁆₂ = f 0
    rw [f.map_bracket₂₁, f.apply_symm_apply, hy1, map_zero]

namespace CompatibleLieIdeal.Quotient

variable {R L} (I : CompatibleLieIdeal R L)

instance instCompatibleLieRingQuotient : CompatibleLieRing (L ⧸ I.toSubmodule) :=
  let mkBr (b : L →+ L →+ L) (hr1 : ∀ r (x y : L), b x (r • y) = r • b x y)
      (hs1 : ∀ r (x y : L), b (r • x) y = r • b x y)
      (hl : ∀ x {y}, y ∈ I.toSubmodule → b x y ∈ I.toSubmodule)
      (hr : ∀ {x}, x ∈ I.toSubmodule → ∀ y, b x y ∈ I.toSubmodule) :
      (L ⧸ I.toSubmodule) →+ (L ⧸ I.toSubmodule) →+ (L ⧸ I.toSubmodule) :=
    let br : (L ⧸ I.toSubmodule) →ₗ[R] (L ⧸ I.toSubmodule) →ₗ[R] (L ⧸ I.toSubmodule) :=
      Submodule.liftQ I.toSubmodule
        { toFun := fun x ↦ Submodule.liftQ I.toSubmodule
            { toFun := fun y ↦ Submodule.Quotient.mk (b x y)
              map_add' := fun _ _ ↦ by rw [map_add, Submodule.Quotient.mk_add]
              map_smul' := fun r y ↦ by rw [hr1, Submodule.Quotient.mk_smul, RingHom.id_apply] }
            fun y hy ↦ by
              rw [LinearMap.mem_ker]; exact (Submodule.Quotient.mk_eq_zero _).mpr (hl x hy)
          map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
            induction z using Submodule.Quotient.induction_on with
            | H z => exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun (map_add b x y) z)
          map_smul' := fun r x ↦ LinearMap.ext fun z ↦ by
            induction z using Submodule.Quotient.induction_on with
            | H z => exact congrArg Submodule.Quotient.mk (hs1 r x z) }
        fun x hx ↦ by
          rw [LinearMap.mem_ker]; refine LinearMap.ext fun z ↦ ?_
          induction z using Submodule.Quotient.induction_on with
          | H z => exact (Submodule.Quotient.mk_eq_zero _).mpr (hr hx z)
    { toFun := fun x ↦ (br x).toAddMonoidHom
      map_add' := fun x y ↦ by ext z; exact LinearMap.congr_fun (map_add br x y) z
      map_zero' := by ext z; simp }
  { bracket₁ := mkBr CompatibleLieRing.bracket₁ CompatibleLieAlgebra.lie₁_smul
      CompatibleLieAlgebra.smul_bracket₁ I.bracket₁_mem_left' I.bracket₁_mem_right
    bracket₂ := mkBr CompatibleLieRing.bracket₂ CompatibleLieAlgebra.lie₂_smul
      CompatibleLieAlgebra.smul_bracket₂ I.bracket₂_mem_left' I.bracket₂_mem_right
    bracket₁_self := fun x ↦ Quotient.inductionOn x fun x ↦
      congrArg Submodule.Quotient.mk (CompatibleLieRing.bracket₁_self x)
    leibniz₁ := fun x y z ↦ Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg Submodule.Quotient.mk (CompatibleLieRing.leibniz₁ x y z)
    bracket₂_self := fun x ↦ Quotient.inductionOn x fun x ↦
      congrArg Submodule.Quotient.mk (CompatibleLieRing.bracket₂_self x)
    leibniz₂ := fun x y z ↦ Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg Submodule.Quotient.mk (CompatibleLieRing.leibniz₂ x y z)
    mixed_jacobi := fun x y z ↦ Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg Submodule.Quotient.mk (CompatibleLieRing.mixed_jacobi x y z) }

instance instCompatibleLieAlgebraQuotient : CompatibleLieAlgebra R (L ⧸ I.toSubmodule) where
  lie₁_smul r x y := Quotient.inductionOn₂ x y fun x y ↦
    congrArg Submodule.Quotient.mk (CompatibleLieAlgebra.lie₁_smul r x y)
  lie₂_smul r x y := Quotient.inductionOn₂ x y fun x y ↦
    congrArg Submodule.Quotient.mk (CompatibleLieAlgebra.lie₂_smul r x y)

/-- The canonical quotient compatible Lie homomorphism `L → L ⧸ I`. -/
@[expose]
def mkQ : CompatibleLieHom R L (L ⧸ I.toSubmodule) where
  toLinearMap := I.toSubmodule.mkQ
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

@[simp]
theorem mkQ_apply (x : L) : mkQ I x = Submodule.Quotient.mk x := rfl

end CompatibleLieIdeal.Quotient

end SubalgebrasIdealsCenter

section Nilpotency

section LowerSeries

variable (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
  [CompatibleLieRing L]

/-- The commutator submodule `⟦S, T⟧ = [S, T] + {S, T}` of two submodules `S, T` of a compatible
Lie algebra. -/
@[expose]
def CompatibleLieAlgebra.commutator (S T : Submodule R L) : Submodule R L :=
  Submodule.span R {z : L | ∃ s ∈ S, ∃ t ∈ T, z = ⁅s, t⁆₁ ∨ z = ⁅s, t⁆₂}

/-- The lower central series `Z_0(L) = L`, `Z_{n+1}(L) = ⟦L, Z_n(L)⟧` of a compatible Lie
algebra. -/
@[expose]
def CompatibleLieAlgebra.lowerCentralSeries : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => CompatibleLieAlgebra.commutator R L ⊤ (CompatibleLieAlgebra.lowerCentralSeries n)

/-- A compatible Lie algebra is nilpotent if its lower central series reaches `⊥`. -/
def CompatibleLieAlgebra.IsNilpotent : Prop :=
  ∃ n : ℕ, CompatibleLieAlgebra.lowerCentralSeries R L n = ⊥

namespace CompatibleLieAlgebra

variable {R L}

@[simp]
theorem lowerCentralSeries_zero : lowerCentralSeries R L 0 = ⊤ := rfl

@[simp]
theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries R L (n + 1) = commutator R L ⊤ (lowerCentralSeries R L n) := rfl

theorem isNilpotent_iff_exists_ideal_chain :
    IsNilpotent R L ↔ ∃ (n : ℕ) (g : Fin (n + 1) → CompatibleLieIdeal R L),
      (g 0).toSubmodule = ⊤ ∧ (g (Fin.last n)).toSubmodule = ⊥ ∧
      ∀ (i : Fin n), commutator R L ⊤ (g i.castSucc).toSubmodule ≤ (g i.succ).toSubmodule := by
  constructor
  · rintro ⟨n, hn⟩
    have hantitone : Antitone (lowerCentralSeries R L) := antitone_nat_of_succ_le fun k ↦ by
      induction k with
      | zero => simp [commutator]
      | succ k ihk =>
        refine Submodule.span_le.mpr ?_
        rintro z ⟨x, -, y, hy, rfl | rfl⟩
        · exact Submodule.subset_span ⟨x, trivial, y, ihk hy, Or.inl rfl⟩
        · exact Submodule.subset_span ⟨x, trivial, y, ihk hy, Or.inr rfl⟩
    refine ⟨n, fun i ↦
      { toSubmodule := lowerCentralSeries R L i
        bracket₁_mem_left' := fun x {y} hy ↦
          hantitone (Nat.le_succ i) (Submodule.subset_span ⟨x, trivial, y, hy, Or.inl rfl⟩)
        bracket₂_mem_left' := fun x {y} hy ↦
          hantitone (Nat.le_succ i) (Submodule.subset_span ⟨x, trivial, y, hy, Or.inr rfl⟩) },
      rfl, hn, fun i ↦ le_rfl⟩
  · rintro ⟨n, g, h0, hn, hstep⟩
    have hle : ∀ (k : ℕ) (hk : k ≤ n),
        lowerCentralSeries R L k ≤ (g ⟨k, Nat.lt_succ_of_le hk⟩).toSubmodule := by
      intro k
      induction k with
      | zero => intro _; rw [lowerCentralSeries_zero]; change ⊤ ≤ (g 0).toSubmodule; rw [h0]
      | succ k ihk =>
        intro hk
        have h1 := ihk (Nat.le_of_succ_le hk)
        have h2 : commutator R L ⊤ (lowerCentralSeries R L k) ≤
            commutator R L ⊤ (g ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).toSubmodule := by
          refine Submodule.span_le.mpr ?_
          rintro z ⟨x, -, y, hy, hxy⟩
          exact Submodule.subset_span ⟨x, trivial, y, h1 hy, hxy⟩
        exact h2.trans (hstep ⟨k, Nat.lt_of_succ_le hk⟩)
    exact ⟨n, le_bot_iff.mp ((hle n le_rfl).trans (by rw [← hn]; rfl))⟩

/-- Right-nested alternating bracket of `n` elements acting on `x`. -/
@[expose]
def nestedBracket : (n : ℕ) → (Fin n → Bool) → (Fin n → L) → L → L
  | 0, _, _, x => x
  | n + 1, b, xs, x =>
    if b 0 then ⁅xs 0, nestedBracket n (fun i ↦ b i.succ) (fun i ↦ xs i.succ) x⁆₁
    else ⁅xs 0, nestedBracket n (fun i ↦ b i.succ) (fun i ↦ xs i.succ) x⁆₂

theorem mem_lowerCentralSeries_nestedBracket (n : ℕ) (b : Fin n → Bool) (xs : Fin n → L) (x : L) :
    nestedBracket n b xs x ∈ lowerCentralSeries R L n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [nestedBracket, lowerCentralSeries_succ]
    split_ifs
    · exact Submodule.subset_span ⟨xs 0, trivial, _, ih _ _, Or.inl rfl⟩
    · exact Submodule.subset_span ⟨xs 0, trivial, _, ih _ _, Or.inr rfl⟩

private lemma nestedBracket_zero (m : ℕ) (b : Fin m → Bool) (xs : Fin m → L) :
    nestedBracket m b xs 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [nestedBracket]; split_ifs <;> simp [ih]

private lemma nestedBracket_add (m : ℕ) (b : Fin m → Bool) (xs : Fin m → L) (u v : L) :
    nestedBracket m b xs (u + v) = nestedBracket m b xs u + nestedBracket m b xs v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [nestedBracket]; split_ifs <;> simp [ih, map_add]

end CompatibleLieAlgebra
end LowerSeries

section UpperSeries
variable (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
  [CompatibleLieRing L] [CompatibleLieAlgebra R L]
namespace CompatibleLieAlgebra
/-- The upper central series `Z^0(L) = 0`, `Z^{n+1}(L) = {x ∈ L | ∀ y, [x,y], {x,y} ∈ Z^n(L)}` of
a compatible Lie algebra. -/
@[expose]
def upperCentralSeries : ℕ → Submodule R L
  | 0 => ⊥
  | n + 1 =>
    { carrier := {x : L |
        (∀ y : L, ⁅x, y⁆₁ ∈ upperCentralSeries n) ∧
        (∀ y : L, ⁅x, y⁆₂ ∈ upperCentralSeries n)}
      add_mem' := fun {a b} ha hb ↦
        ⟨fun y ↦ by
          rw [map_add, AddMonoidHom.add_apply]
          exact (upperCentralSeries n).add_mem (ha.1 y) (hb.1 y),
         fun y ↦ by
          rw [map_add, AddMonoidHom.add_apply]
          exact (upperCentralSeries n).add_mem (ha.2 y) (hb.2 y)⟩
      zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
      smul_mem' := fun r {a} ha ↦
        ⟨fun y ↦ by rw [smul_bracket₁]; exact (upperCentralSeries n).smul_mem r (ha.1 y),
         fun y ↦ by rw [smul_bracket₂]; exact (upperCentralSeries n).smul_mem r (ha.2 y)⟩ }
variable {R L}
@[simp]
theorem upperCentralSeries_zero : upperCentralSeries R L 0 = ⊥ := rfl

theorem upperCentralSeries_one_eq_center :
    upperCentralSeries R L 1 = (center R L).toSubmodule := by
  ext x; simp [upperCentralSeries, mem_center_iff]

theorem lowerCentralSeries_le_upperCentralSeries_iff (n : ℕ) :
    lowerCentralSeries R L n ≤ upperCentralSeries R L 0 ↔
      lowerCentralSeries R L 0 ≤ upperCentralSeries R L n := by
  have hshift : ∀ m k : ℕ, lowerCentralSeries R L (k + 1) ≤ upperCentralSeries R L m ↔
      lowerCentralSeries R L k ≤ upperCentralSeries R L (m + 1) := by
    intro m k
    simp only [lowerCentralSeries_succ, commutator, Submodule.span_le, Set.subset_def,
      Set.mem_ofPred_eq, upperCentralSeries]
    constructor
    · intro h x hx
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [bracket₁_skew]
        exact (upperCentralSeries R L m).neg_mem (h ⁅y, x⁆₁ ⟨y, trivial, x, hx, Or.inl rfl⟩)
      · rw [bracket₂_skew]
        exact (upperCentralSeries R L m).neg_mem (h ⁅y, x⁆₂ ⟨y, trivial, x, hx, Or.inr rfl⟩)
    · rintro h z ⟨y, -, x, hx, rfl | rfl⟩
      · rw [bracket₁_skew]; exact (upperCentralSeries R L m).neg_mem ((h hx).1 y)
      · rw [bracket₂_skew]; exact (upperCentralSeries R L m).neg_mem ((h hx).2 y)
  have hrec : ∀ a b : ℕ, lowerCentralSeries R L (a + b) ≤ upperCentralSeries R L 0 ↔
      lowerCentralSeries R L a ≤ upperCentralSeries R L b := by
    intro a b
    induction b generalizing a with
    | zero => simp
    | succ b ihb =>
      rw [← Nat.add_assoc, Nat.add_right_comm a b 1]; exact (ihb (a + 1)).trans (hshift b a)
  simpa using hrec 0 n

theorem isNilpotent_iff_upperCentralSeries :
    IsNilpotent R L ↔ ∃ n : ℕ, upperCentralSeries R L n = ⊤ := by
  simp only [IsNilpotent, ← le_bot_iff, ← top_le_iff]
  exact exists_congr fun n ↦ lowerCentralSeries_le_upperCentralSeries_iff n

private lemma nestedBracket_smul (m : ℕ) (b : Fin m → Bool) (xs : Fin m → L) (r : R) (u : L) :
    nestedBracket m b xs (r • u) = r • nestedBracket m b xs u := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [nestedBracket]; split_ifs <;> simp [ih, bracket₁_smul, bracket₂_smul]

private lemma nestedBracket_snoc (m : ℕ) (b : Fin m → Bool) (xs : Fin m → L) (flag : Bool)
    (x y : L) :
    nestedBracket (m + 1) (Fin.snoc b flag) (Fin.snoc xs x) y =
      nestedBracket m b xs (if flag then ⁅x, y⁆₁ else ⁅x, y⁆₂) := by
  induction m with
  | zero => simp [nestedBracket, Fin.snoc]
  | succ m ih =>
    have h0 : Fin.snoc (α := fun _ ↦ Bool) b flag 0 = b 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ Bool) flag b 0
    have hx0 : Fin.snoc (α := fun _ ↦ L) xs x 0 = xs 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ L) x xs 0
    have hb : (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) b flag i.succ) =
        Fin.snoc (α := fun _ ↦ Bool) (fun i ↦ b i.succ) flag := by
      ext i
      exact Fin.lastCases (by simp [Fin.snoc])
        (fun j ↦ by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]) i
    have hxs : (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ L) xs x i.succ) =
        Fin.snoc (α := fun _ ↦ L) (fun i ↦ xs i.succ) x := by
      ext i
      exact Fin.lastCases (by simp [Fin.snoc])
        (fun j ↦ by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]) i
    rw [nestedBracket, h0, hx0, hb, hxs, ih, nestedBracket]

theorem isNilpotent_iff_nested_brackets :
    IsNilpotent R L ↔ ∃ n : ℕ, ∀ (b : Fin n → Bool) (xs : Fin n → L) (x : L),
      nestedBracket n b xs x = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun b xs x ↦ ?_⟩
    have h := mem_lowerCentralSeries_nestedBracket (R := R) n b xs x
    rw [hn] at h; exact h
  · rintro ⟨n, hn⟩
    have hstep : ∀ k m, k + m = n → lowerCentralSeries R L k ≤
        { carrier := {y : L | ∀ (b : Fin m → Bool) (xs : Fin m → L), nestedBracket m b xs y = 0}
          add_mem' := fun hu hv b xs ↦ by rw [nestedBracket_add, hu, hv, add_zero]
          zero_mem' := fun b xs ↦ nestedBracket_zero m b xs
          smul_mem' := fun r {u} hu b xs ↦ by rw [nestedBracket_smul, hu, smul_zero] } := by
      intro k
      induction k with
      | zero =>
        intro m hkm y _ b xs
        simp only [Nat.zero_add] at hkm
        subst hkm
        exact hn b xs y
      | succ k ihk =>
        intro m hkm
        have ih' := ihk (m + 1) (by omega)
        refine Submodule.span_le.mpr ?_
        rintro z ⟨x, -, y, hy, rfl | rfl⟩ b xs
        · simpa [nestedBracket_snoc] using ih' hy (Fin.snoc b true) (Fin.snoc xs x)
        · simpa [nestedBracket_snoc] using ih' hy (Fin.snoc b false) (Fin.snoc xs x)
    exact ⟨n, le_bot_iff.mp fun y hy ↦ by
      simpa [nestedBracket] using hstep n 0 rfl hy Fin.elim0 Fin.elim0⟩

theorem center_ne_bot_of_isNilpotent [Nontrivial L] (h : IsNilpotent R L) :
    (center R L).toSubmodule ≠ ⊥ := by
  rcases isNilpotent_iff_upperCentralSeries.mp h with ⟨n, hn⟩
  intro hbot
  have hzero : ∀ k : ℕ, upperCentralSeries R L k = ⊥ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ihk =>
      ext x
      simp only [upperCentralSeries, ihk, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot]
      change x ∈ (center R L).toSubmodule ↔ _
      rw [hbot, Submodule.mem_bot]
  exact top_ne_bot (hn.symm.trans (hzero n))

theorem isNilpotent_iff_quotient_center :
    IsNilpotent R L ↔ IsNilpotent R (L ⧸ (center R L).toSubmodule) := by
  rw [isNilpotent_iff_upperCentralSeries, isNilpotent_iff_upperCentralSeries]
  have hlift : ∀ k : ℕ, (upperCentralSeries R (L ⧸ (center R L).toSubmodule) k).comap
      (center R L).toSubmodule.mkQ = upperCentralSeries R L (k + 1) := fun k ↦ by
    induction k with
    | zero => ext x; simp [upperCentralSeries_one_eq_center]
    | succ k ihk =>
      ext x
      simp only [Submodule.mem_comap, Submodule.mkQ_apply, upperCentralSeries,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
        · have hy := h1 (Submodule.Quotient.mk y)
          change ⁅x, y⁆₁ ∈ (upperCentralSeries R (L ⧸ (center R L).toSubmodule) k).comap
            (center R L).toSubmodule.mkQ at hy
          rw [ihk] at hy; exact hy
        · have hy := h2 (Submodule.Quotient.mk y)
          change ⁅x, y⁆₂ ∈ (upperCentralSeries R (L ⧸ (center R L).toSubmodule) k).comap
            (center R L).toSubmodule.mkQ at hy
          rw [ihk] at hy; exact hy
      · rintro ⟨h1, h2⟩
        refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
        · induction y using Submodule.Quotient.induction_on with
          | H y => have hy : ⁅x, y⁆₁ ∈ upperCentralSeries R L (k + 1) := h1 y; rwa [← ihk] at hy
        · induction y using Submodule.Quotient.induction_on with
          | H y => have hy : ⁅x, y⁆₂ ∈ upperCentralSeries R L (k + 1) := h2 y; rwa [← ihk] at hy
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, by rw [← hlift n, hn, Submodule.comap_top]⟩⟩
  have h1 : upperCentralSeries R L (n + 1) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true, upperCentralSeries, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
    rw [hn]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  rw [← hlift n] at h1
  ext x; induction x using Submodule.Quotient.induction_on with
  | H x =>
    have hx : x ∈ (⊤ : Submodule R L) := trivial
    rw [← h1, Submodule.mem_comap] at hx
    simpa using hx

omit [CompatibleLieAlgebra R L] in
private lemma lieRing_isNilpotent_of_linearComb_bracket {M : Type*} [LieRing M] [LieAlgebra R M]
    (e : M ≃ₗ[R] L) (c₁ c₂ : R)
    (hbr : ∀ x y : M, e ⁅x, y⁆ = c₁ • ⁅e x, e y⁆₁ + c₂ • ⁅e x, e y⁆₂)
    (h : IsNilpotent R L) : LieRing.IsNilpotent M := by
  have hle : ∀ k : ℕ, ∀ m : M, m ∈ LieModule.lowerCentralSeries R M M k →
      e m ∈ lowerCentralSeries R L k := fun k ↦ by
    induction k with
    | zero => intro _ _; trivial
    | succ k ih =>
      intro m hm
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
      induction hm using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨a, _, b, hb, rfl⟩
        rw [hbr]
        exact (lowerCentralSeries R L (k + 1)).add_mem
          ((lowerCentralSeries R L (k + 1)).smul_mem c₁
            (Submodule.subset_span ⟨e a, trivial, e b, ih b hb, Or.inl rfl⟩))
          ((lowerCentralSeries R L (k + 1)).smul_mem c₂
            (Submodule.subset_span ⟨e a, trivial, e b, ih b hb, Or.inr rfl⟩))
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add]; exact (lowerCentralSeries R L (k + 1)).add_mem hx hy
      | smul r _ _ hx => rw [map_smul]; exact (lowerCentralSeries R L (k + 1)).smul_mem r hx
  rcases h with ⟨n, hn⟩
  refine LieModule.IsNilpotent.mk (R := R) (L := M) (M := M) (k := n) (eq_bot_iff.mpr fun m hm ↦ ?_)
  have hmem := hle n m hm
  rw [hn, Submodule.mem_bot] at hmem
  exact e.injective (hmem.trans (map_zero e).symm)

/-- If a compatible Lie algebra `L` is nilpotent, its first Lie algebra `FirstLie L` is
nilpotent. -/
theorem IsNilpotent.firstLie (h : IsNilpotent R L) : LieRing.IsNilpotent (FirstLie L) :=
  lieRing_isNilpotent_of_linearComb_bracket FirstLie.linearEquiv 1 0
    (fun x y ↦ by change (⁅x.val, y.val⁆₁ : L) = _; simp) h

/-- If a compatible Lie algebra `L` is nilpotent, its second Lie algebra `SecondLie L` is
nilpotent. -/
theorem IsNilpotent.secondLie (h : IsNilpotent R L) : LieRing.IsNilpotent (SecondLie L) :=
  lieRing_isNilpotent_of_linearComb_bracket SecondLie.linearEquiv 0 1
    (fun x y ↦ by change (⁅x.val, y.val⁆₂ : L) = _; simp) h

/-- If a compatible Lie algebra `L` is nilpotent, every linear-combination Lie algebra
`LinearCombLie R L a b` is nilpotent. -/
theorem IsNilpotent.linearComb (h : IsNilpotent R L) (a b : R) :
    LieRing.IsNilpotent (LinearCombLie R L a b) :=
  lieRing_isNilpotent_of_linearComb_bracket LinearCombLie.linearEquiv a b (fun _ _ ↦ rfl) h

omit [CompatibleLieAlgebra R L] in
/-- A compatible Lie algebra `L` is nilpotent if and only if its switched copy `Switched L` is
nilpotent. -/
theorem IsNilpotent.switched_iff : IsNilpotent R (Switched L) ↔ IsNilpotent R L := by
  have hmap : ∀ k : ℕ,
      (lowerCentralSeries R (Switched L) k).map Switched.linearEquiv.toLinearMap =
        lowerCentralSeries R L k := fun k ↦ by
    induction k with
    | zero => ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨x⟩, trivial, rfl⟩⟩
    | succ k ih =>
      apply le_antisymm
      · refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
        rintro _ ⟨s, -, t, ht, rfl | rfl⟩
        · exact Submodule.subset_span ⟨s.val, trivial, t.val,
            ih ▸ Submodule.mem_map_of_mem ht, Or.inr rfl⟩
        · exact Submodule.subset_span ⟨s.val, trivial, t.val,
            ih ▸ Submodule.mem_map_of_mem ht, Or.inl rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, -, t, ht, rfl | rfl⟩
        · rw [← ih, Submodule.mem_map] at ht
          rcases ht with ⟨y, hy, rfl⟩
          exact ⟨⁅⟨s⟩, y⁆₂, Submodule.subset_span ⟨⟨s⟩, trivial, y, hy, Or.inr rfl⟩, rfl⟩
        · rw [← ih, Submodule.mem_map] at ht
          rcases ht with ⟨y, hy, rfl⟩
          exact ⟨⁅⟨s⟩, y⁆₁, Submodule.subset_span ⟨⟨s⟩, trivial, y, hy, Or.inl rfl⟩, rfl⟩
  refine exists_congr fun n ↦ ?_
  rw [← hmap n]
  refine ⟨fun h ↦ by simp [h], fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hx' : Switched.linearEquiv (R := R) x ∈
      (lowerCentralSeries R (Switched L) n).map Switched.linearEquiv.toLinearMap :=
    Submodule.mem_map_of_mem hx
  rw [h, Submodule.mem_bot] at hx'
  exact Switched.linearEquiv.injective (hx'.trans (map_zero _).symm)
end CompatibleLieAlgebra
end UpperSeries
end Nilpotency

end CompatibleLie

end
