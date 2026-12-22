module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.Ring.BooleanRing
public import TauCeti.RingTheory.Jacobson.Semiperfect

import PaperLib.RingTheory.Idempotents.Equivalence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Clean Elements, Nicholson Exchange Rings, and Universal Idempotent Lifting
This module develops clean (`Ring.IsCleanElem`, `Ring.IsCleanRing`), strongly clean
(`Ring.IsStronglyCleanElem`, `Ring.IsStronglyCleanRing`), and Nicholson exchange
(`Ring.IsExchangeElem`, `Ring.IsExchangeRing`) elements and rings over arbitrary associative unital
rings: elementwise and ringwise implications and abelian equivalence, separation witnesses in
`Matrix (Fin 2) (Fin 2) ℤ` and `ℤ`, corner hereditariness of exchange rings, universal lifting of
idempotents and finite (complete) orthogonal idempotent families modulo *every* two-sided ideal,
Jacobson-radical quotient characterizations, and structure of local, Boolean, product, semisimple,
semiperfect, and modular (`ZMod n`) rings.

## Main declarations
* `Ring.IsCleanElem`, `Ring.IsStronglyCleanElem`, `Ring.IsExchangeElem`, `Ring.IsCleanRing`,
  `Ring.IsStronglyCleanRing`, `Ring.IsExchangeRing`.
* `Ring.isStronglyCleanElem_of_isUnit`, `IsIdempotentElem.isStronglyCleanElem`,
  `IsNilpotent.isStronglyCleanElem`, `Ring.isStronglyCleanElem_of_mem_jacobson`,
  `Ring.IsStronglyCleanElem.isCleanElem`, `Ring.IsCleanElem.isExchangeElem`,
  `Ring.isExchangeElem_tfae`, `Ring.isExchangeRing_tfae`.
* `Matrix.intCleanNotStronglyCleanWitness`, `Matrix.isCleanElem_intCleanNotStronglyCleanWitness`,
  `Matrix.not_isStronglyCleanElem_intCleanNotStronglyCleanWitness`, `Int.isStronglyCleanElem_two`,
  `Int.not_isExchangeElem_neg_two`, `Int.not_isExchangeElem_three`, `Int.not_isExchangeRing`.
* `Ring.IsExchangeElem.exists_isIdempotentElem_sub_mem_span`,
  `IsIdempotentElem.isExchangeRing_corner`,
  `Ring.IsExchangeRing.exists_isIdempotentElem_eq_of_surjective`,
  `Ring.IsExchangeRing.lift_orthogonalIdempotents_of_surjective`,
  `Ring.IsExchangeRing.lift_completeOrthogonalIdempotents_of_surjective`,
  `Ring.IsExchangeRing.exists_isIdempotentElem_mk_eq`,
  `Ring.IsExchangeRing.lift_orthogonalIdempotents_quotient`,
  `Ring.IsExchangeRing.lift_completeOrthogonalIdempotents_quotient`.
* `Ring.isCleanRing_iff_quotient_of_le_jacobson`, `Ring.isExchangeRing_iff_quotient_of_le_jacobson`,
  `Ring.isLocalRing_iff_isCleanRing_and_idempotent_eq_zero_or_one`,
  `IsLocalRing.isStronglyCleanRing`, `BooleanRing.isStronglyCleanRing`,
  `IsSemisimpleRing.isExchangeRing`, `TauCeti.IsSemiperfectRing.isExchangeRing`,
  `ZMod.isStronglyCleanRing`, `ZMod.not_isExchangeRing_zero`.
-/

@[expose] public section
namespace Ring

/-! ### 1. Clean, Strongly Clean, and Exchange Definitions -/
section Defs
variable {R : Type*} [Semiring R]
/-- An element `x` of a semiring `R` is *clean* if `x = e + u` for some idempotent `e : R` and unit
`u : R` (`IsUnit u`). -/
def IsCleanElem (x : R) : Prop := ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u

/-- Definitional equality for `Ring.IsCleanElem`. -/
theorem isCleanElem_def (x : R) :
    IsCleanElem x = (∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u) := rfl

/-- Unfolding equivalence for `Ring.IsCleanElem`. -/
@[simp, grind =] theorem isCleanElem_iff {x : R} :
    IsCleanElem x ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u := Iff.rfl

/-- An element `x` of a semiring `R` is *strongly clean* if `x = e + u` for some commuting
idempotent `e : R` and unit `u : R`. -/
def IsStronglyCleanElem (x : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u

/-- Definitional equality for `Ring.IsStronglyCleanElem`. -/
theorem isStronglyCleanElem_def (x : R) : IsStronglyCleanElem x =
      (∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u) := rfl

/-- Unfolding equivalence for `Ring.IsStronglyCleanElem`. -/
@[simp, grind =] theorem isStronglyCleanElem_iff {x : R} : IsStronglyCleanElem x ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u := Iff.rfl

variable (R) in
/-- A semiring `R` is *clean* (Nicholson) if every element of `R` is clean. -/
class IsCleanRing : Prop where
  /-- Every element of `R` decomposes as the sum of an idempotent and a unit. -/
  isCleanElem : ∀ x : R, IsCleanElem x

/-- Characterization of `Ring.IsCleanRing`. -/
@[grind =] theorem isCleanRing_iff : IsCleanRing R ↔ ∀ x : R, IsCleanElem x :=
  ⟨fun h ↦ h.isCleanElem, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A semiring `R` is *strongly clean* (Nicholson) if every element of `R` is strongly clean. -/
class IsStronglyCleanRing : Prop where
  /-- Every element of `R` decomposes as the sum of a commuting idempotent and unit. -/
  isStronglyCleanElem : ∀ x : R, IsStronglyCleanElem x

/-- Characterization of `Ring.IsStronglyCleanRing`. -/
@[grind =]
theorem isStronglyCleanRing_iff : IsStronglyCleanRing R ↔ ∀ x : R, IsStronglyCleanElem x :=
  ⟨fun h ↦ h.isStronglyCleanElem, fun h ↦ ⟨h⟩⟩
end Defs
section ExchangeDefs
variable {R : Type*} [Ring R]
/-- An element `x` of a ring `R` is an *exchange element* (Nicholson) if there exists an idempotent
`e : R` with `e ∈ Ideal.span {x}` and `1 - e ∈ Ideal.span {1 - x}` as left ideals of `R`. -/
def IsExchangeElem (x : R) : Prop := ∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
    1 - e ∈ (Ideal.span {1 - x} : Ideal R)

/-- Definitional equality for `Ring.IsExchangeElem`. -/
theorem isExchangeElem_def (x : R) :
    IsExchangeElem x = (∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
      1 - e ∈ (Ideal.span {1 - x} : Ideal R)) := rfl

/-- Unfolding equivalence for `Ring.IsExchangeElem`. -/
@[simp, grind =] theorem isExchangeElem_iff {x : R} :
    IsExchangeElem x ↔ ∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
      1 - e ∈ (Ideal.span {1 - x} : Ideal R) := Iff.rfl

/-- Elementwise multiplier characterization of `Ring.IsExchangeElem`. -/
theorem isExchangeElem_iff_exists_mul {x : R} : IsExchangeElem x ↔
      ∃ e a b : R, IsIdempotentElem e ∧ a * x = e ∧ b * (1 - x) = 1 - e := by
  rw [isExchangeElem_iff]
  refine ⟨fun ⟨e, he, hx, h1x⟩ ↦ ?_, fun ⟨e, a, b, he, ha, hb⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1x
    exact ⟨e, a, b, he, ha, hb⟩
  · exact ⟨e, he, Ideal.mem_span_singleton'.mpr ⟨a, ha⟩, Ideal.mem_span_singleton'.mpr ⟨b, hb⟩⟩

variable (R) in
/-- A ring `R` is an *exchange ring* (Warfield–Nicholson) if every element of `R` is an exchange
element. -/
class IsExchangeRing : Prop where
  /-- Every element `x : R` admits an idempotent `e ∈ R x` with `1 - e ∈ R(1 - x)`. -/
  isExchangeElem : ∀ x : R, IsExchangeElem x

/-- Characterization of `Ring.IsExchangeRing`. -/
@[grind =] theorem isExchangeRing_iff : IsExchangeRing R ↔ ∀ x : R, IsExchangeElem x :=
  ⟨fun h ↦ h.isExchangeElem, fun h ↦ ⟨h⟩⟩
end ExchangeDefs

/-! ### 2. Elementwise & Ringwise Hierarchy, Symmetry, and Functoriality -/
section Hierarchy
variable {R S : Type*} [Ring R] [Ring S]
/-- In `x = e + u`, `e` commutes with `u` if and only if `e` commutes with `x`. -/
theorem isStronglyCleanElem_iff_commute_self {x : R} : IsStronglyCleanElem x ↔
      ∃ e : R, IsIdempotentElem e ∧ IsUnit (x - e) ∧ Commute e x := by
  rw [isStronglyCleanElem_iff]
  refine ⟨fun ⟨e, u, he, hu, hcomm, hsum⟩ ↦ ?_, fun ⟨e, he, hu, hcomm⟩ ↦ ?_⟩
  · have hu_eq : x - e = u := (eq_sub_of_add_eq' hsum.symm).symm
    refine ⟨e, he, hu_eq.symm ▸ hu, ?_⟩
    rw [hsum]
    exact (Commute.refl e).add_right hcomm
  · refine ⟨e, x - e, he, hu, hcomm.sub_right (Commute.refl e), (add_sub_cancel e x).symm⟩

/-- Every strongly clean element is clean. -/
theorem IsStronglyCleanElem.isCleanElem {x : R} (hx : IsStronglyCleanElem x) : IsCleanElem x := by
  rcases hx with ⟨e, u, he, hu, _, hsum⟩
  exact ⟨e, u, he, hu, hsum⟩

/-- Every unit of a ring is strongly clean (`u = 0 + u`). -/
theorem isStronglyCleanElem_of_isUnit {u : R} (hu : IsUnit u) : IsStronglyCleanElem u :=
  ⟨0, u, IsIdempotentElem.zero, hu, Commute.zero_left u, (zero_add u).symm⟩

/-- Zero is strongly clean in every ring. -/
theorem isStronglyCleanElem_zero : IsStronglyCleanElem (0 : R) :=
  ⟨1, -1, IsIdempotentElem.one, isUnit_one.neg, (Commute.one_left 1).neg_right,
    (add_neg_cancel 1).symm⟩

/-- One is strongly clean in every ring. -/
theorem isStronglyCleanElem_one : IsStronglyCleanElem (1 : R) :=
  isStronglyCleanElem_of_isUnit isUnit_one

/-- Every idempotent `e` of a ring `R` is strongly clean via `e = (1 - e) + (2 * e - 1)`. -/
theorem _root_.IsIdempotentElem.isStronglyCleanElem {e : R} (he : IsIdempotentElem e) :
    IsStronglyCleanElem e := by
  have hinv : (2 * e - 1) * (2 * e - 1) = 1 := by
    have key : (2 * e - 1) * (2 * e - 1) = 4 * (e * e - e) + 1 := by noncomm_ring
    rw [key, he.eq, sub_self, mul_zero, zero_add]
  have hu : IsUnit (2 * e - 1) := isUnit_iff_exists.mpr ⟨2 * e - 1, hinv, hinv⟩
  have hcomm : Commute (1 - e) (2 * e - 1) := by
    change (1 - e) * (2 * e - 1) = (2 * e - 1) * (1 - e)
    have key : (1 - e) * (2 * e - 1) - (2 * e - 1) * (1 - e) =
        2 * ((1 - e) * e - e * (1 - e)) := by noncomm_ring
    exact sub_eq_zero.mp (by rw [key, he.one_sub_mul_self, he.mul_one_sub_self, sub_self, mul_zero])
  exact ⟨1 - e, 2 * e - 1, he.one_sub, hu, hcomm, by noncomm_ring⟩

/-- Every nilpotent element `x` of a ring `R` is strongly clean via `x = 1 + (x - 1)`. -/
theorem _root_.IsNilpotent.isStronglyCleanElem {x : R} (hx : IsNilpotent x) :
    IsStronglyCleanElem x := by
  have hu : IsUnit (x - 1) := by
    have h1 : IsUnit (1 - x) := hx.isUnit_one_sub
    have hneg : -(1 - x) = x - 1 := neg_sub 1 x
    exact hneg ▸ h1.neg
  exact ⟨1, x - 1, IsIdempotentElem.one, hu, Commute.one_left (x - 1), (add_sub_cancel 1 x).symm⟩

/-- Every element of the Jacobson radical `Ring.jacobson R` is strongly clean via `x = 1 + (x - 1)`.
-/
theorem isStronglyCleanElem_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) :
    IsStronglyCleanElem x := by
  have h1 : IsUnit (1 - x) := by
    simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (-1)
  have hu : IsUnit (x - 1) := (neg_sub 1 x) ▸ h1.neg
  exact ⟨1, x - 1, IsIdempotentElem.one, hu, Commute.one_left (x - 1), (add_sub_cancel 1 x).symm⟩

/-- `Ring.IsStronglyCleanElem` is preserved under `x ↦ 1 - x`. -/
theorem IsStronglyCleanElem.one_sub {x : R} (hx : IsStronglyCleanElem x) :
    IsStronglyCleanElem (1 - x) := by
  rcases hx with ⟨e, u, he, hu, hcomm, rfl⟩
  refine ⟨1 - e, -u, he.one_sub, hu.neg, ?_, by abel⟩
  exact ((Commute.one_left u).sub_left hcomm).neg_right

/-- Equivalence of `Ring.IsStronglyCleanElem` at `1 - x` and `x`. -/
theorem isStronglyCleanElem_one_sub_iff {x : R} :
    IsStronglyCleanElem (1 - x) ↔ IsStronglyCleanElem x :=
  ⟨fun h ↦ sub_sub_cancel 1 x ▸ h.one_sub, IsStronglyCleanElem.one_sub⟩

/-- `Ring.IsCleanElem` is preserved under `x ↦ 1 - x`. -/
theorem IsCleanElem.one_sub {x : R} (hx : IsCleanElem x) : IsCleanElem (1 - x) := by
  rcases hx with ⟨e, u, he, hu, rfl⟩
  exact ⟨1 - e, -u, he.one_sub, hu.neg, by abel⟩

/-- Equivalence of `Ring.IsCleanElem` at `1 - x` and `x`. -/
theorem isCleanElem_one_sub_iff {x : R} : IsCleanElem (1 - x) ↔ IsCleanElem x :=
  ⟨fun h ↦ sub_sub_cancel 1 x ▸ h.one_sub, IsCleanElem.one_sub⟩

/-- `Ring.IsExchangeElem` is preserved under `x ↦ 1 - x`. -/
theorem IsExchangeElem.one_sub {x : R} (hx : IsExchangeElem x) : IsExchangeElem (1 - x) := by
  rcases hx with ⟨e, he, hx1, hx2⟩
  refine ⟨1 - e, he.one_sub, hx2, ?_⟩
  simpa only [sub_sub_cancel] using hx1

/-- Equivalence of `Ring.IsExchangeElem` at `1 - x` and `x`. -/
theorem isExchangeElem_one_sub_iff {x : R} : IsExchangeElem (1 - x) ↔ IsExchangeElem x :=
  ⟨fun h ↦ sub_sub_cancel 1 x ▸ h.one_sub, IsExchangeElem.one_sub⟩

/-- **Nicholson's clean-to-exchange implication**: every clean element `x = f + u` is an exchange
element, witnessed by the conjugate idempotent `u⁻¹ (1 - f) u`. -/
theorem IsCleanElem.isExchangeElem {x : R} (hx : IsCleanElem x) : IsExchangeElem x := by
  rcases hx with ⟨f, u₀, hf, hu₀, rfl⟩
  obtain ⟨u, rfl⟩ := hu₀
  let e : R := ↑u⁻¹ * (1 - f) * u
  have he : IsIdempotentElem e := by
    change (↑u⁻¹ * (1 - f) * u) * (↑u⁻¹ * (1 - f) * u) = ↑u⁻¹ * (1 - f) * u
    calc (↑u⁻¹ * (1 - f) * u) * (↑u⁻¹ * (1 - f) * u)
      _ = ↑u⁻¹ * (1 - f) * (u * ↑u⁻¹) * (1 - f) * u := by simp only [mul_assoc]
      _ = ↑u⁻¹ * ((1 - f) * (1 - f)) * u := by
          rw [u.mul_inv, mul_one]
          simp only [mul_assoc]
      _ = ↑u⁻¹ * (1 - f) * u := by rw [hf.one_sub.eq]
  have h1e : 1 - e = ↑u⁻¹ * f * u := by
    calc 1 - ↑u⁻¹ * (1 - f) * u = ↑u⁻¹ * u - ↑u⁻¹ * (1 - f) * u := by rw [u.inv_mul]
      _ = ↑u⁻¹ * f * u := by noncomm_ring
  rw [isExchangeElem_iff_exists_mul]
  refine ⟨e, ↑u⁻¹ * (1 - f), -(↑u⁻¹ * f), he, ?_, ?_⟩
  · calc (↑u⁻¹ * (1 - f)) * (f + u)
      _ = ↑u⁻¹ * ((1 - f) * f) + ↑u⁻¹ * (1 - f) * u := by rw [mul_add, mul_assoc, mul_assoc]
      _ = e := by rw [hf.one_sub_mul_self, mul_zero, zero_add]
  · calc -(↑u⁻¹ * f) * (1 - (f + u))
      _ = -(↑u⁻¹ * f) * ((1 - f) - u) := by congr 1; abel
      _ = -(↑u⁻¹ * (f * (1 - f))) + ↑u⁻¹ * f * u := by
          rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc]
      _ = 1 - e := by rw [hf.mul_one_sub_self, mul_zero, neg_zero, zero_add, h1e]

/-- Every strongly clean ring is a clean ring. -/
instance (priority := 100) IsStronglyCleanRing.toIsCleanRing [IsStronglyCleanRing R] :
    IsCleanRing R := ⟨fun x ↦ (IsStronglyCleanRing.isStronglyCleanElem x).isCleanElem⟩

/-- Every clean ring is an exchange ring. -/
instance (priority := 100) IsCleanRing.toIsExchangeRing [IsCleanRing R] : IsExchangeRing R :=
  ⟨fun x ↦ (IsCleanRing.isCleanElem x).isExchangeElem⟩

/-- Ring homomorphisms preserve strongly clean elements. -/
theorem IsStronglyCleanElem.map (φ : R →+* S) {x : R} (hx : IsStronglyCleanElem x) :
    IsStronglyCleanElem (φ x) := by
  rcases hx with ⟨e, u, he, hu, hcomm, rfl⟩
  exact ⟨φ e, φ u, he.map φ, hu.map φ, hcomm.map φ, map_add φ e u⟩

/-- Ring homomorphisms preserve clean elements. -/
theorem IsCleanElem.map (φ : R →+* S) {x : R} (hx : IsCleanElem x) : IsCleanElem (φ x) := by
  rcases hx with ⟨e, u, he, hu, rfl⟩
  exact ⟨φ e, φ u, he.map φ, hu.map φ, map_add φ e u⟩

/-- Ring homomorphisms preserve exchange elements. -/
theorem IsExchangeElem.map (φ : R →+* S) {x : R} (hx : IsExchangeElem x) :
    IsExchangeElem (φ x) := by
  rw [isExchangeElem_iff_exists_mul] at hx ⊢
  rcases hx with ⟨e, a, b, he, ha, hb⟩
  refine ⟨φ e, φ a, φ b, he.map φ, ?_, ?_⟩
  · rw [← map_mul, ha]
  · rw [← map_one φ, ← map_sub, ← map_mul, hb, map_sub, map_one]

/-- Surjective ring homomorphisms preserve `Ring.IsStronglyCleanRing`. -/
theorem IsStronglyCleanRing.of_surjective [IsStronglyCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsStronglyCleanRing S :=
  ⟨fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ (IsStronglyCleanRing.isStronglyCleanElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `Ring.IsCleanRing`. -/
theorem IsCleanRing.of_surjective [IsCleanRing R] (φ : R →+* S) (hφ : Function.Surjective φ) :
    IsCleanRing S := ⟨fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ (IsCleanRing.isCleanElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `Ring.IsExchangeRing`. -/
theorem IsExchangeRing.of_surjective [IsExchangeRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsExchangeRing S :=
  ⟨fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ (IsExchangeRing.isExchangeElem x).map φ⟩

/-- In an abelian (`Ring.IsIdempotentCentral`) ring, every exchange element is strongly clean. -/
theorem IsExchangeElem.isStronglyCleanElem [IsIdempotentCentral R] {x : R}
    (hx : IsExchangeElem x) : IsStronglyCleanElem x := by
  obtain ⟨e, a, b, he, ha, hb⟩ := isExchangeElem_iff_exists_mul.mp hx
  have hec (y : R) : y * e = e * y := (IsIdempotentCentral.commute_of_isIdempotentElem he y).symm.eq
  have h1ec (y : R) : y * (1 - e) = (1 - e) * y :=
    (IsIdempotentCentral.commute_of_isIdempotentElem he.one_sub y).symm.eq
  let f : R := 1 - e
  let u : R := x - f
  let v : R := e * a - (1 - e) * b
  have heu : e * u = e * x := by
    calc e * (x - (1 - e)) = e * x - e * (1 - e) := mul_sub e x (1 - e)
      _ = e * x := by rw [he.mul_one_sub_self, sub_zero]
  have h1eu : (1 - e) * u = -(1 - x) * (1 - e) := by
    calc (1 - e) * (x - (1 - e)) = (1 - e) * (x - 1) + (1 - e) * e := by noncomm_ring
      _ = (1 - e) * (-(1 - x)) := by rw [he.one_sub_mul_self, add_zero, neg_sub]
      _ = (-(1 - x)) * (1 - e) := (h1ec (-(1 - x))).symm
  have hvu : v * u = 1 := by
    calc (e * a - (1 - e) * b) * u = a * (e * u) - b * ((1 - e) * u) := by
          rw [sub_mul, ← hec a, mul_assoc, ← h1ec b, mul_assoc]
      _ = (a * x) * e + (b * (1 - x)) * (1 - e) := by
          rw [heu, ← hec x, mul_assoc, h1eu, neg_mul, mul_neg, sub_neg_eq_add, mul_assoc]
      _ = e * e + (1 - e) * (1 - e) := by rw [ha, hb]
      _ = 1 := by rw [he.eq, he.one_sub.eq, add_sub_cancel]
  have _ : IsDedekindFiniteMonoid R := IsIdempotentCentral.isDedekindFiniteMonoid R
  refine ⟨f, u, he.one_sub, isUnit_iff_exists.mpr ⟨v, mul_eq_one_symm hvu, hvu⟩, ?_,
    (add_sub_cancel f x).symm⟩
  exact (h1ec u).symm

/-- In an abelian (`Ring.IsIdempotentCentral`) ring, strongly clean, clean, and exchange coincide
for every element. -/
theorem isExchangeElem_tfae [IsIdempotentCentral R] (x : R) :
    List.TFAE [IsStronglyCleanElem x, IsCleanElem x, IsExchangeElem x] := by
  tfae_have 1 → 2 := IsStronglyCleanElem.isCleanElem
  tfae_have 2 → 3 := IsCleanElem.isExchangeElem
  tfae_have 3 → 1 := IsExchangeElem.isStronglyCleanElem
  tfae_finish

/-- In an abelian (`Ring.IsIdempotentCentral`) ring, `IsStronglyCleanRing R`, `IsCleanRing R`, and
`IsExchangeRing R` are equivalent. -/
theorem isExchangeRing_tfae [IsIdempotentCentral R] :
    List.TFAE [IsStronglyCleanRing R, IsCleanRing R, IsExchangeRing R] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun h ↦ ⟨fun x ↦ (h.isExchangeElem x).isStronglyCleanElem⟩
  tfae_finish
end Hierarchy
end Ring

/-! ### 3. Concrete Separation Witnesses in `Matrix (Fin 2) (Fin 2) ℤ` and `ℤ` -/
namespace Matrix
/-- The `2 × 2` integer matrix `[[4, 2], [1, 1]]`, which is clean (hence an exchange element) in
`Matrix (Fin 2) (Fin 2) ℤ` without being strongly clean. -/
def intCleanNotStronglyCleanWitness : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun | 0, 0 => 4 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1

/-- Definitional equality for `Matrix.intCleanNotStronglyCleanWitness`. -/
theorem intCleanNotStronglyCleanWitness_def : intCleanNotStronglyCleanWitness =
      Matrix.of (fun | (0 : Fin 2), (0 : Fin 2) => 4 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1) := rfl

/-- The `(0, 0)`-entry of `Matrix.intCleanNotStronglyCleanWitness` equals `4`. -/
@[simp, grind =] theorem intCleanNotStronglyCleanWitness_apply_zero_zero :
    intCleanNotStronglyCleanWitness 0 0 = 4 := rfl

/-- The `(0, 1)`-entry of `Matrix.intCleanNotStronglyCleanWitness` equals `2`. -/
@[simp, grind =] theorem intCleanNotStronglyCleanWitness_apply_zero_one :
    intCleanNotStronglyCleanWitness 0 1 = 2 := rfl

/-- The `(1, 0)`-entry of `Matrix.intCleanNotStronglyCleanWitness` equals `1`. -/
@[simp, grind =] theorem intCleanNotStronglyCleanWitness_apply_one_zero :
    intCleanNotStronglyCleanWitness 1 0 = 1 := rfl

/-- The `(1, 1)`-entry of `Matrix.intCleanNotStronglyCleanWitness` equals `1`. -/
@[simp, grind =] theorem intCleanNotStronglyCleanWitness_apply_one_one :
    intCleanNotStronglyCleanWitness 1 1 = 1 := rfl

/-- `Matrix.intCleanNotStronglyCleanWitness` is clean in `Matrix (Fin 2) (Fin 2) ℤ`, decomposing as
`Matrix.single 0 0 1 + [[3, 2], [1, 1]]`. -/
theorem isCleanElem_intCleanNotStronglyCleanWitness :
    Ring.IsCleanElem intCleanNotStronglyCleanWitness := by
  let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun | 0, 0 => 3 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1
  let V : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => -1 | 1, 1 => 3
  have hE : IsIdempotentElem E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hUV : U * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hVU : V * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨E, U, hE, isUnit_iff_exists.mpr ⟨V, hUV, hVU⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intCleanNotStronglyCleanWitness, E, U]

/-- `Matrix.intCleanNotStronglyCleanWitness` is an exchange element in `Matrix (Fin 2) (Fin 2) ℤ`.
-/
theorem isExchangeElem_intCleanNotStronglyCleanWitness :
    Ring.IsExchangeElem intCleanNotStronglyCleanWitness :=
  isCleanElem_intCleanNotStronglyCleanWitness.isExchangeElem

/-- `Matrix.intCleanNotStronglyCleanWitness` is *not* strongly clean in `Matrix (Fin 2) (Fin 2) ℤ`.
-/
theorem not_isStronglyCleanElem_intCleanNotStronglyCleanWitness :
    ¬ Ring.IsStronglyCleanElem intCleanNotStronglyCleanWitness := by
  rintro ⟨E, U, hE, hU, hcomm, hsum⟩
  have hEM : E * intCleanNotStronglyCleanWitness = intCleanNotStronglyCleanWitness * E := by
    rw [hsum, mul_add, add_mul, hE.eq, hcomm.eq]
  have h00 : E 0 1 = 2 * E 1 0 := by
    have h := congr_fun (congr_fun hEM 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      intCleanNotStronglyCleanWitness_apply_zero_zero,
      intCleanNotStronglyCleanWitness_apply_zero_one,
      intCleanNotStronglyCleanWitness_apply_one_zero] at h
    linarith
  have h10 : E 0 0 = E 1 1 + 3 * E 1 0 := by
    have h := congr_fun (congr_fun hEM 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      intCleanNotStronglyCleanWitness_apply_zero_zero,
      intCleanNotStronglyCleanWitness_apply_one_zero,
      intCleanNotStronglyCleanWitness_apply_one_one] at h
    linarith
  have hE2 := hE.eq
  by_cases hc : E 1 0 = 0
  · have hb : E 0 1 = 0 := by linarith
    have ha : E 0 0 = E 1 1 := by linarith
    have hd2 : E 1 1 * E 1 1 = E 1 1 := by
      have h := congr_fun (congr_fun hE2 1) 1
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, hb, mul_zero, zero_add] using h
    have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    rw [Int.isUnit_iff] at hdetU
    have hUeq : U = intCleanNotStronglyCleanWitness - E := eq_sub_of_add_eq' hsum.symm
    have hdet_val : U.det = (4 - E 1 1) * (1 - E 1 1) - 2 := by
      rw [hUeq, Matrix.det_fin_two]
      simp only [Matrix.sub_apply,
        intCleanNotStronglyCleanWitness_apply_zero_zero,
        intCleanNotStronglyCleanWitness_apply_zero_one,
        intCleanNotStronglyCleanWitness_apply_one_zero,
        intCleanNotStronglyCleanWitness_apply_one_one, ha, hb, hc]
      ring
    rcases hdetU with h1 | hm1 <;> nlinarith
  · have h10_sq : E 1 0 * E 0 0 + E 1 1 * E 1 0 = E 1 0 := by
      have h := congr_fun (congr_fun hE2 1) 0
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using h
    have h11_sq : E 1 0 * E 0 1 + E 1 1 * E 1 1 = E 1 1 := by
      have h := congr_fun (congr_fun hE2 1) 1
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using h
    have had : E 0 0 + E 1 1 = 1 := by
      apply mul_left_cancel₀ hc
      linarith
    have h2d : 2 * E 1 1 + 3 * E 1 0 = 1 := by linarith
    have h17 : 17 * (E 1 0 * E 1 0) = 1 := by
      set c₀ : ℤ := E 1 0
      set d₀ : ℤ := E 1 1
      set b₀ : ℤ := E 0 1
      have h2d_z : 2 * d₀ + 3 * c₀ - 1 = 0 := by linarith
      have hb_z : b₀ - 2 * c₀ = 0 := by linarith
      have h11_z : c₀ * b₀ + d₀ * d₀ - d₀ = 0 := by linarith
      have key : 4 * (c₀ * b₀ + d₀ * d₀ - d₀) =
          17 * (c₀ * c₀) - 1 + (2 * d₀ + 3 * c₀ - 1) * (2 * d₀ - 3 * c₀ - 1) +
          4 * c₀ * (b₀ - 2 * c₀) := by ring
      rw [h11_z, h2d_z, hb_z] at key
      linarith
    have hpos : 1 ≤ E 1 0 * E 1 0 := by
      have hne : 0 < E 1 0 * E 1 0 := mul_self_pos.mpr hc
      omega
    linarith

/-- Non-vacuous separation of `Ring.IsCleanElem` and `Ring.IsStronglyCleanElem` on the nontrivial
ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_isCleanElem_and_not_isStronglyCleanElem_fin_two_int : ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      Ring.IsCleanElem M ∧ ¬ Ring.IsStronglyCleanElem M :=
  ⟨intCleanNotStronglyCleanWitness, isCleanElem_intCleanNotStronglyCleanWitness,
    not_isStronglyCleanElem_intCleanNotStronglyCleanWitness⟩
end Matrix
namespace Int
/-- In `ℤ`, `2 = 1 + 1` is strongly clean. -/
theorem isStronglyCleanElem_two : Ring.IsStronglyCleanElem (2 : ℤ) :=
  ⟨1, 1, IsIdempotentElem.one, isUnit_one, Commute.one_left 1, by norm_num⟩

/-- In `ℤ`, `-2` is not an exchange element (so negation does not preserve cleanness). -/
theorem not_isExchangeElem_neg_two : ¬ Ring.IsExchangeElem (-2 : ℤ) := by
  rw [Ring.isExchangeElem_iff_exists_mul]
  rintro ⟨e, a, b, he, ha, hb⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · omega
  · omega

/-- In `ℤ`, `3` is not an exchange element. -/
theorem not_isExchangeElem_three : ¬ Ring.IsExchangeElem (3 : ℤ) := by
  rw [Ring.isExchangeElem_iff_exists_mul]
  rintro ⟨e, a, b, he, ha, hb⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · omega
  · omega

/-- `ℤ` is not an exchange ring (hence neither clean nor strongly clean). -/
theorem not_isExchangeRing : ¬ Ring.IsExchangeRing ℤ :=
  fun h ↦ not_isExchangeElem_three (h.isExchangeElem 3)

/-- `ℤ` is not a clean ring. -/
theorem not_isCleanRing : ¬ Ring.IsCleanRing ℤ := fun h ↦ not_isExchangeRing h.toIsExchangeRing

/-- `ℤ` is not a strongly clean ring. -/
theorem not_isStronglyCleanRing : ¬ Ring.IsStronglyCleanRing ℤ :=
  fun h ↦ not_isCleanRing h.toIsCleanRing
end Int

/-! ### 4. Corner Hereditariness, Universal Idempotent Lifting, and Jacobson Criteria -/
namespace Ring
section ExchangeLifting
variable {R S : Type*} [Ring R] [Ring S]
/-- For every exchange element `x : R`, there exists an idempotent `e : R` with `e - x ∈ Ideal.span
{x - x ^ 2}` (and simultaneously `e ∈ Ideal.span {x}` and `1 - e ∈ Ideal.span {1 - x}`). -/
theorem IsExchangeElem.exists_isIdempotentElem_sub_mem_span {x : R} (hx : IsExchangeElem x) :
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ (Ideal.span {x - x ^ 2} : Ideal R) := by
  obtain ⟨e, a, b, he, ha, hb⟩ := isExchangeElem_iff_exists_mul.mp hx
  refine ⟨e, he, Ideal.mem_span_singleton'.mpr ⟨a - b, ?_⟩⟩
  have key : (a - b) * (x - x ^ 2) = (a * x) * (1 - x) - (b * (1 - x)) * x := by noncomm_ring
  rw [key, ha, hb]
  noncomm_ring

/-- **Corner hereditariness of exchange rings**: if `R` is an exchange ring and `e : R` is an
idempotent, then the corner ring `he.Corner` (`e R e`) is also an exchange ring. -/
theorem _root_.IsIdempotentElem.isExchangeRing_corner [IsExchangeRing R] {e : R}
    (he : IsIdempotentElem e) : IsExchangeRing he.Corner where
  isExchangeElem c := by
    obtain ⟨f, a, b, hf, ha, hb⟩ :=
      isExchangeElem_iff_exists_mul.mp (IsExchangeRing.isExchangeElem (c.val + (1 - e)))
    have hsub : 1 - (c.val + (1 - e)) = e - c.val := by abel
    rw [hsub] at hb
    have h1f_orth : (1 - f) * (1 - e) = 0 := by
      have hc1e : c.val * (1 - e) = 0 := by rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
      rw [← hb, mul_assoc, sub_mul, he.mul_one_sub_self, hc1e, sub_zero, mul_zero]
    have hf1e : f * (1 - e) = 1 - e := by
      have hdiff : f * (1 - e) - (1 - e) = -((1 - f) * (1 - e)) := by noncomm_ring
      exact sub_eq_zero.mp (by rw [hdiff, h1f_orth, neg_zero])
    have hef_eq : e * f = e * f * e := by
      have hdiff : e * f - e * f * e = e * (f * (1 - e)) := by noncomm_ring
      exact sub_eq_zero.mp (by rw [hdiff, hf1e, he.mul_one_sub_self])
    let p : he.Corner := he.compress f
    have hp : IsIdempotentElem p := by
      refine Subtype.ext ?_
      simp only [p, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
      have hstep : (e * f) * (e * f) = e * (f * f) := by
        calc (e * f) * (e * f) = ((e * f) * e) * f := (mul_assoc (e * f) e f).symm
          _ = (e * f) * f := by rw [← hef_eq]
          _ = e * (f * f) := mul_assoc e f f
      have hpair : (e * f * e) * (e * f * e) = ((e * f) * (e * f)) * e :=
        (mul_assoc (e * f * e) (e * f) e).symm.trans
          (congrArg (· * e) (congrArg (· * (e * f)) hef_eq.symm))
      calc (e * f * e) * (e * f * e) = ((e * f) * (e * f)) * e := hpair
        _ = (e * (f * f)) * e := by rw [hstep]
        _ = e * f * e := by rw [hf.eq]
    rw [isExchangeElem_iff_exists_mul]
    refine ⟨p, he.compress a, he.compress b, hp, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [p, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
      have h1 : (c.val + (1 - e)) * e = c.val := by
        rw [add_mul, he.corner_val_mul, he.one_sub_mul_self, add_zero]
      have h2 : a * c.val = f * e := by
        calc a * c.val = a * ((c.val + (1 - e)) * e) := by rw [h1]
          _ = (a * (c.val + (1 - e))) * e := (mul_assoc _ _ _).symm
          _ = f * e := by rw [ha]
      calc e * a * e * c.val = e * a * (e * c.val) := by rw [mul_assoc]
        _ = e * (a * c.val) := by rw [he.mul_corner_val, mul_assoc]
        _ = e * f * e := by rw [h2, mul_assoc]
    · simp only [p, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_sub,
        IsIdempotentElem.Corner.val_one, IsIdempotentElem.val_compress]
      have h1 : (e - c.val) * e = e - c.val := by rw [sub_mul, he.eq, he.corner_val_mul]
      have h2 : b * (e - c.val) = (1 - f) * e := by
        calc b * (e - c.val) = b * ((e - c.val) * e) := by rw [h1]
          _ = (b * (e - c.val)) * e := (mul_assoc _ _ _).symm
          _ = (1 - f) * e := by rw [hb]
      have heec : e * (e - c.val) = e - c.val := by rw [mul_sub, he.eq, he.mul_corner_val]
      calc e * b * e * (e - c.val) = e * b * (e * (e - c.val)) := by rw [mul_assoc]
        _ = e * (b * (e - c.val)) := by rw [heec, mul_assoc]
        _ = e * ((1 - f) * e) := by rw [h2]
        _ = e * e - e * f * e := by noncomm_ring
        _ = e - e * f * e := by rw [he.eq]

/-- **Nicholson's universal idempotent lifting**: over an exchange ring `R`, every idempotent in the
target of any surjective ring homomorphism `φ : R →+* S` lifts to an idempotent of `R`. -/
theorem IsExchangeRing.exists_isIdempotentElem_eq_of_surjective [IsExchangeRing R]
    (φ : R →+* S) (hφ : Function.Surjective φ) {e : S} (he : IsIdempotentElem e) :
    ∃ f : R, IsIdempotentElem f ∧ φ f = e := by
  obtain ⟨x, rfl⟩ := hφ e
  obtain ⟨f, hf, hmem⟩ := (IsExchangeRing.isExchangeElem x).exists_isIdempotentElem_sub_mem_span
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨f, hf, ?_⟩
  have hmap0 : φ (x - x ^ 2) = 0 := by
    rw [map_sub, pow_two, map_mul, he.eq, sub_self]
  have hdiff : φ (f - x) = 0 := by
    rw [← hc, map_mul, hmap0, mul_zero]
  rwa [map_sub, sub_eq_zero] at hdiff

private theorem lift_orthogonalIdempotents_fin {n : ℕ} :
    ∀ {R S : Type*} [Ring R] [Ring S] [IsExchangeRing R] (φ : R →+* S),
      Function.Surjective φ → ∀ {e : Fin n → S},
        OrthogonalIdempotents e → ∃ f : Fin n → R, OrthogonalIdempotents f ∧ φ ∘ f = e := by
  induction n with
  | zero =>
    intro R S _ _ _ φ _ e _
    exact ⟨0, ⟨finZeroElim, finZeroElim⟩, funext finZeroElim⟩
  | succ n ih =>
    intro R S _ _ _ φ hφ e he
    obtain ⟨f₀, hf₀, hφf₀⟩ :=
      IsExchangeRing.exists_isIdempotentElem_eq_of_surjective φ hφ (he.idem 0)
    have hf₀' : IsIdempotentElem (1 - f₀) := hf₀.one_sub
    have _ : IsExchangeRing hf₀'.Corner := hf₀'.isExchangeRing_corner
    let ψ : hf₀'.Corner →+* (hf₀'.map φ.toNonUnitalRingHom).Corner :=
      hf₀'.cornerMap (hf₀'.map φ.toNonUnitalRingHom) φ.toNonUnitalRingHom rfl
    have hψ : Function.Surjective ψ :=
      hf₀'.cornerMap_surjective (hf₀'.map φ.toNonUnitalRingHom) φ.toNonUnitalRingHom rfl hφ
    have hval_eq : φ (1 - f₀) = 1 - e 0 := by rw [map_sub, map_one, hφf₀]
    let eTail (i : Fin n) : (hf₀'.map φ.toNonUnitalRingHom).Corner :=
      ⟨e i.succ, (Subsemigroup.mem_corner_iff (hf₀'.map φ.toNonUnitalRingHom)).mpr ⟨by
        change φ (1 - f₀) * e i.succ = e i.succ
        rw [hval_eq, sub_mul, one_mul, he.ortho (Fin.succ_ne_zero i).symm, sub_zero],
        by
        change e i.succ * φ (1 - f₀) = e i.succ
        rw [hval_eq, mul_sub, mul_one, he.ortho (Fin.succ_ne_zero i), sub_zero]⟩⟩
    have heTail : OrthogonalIdempotents eTail := ⟨fun i ↦ Subtype.ext (he.idem i.succ),
        fun _ _ hij ↦ Subtype.ext (he.ortho (Fin.succ_inj.ne.mpr hij))⟩
    obtain ⟨g, hg, hψg⟩ := ih ψ hψ heTail
    let f : Fin (n + 1) → R := Fin.cases f₀ (fun i ↦ (g i).val)
    refine ⟨f, ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
    · intro i
      exact Fin.cases hf₀ (fun j ↦ congr_arg Subtype.val (hg.idem j)) i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          change f₀ * (g j).val = 0
          rw [← hf₀'.mul_corner_val (g j), ← mul_assoc, hf₀.mul_one_sub_self, zero_mul]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          change (g i).val * f₀ = 0
          rw [← hf₀'.corner_val_mul (g i), mul_assoc, hf₀.one_sub_mul_self, mul_zero]
        | succ j =>
          exact congr_arg Subtype.val (hg.ortho (Fin.succ_inj.ne.mp hij))
    · cases i using Fin.cases with
      | zero => exact hφf₀
      | succ j =>
        have hj : (ψ (g j)).val = (eTail j).val := congr_arg Subtype.val (congr_fun hψg j)
        rw [hf₀'.val_cornerMap] at hj; exact hj

/-- Over an exchange ring `R`, every finite family of orthogonal idempotents lifts along any
surjective ring homomorphism `φ : R →+* S`. -/
theorem IsExchangeRing.lift_orthogonalIdempotents_of_surjective [IsExchangeRing R]
    {I : Type*} [Finite I] (φ : R →+* S) (hφ : Function.Surjective φ) {e : I → S}
    (he : OrthogonalIdempotents e) : ∃ f : I → R, OrthogonalIdempotents f ∧ φ ∘ f = e := by
  cases nonempty_fintype I
  obtain ⟨f', hf', hφf'⟩ := lift_orthogonalIdempotents_fin φ hφ
    (he.embedding (Fintype.equivFin I).symm.toEmbedding)
  refine ⟨f' ∘ Fintype.equivFin I, hf'.embedding (Fintype.equivFin I).toEmbedding, ?_⟩
  ext i
  simpa using congr_fun hφf' (Fintype.equivFin I i)

/-- Over an exchange ring `R`, every finite complete orthogonal family of idempotents lifts along
any surjective ring homomorphism `φ : R →+* S` provided either `Nonempty I` or `Subsingleton R`. -/
theorem IsExchangeRing.lift_completeOrthogonalIdempotents_of_surjective [IsExchangeRing R]
    {I : Type*} [Fintype I] (φ : R →+* S) (hφ : Function.Surjective φ) {e : I → S}
    (he : CompleteOrthogonalIdempotents e) (hI : Nonempty I ∨ Subsingleton R) :
    ∃ f : I → R, CompleteOrthogonalIdempotents f ∧ φ ∘ f = e := by
  rcases hI with ⟨⟨i₀⟩⟩ | hsub
  · classical
    let J := {i : I // i ≠ i₀}
    let eJ : J → S := fun j ↦ e j.val
    have heJ : OrthogonalIdempotents eJ :=
      he.toOrthogonalIdempotents.embedding (Function.Embedding.subtype _)
    obtain ⟨fJ, hfJ, hφfJ⟩ := lift_orthogonalIdempotents_of_surjective φ hφ heJ
    let f : I → R := fun i ↦ if hi : i = i₀ then 1 - ∑ j : J, fJ j else fJ ⟨i, hi⟩
    have hf_option : CompleteOrthogonalIdempotents (Option.elim · (1 - ∑ j : J, fJ j) fJ) :=
      CompleteOrthogonalIdempotents.option hfJ
    let eqv : I ≃ Option J :=
      { toFun i := if hi : i = i₀ then none else some ⟨i, hi⟩
        invFun o := o.elim i₀ Subtype.val
        left_inv i := by by_cases hi : i = i₀ <;> simp [hi]
        right_inv o := by cases o with
          | none => simp
          | some j => simp [j.property] }
    have hf_eq : f = (Option.elim · (1 - ∑ j : J, fJ j) fJ) ∘ eqv := by
      ext i
      by_cases hi : i = i₀ <;> simp [f, eqv, hi]
    refine ⟨f, hf_eq ▸ (CompleteOrthogonalIdempotents.equiv eqv).mpr hf_option, ?_⟩
    ext i
    simp only [Function.comp_apply, f]
    split_ifs with hi
    · subst hi
      have hsumJ : φ (∑ j : J, fJ j) = ∑ j : J, e j.val := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ congr_fun hφfJ j
      have htotal : e i + ∑ j : J, e j.val = 1 := by
        rw [← he.complete]
        have := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
        rw [← this]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j.val)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [map_sub, map_one, hsumJ]
      exact (eq_sub_of_add_eq htotal).symm
    · exact congr_fun hφfJ ⟨i, hi⟩
  · refine ⟨0, CompleteOrthogonalIdempotents.of_subsingleton, funext fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := hφ (e i)
    have hx0 : (0 : R) = x := Subsingleton.elim _ _
    simp [hx0, hx]

/-- Over an exchange ring `R`, every idempotent of `R ⧸ I` lifts to an idempotent of `R` for *every*
two-sided ideal `I : Ideal R`. -/
theorem IsExchangeRing.exists_isIdempotentElem_mk_eq [IsExchangeRing R]
    (I : Ideal R) [I.IsTwoSided] {e : R ⧸ I} (he : IsIdempotentElem e) :
    ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e :=
  exists_isIdempotentElem_eq_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective he

/-- Over an exchange ring `R`, every finite orthogonal family of idempotents in `R ⧸ I` lifts to an
orthogonal family of idempotents in `R` for *every* two-sided ideal `I : Ideal R`. -/
theorem IsExchangeRing.lift_orthogonalIdempotents_quotient [IsExchangeRing R]
    {I₀ : Type*} [Finite I₀] (I : Ideal R) [I.IsTwoSided] {e : I₀ → R ⧸ I}
    (he : OrthogonalIdempotents e) :
    ∃ f : I₀ → R, OrthogonalIdempotents f ∧ Ideal.Quotient.mk I ∘ f = e :=
  lift_orthogonalIdempotents_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective he

/-- Over an exchange ring `R`, every finite complete orthogonal family of idempotents in `R ⧸ I`
lifts to `R` whenever `Nonempty I₀` or `Subsingleton R`. -/
theorem IsExchangeRing.lift_completeOrthogonalIdempotents_quotient [IsExchangeRing R]
    {I₀ : Type*} [Fintype I₀] (I : Ideal R) [I.IsTwoSided] {e : I₀ → R ⧸ I}
    (he : CompleteOrthogonalIdempotents e) (hI₀ : Nonempty I₀ ∨ Subsingleton R) :
    ∃ f : I₀ → R, CompleteOrthogonalIdempotents f ∧ Ideal.Quotient.mk I ∘ f = e :=
  lift_completeOrthogonalIdempotents_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective he hI₀

/-- Over an exchange ring `R`, every finite complete orthogonal family of idempotents in `R ⧸ I`
lifts unconditionally whenever `I ≠ ⊤`. -/
theorem IsExchangeRing.lift_completeOrthogonalIdempotents_quotient_of_ne_top [IsExchangeRing R]
    {I₀ : Type*} [Fintype I₀] (I : Ideal R) [I.IsTwoSided] (hI_ne_top : I ≠ ⊤)
    {e : I₀ → R ⧸ I} (he : CompleteOrthogonalIdempotents e) :
    ∃ f : I₀ → R, CompleteOrthogonalIdempotents f ∧ Ideal.Quotient.mk I ∘ f = e := by
  by_cases hne : Nonempty I₀
  · exact lift_completeOrthogonalIdempotents_quotient I he (Or.inl hne)
  · exfalso
    have _ : IsEmpty I₀ := not_nonempty_iff.mp hne
    have h01 : (0 : R ⧸ I) = 1 := by simpa using he.complete
    have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
    exact zero_ne_one h01
end ExchangeLifting

/-! ### 5. Jacobson Radical Quotient Equivalences and Classical Ring Classes -/
section JacobsonAndClasses
variable {R : Type*} [Ring R]
/-- **Camillo–Yu / Nicholson clean radical theorem**: for any two-sided ideal `I ≤ Ring.jacobson R`,
`R` is clean if and only if `R ⧸ I` is clean and idempotents lift modulo `I`. -/
theorem isCleanRing_iff_quotient_of_le_jacobson (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) : IsCleanRing R ↔ IsCleanRing (R ⧸ I) ∧
      ∀ e : R ⧸ I, IsIdempotentElem e →
        ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e := by
  refine ⟨fun h ↦ ⟨IsCleanRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    fun _ he ↦ IsExchangeRing.exists_isIdempotentElem_mk_eq I he⟩, ?_⟩
  rintro ⟨hquot, hlift⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨ebar, ubar, hebar, hubar, hsum⟩ := hquot.isCleanElem (Ideal.Quotient.mk I x)
  obtain ⟨e, he, rfl⟩ := hlift ebar hebar
  have hsub_unit : IsUnit (Ideal.Quotient.mk I (x - e)) := by
    have heq : Ideal.Quotient.mk I (x - e) = ubar := by
      rw [map_sub, hsum, add_sub_cancel_left]
    exact heq ▸ hubar
  exact ⟨e, x - e, he, (Ideal.Quotient.isUnit_mk_iff_of_le_jacobson hI).mp hsub_unit,
    (add_sub_cancel e x).symm⟩

/-- **Nicholson's exchange radical theorem**: for any two-sided ideal `I ≤ Ring.jacobson R`, `R` is
an exchange ring if and only if `R ⧸ I` is an exchange ring and idempotents lift modulo `I`. -/
theorem isExchangeRing_iff_quotient_of_le_jacobson (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) : IsExchangeRing R ↔ IsExchangeRing (R ⧸ I) ∧
      ∀ e : R ⧸ I, IsIdempotentElem e →
        ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e := by
  refine ⟨fun h ↦ ⟨IsExchangeRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    fun _ he ↦ IsExchangeRing.exists_isIdempotentElem_mk_eq I he⟩, ?_⟩
  rintro ⟨hquot, hlift⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨ebar, abar, bbar, hebar, habar, hbbar⟩ :=
    isExchangeElem_iff_exists_mul.mp (hquot.isExchangeElem (Ideal.Quotient.mk I x))
  obtain ⟨e₀, he₀, hmk_e₀⟩ := hlift ebar hebar
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective abar
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective bbar
  let a₁ : R := e₀ * a₀
  let b₁ : R := (1 - e₀) * b₀
  let u : R := a₁ * x + b₁ * (1 - x)
  have hu_mk : Ideal.Quotient.mk I u = 1 := by
    simp only [u, a₁, b₁, map_add, map_mul, map_sub, map_one, hmk_e₀]
    calc ebar * Ideal.Quotient.mk I a₀ * Ideal.Quotient.mk I x +
          (1 - ebar) * Ideal.Quotient.mk I b₀ * (1 - Ideal.Quotient.mk I x)
      _ = ebar * (Ideal.Quotient.mk I a₀ * Ideal.Quotient.mk I x) +
          (1 - ebar) * (Ideal.Quotient.mk I b₀ * (1 - Ideal.Quotient.mk I x)) := by
          rw [mul_assoc, mul_assoc]
      _ = ebar * ebar + (1 - ebar) * (1 - ebar) := by rw [habar, hbbar]
      _ = 1 := by rw [hebar.eq, hebar.one_sub.eq, add_sub_cancel]
  obtain ⟨v, hv⟩ := (Ideal.Quotient.isUnit_mk_iff_of_le_jacobson hI).mp (hu_mk ▸ isUnit_one)
  have he₀u : e₀ * (v : R) = a₁ * x := by
    rw [hv]
    simp only [u, a₁, b₁, mul_add, ← mul_assoc, he₀.eq, he₀.mul_one_sub_self, zero_mul, add_zero]
  have h1e₀u : (1 - e₀) * (v : R) = b₁ * (1 - x) := by
    rw [hv]
    simp only [u, a₁, b₁, mul_add, ← mul_assoc, he₀.one_sub_mul_self, he₀.one_sub.eq,
      zero_mul, zero_add]
  let e : R := ↑v⁻¹ * e₀ * v
  have he : IsIdempotentElem e := by
    change (↑v⁻¹ * e₀ * v) * (↑v⁻¹ * e₀ * v) = ↑v⁻¹ * e₀ * v
    calc (↑v⁻¹ * e₀ * v) * (↑v⁻¹ * e₀ * v)
      _ = ↑v⁻¹ * e₀ * (v * ↑v⁻¹) * e₀ * v := by simp only [mul_assoc]
      _ = ↑v⁻¹ * (e₀ * e₀) * v := by
          rw [v.mul_inv, mul_one]
          simp only [mul_assoc]
      _ = ↑v⁻¹ * e₀ * v := by rw [he₀.eq]
  have h1e : 1 - e = ↑v⁻¹ * (1 - e₀) * v := by
    calc 1 - ↑v⁻¹ * e₀ * v = ↑v⁻¹ * v - ↑v⁻¹ * e₀ * v := by rw [v.inv_mul]
      _ = ↑v⁻¹ * (1 - e₀) * v := by noncomm_ring
  rw [isExchangeElem_iff_exists_mul]
  refine ⟨e, ↑v⁻¹ * a₁, ↑v⁻¹ * b₁, he, ?_, ?_⟩
  · rw [mul_assoc, ← he₀u, ← mul_assoc]
  · rw [mul_assoc, ← h1e₀u, h1e, ← mul_assoc]

/-- Every local ring is strongly clean. -/
instance (priority := 100) _root_.IsLocalRing.isStronglyCleanRing [IsLocalRing R] :
    IsStronglyCleanRing R where
  isStronglyCleanElem x := by
    have hsum : x + (1 - x) = 1 := add_sub_cancel x 1
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hx | h1x
    · exact isStronglyCleanElem_of_isUnit hx
    · have hu : IsUnit (x - 1) := (neg_sub 1 x) ▸ h1x.neg
      exact ⟨1, x - 1, IsIdempotentElem.one, hu, Commute.one_left (x - 1),
        (add_sub_cancel 1 x).symm⟩

/-- **Characterization of local rings via cleanness**: a ring `R` is local if and only if `R` is
nontrivial, clean, and has no idempotents other than `0` and `1`. -/
theorem isLocalRing_iff_isCleanRing_and_idempotent_eq_zero_or_one :
    IsLocalRing R ↔ Nontrivial R ∧ IsCleanRing R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance,
    fun _ he ↦ he.eq_zero_or_eq_one_of_isLocalRing⟩, ?_⟩
  · rintro ⟨hnt, hclean, hidem⟩
    refine @IsLocalRing.of_is_unit_or_is_unit_of_add_one R _ hnt fun {a b} hab ↦ ?_
    obtain ⟨e, u, he, hu, ha⟩ := hclean.isCleanElem a
    rcases hidem e he with rfl | rfl
    · rw [zero_add] at ha
      exact Or.inl (ha ▸ hu)
    · have hb : b = -u := by
        have : 1 + (u + b) = 1 := by
          calc 1 + (u + b) = (1 + u) + b := (add_assoc 1 u b).symm
            _ = a + b := by rw [← ha]
            _ = 1 := hab
        have hub : u + b = 0 := add_left_cancel (this.trans (add_zero 1).symm)
        exact eq_neg_of_add_eq_zero_right hub
      exact Or.inr (hb ▸ hu.neg)

/-- Every Boolean ring is strongly clean (every element is idempotent). -/
instance (priority := 100) _root_.BooleanRing.isStronglyCleanRing {B : Type*} [BooleanRing B] :
    IsStronglyCleanRing B := ⟨fun x ↦ (BooleanRing.isIdempotentElem x).isStronglyCleanElem⟩

/-- Arbitrary direct products of strongly clean rings are strongly clean. -/
instance instIsStronglyCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, IsStronglyCleanRing (A i)] : IsStronglyCleanRing (∀ i, A i) where
  isStronglyCleanElem x := by
    choose e u he hu hcomm hsum using fun i ↦ IsStronglyCleanRing.isStronglyCleanElem (x i)
    choose u' hu' using hu
    let uUnit : (∀ i, A i)ˣ := ⟨u, fun i ↦ ↑(u' i)⁻¹,
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.mul_inv],
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.inv_mul]⟩
    refine ⟨e, u, funext fun i ↦ (he i).eq, ⟨uUnit, rfl⟩, ?_, funext hsum⟩
    ext i
    exact (hcomm i).eq

/-- Binary products of strongly clean rings are strongly clean. -/
instance instIsStronglyCleanRingProd {A B : Type*} [Semiring A] [Semiring B]
    [IsStronglyCleanRing A] [IsStronglyCleanRing B] : IsStronglyCleanRing (A × B) where
  isStronglyCleanElem x := by
    obtain ⟨e₁, u₁, he₁, hu₁, hc₁, hs₁⟩ := IsStronglyCleanRing.isStronglyCleanElem x.1
    obtain ⟨e₂, u₂, he₂, hu₂, hc₂, hs₂⟩ := IsStronglyCleanRing.isStronglyCleanElem x.2
    exact ⟨(e₁, e₂), (u₁, u₂), Prod.ext he₁.eq he₂.eq, Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩,
      Prod.ext hc₁.eq hc₂.eq, Prod.ext hs₁ hs₂⟩

/-- Arbitrary direct products of clean rings are clean. -/
instance instIsCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, IsCleanRing (A i)] : IsCleanRing (∀ i, A i) where
  isCleanElem x := by
    choose e u he hu hsum using fun i ↦ IsCleanRing.isCleanElem (x i)
    choose u' hu' using hu
    let uUnit : (∀ i, A i)ˣ := ⟨u, fun i ↦ ↑(u' i)⁻¹,
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.mul_inv],
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.inv_mul]⟩
    exact ⟨e, u, funext fun i ↦ (he i).eq, ⟨uUnit, rfl⟩, funext hsum⟩

/-- Binary products of clean rings are clean. -/
instance instIsCleanRingProd {A B : Type*} [Semiring A] [Semiring B]
    [IsCleanRing A] [IsCleanRing B] : IsCleanRing (A × B) where
  isCleanElem x := by
    obtain ⟨e₁, u₁, he₁, hu₁, hs₁⟩ := IsCleanRing.isCleanElem x.1
    obtain ⟨e₂, u₂, he₂, hu₂, hs₂⟩ := IsCleanRing.isCleanElem x.2
    exact ⟨(e₁, e₂), (u₁, u₂), Prod.ext he₁.eq he₂.eq, Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩,
      Prod.ext hs₁ hs₂⟩

/-- Arbitrary direct products of exchange rings are exchange rings. -/
instance instIsExchangeRingPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsExchangeRing (A i)] : IsExchangeRing (∀ i, A i) where
  isExchangeElem x := by
    choose e a b he ha hb using fun i ↦
      isExchangeElem_iff_exists_mul.mp (IsExchangeRing.isExchangeElem (x i))
    exact isExchangeElem_iff_exists_mul.mpr
      ⟨e, a, b, funext fun i ↦ (he i).eq, funext ha, funext hb⟩

/-- Binary products of exchange rings are exchange rings. -/
instance instIsExchangeRingProd {A B : Type*} [Ring A] [Ring B]
    [IsExchangeRing A] [IsExchangeRing B] : IsExchangeRing (A × B) where
  isExchangeElem x := by
    obtain ⟨e₁, a₁, b₁, he₁, ha₁, hb₁⟩ :=
      isExchangeElem_iff_exists_mul.mp (IsExchangeRing.isExchangeElem x.1)
    obtain ⟨e₂, a₂, b₂, he₂, ha₂, hb₂⟩ :=
      isExchangeElem_iff_exists_mul.mp (IsExchangeRing.isExchangeElem x.2)
    exact isExchangeElem_iff_exists_mul.mpr
      ⟨(e₁, e₂), (a₁, a₂), (b₁, b₂), Prod.ext he₁.eq he₂.eq, Prod.ext ha₁ ha₂,
        Prod.ext hb₁ hb₂⟩

/-- Every semisimple ring is an exchange ring. -/
instance (priority := 100) _root_.IsSemisimpleRing.isExchangeRing [IsSemisimpleRing R] :
    IsExchangeRing R where
  isExchangeElem x := by
    let L₁ : Ideal R := Ideal.span {x}
    let L₂ : Ideal R := Ideal.span {1 - x}
    have hsup : L₁ ⊔ L₂ = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
      have hx : x + (1 - x) ∈ L₁ ⊔ L₂ := Submodule.add_mem_sup (Ideal.mem_span_singleton_self x)
          (Ideal.mem_span_singleton_self (1 - x))
      rwa [add_sub_cancel] at hx
    obtain ⟨K₀, hK₀⟩ := ComplementedLattice.exists_isCompl
      (Submodule.comap L₁.subtype (L₁ ⊓ L₂) : Submodule R L₁)
    let K : Ideal R := Submodule.map L₁.subtype K₀
    have hKL₁ : K ≤ L₁ := Submodule.map_subtype_le L₁ K₀
    have hdisj : Disjoint K L₂ := by
      rw [Submodule.disjoint_def]
      intro y hyK hy₂
      rcases Submodule.mem_map.mp hyK with ⟨z, hz, rfl⟩
      have hz_inf : z ∈ Submodule.comap L₁.subtype (L₁ ⊓ L₂) := ⟨z.property, hy₂⟩
      have hz0 : z = 0 := Submodule.disjoint_def.mp hK₀.symm.disjoint z hz hz_inf
      simp [hz0]
    have hcodisj : K ⊔ L₂ = ⊤ := by
      rw [eq_top_iff, ← hsup, sup_le_iff]
      refine ⟨fun y hy₁ ↦ ?_, le_sup_right⟩
      have htop : (⟨y, hy₁⟩ : L₁) ∈ Submodule.comap L₁.subtype (L₁ ⊓ L₂) ⊔ K₀ := by
        rw [hK₀.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨v, hv, u, hu, hvu⟩
      have hy_eq : y = (u : R) + (v : R) := by
        simpa [add_comm] using (congr_arg Subtype.val hvu).symm
      rw [hy_eq]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) hv.2
    have h1 : (1 : R) ∈ K ⊔ L₂ := by rw [hcodisj]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨e, heK, d, hdL₂, hed⟩
    have hd_eq : d = 1 - e := eq_sub_of_add_eq' hed
    refine ⟨e, ?_, hKL₁ heK, hd_eq ▸ hdL₂⟩
    have hed_mem : e - e * e ∈ K ⊓ L₂ := by
      have h_eq : e - e * e = e * d := by rw [hd_eq, mul_sub, mul_one]
      refine ⟨K.sub_mem heK (K.mul_mem_left e heK), ?_⟩
      rw [h_eq]
      exact L₂.mul_mem_left e hdL₂
    have h0 : e - e * e = 0 := by rwa [hdisj.eq_bot, Submodule.mem_bot] at hed_mem
    exact (sub_eq_zero.mp h0).symm

/-- **Nicholson's semiperfect exchange theorem**: every semiperfect ring (hence every left or right
Artinian or semiprimary ring) is an exchange ring. -/
instance (priority := 100) _root_.TauCeti.IsSemiperfectRing.isExchangeRing
    [TauCeti.IsSemiperfectRing R] : IsExchangeRing R :=
  (isExchangeRing_iff_quotient_of_le_jacobson (Ring.jacobson R) le_rfl).mpr
    ⟨inferInstance, fun e he ↦ TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq e he⟩

/-- Every abelian semiperfect ring (in particular every commutative semiperfect ring) is strongly
clean. -/
theorem isStronglyCleanRing_of_isIdempotentCentral_of_isSemiperfectRing [IsIdempotentCentral R]
    [TauCeti.IsSemiperfectRing R] : IsStronglyCleanRing R :=
  ⟨fun x ↦ (IsExchangeRing.isExchangeElem x).isStronglyCleanElem⟩
end JacobsonAndClasses
end Ring
namespace ZMod
/-- Boundary sharpness for `Ring.IsExchangeRing.lift_completeOrthogonalIdempotents_quotient`: over
the nontrivial exchange ring `ZMod 2`, at `I = ⊤` and `I₀ = Empty`, the empty family is complete
orthogonal in `ZMod 2 ⧸ (⊤ : Ideal (ZMod 2))` yet admits no complete orthogonal lift in `ZMod 2`. -/
theorem empty_completeOrthogonalIdempotents_quotient_top_not_lift :
    CompleteOrthogonalIdempotents (Empty.elim : Empty → ZMod 2 ⧸ (⊤ : Ideal (ZMod 2))) ∧
      ¬ ∃ f : Empty → ZMod 2, CompleteOrthogonalIdempotents f := by
  have _ : Subsingleton (ZMod 2 ⧸ (⊤ : Ideal (ZMod 2))) := Ideal.Quotient.subsingleton_iff.mpr rfl
  refine ⟨CompleteOrthogonalIdempotents.of_subsingleton, fun ⟨f, hf⟩ ↦ ?_⟩
  have h01 : (0 : ZMod 2) = 1 := by simpa using hf.complete
  exact zero_ne_one h01

/-- For every nonzero modulus `n : ℕ` (`[NeZero n]`), `ZMod n` is strongly clean (and hence clean
and an exchange ring). -/
instance isStronglyCleanRing (n : ℕ) [NeZero n] : Ring.IsStronglyCleanRing (ZMod n) := by
  have : IsArtinianRing (ZMod n) := inferInstance
  exact Ring.isStronglyCleanRing_of_isIdempotentCentral_of_isSemiperfectRing

/-- Guard sharpness at `n = 0`: `ZMod 0` (`≃+* ℤ`) is *not* an exchange ring. -/
theorem not_isExchangeRing_zero : ¬ Ring.IsExchangeRing (ZMod 0) := by
  intro h
  let eqv : ℤ ≃+* ZMod 0 := RingEquiv.refl ℤ
  have hZ : Ring.IsExchangeRing ℤ :=
    Ring.IsExchangeRing.of_surjective eqv.symm.toRingHom eqv.symm.surjective
  exact Int.not_isExchangeRing hZ
end ZMod
