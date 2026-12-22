module

import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.Subring.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Nil-Clean and Strongly Nil-Clean Elements and Rings

Nil-clean, strongly nil-clean, and unipotent elements and rings, nilpotency and Jacobson-radical
membership of `2`, clean decompositions, Boolean rings, and Newton–Hensel idempotent lifting modulo
nil two-sided ideals.

## Main definitions

* `PaperLib.Ring.IsNilCleanElement`, `PaperLib.Ring.IsStronglyNilCleanElement`,
  `PaperLib.Ring.IsUnipotentElement`: element-level nil-cleanness, strong nil-cleanness, and
  unipotency in a semiring.
* `PaperLib.Ring.IsNilCleanRing`, `PaperLib.Ring.IsStronglyNilCleanRing`: ring-level nil-cleanness
  and strong nil-cleanness typeclasses.

## Main results

* `PaperLib.Ring.IsStronglyNilCleanElement.exists_isIdempotentElem_isUnit_commute_add`,
  `PaperLib.Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit`: strong cleanness of
  strongly nil-clean elements and characterization of strongly nil-clean units as unipotent.
* `PaperLib.Ring.isNilpotent_two_of_isNilCleanRing`,
  `PaperLib.Ring.two_mem_jacobson_of_isNilCleanRing`,
  `PaperLib.Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add`: in any nil-clean ring, `2` is
  nilpotent and lies in the Jacobson radical, and every element is clean.
* `PaperLib.Ring.exists_isIdempotentElem_sub_mem_of_isNil`,
  `PaperLib.Ring.isNilCleanRing_iff_quotient_of_isNil`,
  `PaperLib.Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil`: idempotent lifting modulo a
  nil two-sided ideal and the Nicholson–Diesl lifting theorem.

## References

* A. J. Diesl, *Nil clean rings*, J. Algebra (2013), DOI: `10.1016/j.jalgebra.2013.02.020`.
* W. K. Nicholson, *Lifting Idempotents and Exchange Rings*, Trans. Amer. Math. Soc. (1977),
  DOI: `10.1090/s0002-9947-1977-0439876-2`.
* T. Koşan, Z. Wang, and Y. Zhou, *Nil-clean and strongly nil-clean rings*, J. Pure Appl. Algebra
  (2016), DOI: `10.1016/j.jpaa.2015.07.009`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, DOI: `10.1007/978-1-4612-0525-8`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001, DOI: `10.1007/978-1-4419-8616-0`.
* O. Bezushchak, *Derivations of rings of infinite matrices*, arXiv:2310.11509 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Ring

section SemiringDefs

variable {R : Type*} [Semiring R]

/-- An element `x` of a semiring is *nil-clean* if `x = e + n` for an idempotent `e` and a
nilpotent `n`. -/
@[expose]
def IsNilCleanElement (x : R) : Prop :=
  ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ x = e + n

/-- Definitional expansion of `PaperLib.Ring.IsNilCleanElement`. -/
theorem isNilCleanElement_def (x : R) :
    IsNilCleanElement x = (∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ x = e + n) := rfl

@[grind =]
theorem isNilCleanElement_iff {x : R} :
    IsNilCleanElement x ↔ ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ x = e + n := Iff.rfl

/-- An element `x` of a semiring is *strongly nil-clean* if `x = e + n` for an idempotent `e` and
a nilpotent `n` that commute (`e * n = n * e`). -/
@[expose]
def IsStronglyNilCleanElement (x : R) : Prop :=
  ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ x = e + n

/-- Definitional expansion of `PaperLib.Ring.IsStronglyNilCleanElement`. -/
theorem isStronglyNilCleanElement_def (x : R) :
    IsStronglyNilCleanElement x =
      (∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ x = e + n) := rfl

@[grind =]
theorem isStronglyNilCleanElement_iff {x : R} :
    IsStronglyNilCleanElement x ↔
      ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ x = e + n := Iff.rfl

/-- An element `x` of a semiring is *unipotent* if `x = 1 + n` for a nilpotent element `n`. -/
@[expose]
def IsUnipotentElement (x : R) : Prop :=
  ∃ n : R, IsNilpotent n ∧ x = 1 + n

/-- Definitional expansion of `PaperLib.Ring.IsUnipotentElement`. -/
theorem isUnipotentElement_def (x : R) :
    IsUnipotentElement x = (∃ n : R, IsNilpotent n ∧ x = 1 + n) := rfl

@[grind =]
theorem isUnipotentElement_iff {x : R} :
    IsUnipotentElement x ↔ ∃ n : R, IsNilpotent n ∧ x = 1 + n := Iff.rfl

end SemiringDefs

/-- A semiring `R` is *nil-clean* if every element of `R` is nil-clean. -/
class IsNilCleanRing (R : Type*) [Semiring R] : Prop where
  /-- Every element of `R` is the sum of an idempotent and a nilpotent. -/
  isNilCleanElement : ∀ x : R, IsNilCleanElement x

/-- Equivalence characterizing `PaperLib.Ring.IsNilCleanRing`. -/
theorem isNilCleanRing_iff {R : Type*} [Semiring R] :
    IsNilCleanRing R ↔ ∀ x : R, IsNilCleanElement x :=
  ⟨fun h ↦ h.isNilCleanElement, fun h ↦ ⟨h⟩⟩

/-- A semiring `R` is *strongly nil-clean* if every element of `R` is strongly nil-clean. -/
class IsStronglyNilCleanRing (R : Type*) [Semiring R] : Prop where
  /-- Every element of `R` is the sum of a commuting idempotent and nilpotent. -/
  isStronglyNilCleanElement : ∀ x : R, IsStronglyNilCleanElement x

/-- Equivalence characterizing `PaperLib.Ring.IsStronglyNilCleanRing`. -/
theorem isStronglyNilCleanRing_iff {R : Type*} [Semiring R] :
    IsStronglyNilCleanRing R ↔ ∀ x : R, IsStronglyNilCleanElement x :=
  ⟨fun h ↦ h.isStronglyNilCleanElement, fun h ↦ ⟨h⟩⟩

section SemiringDefs

variable {R : Type*} [Semiring R]

/-- Every strongly nil-clean element is nil-clean. -/
theorem IsStronglyNilCleanElement.isNilCleanElement {x : R} (hx : IsStronglyNilCleanElement x) :
    IsNilCleanElement x := by
  rcases hx with ⟨e, n, he, hn, _, rfl⟩
  exact ⟨e, n, he, hn, rfl⟩

/-- Every strongly nil-clean semiring is nil-clean. -/
instance (priority := 100) IsStronglyNilCleanRing.toIsNilCleanRing [IsStronglyNilCleanRing R] :
    IsNilCleanRing R :=
  ⟨fun x ↦ (IsStronglyNilCleanRing.isStronglyNilCleanElement x).isNilCleanElement⟩

/-- Every unipotent element is strongly nil-clean (`1 + n` with `1` idempotent). -/
theorem IsUnipotentElement.isStronglyNilCleanElement {x : R} (hx : IsUnipotentElement x) :
    IsStronglyNilCleanElement x := by
  rcases hx with ⟨n, hn, rfl⟩
  exact ⟨1, n, IsIdempotentElem.one, hn, Commute.one_left n, rfl⟩

end SemiringDefs

end Ring

section SemiringExtensions

variable {R : Type*} [Semiring R]

/-- Every idempotent element is strongly nil-clean (`e = e + 0`). -/
theorem IsIdempotentElem.isStronglyNilCleanElement {e : R} (he : IsIdempotentElem e) :
    Ring.IsStronglyNilCleanElement e :=
  ⟨e, 0, he, IsNilpotent.zero, Commute.zero_right e, (add_zero e).symm⟩

/-- Every nilpotent element is strongly nil-clean (`n = 0 + n`). -/
theorem IsNilpotent.isStronglyNilCleanElement {n : R} (hn : IsNilpotent n) :
    Ring.IsStronglyNilCleanElement n :=
  ⟨0, n, IsIdempotentElem.zero, hn, Commute.zero_left n, (zero_add n).symm⟩

end SemiringExtensions

namespace Ring

section SemiringDefs

variable {R : Type*} [Semiring R]

/-- `0` is strongly nil-clean. -/
theorem isStronglyNilCleanElement_zero : IsStronglyNilCleanElement (0 : R) :=
  IsIdempotentElem.isStronglyNilCleanElement IsIdempotentElem.zero

/-- `1` is strongly nil-clean. -/
theorem isStronglyNilCleanElement_one : IsStronglyNilCleanElement (1 : R) :=
  IsIdempotentElem.isStronglyNilCleanElement IsIdempotentElem.one

end SemiringDefs

section HomAndProducts

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Ring homomorphisms preserve nil-clean elements. -/
theorem IsNilCleanElement.map (φ : R →+* S) {x : R} (hx : IsNilCleanElement x) :
    IsNilCleanElement (φ x) := by
  rcases hx with ⟨e, n, he, hn, rfl⟩
  exact ⟨φ e, φ n, he.map φ, hn.map φ, map_add φ e n⟩

/-- Ring homomorphisms preserve strongly nil-clean elements. -/
theorem IsStronglyNilCleanElement.map (φ : R →+* S) {x : R} (hx : IsStronglyNilCleanElement x) :
    IsStronglyNilCleanElement (φ x) := by
  rcases hx with ⟨e, n, he, hn, hcomm, rfl⟩
  exact ⟨φ e, φ n, he.map φ, hn.map φ, hcomm.map φ, map_add φ e n⟩

/-- Ring homomorphisms preserve unipotent elements. -/
theorem IsUnipotentElement.map (φ : R →+* S) {x : R} (hx : IsUnipotentElement x) :
    IsUnipotentElement (φ x) := by
  rcases hx with ⟨n, hn, rfl⟩
  exact ⟨φ n, hn.map φ, by rw [map_add, map_one]⟩

/-- Ring equivalences preserve and reflect nil-clean elements. -/
theorem isNilCleanElement_ringEquiv_iff (e : R ≃+* S) {x : R} :
    IsNilCleanElement (e x) ↔ IsNilCleanElement x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Ring equivalences preserve and reflect strongly nil-clean elements. -/
theorem isStronglyNilCleanElement_ringEquiv_iff (e : R ≃+* S) {x : R} :
    IsStronglyNilCleanElement (e x) ↔ IsStronglyNilCleanElement x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Surjective ring homomorphisms preserve `IsNilCleanRing`. -/
theorem IsNilCleanRing.of_surjective [IsNilCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsNilCleanRing S :=
  ⟨fun y ↦ by obtain ⟨x, rfl⟩ := hφ y; exact (IsNilCleanRing.isNilCleanElement x).map φ⟩

/-- Surjective ring homomorphisms preserve `IsStronglyNilCleanRing`. -/
theorem IsStronglyNilCleanRing.of_surjective [IsStronglyNilCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsStronglyNilCleanRing S :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hφ y
    exact (IsStronglyNilCleanRing.isStronglyNilCleanElement x).map φ⟩

/-- Arbitrary finite products of nil-clean semirings are nil-clean. -/
instance instIsNilCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [Finite ι] [∀ i, IsNilCleanRing (A i)] : IsNilCleanRing (∀ i, A i) where
  isNilCleanElement x := by
    choose e n he hn hsum using fun i ↦ IsNilCleanRing.isNilCleanElement (x i)
    choose k hk using hn
    let _ := Fintype.ofFinite ι
    refine ⟨e, n, funext fun i ↦ (he i).eq, ⟨∑ i : ι, k i, ?_⟩, funext hsum⟩
    ext i
    rw [Pi.pow_apply, Pi.zero_apply]
    exact pow_eq_zero_of_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i))
      (hk i)

/-- Arbitrary finite products of strongly nil-clean semirings are strongly nil-clean. -/
instance instIsStronglyNilCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [Finite ι] [∀ i, IsStronglyNilCleanRing (A i)] : IsStronglyNilCleanRing (∀ i, A i) where
  isStronglyNilCleanElement x := by
    choose e n he hn hcomm hsum using fun i ↦ IsStronglyNilCleanRing.isStronglyNilCleanElement (x i)
    choose k hk using hn
    let _ := Fintype.ofFinite ι
    refine ⟨e, n, funext fun i ↦ (he i).eq, ⟨∑ i : ι, k i, ?_⟩, funext fun i ↦ (hcomm i).eq,
      funext hsum⟩
    ext i
    rw [Pi.pow_apply, Pi.zero_apply]
    exact pow_eq_zero_of_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i))
      (hk i)

/-- Binary products of nil-clean semirings are nil-clean. -/
instance instIsNilCleanRingProd {A B : Type*} [Semiring A] [Semiring B]
    [IsNilCleanRing A] [IsNilCleanRing B] : IsNilCleanRing (A × B) where
  isNilCleanElement x := by
    obtain ⟨e₁, n₁, he₁, hn₁, hx₁⟩ := IsNilCleanRing.isNilCleanElement x.1
    obtain ⟨e₂, n₂, he₂, hn₂, hx₂⟩ := IsNilCleanRing.isNilCleanElement x.2
    obtain ⟨k₁, hk₁⟩ := hn₁
    obtain ⟨k₂, hk₂⟩ := hn₂
    refine ⟨(e₁, e₂), (n₁, n₂), Prod.ext he₁.eq he₂.eq, ⟨k₁ + k₂, Prod.ext ?_ ?_⟩,
      Prod.ext hx₁ hx₂⟩
    · exact pow_eq_zero_of_le (Nat.le_add_right k₁ k₂) hk₁
    · exact pow_eq_zero_of_le (Nat.le_add_left k₂ k₁) hk₂

/-- Binary products of strongly nil-clean semirings are strongly nil-clean. -/
instance instIsStronglyNilCleanRingProd {A B : Type*} [Semiring A] [Semiring B]
    [IsStronglyNilCleanRing A] [IsStronglyNilCleanRing B] : IsStronglyNilCleanRing (A × B) where
  isStronglyNilCleanElement x := by
    obtain ⟨e₁, n₁, he₁, hn₁, hc₁, hx₁⟩ := IsStronglyNilCleanRing.isStronglyNilCleanElement x.1
    obtain ⟨e₂, n₂, he₂, hn₂, hc₂, hx₂⟩ := IsStronglyNilCleanRing.isStronglyNilCleanElement x.2
    obtain ⟨k₁, hk₁⟩ := hn₁
    obtain ⟨k₂, hk₂⟩ := hn₂
    refine ⟨(e₁, e₂), (n₁, n₂), Prod.ext he₁.eq he₂.eq, ⟨k₁ + k₂, Prod.ext ?_ ?_⟩,
      Prod.ext hc₁.eq hc₂.eq, Prod.ext hx₁ hx₂⟩
    · exact pow_eq_zero_of_le (Nat.le_add_right k₁ k₂) hk₁
    · exact pow_eq_zero_of_le (Nat.le_add_left k₂ k₁) hk₂

/-- Every subsingleton semiring is strongly nil-clean. -/
instance instIsStronglyNilCleanRingOfSubsingleton [Subsingleton R] :
    IsStronglyNilCleanRing R where
  isStronglyNilCleanElement x := by
    rw [Subsingleton.elim x 0]
    exact isStronglyNilCleanElement_zero

end HomAndProducts

section RingProperties

variable {R : Type*} [Ring R]

/-- Every unipotent element in a ring is a unit. -/
theorem IsUnipotentElement.isUnit {x : R} (hx : IsUnipotentElement x) : IsUnit x := by
  rcases hx with ⟨n, hn, rfl⟩
  exact hn.isUnit_one_add

/-- Every strongly nil-clean element in a ring is strongly clean, i.e. decomposes as a commuting
sum `x = (1 - e) + ((2 e - 1) + n)` of an idempotent and a unit. -/
theorem IsStronglyNilCleanElement.exists_isIdempotentElem_isUnit_commute_add {x : R}
    (hx : IsStronglyNilCleanElement x) :
    ∃ f u : R, IsIdempotentElem f ∧ IsUnit u ∧ Commute f u ∧ x = f + u := by
  rcases hx with ⟨e, n, he, hn, hcomm, rfl⟩
  have hv_sq : (2 * e - 1) * (2 * e - 1) = 1 := by
    calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
      _ = 1 := by rw [he.eq]; noncomm_ring
  have hv_unit : IsUnit (2 * e - 1) := isUnit_iff_exists.mpr ⟨2 * e - 1, hv_sq, hv_sq⟩
  have hvn_comm : Commute (2 * e - 1) n := by
    change (2 * e - 1) * n = n * (2 * e - 1)
    calc (2 * e - 1) * n = 2 * (e * n) - n := by noncomm_ring
      _ = 2 * (n * e) - n := by rw [hcomm.eq]
      _ = n * (2 * e - 1) := by noncomm_ring
  have hu : IsUnit (2 * e - 1 + n) := hn.isUnit_add_left_of_commute hv_unit hvn_comm.symm
  have hfu_comm : Commute (1 - e) (2 * e - 1 + n) := by
    change (1 - e) * (2 * e - 1 + n) = (2 * e - 1 + n) * (1 - e)
    calc (1 - e) * (2 * e - 1 + n)
        = 3 * e - 2 * (e * e) - 1 + n - e * n := by noncomm_ring
      _ = 3 * e - 2 * (e * e) - 1 + n - n * e := by rw [hcomm.eq]
      _ = (2 * e - 1 + n) * (1 - e) := by noncomm_ring
  refine ⟨1 - e, 2 * e - 1 + n, he.one_sub, hu, hfu_comm, ?_⟩
  noncomm_ring

/-- In any nil-clean ring `R`, `2` is nilpotent
(`2 = e + n` forces `e * (1 - n) = 0`, hence `e = 0`). -/
theorem isNilpotent_two_of_isNilCleanRing [IsNilCleanRing R] : IsNilpotent (2 : R) := by
  obtain ⟨e, n, he, hn, h2⟩ := IsNilCleanRing.isNilCleanElement (2 : R)
  have hn_eq : n = 2 - e := eq_sub_of_add_eq' h2.symm
  have he_mul : e * (1 - n) = 0 := by
    rw [hn_eq]
    calc e * (1 - (2 - e)) = e * e - e := by noncomm_ring
      _ = 0 := by rw [he.eq, sub_self]
  obtain ⟨u, hu⟩ := hn.isUnit_one_sub
  have he0 : e = 0 := by
    calc e = e * ((u : R) * (u⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
      _ = (e * (1 - n)) * (u⁻¹ : Rˣ) := by rw [hu, mul_assoc]
      _ = 0 := by rw [he_mul, zero_mul]
  rw [he0, zero_add] at h2
  rwa [h2]

private lemma commute_two_left (x : R) : Commute (2 : R) x := by
  rw [← one_add_one_eq_two]
  exact (Commute.one_left x).add_left (Commute.one_left x)

/-- In any nil-clean ring `R`, `2` belongs to the Jacobson radical `_root_.Ring.jacobson R`. -/
theorem two_mem_jacobson_of_isNilCleanRing [IsNilCleanRing R] :
    (2 : R) ∈ _root_.Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hnil : IsNilpotent (y * (2 : R)) :=
    (commute_two_left y).symm.isNilpotent_mul_left isNilpotent_two_of_isNilCleanRing
  obtain ⟨u, hu⟩ := hnil.isUnit_add_one
  refine ⟨(u⁻¹ : Rˣ), ?_⟩
  rw [Ideal.mem_bot]
  calc (u⁻¹ : Rˣ) * y * 2 + (u⁻¹ : Rˣ) - 1
      = (u⁻¹ : Rˣ) * (y * 2 + 1) - 1 := by noncomm_ring
    _ = 0 := by rw [← hu, Units.inv_mul, sub_self]

/-- Every element of a nil-clean ring is clean, i.e. decomposes as the sum of an idempotent
`1 - e` and a unit `(n - 1) + 2 * e`. -/
theorem IsNilCleanRing.exists_isIdempotentElem_isUnit_add [IsNilCleanRing R] (x : R) :
    ∃ f u : R, IsIdempotentElem f ∧ IsUnit u ∧ x = f + u := by
  obtain ⟨e, n, he, hn, rfl⟩ := IsNilCleanRing.isNilCleanElement x
  obtain ⟨u, hu⟩ := hn.isUnit_sub_one
  have hcomm2 : Commute (2 : R) ((u⁻¹ : Rˣ) * e) := commute_two_left _
  have h2nil : IsNilpotent ((u⁻¹ : Rˣ) * (2 * e)) := by
    have heq : (u⁻¹ : Rˣ) * (2 * e) = (2 : R) * ((u⁻¹ : Rˣ) * e) := by
      noncomm_ring
    rw [heq]
    exact hcomm2.isNilpotent_mul_right isNilpotent_two_of_isNilCleanRing
  have hunit : IsUnit (n - 1 + 2 * e) := by
    have hprod : (u : R) * (1 + (u⁻¹ : Rˣ) * (2 * e)) = n - 1 + 2 * e := by
      calc (u : R) * (1 + (u⁻¹ : Rˣ) * (2 * e))
          = (u : R) + ((u : R) * (u⁻¹ : Rˣ)) * (2 * e) := by noncomm_ring
        _ = n - 1 + 2 * e := by rw [Units.mul_inv, one_mul, hu]
    rw [← hprod]
    exact u.isUnit.mul h2nil.isUnit_one_add
  refine ⟨1 - e, n - 1 + 2 * e, he.one_sub, hunit, ?_⟩
  noncomm_ring

/-- A unit in a ring is strongly nil-clean if and only if it is unipotent. -/
theorem isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit {u : R} (hu : IsUnit u) :
    IsStronglyNilCleanElement u ↔ IsUnipotentElement u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isStronglyNilCleanElement⟩
  rcases h with ⟨e, n, he, hn, hcomm, hu_eq⟩
  obtain ⟨v, hv⟩ := hu
  have hvn_comm : Commute (v : R) n := by
    rw [hv, hu_eq]
    change (e + n) * n = n * (e + n)
    rw [add_mul, mul_add, hcomm.eq]
  have hvinv_n : Commute ((v⁻¹ : Rˣ) : R) n := hvn_comm.units_inv_left
  have hnil : IsNilpotent (((v⁻¹ : Rˣ) : R) * n) := hvinv_n.isNilpotent_mul_left hn
  have he_unit : IsUnit e := by
    have he_prod : (v : R) * (1 - ((v⁻¹ : Rˣ) : R) * n) = e := by
      calc (v : R) * (1 - ((v⁻¹ : Rˣ) : R) * n)
          = (v : R) - ((v : R) * (v⁻¹ : Rˣ)) * n := by noncomm_ring
        _ = (e + n) - 1 * n := by rw [Units.mul_inv, hv, hu_eq]
        _ = e := by noncomm_ring
    rw [← he_prod]
    exact v.isUnit.mul hnil.isUnit_one_sub
  obtain ⟨w, hw⟩ := he_unit
  have he1 : e = 1 := by
    calc e = e * ((w : R) * (w⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
      _ = (e * e) * (w⁻¹ : Rˣ) := by rw [hw, mul_assoc]
      _ = (w : R) * (w⁻¹ : Rˣ) := by rw [he.eq, ← hw]
      _ = 1 := Units.mul_inv w
  exact ⟨n, hn, by rw [hu_eq, he1]⟩

end RingProperties

end Ring

/-- Every Boolean ring is strongly nil-clean (`x = x + 0`). -/
instance (priority := 100) BooleanRing.toIsStronglyNilCleanRing {B : Type*}
    [BooleanRing B] : Ring.IsStronglyNilCleanRing B where
  isStronglyNilCleanElement x :=
    IsIdempotentElem.isStronglyNilCleanElement (BooleanRing.isIdempotentElem x)

namespace Ring

section NilIdealLifting

variable {R : Type*} [Ring R]

private def newtonIdemStep (x : R) : R := 3 * x ^ 2 - 2 * x ^ 3

private lemma newtonIdemStep_mem_closure {a x : R} (hx : x ∈ Subring.closure ({a} : Set R)) :
    newtonIdemStep x ∈ Subring.closure ({a} : Set R) := by
  unfold newtonIdemStep
  exact sub_mem (mul_mem (natCast_mem _ 3) (pow_mem hx 2))
    (mul_mem (natCast_mem _ 2) (pow_mem hx 3))

private lemma newtonIdemStep_sub_mem (I : Ideal R) [I.IsTwoSided] {x : R}
    (hx : x ^ 2 - x ∈ I) : newtonIdemStep x - x ∈ I := by
  have heq : newtonIdemStep x - x = (x ^ 2 - x) * (1 - 2 * x) := by
    unfold newtonIdemStep; noncomm_ring
  rw [heq]
  exact Ideal.mul_mem_right _ I hx

private lemma newtonIdemStep_sq_sub_self (x : R) :
    (newtonIdemStep x) ^ 2 - newtonIdemStep x = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
  unfold newtonIdemStep
  noncomm_ring

private lemma comm_of_mem_closure_singleton {a u v : R}
    (hu : u ∈ Subring.closure ({a} : Set R)) (hv : v ∈ Subring.closure ({a} : Set R)) :
    Commute u v := by
  have hca : ∀ y ∈ Subring.closure ({a} : Set R), Commute a y := fun y hy ↦ by
    refine Subring.closure_induction (fun z hz ↦ ?_) (Commute.zero_right a) (Commute.one_right a)
      (fun _ _ _ _ h₁ h₂ ↦ h₁.add_right h₂) (fun _ _ h₁ ↦ h₁.neg_right)
      (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂) hy
    rw [Set.mem_singleton_iff.mp hz]
  refine Subring.closure_induction (fun z hz ↦ ?_) (Commute.zero_left v) (Commute.one_left v)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add_left h₂) (fun _ _ h₁ ↦ h₁.neg_left)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) hu
  rw [Set.mem_singleton_iff.mp hz]
  exact hca v hv

private lemma newtonIdemIter_props (I : Ideal R) [I.IsTwoSided] (a : R) (ha : a ^ 2 - a ∈ I) :
    ∀ m : ℕ, ∃ y : R,
      y ∈ Subring.closure ({a} : Set R) ∧
      y - a ∈ I ∧
      ∃ c : R, c ∈ Subring.closure ({a} : Set R) ∧ y ^ 2 - y = (a ^ 2 - a) ^ (2 ^ m) * c
  | 0 =>
    ⟨a, Subring.subset_closure (Set.mem_singleton a), by rw [sub_self]; exact I.zero_mem,
      1, Subring.one_mem _, by rw [pow_zero, pow_one, mul_one]⟩
  | m + 1 => by
    obtain ⟨y, hy_mem, hy_mod, c, hc_mem, hy_err⟩ := newtonIdemIter_props I a ha m
    refine ⟨newtonIdemStep y, newtonIdemStep_mem_closure hy_mem, ?_, ?_⟩
    · have hyI : y ^ 2 - y ∈ I := by
        rw [hy_err]
        exact Ideal.mul_mem_right _ I (Ideal.pow_mem_of_mem I ha _ (Nat.two_pow_pos m))
      have hstep := newtonIdemStep_sub_mem I hyI
      have hsum : newtonIdemStep y - a = (newtonIdemStep y - y) + (y - a) := by abel
      rw [hsum]
      exact I.add_mem hstep hy_mod
    · have hz_mem : a ^ 2 - a ∈ Subring.closure ({a} : Set R) :=
        sub_mem (pow_mem (Subring.subset_closure (Set.mem_singleton a)) 2)
          (Subring.subset_closure (Set.mem_singleton a))
      have hcomm : Commute c ((a ^ 2 - a) ^ (2 ^ m)) :=
        comm_of_mem_closure_singleton hc_mem (pow_mem hz_mem (2 ^ m))
      let d := 4 * y ^ 2 - 4 * y - 3
      have hd_mem : d ∈ Subring.closure ({a} : Set R) :=
        sub_mem (sub_mem (mul_mem (natCast_mem _ 4) (pow_mem hy_mem 2))
          (mul_mem (natCast_mem _ 4) hy_mem)) (natCast_mem _ 3)
      refine ⟨c ^ 2 * d, mul_mem (pow_mem hc_mem 2) hd_mem, ?_⟩
      rw [newtonIdemStep_sq_sub_self y, hy_err]
      calc ((a ^ 2 - a) ^ (2 ^ m) * c) ^ 2 * d
          = (a ^ 2 - a) ^ (2 ^ m) * (c * (a ^ 2 - a) ^ (2 ^ m)) * c * d := by noncomm_ring
        _ = (a ^ 2 - a) ^ (2 ^ m) * ((a ^ 2 - a) ^ (2 ^ m) * c) * c * d := by rw [hcomm.eq]
        _ = ((a ^ 2 - a) ^ (2 ^ m) * (a ^ 2 - a) ^ (2 ^ m)) * (c ^ 2 * d) := by noncomm_ring
        _ = (a ^ 2 - a) ^ (2 ^ (m + 1)) * (c ^ 2 * d) := by rw [← pow_add, ← two_mul, ← pow_succ']

/-- **Idempotent lifting modulo a nil two-sided ideal** (in the commutative subring generated by
`a`): if `a ^ 2 - a ∈ I` for a nil two-sided ideal `I`, there exists an idempotent `e` in
`Subring.closure {a}` (so `Commute e a`) with `e - a ∈ I`. -/
theorem exists_isIdempotentElem_sub_mem_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) {a : R} (ha : a ^ 2 - a ∈ I) :
    ∃ e : R, IsIdempotentElem e ∧ Commute e a ∧ e - a ∈ I := by
  obtain ⟨k, hk⟩ := hI (a ^ 2 - a) ha
  obtain ⟨e, he_mem, he_mod, c, _, he_err⟩ := newtonIdemIter_props I a ha k
  have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hz0 : (a ^ 2 - a) ^ (2 ^ k) = 0 := pow_eq_zero_of_le hk_le hk
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← sq, ← sub_eq_zero, he_err, hz0, zero_mul]
  have he_comm : Commute e a :=
    comm_of_mem_closure_singleton he_mem (Subring.subset_closure (Set.mem_singleton a))
  exact ⟨e, he_idem, he_comm, he_mod⟩

/-- A ring `R` is nil-clean if and only if `R ⧸ I` is nil-clean, for any nil two-sided ideal `I`. -/
theorem isNilCleanRing_iff_quotient_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) :
    IsNilCleanRing R ↔ IsNilCleanRing (R ⧸ I) := by
  refine ⟨fun _ ↦ IsNilCleanRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    fun hq ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨ebar, nbar, hebar, hnbar, habar⟩ :=
    @IsNilCleanRing.isNilCleanElement (R ⧸ I) _ hq (Ideal.Quotient.mk I a)
  obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective ebar
  have he₀ : e₀ ^ 2 - e₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
  obtain ⟨e, he, _, he_mod⟩ := exists_isIdempotentElem_sub_mem_of_isNil I hI he₀
  have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I e₀ :=
    Ideal.Quotient.eq.mpr he_mod
  have hmk_sub : Ideal.Quotient.mk I (a - e) = nbar := by
    rw [map_sub, hmk_e, habar, add_sub_cancel_left]
  obtain ⟨r, hr⟩ := hnbar
  have hpow_mem : (a - e) ^ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hmk_sub, hr]
  obtain ⟨s, hs⟩ := hI ((a - e) ^ r) hpow_mem
  have hnil : IsNilpotent (a - e) := ⟨r * s, by rw [pow_mul, hs]⟩
  exact ⟨e, a - e, he, hnil, (add_sub_cancel e a).symm⟩

/-- **Nicholson–Diesl Lifting Theorem**: if `I` is a nil two-sided ideal of `R` and `a ^ 2 - a ∈ I`
for every `a : R` (i.e. `R ⧸ I` is Boolean), then `R` is strongly nil-clean. -/
theorem isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) (hbool : ∀ a : R, a ^ 2 - a ∈ I) :
    IsStronglyNilCleanRing R where
  isStronglyNilCleanElement a := by
    obtain ⟨e, he, hcomm_ea, he_mod⟩ := exists_isIdempotentElem_sub_mem_of_isNil I hI (hbool a)
    have hae_mem : a - e ∈ I := by
      have hneg : -(e - a) ∈ I := I.neg_mem he_mod
      rwa [neg_sub] at hneg
    have hcomm_en : Commute e (a - e) := hcomm_ea.sub_right (Commute.refl e)
    exact ⟨e, a - e, he, hI (a - e) hae_mem, hcomm_en, (add_sub_cancel e a).symm⟩

end NilIdealLifting

section ConcreteWitnesses

/-- `ZMod 2` (`[Nontrivial (ZMod 2)]`) is strongly nil-clean. -/
instance instIsStronglyNilCleanRingZModTwo : IsStronglyNilCleanRing (ZMod 2) where
  isStronglyNilCleanElement x := by
    fin_cases x
    · exact isStronglyNilCleanElement_zero
    · exact isStronglyNilCleanElement_one

/-- `ZMod 4` is strongly nil-clean (`[Nontrivial]` non-reduced witness). -/
theorem isStronglyNilCleanRing_zmod_four :
    Nontrivial (ZMod 4) ∧ IsStronglyNilCleanRing (ZMod 4) := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ⟨fun x ↦ ?_⟩⟩
  fin_cases x
  · exact isStronglyNilCleanElement_zero
  · exact isStronglyNilCleanElement_one
  · exact ⟨0, 2, IsIdempotentElem.zero, ⟨2, by decide⟩, Commute.zero_left 2, rfl⟩
  · exact ⟨1, 2, IsIdempotentElem.one, ⟨2, by decide⟩, Commute.one_left 2, rfl⟩

/-- `ℤ` is not nil-clean (`2` is not nilpotent in `ℤ`). -/
theorem not_isNilCleanRing_int : ¬ IsNilCleanRing ℤ := fun h ↦ by
  obtain ⟨k, hk⟩ := @isNilpotent_two_of_isNilCleanRing ℤ _ h
  exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) hk

/-- `ZMod 3` (`[Nontrivial (ZMod 3)]`) is not nil-clean (`2` is a unit, not nilpotent). -/
theorem not_isNilCleanRing_zmod_three : ¬ IsNilCleanRing (ZMod 3) := fun h ↦ by
  obtain ⟨k, hk⟩ := @isNilpotent_two_of_isNilCleanRing (ZMod 3) _ h
  have hunit : IsUnit ((2 : ZMod 3) ^ k) := IsUnit.pow k (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩)
  exact hunit.ne_zero hk

end ConcreteWitnesses

end Ring

end PaperLib
