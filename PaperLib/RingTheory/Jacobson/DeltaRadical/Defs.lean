module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Idempotents.UniquelyClean
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer

import PaperLib.RingTheory.Jacobson.Quotient

/-!
# The $\Delta$-Radical, Double Commutants, Quasinilpotence, and Clean/Quasipolar Definitions

For an arbitrary associative unital ring `R`, the *Leroy–Matczuk $\Delta$-radical*
`PaperLib.Ring.deltaRadical R` consists of all elements `r : R` whose sum `r + u` with every
unit `u : R` remains a unit. Unlike the Jacobson radical `Ring.jacobson R`,
`PaperLib.Ring.deltaRadical R` need not be a left or right ideal of `R`; instead it forms the
unique largest right-quasiregular `NonUnitalSubring R` closed under left or right multiplication
by units, and is closed under multiplication by nilpotent elements and idempotents while
containing no nonzero idempotents.

This module establishes:
1. **Left-ideal embedding into `NonUnitalSubring`** (`PaperLib.Ideal.asNonUnitalSubring`) and
   ideal-predicate inheritance (`PaperLib.Ideal.isLeftIdeal_asNonUnitalSubring`,
   `PaperLib.Ideal.isRightIdeal_asNonUnitalSubring`,
   `PaperLib.Ideal.isTwoSidedIdeal_asNonUnitalSubring`).
2. **The $\Delta$-radical (`PaperLib.Ring.deltaRadical`)**: non-unital subring structure,
   five-way unit-multiplier equivalence (`PaperLib.Ring.mem_deltaRadical_tfae`), Jacobson
   inclusion (`PaperLib.Ring.jacobson_le_deltaRadical`), radical quotient correspondence
   (`PaperLib.Ring.mem_deltaRadical_quotient_mk_iff_of_le_jacobson`,
   `PaperLib.Ring.comap_deltaRadical_quotient_mk_of_le_jacobson`), two-sided quasiregularity
   inside `PaperLib.Ring.deltaRadical R` (`PaperLib.Ring.exists_mem_deltaRadical_quasiregular`),
   closure under units, nilpotents, and idempotents, maximality among right-quasiregular
   unit-closed non-unital subrings, absence of nonzero idempotents, five-way ideal criterion
   (`PaperLib.Ring.deltaRadical_ideal_tfae`), and equality
   `PaperLib.Ring.deltaRadical R = PaperLib.Ideal.asNonUnitalSubring (Ring.jacobson R)` over
   clean and local rings.
3. **Commutants, double commutants, and algebraic quasinilpotence**: `PaperLib.Ring.commutant`,
   `PaperLib.Ring.doubleCommutant` (with commutative subring instance
   `PaperLib.Ring.instCommRingDoubleCommutant`, central shifts, and unit conjugation),
   `PaperLib.Ring.IsQuasinilpotent`, `PaperLib.Ring.quasinilpotentSet`, nilpotent and Jacobson
   inclusions, and the central-unit inclusion into `PaperLib.Ring.deltaRadical R`.
4. **Clean, $\Delta$-clean, uniquely clean, and quasipolar hierarchy definitions**: element
   predicates, spectral-idempotent predicates, and ring mixin classes for $J$-clean, strongly
   $J$-clean, $\Delta$-clean, strongly $\Delta$-clean, uniquely clean, uniquely $\Delta$-clean,
   $J$-quasipolar, $\Delta$-quasipolar, and quasipolar decompositions.

## Main declarations

* `PaperLib.Ideal.asNonUnitalSubring`, `PaperLib.Ideal.mem_asNonUnitalSubring`,
  `PaperLib.Ideal.coe_asNonUnitalSubring`, `PaperLib.Ideal.isLeftIdeal_asNonUnitalSubring`,
  `PaperLib.Ideal.isRightIdeal_asNonUnitalSubring`,
  `PaperLib.Ideal.isTwoSidedIdeal_asNonUnitalSubring`.
* `PaperLib.Ring.deltaRadical`, `PaperLib.Ring.deltaRadical_def`,
  `PaperLib.Ring.mem_deltaRadical_iff`, `PaperLib.Ring.mem_deltaRadical_tfae`,
  `PaperLib.Ring.jacobson_le_deltaRadical`, `PaperLib.Ring.mem_deltaRadical_of_mem_jacobson`,
  `PaperLib.Ring.mem_deltaRadical_quotient_mk_iff_of_le_jacobson`,
  `PaperLib.Ring.comap_deltaRadical_quotient_mk_of_le_jacobson`.
* `PaperLib.Ring.isUnit_one_add_of_mem_deltaRadical`,
  `PaperLib.Ring.isUnit_add_one_of_mem_deltaRadical`,
  `PaperLib.Ring.isQuasiregular_of_mem_deltaRadical`,
  `PaperLib.Ring.exists_mem_deltaRadical_quasiregular`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isUnit_left`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isUnit_right`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isNilpotent_left`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isNilpotent_right`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isIdempotentElem_left`,
  `PaperLib.Ring.mul_mem_deltaRadical_of_isIdempotentElem_right`,
  `PaperLib.Ring.le_deltaRadical_of_quasiregular_of_mul_isUnit_right`,
  `PaperLib.Ring.le_deltaRadical_of_quasiregular_of_mul_isUnit_left`,
  `PaperLib.Ring.eq_zero_of_mem_deltaRadical_of_isIdempotentElem`,
  `PaperLib.Ring.not_one_mem_deltaRadical`, `PaperLib.Ring.deltaRadical_ideal_tfae`,
  `PaperLib.Ring.deltaRadical_eq_jacobson_of_isLocalRing`,
  `PaperLib.Ring.deltaRadical_eq_jacobson_of_isCleanRing`.
* `PaperLib.Ring.commutant`, `PaperLib.Ring.doubleCommutant`,
  `PaperLib.Ring.instCommRingDoubleCommutant`, `PaperLib.Ring.center_le_doubleCommutant`,
  `PaperLib.Ring.doubleCommutant_le_commutant`, `PaperLib.Ring.commutant_add_of_mem_center`,
  `PaperLib.Ring.doubleCommutant_add_of_mem_center`,
  `PaperLib.Ring.mem_commutant_conj_units_iff`,
  `PaperLib.Ring.mem_doubleCommutant_conj_units_iff`, `PaperLib.Ring.IsQuasinilpotent`,
  `PaperLib.Ring.quasinilpotentSet`, `PaperLib.Ring.isQuasinilpotent_of_isNilpotent`,
  `PaperLib.Ring.isQuasinilpotent_of_mem_jacobson`,
  `PaperLib.Ring.mem_deltaRadical_of_isQuasinilpotent_of_units_le_center`,
  `PaperLib.Ring.quasinilpotentSet_subset_deltaRadical_of_units_le_center`.
* `PaperLib.Ring.IsJCleanElem`, `PaperLib.Ring.IsJCleanRing`,
  `PaperLib.Ring.IsStronglyJCleanElem`, `PaperLib.Ring.IsStronglyJCleanRing`,
  `PaperLib.Ring.IsDeltaCleanElem`, `PaperLib.Ring.IsDeltaCleanRing`,
  `PaperLib.Ring.IsStronglyDeltaCleanElem`, `PaperLib.Ring.IsStronglyDeltaCleanRing`,
  `PaperLib.Ring.IsUniqueCleanElem`, `PaperLib.Ring.IsUniqueCleanRing`,
  `PaperLib.Ring.IsUniquelyDeltaCleanElem`, `PaperLib.Ring.IsUniquelyDeltaCleanRing`,
  `PaperLib.Ring.IsJSpectralIdempotent`, `PaperLib.Ring.IsJQuasipolarElem`,
  `PaperLib.Ring.IsJQuasipolarRing`, `PaperLib.Ring.IsDeltaSpectralIdempotent`,
  `PaperLib.Ring.IsDeltaQuasipolarElem`, `PaperLib.Ring.IsDeltaQuasipolarRing`,
  `PaperLib.Ring.IsSpectralIdempotent`, `PaperLib.Ring.IsQuasipolarElem`,
  `PaperLib.Ring.IsQuasipolarRing`.

## References

* Tugce Pekacar Calci, Serhat Emirhan Soycan, *Rings with $Δ$-quasipolarity Property*,
  arXiv:2509.13885 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Left ideals as non-unital subrings -/

namespace Ideal

section NonUnitalSubring

variable {R : Type*} [Ring R]

/-- View a left ideal `I : Ideal R` of a ring `R` as a `NonUnitalSubring R` via
`NonUnitalSubring.ofClass`. -/
@[expose] def asNonUnitalSubring (I : Ideal R) : NonUnitalSubring R :=
  NonUnitalSubring.ofClass I

/-- Definitional unfolding of `Ideal.asNonUnitalSubring`. -/
theorem asNonUnitalSubring_def (I : Ideal R) :
    asNonUnitalSubring I = NonUnitalSubring.ofClass I :=
  rfl

/-- Membership in `asNonUnitalSubring I` coincides with membership in `I`. -/
@[simp, grind =]
theorem mem_asNonUnitalSubring {I : Ideal R} {x : R} :
    x ∈ asNonUnitalSubring I ↔ x ∈ I :=
  Iff.rfl

/-- The underlying carrier set of `asNonUnitalSubring I` is `(I : Set R)`. -/
@[simp]
theorem coe_asNonUnitalSubring (I : Ideal R) :
    (asNonUnitalSubring I : Set R) = I :=
  rfl

/-- `Ideal.asNonUnitalSubring` is injective. -/
theorem asNonUnitalSubring_injective :
    Function.Injective (Ideal.asNonUnitalSubring (R := R)) :=
  fun _ _ h ↦ _root_.Ideal.ext fun x ↦ by rw [← mem_asNonUnitalSubring, ← mem_asNonUnitalSubring, h]

/-- Two left ideals have equal underlying non-unital subrings if and only if they are equal. -/
@[simp]
theorem asNonUnitalSubring_inj {I J : Ideal R} :
    asNonUnitalSubring I = asNonUnitalSubring J ↔ I = J :=
  asNonUnitalSubring_injective.eq_iff

/-- Inclusion of underlying non-unital subrings matches ideal inclusion. -/
@[simp]
theorem asNonUnitalSubring_le_iff {I J : Ideal R} :
    asNonUnitalSubring I ≤ asNonUnitalSubring J ↔ I ≤ J :=
  Iff.rfl

/-- Every left ideal `I : Ideal R` viewed as `asNonUnitalSubring I` satisfies
`NonUnitalSubring.IsLeftIdeal`. -/
theorem isLeftIdeal_asNonUnitalSubring (I : Ideal R) :
    (asNonUnitalSubring I).IsLeftIdeal :=
  fun r _ hx ↦ I.mul_mem_left r hx

/-- Every two-sided ideal `I : Ideal R` viewed as `asNonUnitalSubring I` satisfies
`NonUnitalSubring.IsRightIdeal`. -/
theorem isRightIdeal_asNonUnitalSubring (I : Ideal R) [I.IsTwoSided] :
    (asNonUnitalSubring I).IsRightIdeal :=
  fun r _ hx ↦ I.mul_mem_right r hx

/-- Every two-sided ideal `I : Ideal R` viewed as `asNonUnitalSubring I` satisfies
`NonUnitalSubring.IsTwoSidedIdeal`. -/
theorem isTwoSidedIdeal_asNonUnitalSubring (I : Ideal R) [I.IsTwoSided] :
    (asNonUnitalSubring I).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_asNonUnitalSubring I, isRightIdeal_asNonUnitalSubring I⟩

end NonUnitalSubring

end Ideal

namespace Ring

/-! ### 1. The $\Delta$-radical -/

section DeltaRadicalDefs

/-- The *$\Delta$-radical* (or *Leroy–Matczuk radical*) of an associative unital ring `R` is the
non-unital subring `{r : R | ∀ u : R, IsUnit u → IsUnit (r + u)}` of elements whose addition leaves
the unit group of `R` stable. -/
@[expose] def deltaRadical (R : Type*) [Ring R] : NonUnitalSubring R where
  carrier := {r : R | ∀ u : R, IsUnit u → IsUnit (r + u)}
  zero_mem' u hu := by rwa [zero_add]
  add_mem' {r s} hr hs u hu := add_assoc r s u ▸ hr (s + u) (hs u hu)
  neg_mem' {r} hr u hu := by
    have hneg : -(r + -u) = -r + u := by abel
    exact hneg ▸ (hr (-u) hu.neg).neg
  mul_mem' {r s} hr hs u hu := by
    obtain ⟨v, rfl⟩ := hu
    have hsu : ∀ w : R, IsUnit w → IsUnit (s * ↑v⁻¹ + w) := fun w hw ↦ by
      obtain ⟨w₀, rfl⟩ := hw
      have hsum : (s + ↑(w₀ * v)) * ↑v⁻¹ = s * ↑v⁻¹ + w₀ := by
        rw [add_mul, Units.val_mul, mul_assoc, v.mul_inv, mul_one]
      exact hsum ▸ (hs ↑(w₀ * v) (w₀ * v).isUnit).mul v⁻¹.isUnit
    have h1r : IsUnit (1 + r) := add_comm r 1 ▸ hr 1 isUnit_one
    have h1su : IsUnit (1 + s * ↑v⁻¹) := add_comm (s * ↑v⁻¹) 1 ▸ hsu 1 isUnit_one
    have hkey : 1 + r * s * ↑v⁻¹ = -(r + s * ↑v⁻¹) + (1 + r) * (1 + s * ↑v⁻¹) := by
      noncomm_ring
    have h1 : IsUnit (1 + r * s * ↑v⁻¹) := by
      rw [hkey]
      have hneg : -(r + (s * ↑v⁻¹ + -((1 + r) * (1 + s * ↑v⁻¹)))) =
          -(r + s * ↑v⁻¹) + (1 + r) * (1 + s * ↑v⁻¹) := by abel
      exact hneg ▸ (hr _ (hsu _ (h1r.mul h1su).neg)).neg
    have hmul : (1 + r * s * ↑v⁻¹) * (v : R) = r * s + v := by
      rw [add_mul, one_mul, mul_assoc, v.inv_mul, mul_one, add_comm]
    exact hmul ▸ h1.mul v.isUnit

/-- Definitional carrier equality for `Ring.deltaRadical`. -/
theorem deltaRadical_def (R : Type*) [Ring R] :
    (deltaRadical R : Set R) = {r : R | ∀ u : R, IsUnit u → IsUnit (r + u)} :=
  rfl

/-- Membership characterization of `Ring.deltaRadical`. -/
@[grind =]
theorem mem_deltaRadical_iff {R : Type*} [Ring R] {r : R} :
    r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (r + u) :=
  Iff.rfl

end DeltaRadicalDefs

section DeltaRadicalProperties

variable {R : Type*} [Ring R]

/-- Right unit-multiplier characterization of `Ring.deltaRadical`: `r ∈ deltaRadical R` iff
`1 + r * u` is a unit for every unit `u : R`. -/
theorem mem_deltaRadical_iff_forall_isUnit_one_add_mul_right {r : R} :
    r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (1 + r * u) := by
  rw [mem_deltaRadical_iff]
  refine ⟨fun hr u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hu
    have h1 : (r + ↑v⁻¹) * (v : R) = 1 + r * v := by
      rw [add_mul, v.inv_mul, add_comm]
    exact h1 ▸ (hr ↑v⁻¹ v⁻¹.isUnit).mul v.isUnit
  · obtain ⟨v, rfl⟩ := hu
    have h1 : (1 + r * ↑v⁻¹) * (v : R) = r + v := by
      rw [add_mul, one_mul, mul_assoc, v.inv_mul, mul_one, add_comm]
    exact h1 ▸ (h ↑v⁻¹ v⁻¹.isUnit).mul v.isUnit

/-- Left unit-multiplier characterization of `Ring.deltaRadical`: `r ∈ deltaRadical R` iff
`1 + u * r` is a unit for every unit `u : R`. -/
theorem mem_deltaRadical_iff_forall_isUnit_one_add_mul_left {r : R} :
    r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (1 + u * r) :=
  mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.trans
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ TauCeti.isUnit_one_add_mul_comm)

/-- Right subtractive unit-multiplier characterization of `Ring.deltaRadical`: `r ∈ deltaRadical R`
iff `1 - r * u` is a unit for every unit `u : R`. -/
theorem mem_deltaRadical_iff_forall_isUnit_one_sub_mul_right {r : R} :
    r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (1 - r * u) := by
  rw [mem_deltaRadical_iff_forall_isUnit_one_add_mul_right]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · simpa only [mul_neg, ← sub_eq_add_neg] using h (-u) hu.neg
  · simpa only [mul_neg, sub_neg_eq_add] using h (-u) hu.neg

/-- Left subtractive unit-multiplier characterization of `Ring.deltaRadical`: `r ∈ deltaRadical R`
iff `1 - u * r` is a unit for every unit `u : R`. -/
theorem mem_deltaRadical_iff_forall_isUnit_one_sub_mul_left {r : R} :
    r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (1 - u * r) :=
  mem_deltaRadical_iff_forall_isUnit_one_sub_mul_right.trans
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ TauCeti.isUnit_one_sub_mul_comm)

/-- Five-way equivalence of defining and unit-multiplier characterizations of
`r ∈ Ring.deltaRadical R`. -/
theorem mem_deltaRadical_tfae (r : R) :
    List.TFAE
      [r ∈ deltaRadical R,
       ∀ u : R, IsUnit u → IsUnit (1 + r * u),
       ∀ u : R, IsUnit u → IsUnit (1 + u * r),
       ∀ u : R, IsUnit u → IsUnit (1 - r * u),
       ∀ u : R, IsUnit u → IsUnit (1 - u * r)] := by
  tfae_have 1 ↔ 2 := mem_deltaRadical_iff_forall_isUnit_one_add_mul_right
  tfae_have 1 ↔ 3 := mem_deltaRadical_iff_forall_isUnit_one_add_mul_left
  tfae_have 1 ↔ 4 := mem_deltaRadical_iff_forall_isUnit_one_sub_mul_right
  tfae_have 1 ↔ 5 := mem_deltaRadical_iff_forall_isUnit_one_sub_mul_left
  tfae_finish

/-- Every element of the Jacobson radical `Ring.jacobson R` belongs to `Ring.deltaRadical R`. -/
theorem mem_deltaRadical_of_mem_jacobson {r : R} (hr : r ∈ Ring.jacobson R) :
    r ∈ deltaRadical R :=
  mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.mpr fun u _ ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hr u

variable (R) in
/-- The Jacobson radical `Ring.jacobson R` is contained in `Ring.deltaRadical R` as non-unital
subrings of `R`. -/
theorem jacobson_le_deltaRadical :
    Ideal.asNonUnitalSubring (Ring.jacobson R) ≤ deltaRadical R :=
  fun _ hr ↦ mem_deltaRadical_of_mem_jacobson hr

/-- Modulo any two-sided ideal `I ≤ Ring.jacobson R`, an element `r : R` maps into
`deltaRadical (R ⧸ I)` if and only if `r ∈ deltaRadical R`. -/
theorem mem_deltaRadical_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {r : R} :
    Ideal.Quotient.mk I r ∈ deltaRadical (R ⧸ I) ↔ r ∈ deltaRadical R := by
  rw [mem_deltaRadical_iff, mem_deltaRadical_iff]
  refine ⟨fun hmk u hu ↦ ?_, fun hr ubar hubar ↦ ?_⟩
  · refine (_root_.Ring.isUnit_quotient_mk_iff_of_le_jacobson hI).mp ?_
    rw [map_add]
    exact hmk _ (hu.map (Ideal.Quotient.mk I))
  · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective ubar
    have hu : IsUnit u := (_root_.Ring.isUnit_quotient_mk_iff_of_le_jacobson hI).mp hubar
    rw [← map_add]
    exact (hr u hu).map (Ideal.Quotient.mk I)

/-- Pulling `deltaRadical (R ⧸ I)` back along the quotient map `Ideal.Quotient.mk I` for a
two-sided ideal `I ≤ Ring.jacobson R` recovers `deltaRadical R`. -/
theorem comap_deltaRadical_quotient_mk_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    (deltaRadical (R ⧸ I)).comap (Ideal.Quotient.mk I : R →ₙ+* R ⧸ I) = deltaRadical R := by
  ext r
  exact mem_deltaRadical_quotient_mk_iff_of_le_jacobson hI

/-- If `r ∈ deltaRadical R`, then `r + 1` is a unit of `R`. -/
theorem isUnit_add_one_of_mem_deltaRadical {r : R} (hr : r ∈ deltaRadical R) :
    IsUnit (r + 1) :=
  hr 1 isUnit_one

/-- If `r ∈ deltaRadical R`, then `1 + r` is a unit of `R`. -/
theorem isUnit_one_add_of_mem_deltaRadical {r : R} (hr : r ∈ deltaRadical R) :
    IsUnit (1 + r) :=
  add_comm r 1 ▸ isUnit_add_one_of_mem_deltaRadical hr

/-- Every element of `deltaRadical R` is quasiregular (`IsQuasiregular r`). -/
theorem isQuasiregular_of_mem_deltaRadical {r : R} (hr : r ∈ deltaRadical R) :
    IsQuasiregular r :=
  isQuasiregular_iff_isUnit.mpr (isUnit_one_add_of_mem_deltaRadical hr)

/-- `deltaRadical R` is closed under left multiplication by units of `R`. -/
theorem mul_mem_deltaRadical_of_isUnit_left {u r : R} (hu : IsUnit u) (hr : r ∈ deltaRadical R) :
    u * r ∈ deltaRadical R := by
  obtain ⟨v, rfl⟩ := hu
  refine mem_deltaRadical_iff.mpr fun w hw ↦ ?_
  obtain ⟨w₀, rfl⟩ := hw
  have hsum : (v : R) * (r + ↑(v⁻¹ * w₀)) = v * r + w₀ := by
    rw [mul_add, Units.val_mul, ← mul_assoc, v.mul_inv, one_mul]
  exact hsum ▸ v.isUnit.mul (hr _ (v⁻¹ * w₀).isUnit)

/-- `deltaRadical R` is closed under right multiplication by units of `R`. -/
theorem mul_mem_deltaRadical_of_isUnit_right {r u : R} (hr : r ∈ deltaRadical R) (hu : IsUnit u) :
    r * u ∈ deltaRadical R := by
  obtain ⟨v, rfl⟩ := hu
  refine mem_deltaRadical_iff.mpr fun w hw ↦ ?_
  obtain ⟨w₀, rfl⟩ := hw
  have hsum : (r + ↑(w₀ * v⁻¹)) * (v : R) = r * v + w₀ := by
    rw [add_mul, Units.val_mul, mul_assoc, v.inv_mul, mul_one]
  exact hsum ▸ (hr _ (w₀ * v⁻¹).isUnit).mul v.isUnit

/-- Every element `r ∈ deltaRadical R` is two-sided quasiregular inside `deltaRadical R`: there
exists `q ∈ deltaRadical R` such that `r + q + r * q = 0` and `q + r + q * r = 0`. -/
theorem exists_mem_deltaRadical_quasiregular {r : R} (hr : r ∈ deltaRadical R) :
    ∃ q ∈ deltaRadical R, r + q + r * q = 0 ∧ q + r + q * r = 0 := by
  obtain ⟨u, hu⟩ := isUnit_one_add_of_mem_deltaRadical hr
  let q : R := -r * ↑u⁻¹
  have hq_mem : q ∈ deltaRadical R :=
    mul_mem_deltaRadical_of_isUnit_right ((deltaRadical R).neg_mem hr) u⁻¹.isUnit
  have h1q : 1 + q = ↑u⁻¹ := by
    have hmul : (1 + r) * (↑u⁻¹ : R) = 1 := hu ▸ u.mul_inv
    calc 1 + (-r * ↑u⁻¹)
      _ = (1 + r) * (↑u⁻¹ : R) - r * ↑u⁻¹ := by rw [hmul, sub_eq_add_neg, neg_mul]
      _ = ↑u⁻¹ := by rw [add_mul, one_mul, add_sub_cancel_right]
  have hrq : r + q + r * q = 0 := by
    have hprod : (1 + r) * (1 + q) = 1 := by rw [← hu, h1q, u.mul_inv]
    have hexp : r + q + r * q = (1 + r) * (1 + q) - 1 := by noncomm_ring
    rw [hexp, hprod, sub_self]
  have hqr : q + r + q * r = 0 := by
    have hprod : (1 + q) * (1 + r) = 1 := by rw [← hu, h1q, u.inv_mul]
    have hexp : q + r + q * r = (1 + q) * (1 + r) - 1 := by noncomm_ring
    rw [hexp, hprod, sub_self]
  exact ⟨q, hq_mem, hrq, hqr⟩

/-- `deltaRadical R` is closed under left multiplication by nilpotent elements of `R`. -/
theorem mul_mem_deltaRadical_of_isNilpotent_left {a r : R} (ha : IsNilpotent a)
    (hr : r ∈ deltaRadical R) : a * r ∈ deltaRadical R := by
  have h1 : (1 + a) * r ∈ deltaRadical R :=
    mul_mem_deltaRadical_of_isUnit_left ha.isUnit_one_add hr
  have hsub : (1 + a) * r - r = a * r := by rw [add_mul, one_mul, add_sub_cancel_left]
  exact hsub ▸ (deltaRadical R).sub_mem h1 hr

/-- `deltaRadical R` is closed under right multiplication by nilpotent elements of `R`. -/
theorem mul_mem_deltaRadical_of_isNilpotent_right {r a : R} (hr : r ∈ deltaRadical R)
    (ha : IsNilpotent a) : r * a ∈ deltaRadical R := by
  have h1 : r * (1 + a) ∈ deltaRadical R :=
    mul_mem_deltaRadical_of_isUnit_right hr ha.isUnit_one_add
  have hsub : r * (1 + a) - r = r * a := by rw [mul_add, mul_one, add_sub_cancel_left]
  exact hsub ▸ (deltaRadical R).sub_mem h1 hr

private lemma mul_mem_deltaRadical_of_mul_eq_zero {p q x : R} (hpq : p * q = 0)
    (hx : x ∈ deltaRadical R) : p * x * q ∈ deltaRadical R := by
  refine mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.mpr fun u _ ↦ ?_
  have hnil : IsNilpotent (q * u * p) := by
    refine ⟨2, ?_⟩
    calc (q * u * p) ^ 2 = q * u * (p * q) * u * p := by noncomm_ring
      _ = 0 := by rw [hpq, mul_zero, zero_mul, zero_mul]
  have hnx : (q * u * p) * x ∈ deltaRadical R := mul_mem_deltaRadical_of_isNilpotent_left hnil hx
  have h1 : IsUnit (1 + (q * u) * (p * x)) := by
    simpa only [mul_assoc] using isUnit_one_add_of_mem_deltaRadical hnx
  have h2 : IsUnit (1 + (p * x) * (q * u)) := TauCeti.isUnit_one_add_mul_comm.mp h1
  simpa only [mul_assoc] using h2

private lemma isUnit_one_add_corner_of_mem_deltaRadical {e x : R} (he : IsIdempotentElem e)
    (hx : x ∈ deltaRadical R) : IsUnit (1 + e * x * e) := by
  let f : R := 1 - e
  have hef : e * f = 0 := he.mul_one_sub_self
  have hfe : f * e = 0 := he.one_sub_mul_self
  have hexf : e * x * f ∈ deltaRadical R := mul_mem_deltaRadical_of_mul_eq_zero hef hx
  have hfxe : f * x * e ∈ deltaRadical R := mul_mem_deltaRadical_of_mul_eq_zero hfe hx
  let z : R := e * x * e + f * x * f
  have hz_eq : z = x - e * x * f - f * x * e := by
    dsimp [z, f]
    noncomm_ring
  have hz_mem : z ∈ deltaRadical R :=
    hz_eq ▸ (deltaRadical R).sub_mem ((deltaRadical R).sub_mem hx hexf) hfxe
  obtain ⟨u, hu⟩ := isUnit_one_add_of_mem_deltaRadical hz_mem
  let w : R := ↑u⁻¹
  have huw : (1 + z) * w = 1 := hu ▸ u.mul_inv
  have hwu : w * (1 + z) = 1 := hu ▸ u.inv_mul
  have he_z : e * (1 + z) = (1 + e * x * e) * e := by
    have key : e * (1 + z) - (1 + e * x * e) * e =
        (e * e - e) * x * e - e * x * (e * e - e) + (e * f) * x * f := by
      dsimp [z]; noncomm_ring
    exact sub_eq_zero.mp (by simp only [key, he.eq, sub_self, hef, zero_mul, mul_zero, add_zero])
  have hz_e : (1 + z) * e = e * (1 + e * x * e) := by
    have key : (1 + z) * e - e * (1 + e * x * e) =
        e * x * (e * e - e) - (e * e - e) * x * e + f * x * (f * e) := by
      dsimp [z]; noncomm_ring
    exact sub_eq_zero.mp (by simp only [key, he.eq, sub_self, hfe, zero_mul, mul_zero, add_zero])
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨e * w + f, ?_⟩, ⟨w * e + f, ?_⟩⟩
  · calc (1 + e * x * e) * (e * w + f)
      _ = ((1 + e * x * e) * e) * w + (f + e * x * (e * f)) := by noncomm_ring
      _ = (e * (1 + z)) * w + (f + e * x * (e * f)) := by rw [he_z]
      _ = e * ((1 + z) * w) + (f + e * x * (e * f)) := by rw [mul_assoc]
      _ = e + f := by rw [huw, mul_one, hef, mul_zero, add_zero]
      _ = 1 := add_sub_cancel e 1
  · calc (w * e + f) * (1 + e * x * e)
      _ = w * (e * (1 + e * x * e)) + (f + (f * e) * x * e) := by noncomm_ring
      _ = w * ((1 + z) * e) + (f + (f * e) * x * e) := by rw [← hz_e]
      _ = (w * (1 + z)) * e + (f + (f * e) * x * e) := by rw [← mul_assoc]
      _ = e + f := by rw [hwu, one_mul, hfe, zero_mul, zero_mul, add_zero]
      _ = 1 := add_sub_cancel e 1

private lemma isUnit_one_add_idem_mul_of_mem_deltaRadical {e x : R} (he : IsIdempotentElem e)
    (hx : x ∈ deltaRadical R) : IsUnit (1 + e * x) := by
  let f : R := 1 - e
  have hfe : f * e = 0 := he.one_sub_mul_self
  have hnil : IsNilpotent (e * x * f) := by
    refine ⟨2, ?_⟩
    calc (e * x * f) ^ 2 = e * x * (f * e) * x * f := by noncomm_ring
      _ = 0 := by rw [hfe, mul_zero, zero_mul, zero_mul]
  have hprod : (1 + e * x * f) * (1 + e * x * e) = 1 + e * x := by
    have h0 : (e * x * f) * (e * x * e) = 0 := by
      calc (e * x * f) * (e * x * e) = e * x * (f * e) * x * e := by noncomm_ring
        _ = 0 := by rw [hfe, mul_zero, zero_mul, zero_mul]
    calc (1 + e * x * f) * (1 + e * x * e)
      _ = 1 + e * x * e + e * x * f + (e * x * f) * (e * x * e) := by noncomm_ring
      _ = 1 + e * x * (e + f) := by rw [h0, add_zero, mul_add, ← add_assoc]
      _ = 1 + e * x := by dsimp [f]; rw [add_sub_cancel, mul_one]
  exact hprod ▸ hnil.isUnit_one_add.mul (isUnit_one_add_corner_of_mem_deltaRadical he hx)

private lemma isUnit_one_add_mul_idem_of_mem_deltaRadical {e x : R} (he : IsIdempotentElem e)
    (hx : x ∈ deltaRadical R) : IsUnit (1 + x * e) := by
  let f : R := 1 - e
  have hef : e * f = 0 := he.mul_one_sub_self
  have hnil : IsNilpotent (f * x * e) := by
    refine ⟨2, ?_⟩
    calc (f * x * e) ^ 2 = f * x * (e * f) * x * e := by noncomm_ring
      _ = 0 := by rw [hef, mul_zero, zero_mul, zero_mul]
  have hprod : (1 + e * x * e) * (1 + f * x * e) = 1 + x * e := by
    have h0 : (e * x * e) * (f * x * e) = 0 := by
      calc (e * x * e) * (f * x * e) = e * x * (e * f) * x * e := by noncomm_ring
        _ = 0 := by rw [hef, mul_zero, zero_mul, zero_mul]
    calc (1 + e * x * e) * (1 + f * x * e)
      _ = 1 + e * x * e + f * x * e + (e * x * e) * (f * x * e) := by noncomm_ring
      _ = 1 + (e + f) * x * e := by rw [h0, add_zero, add_mul, add_mul, ← add_assoc]
      _ = 1 + x * e := by dsimp [f]; rw [add_sub_cancel, one_mul]
  exact hprod ▸ (isUnit_one_add_corner_of_mem_deltaRadical he hx).mul hnil.isUnit_one_add

/-- `deltaRadical R` is closed under left multiplication by idempotents of `R`. -/
theorem mul_mem_deltaRadical_of_isIdempotentElem_left {e r : R} (he : IsIdempotentElem e)
    (hr : r ∈ deltaRadical R) : e * r ∈ deltaRadical R :=
  mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.mpr fun u hu ↦ by
    rw [mul_assoc]
    exact isUnit_one_add_idem_mul_of_mem_deltaRadical he
      (mul_mem_deltaRadical_of_isUnit_right hr hu)

/-- `deltaRadical R` is closed under right multiplication by idempotents of `R`. -/
theorem mul_mem_deltaRadical_of_isIdempotentElem_right {r e : R} (hr : r ∈ deltaRadical R)
    (he : IsIdempotentElem e) : r * e ∈ deltaRadical R :=
  mem_deltaRadical_iff_forall_isUnit_one_add_mul_left.mpr fun u hu ↦ by
    rw [← mul_assoc]
    exact isUnit_one_add_mul_idem_of_mem_deltaRadical he (mul_mem_deltaRadical_of_isUnit_left hu hr)

private lemma isUnit_one_add_of_right_quasiregular {S : NonUnitalSubring R}
    (hqr : ∀ s ∈ S, ∃ t ∈ S, s + t + s * t = 0) {s : R} (hs : s ∈ S) : IsUnit (1 + s) := by
  obtain ⟨t, ht, hst⟩ := hqr s hs
  obtain ⟨z, _, htz⟩ := hqr t ht
  have h1 : (1 + s) * (1 + t) = 1 := by
    have hexp : (1 + s) * (1 + t) = 1 + (s + t + s * t) := by noncomm_ring
    rw [hexp, hst, add_zero]
  have h2 : (1 + t) * (1 + z) = 1 := by
    have hexp : (1 + t) * (1 + z) = 1 + (t + z + t * z) := by noncomm_ring
    rw [hexp, htz, add_zero]
  have hsz : 1 + s = 1 + z :=
    calc 1 + s = (1 + s) * ((1 + t) * (1 + z)) := by rw [h2, mul_one]
      _ = ((1 + s) * (1 + t)) * (1 + z) := (mul_assoc _ _ _).symm
      _ = 1 + z := by rw [h1, one_mul]
  exact isUnit_iff_exists.mpr ⟨1 + t, h1, hsz ▸ h2⟩

/-- **Maximality of `deltaRadical R` (right unit closure)**: every right-quasiregular non-unital
subring `S` of `R` closed under right multiplication by units of `R` is contained in
`deltaRadical R`. -/
theorem le_deltaRadical_of_quasiregular_of_mul_isUnit_right {S : NonUnitalSubring R}
    (hqr : ∀ s ∈ S, ∃ t ∈ S, s + t + s * t = 0)
    (hmul : ∀ s ∈ S, ∀ u : R, IsUnit u → s * u ∈ S) :
    S ≤ deltaRadical R :=
  fun s hs ↦ mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.mpr fun u hu ↦
    isUnit_one_add_of_right_quasiregular hqr (hmul s hs u hu)

/-- **Maximality of `deltaRadical R` (left unit closure)**: every right-quasiregular non-unital
subring `S` of `R` closed under left multiplication by units of `R` is contained in
`deltaRadical R`. -/
theorem le_deltaRadical_of_quasiregular_of_mul_isUnit_left {S : NonUnitalSubring R}
    (hqr : ∀ s ∈ S, ∃ t ∈ S, s + t + s * t = 0)
    (hmul : ∀ s ∈ S, ∀ u : R, IsUnit u → u * s ∈ S) :
    S ≤ deltaRadical R :=
  fun s hs ↦ mem_deltaRadical_iff_forall_isUnit_one_add_mul_left.mpr fun u hu ↦
    isUnit_one_add_of_right_quasiregular hqr (hmul s hs u hu)

/-- `deltaRadical R` contains no nonzero idempotents: if `e ∈ deltaRadical R` is idempotent, then
`e = 0`. -/
theorem eq_zero_of_mem_deltaRadical_of_isIdempotentElem {e : R} (he_mem : e ∈ deltaRadical R)
    (he : IsIdempotentElem e) : e = 0 := by
  have hu : IsUnit (1 - e) := by
    have hneg : -(e + -1) = 1 - e := by abel
    exact hneg ▸ (he_mem (-1) isUnit_one.neg).neg
  obtain ⟨u, hu_eq⟩ := hu
  calc e = e * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
    _ = (e * (1 - e)) * ↑u⁻¹ := by rw [← mul_assoc, hu_eq]
    _ = 0 := by rw [he.mul_one_sub_self, zero_mul]

/-- In any nontrivial ring `R`, `(1 : R)` does not belong to `deltaRadical R`. -/
theorem not_one_mem_deltaRadical [Nontrivial R] : (1 : R) ∉ deltaRadical R :=
  fun h ↦ one_ne_zero (eq_zero_of_mem_deltaRadical_of_isIdempotentElem h IsIdempotentElem.one)

variable (R) in
/-- **Ideal criterion for `deltaRadical R`**: `deltaRadical R` is a left ideal of `R` iff it is a
right ideal of `R` iff it is a two-sided ideal of `R` iff it coincides with `Ring.jacobson R`. -/
theorem deltaRadical_ideal_tfae :
    List.TFAE
      [(deltaRadical R).IsLeftIdeal,
       (deltaRadical R).IsRightIdeal,
       (deltaRadical R).IsTwoSidedIdeal,
       deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R),
       (deltaRadical R : Set R) = Ring.jacobson R] := by
  tfae_have 4 ↔ 5 := SetLike.coe_set_eq.symm
  tfae_have 4 → 3 := fun h ↦ h ▸ Ideal.isTwoSidedIdeal_asNonUnitalSubring (Ring.jacobson R)
  tfae_have 3 → 1 := NonUnitalSubring.IsTwoSidedIdeal.isLeftIdeal
  tfae_have 3 → 2 := NonUnitalSubring.IsTwoSidedIdeal.isRightIdeal
  tfae_have 1 → 4 := fun hl ↦ le_antisymm
    (fun x hx ↦ Ideal.mem_asNonUnitalSubring.mpr <|
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦
        isUnit_one_add_of_mem_deltaRadical (hl.mul_mem_left y hx))
    (jacobson_le_deltaRadical R)
  tfae_have 2 → 4 := fun hr ↦ le_antisymm
    (fun x hx ↦ Ideal.mem_asNonUnitalSubring.mpr <|
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y ↦
        isUnit_one_add_of_mem_deltaRadical (hr.mul_mem_right y hx))
    (jacobson_le_deltaRadical R)
  tfae_finish

variable (R) in
/-- Over any clean ring `R` (`[IsCleanRing R]`), the $\Delta$-radical equals the Jacobson radical:
`deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R)`. -/
theorem deltaRadical_eq_jacobson_of_isCleanRing [_root_.Ring.IsCleanRing R] :
    deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R) := by
  refine ((deltaRadical_ideal_tfae R).out 2 4).mp ?_
  rw [NonUnitalSubring.isRightIdeal_iff]
  intro a x hx
  obtain ⟨e, u, he, hu, rfl⟩ := _root_.Ring.IsCleanRing.isCleanElem a
  rw [mul_add]
  exact (deltaRadical R).add_mem
    (mul_mem_deltaRadical_of_isIdempotentElem_right hx he)
    (mul_mem_deltaRadical_of_isUnit_right hx hu)

variable (R) in
/-- Over any local ring `R` (`[IsLocalRing R]`), the $\Delta$-radical equals the Jacobson radical:
`deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R)`. -/
theorem deltaRadical_eq_jacobson_of_isLocalRing [IsLocalRing R] :
    deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R) :=
  deltaRadical_eq_jacobson_of_isCleanRing R

end DeltaRadicalProperties

/-! ### 2. Commutants, Double Commutants, and Quasinilpotence -/

section CommutantAndQuasinilpotent

variable {R : Type*} [Ring R]

/-- The *commutant* (or centralizer) `commutant a` of an element `a : R` is the unital subring
`Subring.centralizer {a}` of elements commuting with `a`. -/
@[expose] def commutant (a : R) : Subring R :=
  Subring.centralizer {a}

/-- Definitional unfolding of `Ring.commutant`. -/
theorem commutant_def (a : R) : commutant a = Subring.centralizer {a} :=
  rfl

/-- Membership characterization of `Ring.commutant`. -/
@[simp, grind =]
theorem mem_commutant_iff {a x : R} : x ∈ commutant a ↔ a * x = x * a := by
  simp only [commutant_def, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

/-- `Commute` characterization of membership in `Ring.commutant`. -/
theorem mem_commutant_iff_commute {a x : R} : x ∈ commutant a ↔ Commute a x :=
  mem_commutant_iff.trans ⟨fun h ↦ h, Commute.eq⟩

/-- The *double commutant* (or bicommutant) `doubleCommutant a` of `a : R` is the unital subring
`Subring.centralizer (commutant a : Set R)` of elements commuting with every element of
`commutant a`. -/
@[expose] def doubleCommutant (a : R) : Subring R :=
  Subring.centralizer (commutant a : Set R)

/-- Definitional unfolding of `Ring.doubleCommutant`. -/
theorem doubleCommutant_def (a : R) :
    doubleCommutant a = Subring.centralizer (commutant a : Set R) :=
  rfl

/-- Membership characterization of `Ring.doubleCommutant`. -/
@[grind =]
theorem mem_doubleCommutant_iff {a y : R} :
    y ∈ doubleCommutant a ↔ ∀ x ∈ commutant a, x * y = y * x :=
  Iff.rfl

/-- The center `Subring.center R` is contained in `doubleCommutant a` for every `a : R`. -/
theorem center_le_doubleCommutant (a : R) : Subring.center R ≤ doubleCommutant a :=
  Subring.center_le_centralizer (commutant a : Set R)

/-- Every element `a : R` belongs to its own commutant `commutant a`. -/
theorem self_mem_commutant (a : R) : a ∈ commutant a :=
  mem_commutant_iff.mpr rfl

/-- The double commutant `doubleCommutant a` is contained in `commutant a`. -/
theorem doubleCommutant_le_commutant (a : R) : doubleCommutant a ≤ commutant a :=
  fun _ hy ↦ mem_commutant_iff.mpr (mem_doubleCommutant_iff.mp hy a (self_mem_commutant a))

/-- Every element `a : R` belongs to its own double commutant `doubleCommutant a`. -/
theorem self_mem_doubleCommutant (a : R) : a ∈ doubleCommutant a :=
  mem_doubleCommutant_iff.mpr fun _ hx ↦ (mem_commutant_iff.mp hx).symm

/-- Any two elements of `doubleCommutant a` commute with each other. -/
theorem mul_comm_of_mem_doubleCommutant {a y₁ y₂ : R} (h₁ : y₁ ∈ doubleCommutant a)
    (h₂ : y₂ ∈ doubleCommutant a) : y₁ * y₂ = y₂ * y₁ :=
  (mem_doubleCommutant_iff.mp h₁ y₂ (doubleCommutant_le_commutant a h₂)).symm

/-- The double commutant `doubleCommutant a` is a commutative unital ring. -/
instance instCommRingDoubleCommutant (a : R) : CommRing (doubleCommutant a) where
  __ := (doubleCommutant a).toRing
  mul_comm x y := Subtype.ext (mul_comm_of_mem_doubleCommutant x.property y.property)

/-- Negating `a` leaves `commutant a` unchanged. -/
@[simp]
theorem commutant_neg (a : R) : commutant (-a) = commutant a := by
  ext x
  simp only [mem_commutant_iff, neg_mul, mul_neg, neg_inj]

/-- Negating `a` leaves `doubleCommutant a` unchanged. -/
@[simp]
theorem doubleCommutant_neg (a : R) : doubleCommutant (-a) = doubleCommutant a := by
  rw [doubleCommutant_def, commutant_neg, ← doubleCommutant_def]

/-- Shifting `a` by a central element `z ∈ Subring.center R` leaves `commutant a` unchanged. -/
theorem commutant_add_of_mem_center (a : R) {z : R} (hz : z ∈ Subring.center R) :
    commutant (a + z) = commutant a := by
  ext x
  rw [mem_commutant_iff, mem_commutant_iff, add_mul, mul_add,
    Subring.mem_center_iff.mp hz x, add_right_cancel_iff]

/-- Shifting `a` by a central element `z ∈ Subring.center R` leaves `doubleCommutant a`
unchanged. -/
theorem doubleCommutant_add_of_mem_center (a : R) {z : R} (hz : z ∈ Subring.center R) :
    doubleCommutant (a + z) = doubleCommutant a := by
  rw [doubleCommutant_def, commutant_add_of_mem_center a hz, ← doubleCommutant_def]

/-- Adding `1` leaves `commutant a` unchanged. -/
@[simp]
theorem commutant_add_one (a : R) : commutant (a + 1) = commutant a :=
  commutant_add_of_mem_center a (Subring.center R).one_mem

/-- Subtracting `1` leaves `commutant a` unchanged. -/
@[simp]
theorem commutant_sub_one (a : R) : commutant (a - 1) = commutant a := by
  rw [sub_eq_add_neg]
  exact commutant_add_of_mem_center a ((Subring.center R).neg_mem (Subring.center R).one_mem)

/-- Adding `1` leaves `doubleCommutant a` unchanged. -/
@[simp]
theorem doubleCommutant_add_one (a : R) : doubleCommutant (a + 1) = doubleCommutant a :=
  doubleCommutant_add_of_mem_center a (Subring.center R).one_mem

/-- Subtracting `1` leaves `doubleCommutant a` unchanged. -/
@[simp]
theorem doubleCommutant_sub_one (a : R) : doubleCommutant (a - 1) = doubleCommutant a := by
  rw [sub_eq_add_neg]
  exact doubleCommutant_add_of_mem_center a ((Subring.center R).neg_mem (Subring.center R).one_mem)

private lemma conj_units_comm_iff (u : Rˣ) (p q : R) :
    (↑u⁻¹ * p * ↑u) * q = q * (↑u⁻¹ * p * ↑u) ↔
      p * (↑u * q * ↑u⁻¹) = (↑u * q * ↑u⁻¹) * p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc p * (↑u * q * ↑u⁻¹)
      _ = (↑u * ↑u⁻¹) * p * (↑u * q * ↑u⁻¹) := by rw [u.mul_inv, one_mul]
      _ = ↑u * ((↑u⁻¹ * p * ↑u) * q) * ↑u⁻¹ := by noncomm_ring
      _ = ↑u * (q * (↑u⁻¹ * p * ↑u)) * ↑u⁻¹ := by rw [h]
      _ = (↑u * q * ↑u⁻¹) * p * (↑u * ↑u⁻¹) := by noncomm_ring
      _ = (↑u * q * ↑u⁻¹) * p := by rw [u.mul_inv, mul_one]
  · calc (↑u⁻¹ * p * ↑u) * q
      _ = ↑u⁻¹ * p * ↑u * q * (↑u⁻¹ * ↑u) := by rw [u.inv_mul, mul_one]
      _ = ↑u⁻¹ * (p * (↑u * q * ↑u⁻¹)) * ↑u := by noncomm_ring
      _ = ↑u⁻¹ * ((↑u * q * ↑u⁻¹) * p) * ↑u := by rw [h]
      _ = (↑u⁻¹ * ↑u) * q * (↑u⁻¹ * p * ↑u) := by noncomm_ring
      _ = q * (↑u⁻¹ * p * ↑u) := by rw [u.inv_mul, one_mul]

/-- Conjugation transformation of `Ring.commutant` by a unit `u : Rˣ`:
`x ∈ commutant (↑u⁻¹ * a * ↑u) ↔ ↑u * x * ↑u⁻¹ ∈ commutant a`. -/
theorem mem_commutant_conj_units_iff (a : R) (u : Rˣ) {x : R} :
    x ∈ commutant (↑u⁻¹ * a * ↑u) ↔ ↑u * x * ↑u⁻¹ ∈ commutant a := by
  rw [mem_commutant_iff, mem_commutant_iff]
  exact conj_units_comm_iff u a x

/-- Conjugation transformation of `Ring.doubleCommutant` by a unit `u : Rˣ`:
`y ∈ doubleCommutant (↑u⁻¹ * a * ↑u) ↔ ↑u * y * ↑u⁻¹ ∈ doubleCommutant a`. -/
theorem mem_doubleCommutant_conj_units_iff (a : R) (u : Rˣ) {y : R} :
    y ∈ doubleCommutant (↑u⁻¹ * a * ↑u) ↔ ↑u * y * ↑u⁻¹ ∈ doubleCommutant a := by
  rw [mem_doubleCommutant_iff, mem_doubleCommutant_iff]
  refine ⟨fun hy x' hx' ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hconj : (u : R) * (↑u⁻¹ * x' * ↑u) * ↑u⁻¹ = x' := by
      calc (u : R) * (↑u⁻¹ * x' * ↑u) * ↑u⁻¹
        _ = (↑u * ↑u⁻¹) * x' * (↑u * ↑u⁻¹) := by noncomm_ring
        _ = x' := by rw [u.mul_inv, one_mul, mul_one]
    have hx : ↑u⁻¹ * x' * ↑u ∈ commutant (↑u⁻¹ * a * ↑u) :=
      (mem_commutant_conj_units_iff a u).mpr (hconj.symm ▸ hx')
    exact (conj_units_comm_iff u x' y).mp (hy (↑u⁻¹ * x' * ↑u) hx)
  · have hx' : ↑u * x * ↑u⁻¹ ∈ commutant a := (mem_commutant_conj_units_iff a u).mp hx
    have hxy := hy (↑u * x * ↑u⁻¹) hx'
    calc x * y
      _ = (↑u⁻¹ * ↑u) * x * (↑u⁻¹ * ↑u) * y * (↑u⁻¹ * ↑u) := by
          rw [u.inv_mul, one_mul, mul_one, mul_one]
      _ = ↑u⁻¹ * ((↑u * x * ↑u⁻¹) * (↑u * y * ↑u⁻¹)) * ↑u := by noncomm_ring
      _ = ↑u⁻¹ * ((↑u * y * ↑u⁻¹) * (↑u * x * ↑u⁻¹)) * ↑u := by rw [hxy]
      _ = (↑u⁻¹ * ↑u) * y * (↑u⁻¹ * ↑u) * x * (↑u⁻¹ * ↑u) := by noncomm_ring
      _ = y * x := by rw [u.inv_mul, one_mul, mul_one, mul_one]

/-- An element `a` of a ring `R` is *quasinilpotent* (Koliha–Patrício) if `1 + a * x` is a unit
for every `x ∈ commutant a`. -/
@[expose] def IsQuasinilpotent (a : R) : Prop :=
  ∀ x ∈ commutant a, IsUnit (1 + a * x)

/-- Definitional equality for `Ring.IsQuasinilpotent`. -/
theorem isQuasinilpotent_def (a : R) :
    IsQuasinilpotent a = (∀ x ∈ commutant a, IsUnit (1 + a * x)) :=
  rfl

/-- Unfolding equivalence for `Ring.IsQuasinilpotent`. -/
@[grind =]
theorem isQuasinilpotent_iff {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 + a * x) :=
  Iff.rfl

/-- Subtractive characterization of `Ring.IsQuasinilpotent`: `IsQuasinilpotent a` iff `1 - a * x`
is a unit for every `x ∈ commutant a`. -/
theorem isQuasinilpotent_iff_one_sub {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 - a * x) := by
  rw [isQuasinilpotent_iff]
  refine ⟨fun ha x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [mul_neg, ← sub_eq_add_neg] using ha (-x) ((commutant a).neg_mem hx)
  · simpa only [mul_neg, sub_neg_eq_add] using h (-x) ((commutant a).neg_mem hx)

/-- Left-multiplied characterization of `Ring.IsQuasinilpotent`: `IsQuasinilpotent a` iff
`1 + x * a` is a unit for every `x ∈ commutant a`. -/
theorem isQuasinilpotent_iff_mul_left {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 + x * a) :=
  isQuasinilpotent_iff.trans <| forall₂_congr fun _ hx ↦ by rw [mem_commutant_iff.mp hx]

variable (R) in
/-- The set `{a : R | IsQuasinilpotent a}` of all quasinilpotent elements of `R`. -/
@[expose] def quasinilpotentSet : Set R :=
  {a : R | IsQuasinilpotent a}

variable (R) in
/-- Definitional unfolding of `Ring.quasinilpotentSet`. -/
theorem quasinilpotentSet_def :
    quasinilpotentSet R = {a : R | IsQuasinilpotent a} :=
  rfl

/-- Membership characterization of `Ring.quasinilpotentSet`. -/
@[simp, grind =]
theorem mem_quasinilpotentSet_iff {a : R} :
    a ∈ quasinilpotentSet R ↔ IsQuasinilpotent a :=
  Iff.rfl

/-- Every nilpotent element of a ring `R` is quasinilpotent. -/
theorem isQuasinilpotent_of_isNilpotent {a : R} (ha : IsNilpotent a) :
    IsQuasinilpotent a := by
  refine isQuasinilpotent_iff.mpr fun x hx ↦ ?_
  rcases ha with ⟨m, hm⟩
  have hnil : IsNilpotent (a * x) :=
    ⟨m, by rw [(mem_commutant_iff_commute.mp hx).mul_pow, hm, zero_mul]⟩
  exact hnil.isUnit_one_add

/-- Every element of the Jacobson radical `Ring.jacobson R` is quasinilpotent. -/
theorem isQuasinilpotent_of_mem_jacobson {a : R} (ha : a ∈ Ring.jacobson R) :
    IsQuasinilpotent a :=
  isQuasinilpotent_iff.mpr fun x _ ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp ha x

/-- Whenever all units of `R` are central (`∀ u : R, IsUnit u → u ∈ Subring.center R`), every
quasinilpotent element of `R` lies in `deltaRadical R`. -/
theorem mem_deltaRadical_of_isQuasinilpotent_of_units_le_center
    (hU : ∀ u : R, IsUnit u → u ∈ Subring.center R) {a : R} (ha : IsQuasinilpotent a) :
    a ∈ deltaRadical R :=
  mem_deltaRadical_iff_forall_isUnit_one_add_mul_right.mpr fun u hu ↦
    isQuasinilpotent_iff.mp ha u
      (doubleCommutant_le_commutant a (center_le_doubleCommutant a (hU u hu)))

/-- Set-level inclusion `quasinilpotentSet R ⊆ deltaRadical R` when every unit of `R` lies in the
center `Subring.center R`. -/
theorem quasinilpotentSet_subset_deltaRadical_of_units_le_center
    (hU : ∀ u : R, IsUnit u → u ∈ Subring.center R) :
    quasinilpotentSet R ⊆ (deltaRadical R : Set R) :=
  fun _ ha ↦ mem_deltaRadical_of_isQuasinilpotent_of_units_le_center hU ha

end CommutantAndQuasinilpotent

/-! ### 3. Clean, $\Delta$-Clean, Uniquely Clean, and Quasipolar Hierarchy Definitions -/

section CleanQuasipolarDefs

variable {R : Type*} [Ring R]

/-- An element `a` of a ring `R` is *$J$-clean* if `a = e + j` for some idempotent `e : R` and
`j ∈ Ring.jacobson R`. -/
@[expose] def IsJCleanElem (a : R) : Prop :=
  ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j

/-- Definitional equality for `Ring.IsJCleanElem`. -/
theorem isJCleanElem_def (a : R) :
    IsJCleanElem a = (∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j) := rfl

/-- Unfolding equivalence for `Ring.IsJCleanElem`. -/
@[grind =] theorem isJCleanElem_iff {a : R} :
    IsJCleanElem a ↔ ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j := Iff.rfl

variable (R) in
/-- A ring `R` is *$J$-clean* if every element of `R` is $J$-clean. -/
class IsJCleanRing : Prop where
  /-- Every element of `R` decomposes as an idempotent plus an element of `Ring.jacobson R`. -/
  isJCleanElem : ∀ a : R, IsJCleanElem a

/-- Characterization of `Ring.IsJCleanRing`. -/
@[grind =] theorem isJCleanRing_iff : IsJCleanRing R ↔ ∀ a : R, IsJCleanElem a :=
  ⟨fun h ↦ h.isJCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element `a` of a ring `R` is *strongly $J$-clean* if `a = e + j` for some commuting
idempotent `e : R` and `j ∈ Ring.jacobson R`. -/
@[expose] def IsStronglyJCleanElem (a : R) : Prop :=
  ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ Commute e j ∧ a = e + j

/-- Definitional equality for `Ring.IsStronglyJCleanElem`. -/
theorem isStronglyJCleanElem_def (a : R) :
    IsStronglyJCleanElem a =
      (∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ Commute e j ∧ a = e + j) := rfl

/-- Unfolding equivalence for `Ring.IsStronglyJCleanElem`. -/
@[grind =] theorem isStronglyJCleanElem_iff {a : R} :
    IsStronglyJCleanElem a ↔
      ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ Commute e j ∧ a = e + j := Iff.rfl

variable (R) in
/-- A ring `R` is *strongly $J$-clean* if every element of `R` is strongly $J$-clean. -/
class IsStronglyJCleanRing : Prop where
  /-- Every element of `R` decomposes as a commuting idempotent plus an element of
  `Ring.jacobson R`. -/
  isStronglyJCleanElem : ∀ a : R, IsStronglyJCleanElem a

/-- Characterization of `Ring.IsStronglyJCleanRing`. -/
@[grind =] theorem isStronglyJCleanRing_iff :
    IsStronglyJCleanRing R ↔ ∀ a : R, IsStronglyJCleanElem a :=
        ⟨fun h ↦ h.isStronglyJCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element `a` of a ring `R` is *$\Delta$-clean* if `a = e + d` for some idempotent `e : R` and
`d ∈ deltaRadical R`. -/
@[expose] def IsDeltaCleanElem (a : R) : Prop :=
  ∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ a = e + d

/-- Definitional equality for `Ring.IsDeltaCleanElem`. -/
theorem isDeltaCleanElem_def (a : R) :
    IsDeltaCleanElem a = (∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ a = e + d) := rfl

/-- Unfolding equivalence for `Ring.IsDeltaCleanElem`. -/
@[grind =] theorem isDeltaCleanElem_iff {a : R} :
    IsDeltaCleanElem a ↔ ∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ a = e + d := Iff.rfl

variable (R) in
/-- A ring `R` is *$\Delta$-clean* if every element of `R` is $\Delta$-clean. -/
class IsDeltaCleanRing : Prop where
  /-- Every element of `R` decomposes as an idempotent plus an element of `deltaRadical R`. -/
  isDeltaCleanElem : ∀ a : R, IsDeltaCleanElem a

/-- Characterization of `Ring.IsDeltaCleanRing`. -/
@[grind =] theorem isDeltaCleanRing_iff : IsDeltaCleanRing R ↔ ∀ a : R, IsDeltaCleanElem a :=
  ⟨fun h ↦ h.isDeltaCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element `a` of a ring `R` is *strongly $\Delta$-clean* if `a = e + d` for some commuting
idempotent `e : R` and `d ∈ deltaRadical R`. -/
@[expose] def IsStronglyDeltaCleanElem (a : R) : Prop :=
  ∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ Commute e d ∧ a = e + d

/-- Definitional equality for `Ring.IsStronglyDeltaCleanElem`. -/
theorem isStronglyDeltaCleanElem_def (a : R) :
    IsStronglyDeltaCleanElem a =
      (∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ Commute e d ∧ a = e + d) := rfl

/-- Unfolding equivalence for `Ring.IsStronglyDeltaCleanElem`. -/
@[grind =] theorem isStronglyDeltaCleanElem_iff {a : R} :
    IsStronglyDeltaCleanElem a ↔
      ∃ e d : R, IsIdempotentElem e ∧ d ∈ deltaRadical R ∧ Commute e d ∧ a = e + d := Iff.rfl

variable (R) in
/-- A ring `R` is *strongly $\Delta$-clean* if every element of `R` is strongly $\Delta$-clean. -/
class IsStronglyDeltaCleanRing : Prop where
  /-- Every element of `R` decomposes as a commuting idempotent plus an element of
  `deltaRadical R`. -/
  isStronglyDeltaCleanElem : ∀ a : R, IsStronglyDeltaCleanElem a

/-- Characterization of `Ring.IsStronglyDeltaCleanRing`. -/
@[grind =] theorem isStronglyDeltaCleanRing_iff :
    IsStronglyDeltaCleanRing R ↔ ∀ a : R, IsStronglyDeltaCleanElem a :=
        ⟨fun h ↦ h.isStronglyDeltaCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element `a` of a ring `R` is *uniquely clean* (Nicholson–Zhou) if there exists a unique
idempotent `e : R` such that `a - e` is a unit of `R`. Canonical alias for
`Ring.IsUniquelyCleanElem`. -/
abbrev IsUniqueCleanElem (a : R) : Prop := _root_.Ring.IsUniquelyCleanElem a

/-- Definitional equality for `PaperLib.Ring.IsUniqueCleanElem`. -/
theorem isUniqueCleanElem_def (a : R) :
    IsUniqueCleanElem a = (∃! e : R, IsIdempotentElem e ∧ IsUnit (a - e)) :=
  _root_.Ring.isUniquelyCleanElem_def a

/-- Unfolding equivalence for `PaperLib.Ring.IsUniqueCleanElem`. -/
@[grind =] theorem isUniqueCleanElem_iff {a : R} :
    IsUniqueCleanElem a ↔ ∃! e : R, IsIdempotentElem e ∧ IsUnit (a - e) :=
  _root_.Ring.isUniquelyCleanElem_iff

variable (R) in
/-- A ring `R` is *uniquely clean* (Nicholson–Zhou) if every element of `R` is uniquely clean.
Canonical alias for `Ring.IsUniquelyCleanRing`. -/
abbrev IsUniqueCleanRing : Prop := _root_.Ring.IsUniquelyCleanRing R

/-- Every element `a : R` of a uniquely clean ring admits a unique idempotent `e : R` with
`IsUnit (a - e)`. -/
theorem IsUniqueCleanRing.isUniqueCleanElem [IsUniqueCleanRing R] (a : R) :
    IsUniqueCleanElem a :=
  _root_.Ring.IsUniquelyCleanRing.isUniquelyCleanElem a

/-- Characterization of `PaperLib.Ring.IsUniqueCleanRing`. -/
@[grind =] theorem isUniqueCleanRing_iff :
    IsUniqueCleanRing R ↔ ∀ a : R, IsUniqueCleanElem a :=
  _root_.Ring.isUniquelyCleanRing_iff

/-- An element `a` of a ring `R` is *uniquely $\Delta$-clean* if there exists a unique idempotent
`e : R` such that `a - e ∈ deltaRadical R`. -/
@[expose] def IsUniquelyDeltaCleanElem (a : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ a - e ∈ deltaRadical R

/-- Definitional equality for `Ring.IsUniquelyDeltaCleanElem`. -/
theorem isUniquelyDeltaCleanElem_def (a : R) :
    IsUniquelyDeltaCleanElem a = (∃! e : R, IsIdempotentElem e ∧ a - e ∈ deltaRadical R) := rfl

/-- Unfolding equivalence for `Ring.IsUniquelyDeltaCleanElem`. -/
@[grind =] theorem isUniquelyDeltaCleanElem_iff {a : R} :
    IsUniquelyDeltaCleanElem a ↔ ∃! e : R, IsIdempotentElem e ∧ a - e ∈ deltaRadical R := Iff.rfl

variable (R) in
/-- A ring `R` is *uniquely $\Delta$-clean* if every element of `R` is uniquely $\Delta$-clean. -/
class IsUniquelyDeltaCleanRing : Prop where
  /-- Every element `a : R` admits a unique idempotent `e : R` with `a - e ∈ deltaRadical R`. -/
  isUniquelyDeltaCleanElem : ∀ a : R, IsUniquelyDeltaCleanElem a

/-- Characterization of `Ring.IsUniquelyDeltaCleanRing`. -/
@[grind =] theorem isUniquelyDeltaCleanRing_iff :
    IsUniquelyDeltaCleanRing R ↔ ∀ a : R, IsUniquelyDeltaCleanElem a :=
        ⟨fun h ↦ h.isUniquelyDeltaCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element `p : R` is a *$J$-spectral idempotent* of `a : R` if `p` is an idempotent in
`doubleCommutant a` satisfying `a + p ∈ Ring.jacobson R`. -/
@[expose] def IsJSpectralIdempotent (a p : R) : Prop :=
  IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ Ring.jacobson R

/-- Definitional equality for `Ring.IsJSpectralIdempotent`. -/
theorem isJSpectralIdempotent_def (a p : R) :
    IsJSpectralIdempotent a p =
      (IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ Ring.jacobson R) := rfl

/-- Unfolding equivalence for `Ring.IsJSpectralIdempotent`. -/
@[grind =] theorem isJSpectralIdempotent_iff {a p : R} :
    IsJSpectralIdempotent a p ↔
      IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ Ring.jacobson R := Iff.rfl

/-- An element `a` of a ring `R` is *$J$-quasipolar* (Cui–Chen) if `a` admits a $J$-spectral
idempotent `p : R`. -/
@[expose] def IsJQuasipolarElem (a : R) : Prop := ∃ p : R, IsJSpectralIdempotent a p

/-- Definitional equality for `Ring.IsJQuasipolarElem`. -/
theorem isJQuasipolarElem_def (a : R) :
    IsJQuasipolarElem a = (∃ p : R, IsJSpectralIdempotent a p) := rfl

/-- Unfolding equivalence for `Ring.IsJQuasipolarElem`. -/
@[grind =] theorem isJQuasipolarElem_iff {a : R} :
    IsJQuasipolarElem a ↔ ∃ p : R, IsJSpectralIdempotent a p := Iff.rfl

variable (R) in
/-- A ring `R` is *$J$-quasipolar* if every element of `R` is $J$-quasipolar. -/
class IsJQuasipolarRing : Prop where
  /-- Every element `a : R` admits a $J$-spectral idempotent. -/
  isJQuasipolarElem : ∀ a : R, IsJQuasipolarElem a

/-- Characterization of `Ring.IsJQuasipolarRing`. -/
@[grind =] theorem isJQuasipolarRing_iff : IsJQuasipolarRing R ↔ ∀ a : R, IsJQuasipolarElem a :=
  ⟨fun h ↦ h.isJQuasipolarElem, fun h ↦ ⟨h⟩⟩

/-- An element `p : R` is a *$\Delta$-spectral idempotent* of `a : R` if `p` is an idempotent in
`doubleCommutant a` satisfying `a + p ∈ deltaRadical R`. -/
@[expose] def IsDeltaSpectralIdempotent (a p : R) : Prop :=
  IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ deltaRadical R

/-- Definitional equality for `Ring.IsDeltaSpectralIdempotent`. -/
theorem isDeltaSpectralIdempotent_def (a p : R) :
    IsDeltaSpectralIdempotent a p =
      (IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ deltaRadical R) := rfl

/-- Unfolding equivalence for `Ring.IsDeltaSpectralIdempotent`. -/
@[grind =] theorem isDeltaSpectralIdempotent_iff {a p : R} :
    IsDeltaSpectralIdempotent a p ↔
      IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ deltaRadical R := Iff.rfl

/-- An element `a` of a ring `R` is *$\Delta$-quasipolar* if `a` admits a $\Delta$-spectral
idempotent `p : R`. -/
@[expose] def IsDeltaQuasipolarElem (a : R) : Prop := ∃ p : R, IsDeltaSpectralIdempotent a p

/-- Definitional equality for `Ring.IsDeltaQuasipolarElem`. -/
theorem isDeltaQuasipolarElem_def (a : R) :
    IsDeltaQuasipolarElem a = (∃ p : R, IsDeltaSpectralIdempotent a p) := rfl

/-- Unfolding equivalence for `Ring.IsDeltaQuasipolarElem`. -/
@[grind =] theorem isDeltaQuasipolarElem_iff {a : R} :
    IsDeltaQuasipolarElem a ↔ ∃ p : R, IsDeltaSpectralIdempotent a p := Iff.rfl

variable (R) in
/-- A ring `R` is *$\Delta$-quasipolar* if every element of `R` is $\Delta$-quasipolar. -/
class IsDeltaQuasipolarRing : Prop where
  /-- Every element `a : R` admits a $\Delta$-spectral idempotent. -/
  isDeltaQuasipolarElem : ∀ a : R, IsDeltaQuasipolarElem a

/-- Characterization of `Ring.IsDeltaQuasipolarRing`. -/
@[grind =] theorem isDeltaQuasipolarRing_iff :
    IsDeltaQuasipolarRing R ↔ ∀ a : R, IsDeltaQuasipolarElem a :=
        ⟨fun h ↦ h.isDeltaQuasipolarElem, fun h ↦ ⟨h⟩⟩

/-- An element `p : R` is a *spectral idempotent* of `a : R` (Koliha–Patrício) if `p` is an
idempotent in `doubleCommutant a` satisfying `IsUnit (a + p)` and `IsQuasinilpotent (a * p)`. -/
@[expose] def IsSpectralIdempotent (a p : R) : Prop :=
  IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ IsUnit (a + p) ∧ IsQuasinilpotent (a * p)

/-- Definitional equality for `Ring.IsSpectralIdempotent`. -/
theorem isSpectralIdempotent_def (a p : R) :
    IsSpectralIdempotent a p =
      (IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ IsUnit (a + p) ∧ IsQuasinilpotent (a * p)) :=
  rfl

/-- Unfolding equivalence for `Ring.IsSpectralIdempotent`. -/
@[grind =] theorem isSpectralIdempotent_iff {a p : R} :
    IsSpectralIdempotent a p ↔
      IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ IsUnit (a + p) ∧ IsQuasinilpotent (a * p) :=
  Iff.rfl

/-- An element `a` of a ring `R` is *quasipolar* (Ying–Chen) if `a` admits a spectral idempotent
`p : R`. -/
@[expose] def IsQuasipolarElem (a : R) : Prop := ∃ p : R, IsSpectralIdempotent a p

/-- Definitional equality for `Ring.IsQuasipolarElem`. -/
theorem isQuasipolarElem_def (a : R) :
    IsQuasipolarElem a = (∃ p : R, IsSpectralIdempotent a p) := rfl

/-- Unfolding equivalence for `Ring.IsQuasipolarElem`. -/
@[grind =] theorem isQuasipolarElem_iff {a : R} :
    IsQuasipolarElem a ↔ ∃ p : R, IsSpectralIdempotent a p := Iff.rfl

variable (R) in
/-- A ring `R` is *quasipolar* (Ying–Chen) if every element of `R` is quasipolar. -/
class IsQuasipolarRing : Prop where
  /-- Every element `a : R` admits a spectral idempotent. -/
  isQuasipolarElem : ∀ a : R, IsQuasipolarElem a

/-- Characterization of `Ring.IsQuasipolarRing`. -/
@[grind =] theorem isQuasipolarRing_iff : IsQuasipolarRing R ↔ ∀ a : R, IsQuasipolarElem a :=
  ⟨fun h ↦ h.isQuasipolarElem, fun h ↦ ⟨h⟩⟩

end CleanQuasipolarDefs

end Ring

end PaperLib
