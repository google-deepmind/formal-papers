module

public import PaperLib.RingTheory.Jacobson.Quotient
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import PaperLib.RingTheory.PowerSeries.Jacobson
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.LocalRing.Residue

/-!
# The Δ-Subring `Ring.deltaSubring` and ΔU-Rings

Following Leroy–Matczuk (2019) and Karabacak–Koşan–Quynh–Tai (2021), for an associative unital
ring `R` (not assumed commutative), the Δ-subring `Ring.deltaSubring R` (`Δ(R)`) consists of those
elements `x : R` such that `x + u` is a unit for every unit `u : R`. It is a proper non-unital
subring of `R` (when `Nontrivial R`) containing the Jacobson radical `Ring.jacobson R`, closed
under left and right multiplication by units, and containing no nonzero idempotents. A ring `R` is
a ΔU-ring (`Ring.IsDeltaURing R`) if `u - 1 ∈ Ring.deltaSubring R` for every unit `u : R`,
equivalently `1 + Δ(R) = U(R)` or `U(R) + U(R) = Δ(R)`.

## Main declarations

* `Ideal.toNonUnitalSubring`: canonical coercion of a left ideal `I : Ideal R` to
  `NonUnitalSubring R`, with `Ideal.mem_toNonUnitalSubring`, `Ideal.coe_toNonUnitalSubring`, and
  `Ideal.toAddSubgroup_toNonUnitalSubring`.
* `Ring.deltaSubring`, `Ring.deltaSubring_def`, `Ring.mem_deltaSubring_iff`,
  `Ring.mem_deltaSubring_iff_isUnit_one_sub_mul_left`,
  `Ring.mem_deltaSubring_iff_isUnit_one_sub_mul_right`,
  `Ring.mem_deltaSubring_iff_isUnit_one_add_mul_left`,
  `Ring.mem_deltaSubring_iff_isUnit_one_add_mul_right`,
  `Ring.isUnit_add_of_mem_deltaSubring`, `Ring.isUnit_one_add_of_mem_deltaSubring`,
  `Ring.isUnit_one_sub_of_mem_deltaSubring`,
  `Ring.mul_mem_deltaSubring_of_isUnit_left`,
  `Ring.mul_mem_deltaSubring_of_isUnit_right`: definition and elementwise characterizations of
  `Ring.deltaSubring R` as a `NonUnitalSubring R`.
* `Ring.mem_deltaSubring_of_mem_jacobson`, `Ring.jacobson_le_deltaSubring`,
  `Ring.jacobson_toAddSubgroup_le_deltaSubring`,
  `Ring.deltaSubring_eq_jacobson_iff_left_ideal`,
  `Ring.deltaSubring_eq_jacobson_iff_right_ideal`,
  `Ring.deltaSubring_eq_jacobson_iff_two_sided_ideal`,
  `IsIdempotentElem.eq_zero_of_mem_deltaSubring`, `Ring.not_isUnit_of_mem_deltaSubring`,
  `Ring.one_notMem_deltaSubring`, `Ring.deltaSubring_lt_top`: comparison with `Ring.jacobson`,
  ideal characterizations, idempotent vanishing, and non-unitality.
* `RingEquiv.mem_deltaSubring_iff`, `Ring.op_mem_deltaSubring_mulOpposite_iff`,
  `Ring.mem_deltaSubring_mulOpposite_iff`, `Prod.mem_deltaSubring_iff`,
  `Pi.mem_deltaSubring_iff`, `Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom`,
  `Ring.mem_deltaSubring_quotient_mk_iff_of_le_jacobson`,
  `Ring.mem_deltaSubring_quotient_jacobson_iff`,
  `IsIdempotentElem.mem_deltaSubring_corner_of_coe_mem`,
  `Ring.isLocalRing_iff_forall_isUnit_or_mem_deltaSubring`,
  `Ring.deltaSubring_eq_jacobson_of_isLocalRing`, `PowerSeries.mem_deltaSubring_iff`:
  isomorphism, opposite, product, surjective local homomorphism, quotient, corner, formal power
  series, and local-ring characterizations.
* `Ring.IsDeltaURing`, `Ring.isDeltaURing_def`, `Ring.isDeltaURing_iff`,
  `Ring.isDeltaURing_iff_forall_unit_add_unit_mem`,
  `Ring.exists_isUnit_add_of_mem_deltaSubring`, `Ring.deltaSubring_eq_set_add_units`,
  `Ring.isUnit_iff_sub_one_mem_deltaSubring`,
  `Ring.isDeltaURing_iff_of_surjective_of_isLocalHom`,
  `Ring.isDeltaURing_quotient_iff_of_le_jacobson`, `RingEquiv.isDeltaURing_iff`,
  `Prod.isDeltaURing_iff`, `Pi.isDeltaURing_iff`, `Ring.isDeltaURing_mulOpposite_iff`,
  `PowerSeries.isDeltaURing_iff`: ΔU-rings and their permanence properties.
* `Int.deltaSubring_eq_bot`, `Polynomial.C_powerSeries_X_mem_deltaSubring`,
  `Polynomial.C_powerSeries_X_notMem_jacobson`,
  `Polynomial.X_mul_C_powerSeries_X_notMem_deltaSubring`,
  `Polynomial.jacobson_lt_deltaSubring_powerSeries_rat`,
  `Polynomial.jacobson_toAddSubgroup_lt_deltaSubring_powerSeries_rat`,
  `Polynomial.not_forall_mul_mem_deltaSubring_left_powerSeries_rat`,
  `Polynomial.not_forall_mul_mem_deltaSubring_right_powerSeries_rat`,
  `ZMod.isDeltaURing_two`, `ZMod.isDeltaURing_four`, `ZMod.not_isDeltaURing_three`,
  `Int.not_isDeltaURing`: nontrivial positive and negative witnesses, including strict
  separation `J(ℚ⟦X⟧[Y]) < Δ(ℚ⟦X⟧[Y])`.

## References

* Arash Javan, Ahmad Moussavi, Peter Danchev, *Generalizing Semi-$n$-Potent Rings*,
  arXiv:2501.14632 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Coercing a left ideal to a non-unital subring -/

namespace Ideal

section NonUnitalSubring

variable {R : Type*} [Ring R]

/-- View a left ideal `I : Ideal R` as a `NonUnitalSubring R`. -/
def toNonUnitalSubring (I : Ideal R) : NonUnitalSubring R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  neg_mem' := I.neg_mem
  mul_mem' _ hb := I.mul_mem_left _ hb

/-- Definitional carrier-set equation for `Ideal.toNonUnitalSubring`. -/
theorem toNonUnitalSubring_def (I : Ideal R) :
    (I.toNonUnitalSubring : Set R) = I :=
  rfl

/-- Membership in `I.toNonUnitalSubring` coincides with membership in `I`. -/
@[simp, grind =]
theorem mem_toNonUnitalSubring {I : Ideal R} {x : R} :
    x ∈ I.toNonUnitalSubring ↔ x ∈ I :=
  Iff.rfl

/-- Coercion of `I.toNonUnitalSubring` to `Set R` equals `(I : Set R)`. -/
@[simp]
theorem coe_toNonUnitalSubring (I : Ideal R) :
    (I.toNonUnitalSubring : Set R) = I :=
  rfl

/-- The underlying additive subgroup of `I.toNonUnitalSubring` equals `I.toAddSubgroup`. -/
@[simp]
theorem toAddSubgroup_toNonUnitalSubring (I : Ideal R) :
    I.toNonUnitalSubring.toAddSubgroup = I.toAddSubgroup :=
  rfl

/-- `Ideal.toNonUnitalSubring` is injective. -/
theorem toNonUnitalSubring_injective :
    Function.Injective (toNonUnitalSubring (R := R)) := fun I J h ↦ by
  ext x
  exact SetLike.ext_iff.mp h x

/-- Two left ideals have equal `toNonUnitalSubring` images if and only if they are equal. -/
@[simp]
theorem toNonUnitalSubring_inj {I J : Ideal R} :
    I.toNonUnitalSubring = J.toNonUnitalSubring ↔ I = J :=
  toNonUnitalSubring_injective.eq_iff

/-- Inclusion of `toNonUnitalSubring` images is equivalent to inclusion of left ideals. -/
@[simp]
theorem toNonUnitalSubring_le_iff {I J : Ideal R} :
    I.toNonUnitalSubring ≤ J.toNonUnitalSubring ↔ I ≤ J :=
  ⟨fun h _ hx ↦ mem_toNonUnitalSubring.mp (h (mem_toNonUnitalSubring.mpr hx)),
   fun h _ hx ↦ mem_toNonUnitalSubring.mpr (h (mem_toNonUnitalSubring.mp hx))⟩

end NonUnitalSubring

end Ideal

/-! ### Definition and elementary properties of `Ring.deltaSubring` -/

namespace Ring

section DeltaSubringDef

variable {R : Type*} [Ring R]

private lemma mul_delta_mem_left_aux {u x : R} (hu : IsUnit u)
    (hx : ∀ v : R, IsUnit v → IsUnit (x + v)) :
    ∀ v : R, IsUnit v → IsUnit (u * x + v) := by
  intro v hv
  obtain ⟨u₀, rfl⟩ := hu
  have hsum : IsUnit (x + ↑u₀⁻¹ * v) := hx (↑u₀⁻¹ * v) (u₀⁻¹.isUnit.mul hv)
  have hmul : ↑u₀ * (x + ↑u₀⁻¹ * v) = ↑u₀ * x + v := by
    rw [mul_add, ← mul_assoc, u₀.mul_inv, one_mul]
  exact hmul ▸ u₀.isUnit.mul hsum

private lemma mul_delta_mem_right_aux {x u : R}
    (hx : ∀ v : R, IsUnit v → IsUnit (x + v)) (hu : IsUnit u) :
    ∀ v : R, IsUnit v → IsUnit (x * u + v) := by
  intro v hv
  obtain ⟨u₀, rfl⟩ := hu
  have hsum : IsUnit (x + v * ↑u₀⁻¹) := hx (v * ↑u₀⁻¹) (hv.mul u₀⁻¹.isUnit)
  have hmul : (x + v * ↑u₀⁻¹) * ↑u₀ = x * ↑u₀ + v := by
    rw [add_mul, mul_assoc, u₀.inv_mul, mul_one]
  exact hmul ▸ hsum.mul u₀.isUnit

variable (R) in
/-- Over an arbitrary associative unital ring `R`, the Δ-subring `Ring.deltaSubring R` (`Δ(R)`)
is the non-unital subring `{x : R | ∀ u : R, IsUnit u → IsUnit (x + u)}` (Leroy–Matczuk). -/
def deltaSubring : NonUnitalSubring R where
  carrier := {x : R | ∀ u : R, IsUnit u → IsUnit (x + u)}
  zero_mem' u hu := by simpa only [zero_add] using hu
  add_mem' hx hy u hu := by
    rw [add_assoc]
    exact hx ( _ ) (hy u hu)
  neg_mem' hx u hu := by
    have hneg : IsUnit (-(_ + -u)) := (hx (-u) hu.neg).neg
    simpa [neg_add_rev, add_comm] using hneg
  mul_mem' {x y} hx hy := by
    have hx1 : IsUnit (x + 1) := hx 1 isUnit_one
    have hm1 : IsUnit (-1 : R) := isUnit_one.neg
    have h1 := mul_delta_mem_left_aux hx1 hy
    have h2 := mul_delta_mem_left_aux hm1 hy
    intro u hu
    have hsum : ((x + 1) * y + (-1) * y) + u = x * y + u := by
      have hid : (x + 1) * y + (-1) * y = x * y := by noncomm_ring
      rw [hid]
    rw [← hsum, add_assoc]
    exact h1 _ (h2 u hu)

variable (R) in
/-- Carrier-set characterization of `Ring.deltaSubring R`. -/
theorem deltaSubring_def :
    (deltaSubring R : Set R) = {x : R | ∀ u : R, IsUnit u → IsUnit (x + u)} :=
  rfl

/-- An element `x : R` lies in `Ring.deltaSubring R` if and only if `x + u` is a unit for every
unit `u : R`. -/
@[grind =]
theorem mem_deltaSubring_iff {x : R} :
    x ∈ deltaSubring R ↔ ∀ u : R, IsUnit u → IsUnit (x + u) :=
  Iff.rfl

/-- If `x ∈ Ring.deltaSubring R` and `u` is a unit, then `x + u` is a unit. -/
theorem isUnit_add_of_mem_deltaSubring {x u : R} (hx : x ∈ deltaSubring R) (hu : IsUnit u) :
    IsUnit (x + u) :=
  hx u hu

/-- If `x ∈ Ring.deltaSubring R`, then `1 + x` is a unit. -/
theorem isUnit_one_add_of_mem_deltaSubring {x : R} (hx : x ∈ deltaSubring R) :
    IsUnit (1 + x) :=
  add_comm x 1 ▸ hx 1 isUnit_one

/-- If `x ∈ Ring.deltaSubring R`, then `1 - x` is a unit. -/
theorem isUnit_one_sub_of_mem_deltaSubring {x : R} (hx : x ∈ deltaSubring R) :
    IsUnit (1 - x) := by
  have hneg : -x ∈ deltaSubring R := (deltaSubring R).neg_mem hx
  simpa [sub_eq_add_neg, add_comm] using hneg 1 isUnit_one

/-- `Ring.deltaSubring R` is closed under left multiplication by units of `R`. -/
theorem mul_mem_deltaSubring_of_isUnit_left {u x : R} (hu : IsUnit u)
    (hx : x ∈ deltaSubring R) : u * x ∈ deltaSubring R :=
  mul_delta_mem_left_aux hu hx

/-- `Ring.deltaSubring R` is closed under right multiplication by units of `R`. -/
theorem mul_mem_deltaSubring_of_isUnit_right {x u : R} (hx : x ∈ deltaSubring R)
    (hu : IsUnit u) : x * u ∈ deltaSubring R :=
  mul_delta_mem_right_aux hx hu

/-- `x ∈ Ring.deltaSubring R` if and only if `1 - u * x` is a unit for every unit `u : R`. -/
theorem mem_deltaSubring_iff_isUnit_one_sub_mul_left {x : R} :
    x ∈ deltaSubring R ↔ ∀ u : R, IsUnit u → IsUnit (1 - u * x) := by
  refine ⟨fun hx u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hxu : -(u * x) ∈ deltaSubring R := (deltaSubring R).neg_mem
      (mul_mem_deltaSubring_of_isUnit_left hu hx)
    simpa [sub_eq_add_neg] using isUnit_one_add_of_mem_deltaSubring hxu
  · obtain ⟨u₀, rfl⟩ := hu
    have h1 := h (-(↑u₀⁻¹ : R)) u₀⁻¹.isUnit.neg
    have heq : ↑u₀ * (1 - -(↑u₀⁻¹ : R) * x) = x + ↑u₀ := by
      rw [neg_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, u₀.mul_inv, one_mul, add_comm]
    exact heq ▸ u₀.isUnit.mul h1

/-- `x ∈ Ring.deltaSubring R` if and only if `1 - x * u` is a unit for every unit `u : R`. -/
theorem mem_deltaSubring_iff_isUnit_one_sub_mul_right {x : R} :
    x ∈ deltaSubring R ↔ ∀ u : R, IsUnit u → IsUnit (1 - x * u) :=
  mem_deltaSubring_iff_isUnit_one_sub_mul_left.trans <|
    forall₂_congr fun _ _ ↦ TauCeti.isUnit_one_sub_mul_comm

/-- `x ∈ Ring.deltaSubring R` if and only if `1 + u * x` is a unit for every unit `u : R`. -/
theorem mem_deltaSubring_iff_isUnit_one_add_mul_left {x : R} :
    x ∈ deltaSubring R ↔ ∀ u : R, IsUnit u → IsUnit (1 + u * x) := by
  rw [mem_deltaSubring_iff_isUnit_one_sub_mul_left]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · simpa [neg_mul, sub_neg_eq_add] using h (-u) hu.neg
  · rw [sub_eq_add_neg, ← neg_mul]
    exact h (-u) hu.neg

/-- `x ∈ Ring.deltaSubring R` if and only if `1 + x * u` is a unit for every unit `u : R`. -/
theorem mem_deltaSubring_iff_isUnit_one_add_mul_right {x : R} :
    x ∈ deltaSubring R ↔ ∀ u : R, IsUnit u → IsUnit (1 + x * u) :=
  mem_deltaSubring_iff_isUnit_one_add_mul_left.trans <|
    forall₂_congr fun _ _ ↦ TauCeti.isUnit_one_add_mul_comm

end DeltaSubringDef

/-! ### Comparison with `Ring.jacobson` and idempotents -/

section JacobsonComparison

variable {R : Type*} [Ring R]

/-- Every element of `Ring.jacobson R` belongs to `Ring.deltaSubring R`. -/
theorem mem_deltaSubring_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) :
    x ∈ deltaSubring R :=
  mem_deltaSubring_iff_isUnit_one_add_mul_left.mpr fun u _ ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx u

/-- The Jacobson radical `Ring.jacobson R` (viewed as a non-unital subring) is contained in
`Ring.deltaSubring R`. -/
theorem jacobson_le_deltaSubring :
    (Ring.jacobson R).toNonUnitalSubring ≤ deltaSubring R :=
  fun _ hx ↦ mem_deltaSubring_of_mem_jacobson (Ideal.mem_toNonUnitalSubring.mp hx)

/-- The additive subgroup `(Ring.jacobson R).toAddSubgroup` is contained in
`(Ring.deltaSubring R).toAddSubgroup`. -/
theorem jacobson_toAddSubgroup_le_deltaSubring :
    (Ring.jacobson R).toAddSubgroup ≤ (deltaSubring R).toAddSubgroup :=
  jacobson_le_deltaSubring

/-- `Ring.deltaSubring R` is closed under arbitrary left multiplication by elements of `R` if and
only if `Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring`. -/
theorem deltaSubring_eq_jacobson_iff_left_ideal :
    (∀ r : R, ∀ x ∈ deltaSubring R, r * x ∈ deltaSubring R) ↔
      deltaSubring R = (Ring.jacobson R).toNonUnitalSubring := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) jacobson_le_deltaSubring, fun heq r x hx ↦ ?_⟩
  · rw [Ideal.mem_toNonUnitalSubring, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    exact isUnit_one_add_of_mem_deltaSubring (h y x hx)
  · rw [heq, Ideal.mem_toNonUnitalSubring] at hx ⊢
    exact (Ring.jacobson R).mul_mem_left r hx

/-- `Ring.deltaSubring R` is closed under arbitrary right multiplication by elements of `R` if and
only if `Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring`. -/
theorem deltaSubring_eq_jacobson_iff_right_ideal :
    (∀ r : R, ∀ x ∈ deltaSubring R, x * r ∈ deltaSubring R) ↔
      deltaSubring R = (Ring.jacobson R).toNonUnitalSubring := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) jacobson_le_deltaSubring, fun heq r x hx ↦ ?_⟩
  · rw [Ideal.mem_toNonUnitalSubring, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    exact isUnit_one_add_of_mem_deltaSubring (h y x hx)
  · rw [heq, Ideal.mem_toNonUnitalSubring] at hx ⊢
    exact Ideal.mul_mem_right r (Ring.jacobson R) hx

/-- `Ring.deltaSubring R` is closed under both left and right multiplication by all elements of `R`
if and only if `Ring.deltaSubring R = (Ring.jacobson R).toNonUnitalSubring`. -/
theorem deltaSubring_eq_jacobson_iff_two_sided_ideal :
    (∀ r : R, ∀ x ∈ deltaSubring R, r * x ∈ deltaSubring R ∧ x * r ∈ deltaSubring R) ↔
      deltaSubring R = (Ring.jacobson R).toNonUnitalSubring :=
  ⟨fun h ↦ deltaSubring_eq_jacobson_iff_left_ideal.mp fun r x hx ↦ (h r x hx).1,
   fun heq r x hx ↦
     ⟨deltaSubring_eq_jacobson_iff_left_ideal.mpr heq r x hx,
      deltaSubring_eq_jacobson_iff_right_ideal.mpr heq r x hx⟩⟩

/-- Any idempotent element belonging to `Ring.deltaSubring R` equals `0`. -/
theorem _root_.IsIdempotentElem.eq_zero_of_mem_deltaSubring {e : R} (he : IsIdempotentElem e)
    (hmem : e ∈ deltaSubring R) : e = 0 :=
  (isUnit_one_sub_of_mem_deltaSubring hmem).mul_right_eq_zero.mp he.one_sub_mul_self

/-- In a nontrivial ring `R`, no element of `Ring.deltaSubring R` is a unit. -/
theorem not_isUnit_of_mem_deltaSubring [Nontrivial R] {x : R} (hx : x ∈ deltaSubring R) :
    ¬ IsUnit x := fun hu ↦ by
  have hz : IsUnit (x + -x) := isUnit_add_of_mem_deltaSubring hx hu.neg
  rw [add_neg_cancel] at hz
  exact not_isUnit_zero hz

/-- In a nontrivial ring `R`, `1 ∉ Ring.deltaSubring R`. -/
theorem one_notMem_deltaSubring [Nontrivial R] : (1 : R) ∉ deltaSubring R :=
  fun h ↦ one_ne_zero (IsIdempotentElem.one.eq_zero_of_mem_deltaSubring h)

/-- In a nontrivial ring `R`, `Ring.deltaSubring R` is a proper non-unital subring of `R`. -/
theorem deltaSubring_lt_top [Nontrivial R] : deltaSubring R < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    one_notMem_deltaSubring (htop ▸ NonUnitalSubring.mem_top (1 : R))

end JacobsonComparison

/-! ### Permanence under equivalences, opposites, products, quotients, corners, and local rings -/

section PermanenceAndLocal

variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect membership in `Ring.deltaSubring`. -/
@[simp]
theorem _root_.RingEquiv.mem_deltaSubring_iff (e : R ≃+* S) {x : R} :
    e x ∈ deltaSubring S ↔ x ∈ deltaSubring R := by
  refine ⟨fun hx u hu ↦ ?_, fun hx v hv ↦ ?_⟩
  · have hsum : IsUnit (e (x + u)) := by
      rw [map_add]
      exact hx (e u) (hu.map e)
    simpa using hsum.map e.symm
  · have hsum : IsUnit (e (x + e.symm v)) := (hx (e.symm v) (hv.map e.symm)).map e
    simpa [map_add] using hsum

/-- Left-right symmetry of `Ring.deltaSubring`: `MulOpposite.op x ∈ deltaSubring Rᵐᵒᵖ` if and only
if `x ∈ deltaSubring R`. -/
theorem op_mem_deltaSubring_mulOpposite_iff {x : R} :
    MulOpposite.op x ∈ deltaSubring Rᵐᵒᵖ ↔ x ∈ deltaSubring R := by
  rw [mem_deltaSubring_iff, mem_deltaSubring_iff, MulOpposite.op_surjective.forall]
  exact forall_congr' fun u ↦ by
    rw [isUnit_op, ← MulOpposite.op_add, isUnit_op]

/-- Elementwise left-right symmetry of `Ring.deltaSubring` on `Rᵐᵒᵖ`. -/
@[simp]
theorem mem_deltaSubring_mulOpposite_iff {x : Rᵐᵒᵖ} :
    x ∈ deltaSubring Rᵐᵒᵖ ↔ x.unop ∈ deltaSubring R := by
  conv_lhs => rw [← MulOpposite.op_unop x]
  exact op_mem_deltaSubring_mulOpposite_iff

/-- Left-right symmetry: `Ring.deltaSubring Rᵐᵒᵖ` equals the Jacobson radical if and only if
`Ring.deltaSubring R` does. -/
theorem deltaSubring_mulOpposite_eq_jacobson_iff :
    deltaSubring Rᵐᵒᵖ = (Ring.jacobson Rᵐᵒᵖ).toNonUnitalSubring ↔
      deltaSubring R = (Ring.jacobson R).toNonUnitalSubring := by
  simp only [NonUnitalSubring.ext_iff, Ideal.mem_toNonUnitalSubring]
  rw [MulOpposite.op_surjective.forall]
  exact forall_congr' fun x ↦ by
    rw [op_mem_deltaSubring_mulOpposite_iff, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

/-- An element `(a, b) : R × S` belongs to `Ring.deltaSubring (R × S)` if and only if `a` belongs
to `Ring.deltaSubring R` and `b` belongs to `Ring.deltaSubring S`. -/
@[simp, grind =]
theorem _root_.Prod.mem_deltaSubring_iff {x : R × S} :
    x ∈ deltaSubring (R × S) ↔ x.1 ∈ deltaSubring R ∧ x.2 ∈ deltaSubring S := by
  refine ⟨fun hx ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hx1, hx2⟩ u hu ↦ ?_⟩
  · have h := (Prod.isUnit_iff.mp (hx (u, 1) (Prod.isUnit_iff.mpr ⟨hu, isUnit_one⟩))).1
    exact h
  · have h := (Prod.isUnit_iff.mp (hx (1, v) (Prod.isUnit_iff.mpr ⟨isUnit_one, hv⟩))).2
    exact h
  · obtain ⟨hu1, hu2⟩ := Prod.isUnit_iff.mp hu
    exact Prod.isUnit_iff.mpr ⟨hx1 u.1 hu1, hx2 u.2 hu2⟩

/-- A dependent tuple `x : ∀ i, A i` belongs to `Ring.deltaSubring (∀ i, A i)` if and only if each
coordinate `x i` belongs to `Ring.deltaSubring (A i)`. -/
@[simp, grind =]
theorem _root_.Pi.mem_deltaSubring_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    {x : ∀ i, A i} :
    x ∈ deltaSubring (∀ i, A i) ↔ ∀ i, x i ∈ deltaSubring (A i) := by
  classical
  refine ⟨fun hx i u hu ↦ ?_, fun hx u hu ↦ ?_⟩
  · have hunit : IsUnit (Function.update (1 : ∀ j, A j) i u) := by
      rw [Pi.isUnit_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hu
      · simp [hj]
    have hsum := Pi.isUnit_iff.mp (hx _ hunit) i
    simpa using hsum
  · rw [Pi.isUnit_iff] at hu ⊢
    exact fun i ↦ hx i (u i) (hu i)

/-- Any surjective local ring homomorphism `g : R →+* S` preserves and reflects membership in
`Ring.deltaSubring`. -/
theorem mem_deltaSubring_map_iff_of_surjective_of_isLocalHom {g : R →+* S}
    (hg : Function.Surjective g) (hloc : IsLocalHom g) {x : R} :
    g x ∈ deltaSubring S ↔ x ∈ deltaSubring R := by
  refine ⟨fun hx u hu ↦ ?_, fun hx v hv ↦ ?_⟩
  · exact hloc.map_nonunit (x + u) (by simpa [map_add] using hx (g u) (hu.map g))
  · obtain ⟨u, rfl⟩ := hg v
    have hu : IsUnit u := hloc.map_nonunit u hv
    simpa [map_add] using (hx u hu).map g

/-- For any two-sided ideal `I ≤ Ring.jacobson R`, `Ideal.Quotient.mk I x ∈ deltaSubring (R ⧸ I)`
if and only if `x ∈ deltaSubring R`. -/
theorem mem_deltaSubring_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    Ideal.Quotient.mk I x ∈ deltaSubring (R ⧸ I) ↔ x ∈ deltaSubring R :=
  mem_deltaSubring_map_iff_of_surjective_of_isLocalHom Ideal.Quotient.mk_surjective
    (isLocalHom_quotient_mk_of_le_jacobson hI)

/-- For every `x : R`, `Ideal.Quotient.mk (Ring.jacobson R) x ∈ deltaSubring (R ⧸ Ring.jacobson R)`
if and only if `x ∈ deltaSubring R`. -/
@[simp]
theorem mem_deltaSubring_quotient_jacobson_iff {x : R} :
    Ideal.Quotient.mk (Ring.jacobson R) x ∈ deltaSubring (R ⧸ Ring.jacobson R) ↔
      x ∈ deltaSubring R :=
  mem_deltaSubring_quotient_mk_iff_of_le_jacobson le_rfl

/-- If `e` is an idempotent of `R` and `x : he.Corner` satisfies `x.1 ∈ Ring.deltaSubring R`,
then `x ∈ Ring.deltaSubring he.Corner`. -/
theorem _root_.IsIdempotentElem.mem_deltaSubring_corner_of_coe_mem {e : R}
    (he : IsIdempotentElem e) {x : he.Corner} (hx : x.val ∈ deltaSubring R) :
    x ∈ deltaSubring he.Corner := by
  intro u hu
  rw [he.isUnit_corner_iff] at hu ⊢
  have hval : 1 - e + (x + u).val = x.val + (1 - e + u.val) := by
    rw [IsIdempotentElem.Corner.val_add]
    abel
  rw [hval]
  exact hx (1 - e + u.val) hu

/-- A ring `R` is local (`IsLocalRing R`) if and only if it is nontrivial and every element of `R`
is either a unit or belongs to `Ring.deltaSubring R`. -/
theorem isLocalRing_iff_forall_isUnit_or_mem_deltaSubring :
    IsLocalRing R ↔ Nontrivial R ∧ ∀ x : R, IsUnit x ∨ x ∈ deltaSubring R := by
  refine ⟨fun h ↦ ⟨inferInstance, fun x ↦ ?_⟩, fun ⟨hnt, h⟩ ↦ ?_⟩
  · by_cases hx : IsUnit x
    · exact Or.inl hx
    · exact Or.inr (mem_deltaSubring_of_mem_jacobson
        (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hx))
  · refine IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {a b} hab ↦ ?_
    rcases h a with ha | ha
    · exact Or.inl ha
    · refine Or.inr ?_
      have hb : b = 1 - a := eq_sub_of_add_eq' hab
      exact hb ▸ isUnit_one_sub_of_mem_deltaSubring ha

/-- Over any local ring `R`, `Ring.deltaSubring R` coincides with the Jacobson radical
`Ring.jacobson R`. -/
theorem deltaSubring_eq_jacobson_of_isLocalRing [IsLocalRing R] :
    deltaSubring R = (Ring.jacobson R).toNonUnitalSubring := by
  refine le_antisymm (fun x hx ↦ ?_) jacobson_le_deltaSubring
  rw [Ideal.mem_toNonUnitalSubring, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
  exact not_isUnit_of_mem_deltaSubring hx

end PermanenceAndLocal

/-! ### ΔU-rings (`Ring.IsDeltaURing`) -/

section DeltaURing

variable (R : Type*) [Ring R]

/-- A ring `R` is a *ΔU-ring* (Karabacak–Koşan–Quynh–Tai) if `u - 1 ∈ Ring.deltaSubring R` for
every unit `u` of `R`, equivalently `1 + Δ(R) = U(R)`. -/
class IsDeltaURing : Prop where
  /-- Every unit `u` of `R` satisfies `u - 1 ∈ Ring.deltaSubring R`. -/
  sub_one_mem_deltaSubring : ∀ ⦃u : R⦄, IsUnit u → u - 1 ∈ deltaSubring R

/-- Definitional characterization of `Ring.IsDeltaURing R`. -/
theorem isDeltaURing_def :
    IsDeltaURing R ↔ ∀ ⦃u : R⦄, IsUnit u → u - 1 ∈ deltaSubring R :=
  ⟨fun h ↦ h.sub_one_mem_deltaSubring, fun h ↦ ⟨h⟩⟩

end DeltaURing

section DeltaURingProps

variable {R S : Type*} [Ring R] [Ring S]

/-- Unfolding characterization of `Ring.IsDeltaURing R`. -/
@[grind =]
theorem isDeltaURing_iff :
    IsDeltaURing R ↔ ∀ u : R, IsUnit u → u - 1 ∈ deltaSubring R :=
  ⟨fun h _ hu ↦ h.sub_one_mem_deltaSubring hu, fun h ↦ ⟨fun _ hu ↦ h _ hu⟩⟩

/-- A ring `R` is a ΔU-ring if and only if the sum of any two units of `R` lies in
`Ring.deltaSubring R`. -/
theorem isDeltaURing_iff_forall_unit_add_unit_mem :
    IsDeltaURing R ↔ ∀ ⦃u v : R⦄, IsUnit u → IsUnit v → u + v ∈ deltaSubring R := by
  refine ⟨fun h u v hu hv ↦ ?_, fun h ↦ ⟨fun u hu ↦ ?_⟩⟩
  · obtain ⟨v₀, rfl⟩ := hv
    have hunit : IsUnit (-(↑v₀⁻¹ * u)) := (v₀⁻¹.isUnit.mul hu).neg
    have hsub : -(↑v₀⁻¹ * u) - 1 ∈ deltaSubring R := h.sub_one_mem_deltaSubring hunit
    have hmul : (-↑v₀ : R) * (-(↑v₀⁻¹ * u) - 1) ∈ deltaSubring R :=
      mul_mem_deltaSubring_of_isUnit_left v₀.isUnit.neg hsub
    have heq : (-↑v₀ : R) * (-(↑v₀⁻¹ * u) - 1) = u + ↑v₀ := by
      rw [mul_sub, neg_mul, mul_neg, neg_neg, ← mul_assoc, v₀.mul_inv, one_mul, mul_one,
        sub_neg_eq_add]
    exact heq ▸ hmul
  · simpa [sub_eq_add_neg] using h hu isUnit_one.neg

/-- Every element `x ∈ Ring.deltaSubring R` is a sum of two units `(x - 1) + 1`. -/
theorem exists_isUnit_add_of_mem_deltaSubring {x : R} (hx : x ∈ deltaSubring R) :
    ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x :=
  ⟨x - 1, 1, by simpa [sub_eq_add_neg] using hx (-1) isUnit_one.neg, isUnit_one, sub_add_cancel x 1⟩

/-- In a ΔU-ring `R`, `Ring.deltaSubring R` coincides as a set with the pairwise sumset
`U(R) + U(R)`. -/
theorem deltaSubring_eq_set_add_units [IsDeltaURing R] :
    (deltaSubring R : Set R) = {x : R | ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x} := by
  ext x
  refine ⟨fun hx ↦ exists_isUnit_add_of_mem_deltaSubring hx, ?_⟩
  rintro ⟨u, v, hu, hv, rfl⟩
  exact isDeltaURing_iff_forall_unit_add_unit_mem.mp ‹_› hu hv

/-- In a ΔU-ring `R`, an element `x : R` is a unit if and only if `x - 1 ∈ Ring.deltaSubring R`. -/
theorem isUnit_iff_sub_one_mem_deltaSubring [IsDeltaURing R] {x : R} :
    IsUnit x ↔ x - 1 ∈ deltaSubring R :=
  ⟨fun hx ↦ IsDeltaURing.sub_one_mem_deltaSubring hx,
   fun hx ↦ sub_add_cancel x 1 ▸ isUnit_add_of_mem_deltaSubring hx isUnit_one⟩

/-- Any surjective local ring homomorphism `g : R →+* S` preserves and reflects
`Ring.IsDeltaURing`. -/
theorem isDeltaURing_iff_of_surjective_of_isLocalHom {g : R →+* S}
    (hg : Function.Surjective g) (hloc : IsLocalHom g) :
    IsDeltaURing R ↔ IsDeltaURing S := by
  simp only [Ring.isDeltaURing_iff]
  refine ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hg v
    have hu : IsUnit u := hloc.map_nonunit u hv
    rw [← map_one g, ← map_sub, mem_deltaSubring_map_iff_of_surjective_of_isLocalHom hg hloc]
    exact h u hu
  · rw [← mem_deltaSubring_map_iff_of_surjective_of_isLocalHom hg hloc, map_sub, map_one]
    exact h (g u) (hu.map g)

/-- For any two-sided ideal `I ≤ Ring.jacobson R`, `R` is a ΔU-ring if and only if `R ⧸ I` is. -/
theorem isDeltaURing_quotient_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    IsDeltaURing R ↔ IsDeltaURing (R ⧸ I) :=
  isDeltaURing_iff_of_surjective_of_isLocalHom Ideal.Quotient.mk_surjective
    (isLocalHom_quotient_mk_of_le_jacobson hI)

/-- Ring isomorphisms preserve and reflect `Ring.IsDeltaURing`. -/
theorem _root_.RingEquiv.isDeltaURing_iff (e : R ≃+* S) :
    IsDeltaURing R ↔ IsDeltaURing S :=
  isDeltaURing_iff_of_surjective_of_isLocalHom (g := (e : R →+* S)) e.surjective
    ⟨fun a ha ↦ by simpa using ha.map e.symm⟩

/-- A binary product `R × S` is a ΔU-ring if and only if both `R` and `S` are ΔU-rings. -/
@[simp]
theorem _root_.Prod.isDeltaURing_iff :
    IsDeltaURing (R × S) ↔ IsDeltaURing R ∧ IsDeltaURing S := by
  simp only [Ring.isDeltaURing_iff, Prod.isUnit_iff, Prod.mem_deltaSubring_iff]
  refine ⟨fun h ↦ ⟨fun u hu ↦ (h (u, 1) ⟨hu, isUnit_one⟩).1,
      fun v hv ↦ (h (1, v) ⟨isUnit_one, hv⟩).2⟩,
    fun ⟨hR, hS⟩ u ⟨hu1, hu2⟩ ↦ ⟨hR u.1 hu1, hS u.2 hu2⟩⟩

/-- An indexed product `∀ i, A i` is a ΔU-ring if and only if each factor `A i` is a ΔU-ring. -/
@[simp]
theorem _root_.Pi.isDeltaURing_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    IsDeltaURing (∀ i, A i) ↔ ∀ i, IsDeltaURing (A i) := by
  classical
  simp only [Ring.isDeltaURing_iff, Pi.isUnit_iff, Pi.mem_deltaSubring_iff]
  refine ⟨fun h i u hu ↦ ?_, fun h u hu i ↦ h i (u i) (hu i)⟩
  have hunit : ∀ j, IsUnit (Function.update (1 : ∀ k, A k) i u j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hu
    · simp [hj]
  simpa using h (Function.update 1 i u) hunit i

/-- The opposite ring `Rᵐᵒᵖ` is a ΔU-ring if and only if `R` is a ΔU-ring. -/
@[simp]
theorem isDeltaURing_mulOpposite_iff :
    IsDeltaURing Rᵐᵒᵖ ↔ IsDeltaURing R := by
  simp only [Ring.isDeltaURing_iff, MulOpposite.op_surjective.forall, isUnit_op]
  exact forall_congr' fun u ↦ forall_congr' fun _ ↦ by
    rw [← MulOpposite.op_one, ← MulOpposite.op_sub, op_mem_deltaSubring_mulOpposite_iff]

/-- Every subsingleton ring is vacuously a ΔU-ring. -/
instance instIsDeltaURingOfSubsingleton [Subsingleton R] : IsDeltaURing R where
  sub_one_mem_deltaSubring {u} _ := by
    have hu : u - 1 = 0 := Subsingleton.elim _ _
    exact hu ▸ (deltaSubring R).zero_mem

end DeltaURingProps

end Ring

/-! ### Formal power series transfer -/

namespace PowerSeries

section DeltaSubring

variable {R : Type*} [Ring R]

private lemma isLocalHom_constantCoeff :
    IsLocalHom (constantCoeff (R := R)) where
  map_nonunit _ h := isUnit_iff_constantCoeff.mpr h

/-- Over any associative unital ring `R`, a power series `f : R⟦X⟧` belongs to
`Ring.deltaSubring R⟦X⟧` if and only if `constantCoeff f ∈ Ring.deltaSubring R`. -/
@[simp, grind =]
theorem mem_deltaSubring_iff {f : PowerSeries R} :
    f ∈ Ring.deltaSubring (PowerSeries R) ↔ constantCoeff f ∈ Ring.deltaSubring R :=
  (Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom
    (fun r ↦ ⟨C r, constantCoeff_C r⟩) isLocalHom_constantCoeff).symm

/-- Over any associative unital ring `R`, `R⟦X⟧` is a ΔU-ring if and only if `R` is a ΔU-ring. -/
@[simp]
theorem isDeltaURing_iff :
    Ring.IsDeltaURing (PowerSeries R) ↔ Ring.IsDeltaURing R :=
  Ring.isDeltaURing_iff_of_surjective_of_isLocalHom
    (fun r ↦ ⟨C r, constantCoeff_C r⟩) isLocalHom_constantCoeff

/-- Over any associative unital ring `R`, `PowerSeries.X ∈ Ring.deltaSubring R⟦X⟧`. -/
theorem X_mem_deltaSubring : (X : PowerSeries R) ∈ Ring.deltaSubring (PowerSeries R) :=
  Ring.mem_deltaSubring_of_mem_jacobson
    (MvPowerSeries.mem_jacobson_iff_constantCoeff.mpr
      (constantCoeff_X (R := R) ▸ (Ring.jacobson R).zero_mem))

/-- Over any local ring `R`, `Ring.deltaSubring R⟦X⟧` coincides with
`(Ring.jacobson R⟦X⟧).toNonUnitalSubring`. -/
theorem deltaSubring_eq_jacobson_of_isLocalRing [IsLocalRing R] :
    Ring.deltaSubring (PowerSeries R) = (Ring.jacobson (PowerSeries R)).toNonUnitalSubring := by
  have _ : IsLocalRing (PowerSeries R) := isLocalRing_iff.mpr ‹_›
  exact Ring.deltaSubring_eq_jacobson_of_isLocalRing

end DeltaSubring

end PowerSeries

/-! ### Concrete nontrivial positive and negative witnesses -/

namespace Int

/-- In `ℤ`, the Δ-subring `Ring.deltaSubring ℤ` is trivial (`⊥`). -/
theorem deltaSubring_eq_bot : Ring.deltaSubring ℤ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ NonUnitalSubring.mem_bot.mpr ?_
  have h1 : IsUnit (x + 1) := hx 1 isUnit_one
  have hm1 : IsUnit (x + (-1)) := hx (-1) isUnit_one.neg
  rw [Int.isUnit_iff] at h1 hm1
  omega

/-- The ring of integers `ℤ` is not a ΔU-ring (`-1` is a unit with `-1 - 1 = -2 ∉ Δ(ℤ)`). -/
theorem not_isDeltaURing : ¬ Ring.IsDeltaURing ℤ := fun h ↦ by
  have hmem : (-1 : ℤ) - 1 ∈ Ring.deltaSubring ℤ :=
    h.sub_one_mem_deltaSubring isUnit_one.neg
  rw [deltaSubring_eq_bot, NonUnitalSubring.mem_bot] at hmem
  omega

end Int

namespace ZMod

/-- The field `ZMod 2` is a nontrivial ΔU-ring. -/
theorem isDeltaURing_two : Ring.IsDeltaURing (ZMod 2) := by
  rw [Ring.isDeltaURing_iff]
  intro u hu
  have hmem : ∀ u : ZMod 2, IsUnit u → u - 1 = 0 := by decide
  rw [hmem u hu]
  exact (Ring.deltaSubring (ZMod 2)).zero_mem

/-- The local ring `ZMod 4` is a nontrivial ΔU-ring with nonzero Δ-subring (`(2)`). -/
theorem isDeltaURing_four : Ring.IsDeltaURing (ZMod 4) := by
  rw [Ring.isDeltaURing_iff]
  intro u hu
  rcases (by decide : ∀ u : ZMod 4, IsUnit u → u = 1 ∨ u = 3) u hu with rfl | rfl
  · simp
  · rw [show (3 : ZMod 4) - 1 = 2 by decide]
    exact Ring.mem_deltaSubring_of_mem_jacobson Ring.two_mem_jacobson_zmod_four

/-- The field `ZMod 3` is not a ΔU-ring (`2` is a unit with `2 - 1 = 1 ∉ Δ(ZMod 3)`). -/
theorem not_isDeltaURing_three : ¬ Ring.IsDeltaURing (ZMod 3) := fun h ↦ by
  have hu : IsUnit (2 : ZMod 3) := by decide
  have hmem : (2 : ZMod 3) - 1 ∈ Ring.deltaSubring (ZMod 3) := h.sub_one_mem_deltaSubring hu
  rw [show (2 : ZMod 3) - 1 = 1 by decide] at hmem
  exact Ring.one_notMem_deltaSubring hmem

end ZMod

namespace Polynomial

open scoped PowerSeries

/-- In `Polynomial (PowerSeries ℚ)`, the constant polynomial `C PowerSeries.X` belongs to
`Ring.deltaSubring (Polynomial (PowerSeries ℚ))`. -/
theorem C_powerSeries_X_mem_deltaSubring :
    C (PowerSeries.X : PowerSeries ℚ) ∈
      Ring.deltaSubring (Polynomial (PowerSeries ℚ)) := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [← map_add]
  refine isUnit_C.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
  rw [map_add, PowerSeries.constantCoeff_X, zero_add]
  exact PowerSeries.isUnit_iff_constantCoeff.mp hr

private lemma not_isUnit_one_add_X_mul_C_powerSeries_X :
    ¬ IsUnit (1 + X * C (PowerSeries.X : PowerSeries ℚ)) := by
  intro hu
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu
  have hc := congrArg (fun p : Polynomial (PowerSeries ℚ) ↦ p.coeff 1) hr
  rw [coeff_C_succ, coeff_add, coeff_X_mul, coeff_C_zero] at hc
  simp only [coeff_one, one_ne_zero, ↓reduceIte, zero_add] at hc
  exact PowerSeries.X_ne_zero hc.symm

/-- In `Polynomial (PowerSeries ℚ)`, `C PowerSeries.X` does not belong to the Jacobson radical. -/
theorem C_powerSeries_X_notMem_jacobson :
    C (PowerSeries.X : PowerSeries ℚ) ∉
      Ring.jacobson (Polynomial (PowerSeries ℚ)) := fun hmem ↦
  not_isUnit_one_add_X_mul_C_powerSeries_X <|
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem X

/-- In `Polynomial (PowerSeries ℚ)`, `X * C PowerSeries.X` does not belong to `Ring.deltaSubring`,
explicitly witnessing that `Ring.deltaSubring` is not closed under ambient multiplication. -/
theorem X_mul_C_powerSeries_X_notMem_deltaSubring :
    X * C (PowerSeries.X : PowerSeries ℚ) ∉
      Ring.deltaSubring (Polynomial (PowerSeries ℚ)) := fun hmem ↦
  not_isUnit_one_add_X_mul_C_powerSeries_X <| Ring.isUnit_one_add_of_mem_deltaSubring hmem

/-- In `Polynomial (PowerSeries ℚ)`, the Jacobson radical is strictly contained in the Δ-subring.
-/
theorem jacobson_lt_deltaSubring_powerSeries_rat :
    (Ring.jacobson (Polynomial (PowerSeries ℚ))).toNonUnitalSubring <
      Ring.deltaSubring (Polynomial (PowerSeries ℚ)) :=
  lt_of_le_of_ne Ring.jacobson_le_deltaSubring fun heq ↦
    C_powerSeries_X_notMem_jacobson <|
      Ideal.mem_toNonUnitalSubring.mp (heq ▸ C_powerSeries_X_mem_deltaSubring)

/-- In `Polynomial (PowerSeries ℚ)`, `(Ring.jacobson _).toAddSubgroup` is strictly contained in
`(Ring.deltaSubring _).toAddSubgroup`. -/
theorem jacobson_toAddSubgroup_lt_deltaSubring_powerSeries_rat :
    (Ring.jacobson (Polynomial (PowerSeries ℚ))).toAddSubgroup <
      (Ring.deltaSubring (Polynomial (PowerSeries ℚ))).toAddSubgroup :=
  lt_of_le_of_ne Ring.jacobson_toAddSubgroup_le_deltaSubring fun heq ↦
    C_powerSeries_X_notMem_jacobson <| by
      change C (PowerSeries.X : PowerSeries ℚ) ∈ (Ring.jacobson _).toAddSubgroup
      rw [heq]
      exact C_powerSeries_X_mem_deltaSubring

/-- In `Polynomial (PowerSeries ℚ)`, `Ring.deltaSubring` is not closed under left multiplication by
arbitrary ring elements (`X * C PowerSeries.X ∉ Δ`). -/
theorem not_forall_mul_mem_deltaSubring_left_powerSeries_rat :
    ¬ (∀ r : Polynomial (PowerSeries ℚ),
        ∀ x ∈ Ring.deltaSubring (Polynomial (PowerSeries ℚ)),
          r * x ∈ Ring.deltaSubring (Polynomial (PowerSeries ℚ))) := fun h ↦
  C_powerSeries_X_notMem_jacobson <|
    Ideal.mem_toNonUnitalSubring.mp <|
      (Ring.deltaSubring_eq_jacobson_iff_left_ideal.mp h) ▸ C_powerSeries_X_mem_deltaSubring

/-- In `Polynomial (PowerSeries ℚ)`, `Ring.deltaSubring` is not closed under right multiplication by
arbitrary ring elements (`C PowerSeries.X * X ∉ Δ`). -/
theorem not_forall_mul_mem_deltaSubring_right_powerSeries_rat :
    ¬ (∀ r : Polynomial (PowerSeries ℚ),
        ∀ x ∈ Ring.deltaSubring (Polynomial (PowerSeries ℚ)),
          x * r ∈ Ring.deltaSubring (Polynomial (PowerSeries ℚ))) := fun h ↦
  C_powerSeries_X_notMem_jacobson <|
    Ideal.mem_toNonUnitalSubring.mp <|
      (Ring.deltaSubring_eq_jacobson_iff_right_ideal.mp h) ▸ C_powerSeries_X_mem_deltaSubring

end Polynomial
