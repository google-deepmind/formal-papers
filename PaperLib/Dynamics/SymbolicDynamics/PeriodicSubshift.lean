/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Left Shift Actions, Shift Stabilizers, Orbits, and Periodicity of Group Configurations

This module develops the basic periodicity and orbit-stabilizer theory for configurations
`x : G → A` and subshifts `SymbolicDynamics.FullShift.MulSubshift A G` over arbitrary groups `G`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Left group shift action**: `SymbolicDynamics.FullShift.leftShift g x h = x (g⁻¹ * h)`
   satisfies `leftShift 1 x = x`, `leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x)`,
   continuity, and invariance of every `MulSubshift A G`.
2. **Stabilizers and orbits**: `SymbolicDynamics.FullShift.shiftStabilizer x : Subgroup G`,
   `SymbolicDynamics.FullShift.shiftOrbit x : Set (G → A)`, the canonical coset-orbit bijection
   `SymbolicDynamics.FullShift.quotientShiftStabilizerEquivShiftOrbit x`, and the index
   identities `natCard_shiftOrbit_eq_index` and `finite_shiftOrbit_iff_finiteIndex`.
3. **Weak and strong periodicity**: `SymbolicDynamics.FullShift.IsWeaklyPeriodic x` (the
   stabilizer contains an infinite-order element, equivalently a subgroup isomorphic to
   `Multiplicative ℤ`) and `SymbolicDynamics.FullShift.IsStronglyPeriodic x` (finite shift orbit,
   equivalently finite-index stabilizer), their invariance under `leftShift`, and implication of
   weak periodicity when `G` contains an element of infinite order.
4. **Separation witnesses**: on `Multiplicative ℤ → Fin 2`, the constant `0` configuration is
   both strongly and weakly periodic while `indicatorOneInt` is neither.

## Main definitions

* `SymbolicDynamics.FullShift.leftShift`: left group shift action `leftShift g x = mulShift g⁻¹ x`.
* `SymbolicDynamics.FullShift.shiftStabilizer`: stabilizer subgroup of `x : G → A` under
  `leftShift`.
* `SymbolicDynamics.FullShift.shiftOrbit`: shift orbit `{leftShift g x | g : G}`.
* `SymbolicDynamics.FullShift.quotientShiftStabilizerEquivShiftOrbit`: canonical bijection
  `(G ⧸ shiftStabilizer x) ≃ shiftOrbit x`.
* `SymbolicDynamics.FullShift.IsWeaklyPeriodic`: existence of an infinite-order element in
  `shiftStabilizer x`.
* `SymbolicDynamics.FullShift.IsStronglyPeriodic`: finiteness of `shiftOrbit x`.
* `SymbolicDynamics.FullShift.indicatorOneInt`: indicator configuration at `1` on
  `Multiplicative ℤ → Fin 2`.

## Main results

* `SymbolicDynamics.FullShift.leftShift_one`, `SymbolicDynamics.FullShift.leftShift_mul`,
  `SymbolicDynamics.FullShift.leftShift_inv_leftShift`,
  `SymbolicDynamics.FullShift.leftShift_leftShift_inv`,
  `SymbolicDynamics.FullShift.continuous_leftShift`,
  `SymbolicDynamics.FullShift.MulSubshift.leftShift_mem`: group action, continuity, and subshift
  invariance of `leftShift`.
* `SymbolicDynamics.FullShift.mem_shiftStabilizer_iff_mulShift`,
  `SymbolicDynamics.FullShift.mem_shiftStabilizer_iff_forall`,
  `SymbolicDynamics.FullShift.mem_shiftStabilizer_leftShift_iff`,
  `SymbolicDynamics.FullShift.shiftOrbit_eq_range_mulShift`,
  `SymbolicDynamics.FullShift.shiftOrbit_leftShift`: stabilizer and orbit characterizations and
  shift equivariance.
* `SymbolicDynamics.FullShift.natCard_shiftOrbit_eq_index`,
  `SymbolicDynamics.FullShift.finite_shiftOrbit_iff_finiteIndex`: orbit-stabilizer cardinality and
  finite-index equivalence.
* `SymbolicDynamics.FullShift.IsWeaklyPeriodic.leftShift`,
  `SymbolicDynamics.FullShift.isWeaklyPeriodic_iff_exists_mulEquiv_int`,
  `SymbolicDynamics.FullShift.isStronglyPeriodic_iff_finiteIndex`,
  `SymbolicDynamics.FullShift.IsStronglyPeriodic.leftShift`,
  `SymbolicDynamics.FullShift.isStronglyPeriodic_const`,
  `SymbolicDynamics.FullShift.IsStronglyPeriodic.isWeaklyPeriodic_of_orderOf_eq_zero`:
  periodicity characterizations, shift invariance, and strong-to-weak implication.
* `SymbolicDynamics.FullShift.constZeroInt_stronglyPeriodic_and_weaklyPeriodic`,
  `SymbolicDynamics.FullShift.indicatorOneInt_not_weaklyPeriodic_and_not_stronglyPeriodic`:
  explicit separation witnesses on `Multiplicative ℤ → Fin 2`.

## References

* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2010, Ch. 1, §§1.1 and 1.3.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, Ch. 1.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics, Springer
  New York, NY, 2002, Ch. I, §§2–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated
  abelian groups*, arXiv:2103.04414 (2021) (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, left shift, stabilizer, orbit, weak periodicity, strong periodicity
-/

public section

open Function Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Left Shift Action, Stabilizer, and Orbit -/

section GroupShiftAction

variable {A G : Type*} [Group G]

/-- The left shift action of a group `G` on configurations `G → A`, defined by
`leftShift g x h = x (g⁻¹ * h)` so that `leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x)`. -/
@[expose] def leftShift (g : G) (x : G → A) : G → A :=
  mulShift g⁻¹ x

/-- Definitional expansion of `leftShift`. -/
theorem leftShift_def (g : G) (x : G → A) : leftShift g x = mulShift g⁻¹ x := rfl

/-- Coordinatewise evaluation of `leftShift`. -/
@[simp, grind =]
theorem leftShift_apply (g : G) (x : G → A) (h : G) : leftShift g x h = x (g⁻¹ * h) := rfl

/-- Shifting by the identity fixes every configuration. -/
@[simp]
theorem leftShift_one (x : G → A) : leftShift (1 : G) x = x := by
  ext h
  simp only [leftShift_apply, inv_one, one_mul]

/-- `leftShift` defines a left action of `G` on `G → A`. -/
theorem leftShift_mul (g₁ g₂ : G) (x : G → A) :
    leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x) := by
  ext h
  simp only [leftShift_apply, mul_inv_rev, mul_assoc]

/-- Left cancellation for `leftShift`. -/
@[simp]
theorem leftShift_inv_leftShift (g : G) (x : G → A) : leftShift g⁻¹ (leftShift g x) = x := by
  rw [← leftShift_mul, inv_mul_cancel, leftShift_one]

/-- Right cancellation for `leftShift`. -/
@[simp]
theorem leftShift_leftShift_inv (g : G) (x : G → A) : leftShift g (leftShift g⁻¹ x) = x := by
  rw [← leftShift_mul, mul_inv_cancel, leftShift_one]

/-- Every left shift map `leftShift g` is continuous on `G → A`. -/
@[fun_prop]
theorem continuous_leftShift [TopologicalSpace A] (g : G) :
    Continuous (leftShift (A := A) g) :=
  continuous_mulShift g⁻¹

/-- Every subshift over a group is invariant under the left shift action `leftShift`. -/
theorem MulSubshift.leftShift_mem [TopologicalSpace A] (X : MulSubshift A G) (g : G) {x : G → A}
    (hx : x ∈ X) : leftShift g x ∈ X :=
  X.mapsTo g⁻¹ hx

/-- The stabilizer subgroup of a configuration `x : G → A` under `leftShift`. -/
@[expose] def shiftStabilizer (x : G → A) : Subgroup G where
  carrier := {g : G | leftShift g x = x}
  one_mem' := leftShift_one x
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change leftShift (g₁ * g₂) x = x
    rw [leftShift_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change leftShift g⁻¹ x = x
    calc
      leftShift g⁻¹ x = leftShift g⁻¹ (leftShift g x) := by rw [hg]
      _ = x := leftShift_inv_leftShift g x

/-- Definitional expansion of `shiftStabilizer`. -/
theorem shiftStabilizer_def (x : G → A) :
    (shiftStabilizer x : Set G) = {g : G | leftShift g x = x} := rfl

/-- Membership characterization for `shiftStabilizer`. -/
@[simp, grind =]
theorem mem_shiftStabilizer_iff {x : G → A} {g : G} :
    g ∈ shiftStabilizer x ↔ leftShift g x = x := Iff.rfl

/-- Membership in `shiftStabilizer x` coincides with fixing `x` under `mulShift`. -/
theorem mem_shiftStabilizer_iff_mulShift {x : G → A} {g : G} :
    g ∈ shiftStabilizer x ↔ mulShift g x = x := by
  rw [← Subgroup.inv_mem_iff, mem_shiftStabilizer_iff, leftShift_def, inv_inv]

/-- Coordinatewise characterization of membership in `shiftStabilizer x`. -/
theorem mem_shiftStabilizer_iff_forall {x : G → A} {g : G} :
    g ∈ shiftStabilizer x ↔ ∀ h : G, x (g * h) = x h := by
  rw [mem_shiftStabilizer_iff_mulShift, funext_iff]
  rfl

/-- Conjugation equivariance of `shiftStabilizer` under `leftShift`. -/
theorem mem_shiftStabilizer_leftShift_iff {k g : G} {x : G → A} :
    g ∈ shiftStabilizer (leftShift k x) ↔ k⁻¹ * g * k ∈ shiftStabilizer x := by
  rw [mem_shiftStabilizer_iff, mem_shiftStabilizer_iff]
  constructor
  · intro h
    rw [mul_assoc, leftShift_mul, leftShift_mul, h, leftShift_inv_leftShift]
  · intro h
    calc
      leftShift g (leftShift k x) = leftShift (g * k) x := (leftShift_mul g k x).symm
      _ = leftShift (k * (k⁻¹ * g * k)) x := by rw [← mul_assoc, mul_inv_cancel_left]
      _ = leftShift k (leftShift (k⁻¹ * g * k) x) := leftShift_mul _ _ _
      _ = leftShift k x := by rw [h]

/-- The shift orbit of a configuration `x : G → A` under `leftShift`. -/
@[expose] def shiftOrbit (x : G → A) : Set (G → A) :=
  range fun g : G ↦ leftShift g x

/-- Definitional expansion of `shiftOrbit`. -/
theorem shiftOrbit_def (x : G → A) :
    shiftOrbit x = range fun g : G ↦ leftShift g x := rfl

/-- Membership characterization for `shiftOrbit`. -/
@[simp, grind =]
theorem mem_shiftOrbit_iff {x y : G → A} :
    y ∈ shiftOrbit x ↔ ∃ g : G, leftShift g x = y := Iff.rfl

/-- The `leftShift` orbit coincides with the range of `mulShift`. -/
theorem shiftOrbit_eq_range_mulShift (x : G → A) :
    shiftOrbit x = range fun g : G ↦ mulShift g x := by
  ext y
  simp only [mem_shiftOrbit_iff, mem_range, leftShift_def]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rwa [inv_inv]⟩⟩

/-- Left shifting a configuration leaves its `shiftOrbit` invariant. -/
@[simp]
theorem shiftOrbit_leftShift (g : G) (x : G → A) :
    shiftOrbit (leftShift g x) = shiftOrbit x := by
  ext y
  simp only [mem_shiftOrbit_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [leftShift_mul]⟩, fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, ?_⟩⟩
  rw [← leftShift_mul, inv_mul_cancel_right, hh]

/-- Canonical bijection between the left coset space `G ⧸ shiftStabilizer x` and `shiftOrbit x`. -/
@[expose] noncomputable def quotientShiftStabilizerEquivShiftOrbit (x : G → A) :
    (G ⧸ shiftStabilizer x) ≃ shiftOrbit x :=
  Equiv.ofBijective
    (Quotient.lift (fun g : G ↦ (⟨leftShift g x, g, rfl⟩ : shiftOrbit x)) fun g₁ g₂ h ↦ by
      apply Subtype.ext
      have hmem : g₁⁻¹ * g₂ ∈ shiftStabilizer x := QuotientGroup.leftRel_apply.mp h
      calc
        leftShift g₁ x = leftShift g₁ (leftShift (g₁⁻¹ * g₂) x) := by
          rw [mem_shiftStabilizer_iff.mp hmem]
        _ = leftShift g₂ x := by rw [← leftShift_mul, mul_inv_cancel_left])
    ⟨by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h g₁ =>
      induction q₂ using Quotient.inductionOn with | h g₂ =>
      have hval : leftShift g₁ x = leftShift g₂ x := congrArg Subtype.val hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mem_shiftStabilizer_iff, leftShift_mul,
        ← hval, leftShift_inv_leftShift],
     by
      rintro ⟨y, g, rfl⟩
      exact ⟨(g : G ⧸ shiftStabilizer x), rfl⟩⟩

/-- Evaluation of `quotientShiftStabilizerEquivShiftOrbit x` on a left coset. -/
@[simp]
theorem quotientShiftStabilizerEquivShiftOrbit_apply (x : G → A) (g : G) :
    (quotientShiftStabilizerEquivShiftOrbit x (g : G ⧸ shiftStabilizer x) : G → A) =
      leftShift g x := rfl

/-- The cardinality of `shiftOrbit x` equals the index of `shiftStabilizer x` in `G`. -/
theorem natCard_shiftOrbit_eq_index (x : G → A) :
    Nat.card (shiftOrbit x) = (shiftStabilizer x).index := by
  rw [← Nat.card_congr (quotientShiftStabilizerEquivShiftOrbit x)]
  rfl

/-- `shiftOrbit x` is finite if and only if `shiftStabilizer x` has finite index in `G`. -/
theorem finite_shiftOrbit_iff_finiteIndex (x : G → A) :
    (shiftOrbit x).Finite ↔ (shiftStabilizer x).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← Set.finite_coe_iff]
  exact (quotientShiftStabilizerEquivShiftOrbit x).finite_iff.symm

end GroupShiftAction

/-! ### 2. Weak and Strong Periodicity -/

section Periodicity

variable {A G : Type*} [Group G]

/-- A configuration `x : G → A` is **weakly periodic** if its stabilizer contains an element of
infinite order. -/
@[expose] def IsWeaklyPeriodic (x : G → A) : Prop :=
  ∃ g : G, g ∈ shiftStabilizer x ∧ orderOf g = 0

/-- Definitional expansion of `IsWeaklyPeriodic`. -/
theorem isWeaklyPeriodic_def (x : G → A) :
    IsWeaklyPeriodic x = ∃ g : G, g ∈ shiftStabilizer x ∧ orderOf g = 0 := rfl

/-- Logical characterization of `IsWeaklyPeriodic`. -/
@[simp, grind =]
theorem isWeaklyPeriodic_iff {x : G → A} :
    IsWeaklyPeriodic x ↔ ∃ g : G, g ∈ shiftStabilizer x ∧ orderOf g = 0 := Iff.rfl

/-- Weak periodicity is invariant under `leftShift`. -/
theorem IsWeaklyPeriodic.leftShift {x : G → A} (hx : IsWeaklyPeriodic x) (k : G) :
    IsWeaklyPeriodic (leftShift k x) := by
  rcases hx with ⟨g, hg, hord⟩
  refine ⟨k * g * k⁻¹, ?_, ?_⟩
  · rwa [mem_shiftStabilizer_leftShift_iff, mul_assoc k⁻¹ (k * g * k⁻¹) k,
      inv_mul_cancel_right, inv_mul_cancel_left]
  · rw [show k * g * k⁻¹ = (MulAut.conj k) g by rfl, MulEquiv.orderOf_eq]
    exact hord

private noncomputable def zpowersMulEquivInt {g : G} (hord : orderOf g = 0) :
    Subgroup.zpowers g ≃* Multiplicative ℤ :=
  let φ : Multiplicative ℤ →* Subgroup.zpowers g :=
    (zpowersHom G g).codRestrict (Subgroup.zpowers g) fun m ↦ ⟨Multiplicative.toAdd m, rfl⟩
  have hinj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hval : g ^ Multiplicative.toAdd m₁ = g ^ Multiplicative.toAdd m₂ :=
      congrArg Subtype.val hm
    have hmod := zpow_eq_zpow_iff_modEq.mp hval
    rw [hord, Nat.cast_zero, Int.modEq_zero_iff] at hmod
    exact Multiplicative.toAdd.injective hmod
  have hsurj : Function.Surjective φ := fun ⟨_, k, hk⟩ ↦
    ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩
  (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- A configuration is weakly periodic if and only if its stabilizer contains a subgroup isomorphic
to `Multiplicative ℤ`. -/
theorem isWeaklyPeriodic_iff_exists_mulEquiv_int {x : G → A} :
    IsWeaklyPeriodic x ↔
      ∃ H : Subgroup G, H ≤ shiftStabilizer x ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  constructor
  · rintro ⟨g, hg, hord⟩
    exact ⟨Subgroup.zpowers g, Subgroup.zpowers_le.mpr hg, ⟨zpowersMulEquivInt hord⟩⟩
  · rintro ⟨H, hH, ⟨e⟩⟩
    let u : H := e.symm (Multiplicative.ofAdd (1 : ℤ))
    refine ⟨(u : G), hH u.property, ?_⟩
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq e.symm, orderOf_eq_zero_iff]
    exact Int.not_isOfFinOrder_ofAdd_one

/-- A configuration `x : G → A` is **strongly periodic** if its shift orbit is finite. -/
@[expose] def IsStronglyPeriodic (x : G → A) : Prop :=
  (shiftOrbit x).Finite

/-- Definitional expansion of `IsStronglyPeriodic`. -/
theorem isStronglyPeriodic_def (x : G → A) :
    IsStronglyPeriodic x = (shiftOrbit x).Finite := rfl

/-- Logical characterization of `IsStronglyPeriodic`. -/
@[simp, grind =]
theorem isStronglyPeriodic_iff {x : G → A} :
    IsStronglyPeriodic x ↔ (shiftOrbit x).Finite := Iff.rfl

/-- A configuration is strongly periodic if and only if its stabilizer has finite index in `G`. -/
theorem isStronglyPeriodic_iff_finiteIndex {x : G → A} :
    IsStronglyPeriodic x ↔ (shiftStabilizer x).FiniteIndex :=
  finite_shiftOrbit_iff_finiteIndex x

/-- Strong periodicity is invariant under `leftShift`. -/
theorem IsStronglyPeriodic.leftShift {x : G → A} (hx : IsStronglyPeriodic x) (g : G) :
    IsStronglyPeriodic (leftShift g x) := by
  rwa [isStronglyPeriodic_iff, shiftOrbit_leftShift]

/-- Every constant configuration is strongly periodic. -/
theorem isStronglyPeriodic_const (a : A) : IsStronglyPeriodic (fun _ : G ↦ a) :=
  (Set.finite_singleton (fun _ : G ↦ a)).subset fun _ ⟨_, hg⟩ ↦ hg.symm

/-- If `x : G → A` is strongly periodic and `G` contains an element `g₀` of infinite order, then
`x` is weakly periodic. -/
theorem IsStronglyPeriodic.isWeaklyPeriodic_of_orderOf_eq_zero {x : G → A}
    (hx : IsStronglyPeriodic x) {g₀ : G} (hg₀ : orderOf g₀ = 0) : IsWeaklyPeriodic x := by
  have hfin : Finite (shiftOrbit x) := (isStronglyPeriodic_iff.mp hx).to_subtype
  let f : ℕ → shiftOrbit x := fun n ↦ ⟨FullShift.leftShift (g₀ ^ n)⁻¹ x, (g₀ ^ n)⁻¹, rfl⟩
  obtain ⟨a, b, hab, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨m, n, hlt, hval⟩ : ∃ m n : ℕ, m < n ∧
      FullShift.leftShift (g₀ ^ m)⁻¹ x = FullShift.leftShift (g₀ ^ n)⁻¹ x := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, congrArg Subtype.val hab_eq⟩
    · exact ⟨b, a, hlt, (congrArg Subtype.val hab_eq).symm⟩
  have hpow_mem : g₀ ^ (n - m) ∈ shiftStabilizer x := by
    rw [← Subgroup.inv_mem_iff, mem_shiftStabilizer_iff]
    have hmul : g₀ ^ m * (g₀ ^ n)⁻¹ = (g₀ ^ (n - m))⁻¹ := by
      conv_lhs => rw [(Nat.sub_add_cancel hlt.le).symm, pow_add, mul_inv_rev]
      rw [mul_inv_cancel_left]
    calc
      FullShift.leftShift (g₀ ^ (n - m))⁻¹ x =
          FullShift.leftShift (g₀ ^ m * (g₀ ^ n)⁻¹) x := by rw [hmul]
      _ = FullShift.leftShift (g₀ ^ m) (FullShift.leftShift (g₀ ^ n)⁻¹ x) :=
          leftShift_mul _ _ x
      _ = FullShift.leftShift (g₀ ^ m) (FullShift.leftShift (g₀ ^ m)⁻¹ x) := by rw [← hval]
      _ = x := leftShift_leftShift_inv _ x
  refine ⟨g₀ ^ (n - m), hpow_mem, orderOf_eq_zero_iff'.mpr fun k hk hpow ↦ ?_⟩
  have hprod : g₀ ^ ((n - m) * k) = 1 := by rwa [pow_mul]
  exact absurd (orderOf_dvd_of_pow_eq_one hprod) (by
    rw [hg₀, zero_dvd_iff]
    exact Nat.mul_ne_zero (Nat.sub_pos_of_lt hlt).ne' hk.ne')

end Periodicity

/-! ### 3. Separation Witnesses on `Multiplicative ℤ → Fin 2` -/

section Examples

/-- The indicator configuration at `1` on `Multiplicative ℤ → Fin 2`. -/
@[expose] def indicatorOneInt (g : Multiplicative ℤ) : Fin 2 :=
  if g = 1 then 1 else 0

/-- Definitional expansion of `indicatorOneInt`. -/
theorem indicatorOneInt_def :
    indicatorOneInt = fun g : Multiplicative ℤ ↦ if g = 1 then (1 : Fin 2) else 0 := rfl

/-- Evaluation of `indicatorOneInt` at `g : Multiplicative ℤ`. -/
@[simp, grind =]
theorem indicatorOneInt_apply (g : Multiplicative ℤ) :
    indicatorOneInt g = if g = 1 then 1 else 0 := rfl

/-- The constant configuration `0` on `Multiplicative ℤ → Fin 2` is both strongly periodic and
weakly periodic. -/
theorem constZeroInt_stronglyPeriodic_and_weaklyPeriodic :
    IsStronglyPeriodic (fun _ : Multiplicative ℤ ↦ (0 : Fin 2)) ∧
      IsWeaklyPeriodic (fun _ : Multiplicative ℤ ↦ (0 : Fin 2)) :=
  ⟨isStronglyPeriodic_const (0 : Fin 2), Multiplicative.ofAdd (1 : ℤ), by ext h; rfl,
    orderOf_eq_zero_iff.mpr Int.not_isOfFinOrder_ofAdd_one⟩

/-- The indicator configuration at `1` on `Multiplicative ℤ → Fin 2` is neither weakly periodic
nor strongly periodic. -/
theorem indicatorOneInt_not_weaklyPeriodic_and_not_stronglyPeriodic :
    ¬ IsWeaklyPeriodic indicatorOneInt ∧ ¬ IsStronglyPeriodic indicatorOneInt := by
  have hstab : shiftStabilizer indicatorOneInt = ⊥ := by
    ext g
    rw [Subgroup.mem_bot, mem_shiftStabilizer_iff_forall]
    refine ⟨fun h ↦ ?_, fun hg h ↦ by simp only [hg, one_mul]⟩
    by_contra hg1
    have h1 := h g⁻¹
    simp only [indicatorOneInt_apply, mul_inv_cancel, ↓reduceIte, inv_eq_one, hg1] at h1
    exact one_ne_zero h1
  refine ⟨fun ⟨g, hg, hord⟩ ↦ ?_, ?_⟩
  · rw [hstab, Subgroup.mem_bot] at hg
    subst hg
    rw [orderOf_one] at hord
    exact one_ne_zero hord
  · rw [isStronglyPeriodic_iff_finiteIndex, hstab, Subgroup.finiteIndex_iff, Subgroup.index_bot,
      not_not, Nat.card_eq_zero]
    exact Or.inr inferInstance

end Examples

end SymbolicDynamics.FullShift
