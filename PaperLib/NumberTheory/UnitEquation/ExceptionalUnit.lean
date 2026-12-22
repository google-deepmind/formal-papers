module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exceptional Units, Anharmonic Symmetries, and Lenstra Unit Cliques

This module develops Trygve Nagell's exceptional units and Hendrik W. Lenstra Jr.'s unit-difference
cliques over associative and commutative rings with identity, establishing their bridge to
`TauCeti.IsNondegenerateSolution`, functoriality and direct-product decompositions, the $S_3$
anharmonic cross-ratio action on exceptional units, proper-ideal residue bounds and index-$2$
obstructions, and exact prime-power and Chinese-Remainder formulas over `ZMod`, following.

## Main declarations

* `Ring.IsExceptionalUnit`, `Ring.exceptionalUnitSet`, `Units.IsExceptional`,
  `Units.exceptionalSet`, `Units.exceptionalEquivRing`,
  `Ring.isExceptionalUnit_iff_exists_units_add_eq_one`,
  `Ring.isNondegenerateSolution_of_units_add_eq_one`, `Ring.IsExceptionalClique`: exceptional units
  $E(R)$, $\mathcal{E}(R)$, `TauCeti.IsNondegenerateSolution` bridge, and unit-difference cliques.
* `Ring.IsExceptionalUnit.map`, `Ring.IsExceptionalClique.injOn_ringHom`,
  `Ring.exceptionalUnitProdEquiv`, `RingEquiv.exceptionalUnitEquiv`,
  `Units.exceptionalComplementEquiv`, `Units.exceptionalInvEquiv`, `Units.exceptionalCycleEquiv`,
  `Ring.natCard_exceptionalUnit_of_field`,
  `Ring.exceptionalUnitSet_int`: functoriality, product decomposition, anharmonic $S_3$ involutions
  and $3$-cycle, finite-field ($q - 2$) count, and $E(\mathbb{Z}) = \emptyset$.
* `Ring.cliqueNormalizeEquiv`, `Ring.IsExceptionalClique.normalize_mem_and_sdiff_subset`,
  `Ring.IsExceptionalClique.insert_zero_insert_one`,
  `Ring.exists_finset_card_ge_three_isExceptionalClique_iff`,
  `Ring.IsExceptionalClique.card_le_quotient`,
  `Ring.exceptionalUnitSet_eq_empty_of_card_quotient_eq_two`,
  `Ring.isExceptionalUnit_zmod_prime_pow_iff`, `Ring.natCard_exceptionalUnit_zmod_prime_pow`,
  `Ring.nonempty_exceptionalUnitSet_zmod_iff`, `Ring.exceptionalUnitSet_zmod_eq_empty_iff`:
  Lenstra normalization, proper-ideal residue bounds, and `ZMod` prime-power and parity formulas.
* `Ring.exists_isExceptionalUnit_and_not_zmod_five`, `Ring.exists_isExceptionalUnit_and_not_rat`,
  `Ring.exists_isExceptional_and_not_rat`, `Ring.isExceptionalClique_zero_one_half_rat`,
  `Ring.not_isExceptionalClique_zero_two_int`: concrete positive and negative witnesses on `ZMod 5`,
  `ℚ`, and `ℤ`.

## References

* Elchin Hasanalizade, *On a conjecture of Deaconescu*, arXiv:2206.10355 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Exceptional Units and Unit-Difference Cliques -/

namespace Ring

section Basic

variable {R : Type*} [Ring R]

/-- An element `u` of a ring `R` is an *exceptional unit* if both `u` and `1 - u` are units of
`R`, equivalently if `(u, 1 - u)` solves the unscaled two-term unit equation `x + y = 1` in `Rˣ`. -/
def IsExceptionalUnit (u : R) : Prop := IsUnit u ∧ IsUnit (1 - u)

/-- Definitional characterization of `Ring.IsExceptionalUnit`. -/
theorem isExceptionalUnit_def (u : R) : IsExceptionalUnit u ↔ IsUnit u ∧ IsUnit (1 - u) := Iff.rfl

/-- Unfolding `@[simp]` characterization of `Ring.IsExceptionalUnit`. -/
@[simp, grind =] theorem isExceptionalUnit_iff {u : R} :
    IsExceptionalUnit u ↔ IsUnit u ∧ IsUnit (1 - u) := Iff.rfl

/-- Every exceptional unit of `R` is a unit of `R`. -/
theorem IsExceptionalUnit.isUnit {u : R} (hu : IsExceptionalUnit u) : IsUnit u := hu.1

/-- If `u` is an exceptional unit of `R`, then `1 - u` is a unit of `R`. -/
theorem IsExceptionalUnit.isUnit_one_sub {u : R} (hu : IsExceptionalUnit u) : IsUnit (1 - u) := hu.2

/-- Complement symmetry on exceptional units: if `u` is an exceptional unit, so is `1 - u`. -/
theorem IsExceptionalUnit.one_sub {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (1 - u) := ⟨hu.2, by simpa [sub_sub_cancel] using hu.1⟩

/-- Equivalence of exceptionality for `1 - u` and `u`. -/
theorem isExceptionalUnit_one_sub_iff {u : R} : IsExceptionalUnit (1 - u) ↔ IsExceptionalUnit u :=
  ⟨fun h ↦ by simpa [sub_sub_cancel] using h.one_sub, IsExceptionalUnit.one_sub⟩

variable (R) in
/-- The set `E(R) = {u ∈ R | IsUnit u ∧ IsUnit (1 - u)}` of exceptional units of a ring `R`. -/
def exceptionalUnitSet : Set R := {u | IsExceptionalUnit u}

variable (R) in
/-- Set-builder definition of `Ring.exceptionalUnitSet`. -/
theorem exceptionalUnitSet_def : exceptionalUnitSet R = {u | IsExceptionalUnit u} := rfl

/-- Membership characterization for `Ring.exceptionalUnitSet`. -/
@[simp, grind =] theorem mem_exceptionalUnitSet {u : R} :
    u ∈ exceptionalUnitSet R ↔ IsExceptionalUnit u := Iff.rfl

/-- An element `u : R` is an exceptional unit if and only if it is the first coordinate of a pair
of units `(x, y) ∈ Rˣ × Rˣ` solving `(x : R) + y = 1`. -/
theorem isExceptionalUnit_iff_exists_units_add_eq_one {u : R} :
    IsExceptionalUnit u ↔ ∃ x y : Rˣ, (x : R) = u ∧ (x : R) + y = 1 := by
  refine ⟨fun ⟨hu, h1u⟩ ↦ ⟨hu.unit, h1u.unit, hu.unit_spec, ?_⟩, ?_⟩
  · simp [IsUnit.unit_spec]
  · rintro ⟨x, y, rfl, hxy⟩
    refine ⟨x.isUnit, ?_⟩
    have hy : 1 - (x : R) = y := (eq_sub_of_add_eq' hxy).symm
    exact hy ▸ y.isUnit

/-- Over a nontrivial ring `R`, any solution `(x, y) ∈ Rˣ × Rˣ` of `(x : R) + y = 1` is a
nondegenerate solution (`TauCeti.IsNondegenerateSolution`) of the two-term linear equation with
coefficients `![1, 1]`. -/
theorem isNondegenerateSolution_of_units_add_eq_one [Nontrivial R] {x y : Rˣ}
    (hxy : (x : R) + y = 1) :
    TauCeti.IsNondegenerateSolution ![1, 1] ![(x : R), (y : R)] := by
  rw [TauCeti.isNondegenerateSolution_fin_two_iff]
  simp [hxy, Units.ne_zero]

/-- In a nontrivial ring, `0` is never an exceptional unit. -/
theorem not_isExceptionalUnit_zero [Nontrivial R] : ¬ IsExceptionalUnit (0 : R) :=
  fun h ↦ not_isUnit_zero h.isUnit

/-- In a nontrivial ring, `1` is never an exceptional unit. -/
theorem not_isExceptionalUnit_one [Nontrivial R] : ¬ IsExceptionalUnit (1 : R) :=
  fun h ↦ not_isUnit_zero (by simpa only [sub_self] using h.isUnit_one_sub)

/-- A subset `C ⊆ R` is an *exceptional clique* (or *Lenstra unit-difference clique*) if for all
distinct `x, y ∈ C` (`x ≠ y`), the difference `x - y` is a unit of `R`. -/
def IsExceptionalClique (C : Set R) : Prop := C.Pairwise fun x y ↦ IsUnit (x - y)

/-- Definitional pairwise characterization of `Ring.IsExceptionalClique`. -/
theorem isExceptionalClique_def (C : Set R) :
    IsExceptionalClique C ↔ C.Pairwise fun x y ↦ IsUnit (x - y) := Iff.rfl

/-- Elementwise characterization of `Ring.IsExceptionalClique`. -/
theorem isExceptionalClique_iff {C : Set R} :
    IsExceptionalClique C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≠ y → IsUnit (x - y) := Iff.rfl

/-- Every subset of an exceptional clique is an exceptional clique. -/
theorem IsExceptionalClique.mono {C D : Set R} (hD : IsExceptionalClique D) (hCD : C ⊆ D) :
    IsExceptionalClique C := Set.Pairwise.mono hCD hD

/-- The empty subset of a ring `R` is trivially an exceptional clique. -/
@[simp] theorem isExceptionalClique_empty : IsExceptionalClique (∅ : Set R) := Set.pairwise_empty _

/-- Every singleton subset `{a}` of a ring `R` is trivially an exceptional clique. -/
@[simp] theorem isExceptionalClique_singleton (a : R) : IsExceptionalClique ({a} : Set R) :=
  Set.pairwise_singleton a _

/-- The pair `{0, 1}` forms an exceptional clique in every ring `R`. -/
theorem isExceptionalClique_zero_one : IsExceptionalClique ({0, 1} : Set R) := by
  intro x hx y hy hxy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · simp
  · simp
  · exact (hxy rfl).elim

end Basic

end Ring

namespace Units

section Basic

variable {R : Type*} [Ring R]

/-- A unit `u : Rˣ` is *exceptional* if `1 - (u : R)` is also a unit of `R`. -/
def IsExceptional (u : Rˣ) : Prop := IsUnit (1 - (u : R))

/-- Definitional characterization of `Units.IsExceptional`. -/
theorem isExceptional_def (u : Rˣ) : IsExceptional u ↔ IsUnit (1 - (u : R)) := Iff.rfl

/-- Unfolding `@[simp]` characterization of `Units.IsExceptional`. -/
@[simp, grind =] theorem isExceptional_iff {u : Rˣ} :
    IsExceptional u ↔ IsUnit (1 - (u : R)) := Iff.rfl

/-- Coercion of an exceptional unit `u : Rˣ` satisfies `Ring.IsExceptionalUnit`. -/
theorem IsExceptional.isExceptionalUnit {u : Rˣ} (hu : IsExceptional u) :
    Ring.IsExceptionalUnit (u : R) := ⟨u.isUnit, hu⟩

/-- A unit `u : Rˣ` satisfies `Ring.IsExceptionalUnit (u : R)` iff `Units.IsExceptional u`. -/
theorem isExceptionalUnit_val_iff {u : Rˣ} :
    Ring.IsExceptionalUnit (u : R) ↔ IsExceptional u := ⟨fun h ↦ h.2, fun h ↦ ⟨u.isUnit, h⟩⟩

/-- In a nontrivial ring `R`, the identity unit `(1 : Rˣ)` is never exceptional. -/
theorem not_isExceptional_one [Nontrivial R] : ¬ IsExceptional (1 : Rˣ) :=
  fun h ↦ Ring.not_isExceptionalUnit_one (R := R) (by simpa using h.isExceptionalUnit)

variable (R) in
/-- The set `ℰ(R) = {u ∈ Rˣ | IsUnit (1 - (u : R))}` of exceptional units inside `Rˣ`. -/
def exceptionalSet : Set Rˣ := {u | IsExceptional u}

variable (R) in
/-- Set-builder definition of `Units.exceptionalSet`. -/
theorem exceptionalSet_def : exceptionalSet R = {u | IsExceptional u} := rfl

/-- Membership characterization for `Units.exceptionalSet`. -/
@[simp, grind =] theorem mem_exceptionalSet {u : Rˣ} :
    u ∈ exceptionalSet R ↔ IsExceptional u := Iff.rfl

end Basic

/-- Canonical equivalence between `{u : Rˣ // Units.IsExceptional u}` and
`{u : R // Ring.IsExceptionalUnit u}` given by coercion `Rˣ → R` and `IsUnit.unit`. -/
noncomputable def exceptionalEquivRing (R : Type*) [Ring R] :
    {u : Rˣ // IsExceptional u} ≃ {u : R // Ring.IsExceptionalUnit u} where
  toFun u := ⟨(u.val : R), u.property.isExceptionalUnit⟩
  invFun u := ⟨u.property.1.unit, by simpa only [isExceptional_iff,
    IsUnit.unit_spec] using u.property.2⟩
  left_inv u := Subtype.ext (Units.ext u.val.isUnit.unit_spec)
  right_inv u := Subtype.ext u.property.1.unit_spec

/-- Forward evaluation of `Units.exceptionalEquivRing`. -/
@[simp] theorem exceptionalEquivRing_apply {R : Type*} [Ring R] (u : {u : Rˣ // IsExceptional u}) :
    (exceptionalEquivRing R u).val = (u.val : R) := rfl

/-- Inverse evaluation of `Units.exceptionalEquivRing`. -/
@[simp] theorem exceptionalEquivRing_symm_apply {R : Type*} [Ring R]
    (u : {u : R // Ring.IsExceptionalUnit u}) :
    ((exceptionalEquivRing R).symm u).val = u.property.1.unit := rfl

/-- Underlying ring value of `(Units.exceptionalEquivRing R).symm u`. -/
theorem exceptionalEquivRing_symm_apply_val {R : Type*} [Ring R]
    (u : {u : R // Ring.IsExceptionalUnit u}) :
    (((exceptionalEquivRing R).symm u).val : R) = u.val := u.property.1.unit_spec

end Units

/-! ### 2. Functoriality, Product Decomposition, Anharmonic Symmetries, Fields, and Integers -/

namespace Ring

section Functoriality

variable {R S : Type*} [Ring R] [Ring S]

/-- Every unital ring homomorphism preserves exceptional units. -/
theorem IsExceptionalUnit.map (φ : R →+* S) {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (φ u) := by
  refine ⟨hu.1.map φ, ?_⟩
  have hsub : 1 - φ u = φ (1 - u) := by simp
  exact hsub ▸ hu.2.map φ

/-- Image inclusion `φ '' E(R) ⊆ E(S)` under a unital ring homomorphism `φ : R →+* S`. -/
theorem image_exceptionalUnitSet_subset (φ : R →+* S) :
    φ '' exceptionalUnitSet R ⊆ exceptionalUnitSet S := by
  rintro _ ⟨u, hu, rfl⟩
  exact hu.map φ

/-- Over a nontrivial codomain `S`, every unital ring homomorphism `φ : R →+* S` is injective on
any exceptional clique `C ⊆ R`. -/
theorem IsExceptionalClique.injOn_ringHom [Nontrivial S] {C : Set R}
    (hC : IsExceptionalClique C) (φ : R →+* S) :
    Set.InjOn φ C := by
  intro x hx y hy hxy
  by_contra hne
  have hunit : IsUnit (φ (x - y)) := (hC hx hy hne).map φ
  rw [map_sub, hxy, sub_self] at hunit
  exact not_isUnit_zero hunit

/-- Every unital ring homomorphism `φ : R →+* S` maps any exceptional clique `C ⊆ R` onto an
exceptional clique `φ '' C ⊆ S`. -/
theorem IsExceptionalClique.image_ringHom {C : Set R}
    (hC : IsExceptionalClique C) (φ : R →+* S) :
    IsExceptionalClique (φ '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg φ h)
  have hsub : φ x - φ y = φ (x - y) := (map_sub φ x y).symm
  exact hsub ▸ (hC hx hy hxy).map φ

/-- Ring isomorphisms preserve and reflect exceptional units. -/
theorem isExceptionalUnit_ringEquiv_iff (e : R ≃+* S) {u : R} :
    IsExceptionalUnit (e u) ↔ IsExceptionalUnit u :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Ring isomorphisms map `exceptionalUnitSet` bijectively onto `exceptionalUnitSet`. -/
theorem image_exceptionalUnitSet_ringEquiv (e : R ≃+* S) :
    e '' exceptionalUnitSet R = exceptionalUnitSet S := by
  ext v
  refine ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu.map e.toRingHom,
    fun hv ↦ ⟨e.symm v, hv.map e.symm.toRingHom, e.apply_symm_apply v⟩⟩

/-- Coordinatewise characterization of exceptional units in a direct product of rings `R × S`. -/
theorem isExceptionalUnit_prod_iff {p : R × S} :
    IsExceptionalUnit p ↔ IsExceptionalUnit p.1 ∧ IsExceptionalUnit p.2 := by
  have h1 : IsUnit p ↔ IsUnit p.1 ∧ IsUnit p.2 := Prod.isUnit_iff
  have h2 : IsUnit (1 - p) ↔ IsUnit (1 - p.1) ∧ IsUnit (1 - p.2) := Prod.isUnit_iff
  rw [isExceptionalUnit_def p, isExceptionalUnit_def p.1, isExceptionalUnit_def p.2, h1, h2]
  exact and_and_and_comm

end Functoriality

/-- The exceptional unit set of a product ring decomposes as the Cartesian product
`E(R × S) = E(R) ×ˢ E(S)`. -/
@[simp] theorem exceptionalUnitSet_prod (R S : Type*) [Ring R] [Ring S] :
    exceptionalUnitSet (R × S) = exceptionalUnitSet R ×ˢ exceptionalUnitSet S := by
  ext p
  rw [mem_exceptionalUnitSet, Set.mem_prod, mem_exceptionalUnitSet, mem_exceptionalUnitSet,
    isExceptionalUnit_prod_iff]

/-- Explicit equivalence between exceptional units of `R × S` and pairs of exceptional units of
`R` and `S`. -/
def exceptionalUnitProdEquiv (R S : Type*) [Ring R] [Ring S] :
    {p : R × S // IsExceptionalUnit p} ≃
      {u : R // IsExceptionalUnit u} × {v : S // IsExceptionalUnit v} where
  toFun p := (⟨p.val.1, (isExceptionalUnit_prod_iff.mp p.property).1⟩,
    ⟨p.val.2, (isExceptionalUnit_prod_iff.mp p.property).2⟩)
  invFun q := ⟨(q.1.val, q.2.val), isExceptionalUnit_prod_iff.mpr ⟨q.1.property, q.2.property⟩⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Forward evaluation of `Ring.exceptionalUnitProdEquiv`. -/
@[simp] theorem exceptionalUnitProdEquiv_apply {R S : Type*} [Ring R] [Ring S]
    (p : {p : R × S // IsExceptionalUnit p}) :
    exceptionalUnitProdEquiv R S p =
      (⟨p.val.1, (isExceptionalUnit_prod_iff.mp p.property).1⟩,
        ⟨p.val.2, (isExceptionalUnit_prod_iff.mp p.property).2⟩) := rfl

/-- Inverse evaluation of `Ring.exceptionalUnitProdEquiv`. -/
@[simp] theorem exceptionalUnitProdEquiv_symm_apply {R S : Type*} [Ring R] [Ring S]
    (q : {u : R // IsExceptionalUnit u} × {v : S // IsExceptionalUnit v}) :
    ((exceptionalUnitProdEquiv R S).symm q).val = (q.1.val, q.2.val) := rfl

/-- Multiplicativity of `Nat.card` on exceptional units across direct products of rings. -/
theorem natCard_exceptionalUnit_prod (R S : Type*) [Ring R] [Ring S] :
    Nat.card {p : R × S // IsExceptionalUnit p} =
      Nat.card {u : R // IsExceptionalUnit u} * Nat.card {v : S // IsExceptionalUnit v} := by
  rw [Nat.card_congr (exceptionalUnitProdEquiv R S), Nat.card_prod]

end Ring

namespace RingEquiv

variable {R S : Type*} [Ring R] [Ring S]

/-- Explicit equivalence between `{u : R // Ring.IsExceptionalUnit u}` and
`{v : S // Ring.IsExceptionalUnit v}` induced by a ring isomorphism `e : R ≃+* S`. -/
def exceptionalUnitEquiv (e : R ≃+* S) :
    {u : R // Ring.IsExceptionalUnit u} ≃ {v : S // Ring.IsExceptionalUnit v} where
  toFun u := ⟨e u.val, u.property.map e.toRingHom⟩
  invFun v := ⟨e.symm v.val, v.property.map e.symm.toRingHom⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

/-- Forward evaluation of `RingEquiv.exceptionalUnitEquiv`. -/
@[simp] theorem exceptionalUnitEquiv_apply (e : R ≃+* S) (u : {u : R // Ring.IsExceptionalUnit u}) :
    (e.exceptionalUnitEquiv u).val = e u.val := rfl

/-- Inverse evaluation of `RingEquiv.exceptionalUnitEquiv`. -/
@[simp]
theorem exceptionalUnitEquiv_symm_apply (e : R ≃+* S) (v : {v : S // Ring.IsExceptionalUnit v}) :
    (e.exceptionalUnitEquiv.symm v).val = e.symm v.val := rfl

/-- Ring isomorphisms preserve `Nat.card` of exceptional units. -/
theorem natCard_exceptionalUnit_eq (e : R ≃+* S) :
    Nat.card {u : R // Ring.IsExceptionalUnit u} =
      Nat.card {v : S // Ring.IsExceptionalUnit v} := Nat.card_congr e.exceptionalUnitEquiv

end RingEquiv

namespace Units

section AnharmonicHelpers

variable {R : Type*} [CommRing R]

/-- If `u : Rˣ` is an exceptional unit, its multiplicative inverse `u⁻¹` is also exceptional:
`1 - u⁻¹ = -(1 - u) * u⁻¹` is a product of units. -/
theorem IsExceptional.inv {u : Rˣ} (hu : IsExceptional u) : IsExceptional u⁻¹ := by
  rw [isExceptional_iff]
  have hid : (1 : R) - (↑u⁻¹ : R) = -(1 - (u : R)) * (↑u⁻¹ : R) := by
    calc (1 : R) - (↑u⁻¹ : R) = (u : R) * (↑u⁻¹ : R) - (↑u⁻¹ : R) := by rw [Units.mul_inv]
      _ = -(1 - (u : R)) * (↑u⁻¹ : R) := by ring
  rw [hid]
  exact hu.neg.mul u⁻¹.isUnit

/-- Inversion invariance of `Units.IsExceptional`: `u⁻¹` is exceptional iff `u` is exceptional. -/
theorem isExceptional_inv_iff {u : Rˣ} :
    IsExceptional u⁻¹ ↔ IsExceptional u := ⟨fun h ↦ inv_inv u ▸ h.inv, IsExceptional.inv⟩

/-- For an exceptional unit `u : Rˣ`, the unit `((isExceptional_def u).mp hu).unit` of `1 - u`
is itself exceptional. -/
theorem IsExceptional.complement {u : Rˣ} (hu : IsExceptional u) :
    IsExceptional ((isExceptional_def u).mp hu).unit := by
  rw [isExceptional_def, IsUnit.unit_spec, sub_sub_cancel]
  exact u.isUnit

end AnharmonicHelpers

/-- The *complement involution* `τ(u) = 1 - u` on `{u : Rˣ // Units.IsExceptional u}`. -/
noncomputable def exceptionalComplementEquiv (R : Type*) [CommRing R] :
    {u : Rˣ // IsExceptional u} ≃ {u : Rˣ // IsExceptional u} :=
  let f : {u : Rˣ // IsExceptional u} → {u : Rˣ // IsExceptional u} :=
    fun u ↦ ⟨((isExceptional_def u.val).mp u.property).unit, u.property.complement⟩
  have hf : Function.Involutive f := fun u ↦
    Subtype.ext (Units.ext (by simp only [f, IsUnit.unit_spec, sub_sub_cancel]))
  { toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf }

/-- Underlying ring value of `Units.exceptionalComplementEquiv R u` is `1 - u`. -/
@[simp] theorem exceptionalComplementEquiv_val {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    (((exceptionalComplementEquiv R u).val : Rˣ) : R) = 1 - (u.val : R) :=
  ((isExceptional_def u.val).mp u.property).unit_spec

/-- `Units.exceptionalComplementEquiv R` is its own inverse equivalence. -/
@[simp] theorem exceptionalComplementEquiv_symm (R : Type*) [CommRing R] :
    (exceptionalComplementEquiv R).symm = exceptionalComplementEquiv R := by ext; rfl

/-- Applying `Units.exceptionalComplementEquiv R` twice returns `u`. -/
@[simp] theorem exceptionalComplementEquiv_apply_apply {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    exceptionalComplementEquiv R (exceptionalComplementEquiv R u) = u :=
  (exceptionalComplementEquiv R).left_inv u

/-- The complement equivalence `τ(u) = 1 - u` on exceptional units is an involution. -/
theorem exceptionalComplementEquiv_involutive (R : Type*) [CommRing R] :
    Function.Involutive (exceptionalComplementEquiv R) := exceptionalComplementEquiv_apply_apply

/-- The *inversion involution* `ι(u) = u⁻¹` on `{u : Rˣ // Units.IsExceptional u}`. -/
def exceptionalInvEquiv (R : Type*) [CommRing R] :
    {u : Rˣ // IsExceptional u} ≃ {u : Rˣ // IsExceptional u} where
  toFun u := ⟨u.val⁻¹, u.property.inv⟩
  invFun u := ⟨u.val⁻¹, u.property.inv⟩
  left_inv u := Subtype.ext (inv_inv u.val)
  right_inv u := Subtype.ext (inv_inv u.val)

/-- Underlying unit of `Units.exceptionalInvEquiv R u` is `u.1⁻¹`. -/
@[simp] theorem exceptionalInvEquiv_coe {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    (exceptionalInvEquiv R u).val = u.val⁻¹ := rfl

/-- Underlying ring value of `Units.exceptionalInvEquiv R u` is `(↑u.1⁻¹ : R)`. -/
theorem exceptionalInvEquiv_val {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    (((exceptionalInvEquiv R u).val : Rˣ) : R) = (↑u.val⁻¹ : R) := rfl

/-- `Units.exceptionalInvEquiv R` is its own inverse equivalence. -/
@[simp] theorem exceptionalInvEquiv_symm (R : Type*) [CommRing R] :
    (exceptionalInvEquiv R).symm = exceptionalInvEquiv R := by ext; rfl

/-- Applying `Units.exceptionalInvEquiv R` twice returns `u`. -/
@[simp] theorem exceptionalInvEquiv_apply_apply {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    exceptionalInvEquiv R (exceptionalInvEquiv R u) = u := Subtype.ext (inv_inv u.val)

/-- The inversion equivalence `ι(u) = u⁻¹` on exceptional units is an involution. -/
theorem exceptionalInvEquiv_involutive (R : Type*) [CommRing R] :
    Function.Involutive (exceptionalInvEquiv R) := exceptionalInvEquiv_apply_apply

/-- The order-`3` anharmonic cycle `σ := τ ∘ ι` (`u ↦ 1 - u⁻¹`) on
`{u : Rˣ // Units.IsExceptional u}`, defined as
`exceptionalInvEquiv.trans exceptionalComplementEquiv`. -/
noncomputable def exceptionalCycleEquiv (R : Type*) [CommRing R] :
    {u : Rˣ // IsExceptional u} ≃ {u : Rˣ // IsExceptional u} :=
  (exceptionalInvEquiv R).trans (exceptionalComplementEquiv R)

/-- Definitional factorization of `Units.exceptionalCycleEquiv` as `ι.trans τ`. -/
theorem exceptionalCycleEquiv_def (R : Type*) [CommRing R] :
    exceptionalCycleEquiv R = (exceptionalInvEquiv R).trans (exceptionalComplementEquiv R) := rfl

/-- Forward evaluation of `Units.exceptionalCycleEquiv` as `τ (ι u)`. -/
@[simp] theorem exceptionalCycleEquiv_apply {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    exceptionalCycleEquiv R u = exceptionalComplementEquiv R (exceptionalInvEquiv R u) := rfl

/-- On underlying ring elements, `exceptionalCycleEquiv R u` equals `1 - u⁻¹`. -/
theorem exceptionalCycleEquiv_val {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    (((exceptionalCycleEquiv R u).val : Rˣ) : R) = 1 - (↑u.val⁻¹ : R) := by
  simp

/-- Applying `σ = τ ∘ ι` twice equals `ι ∘ τ`, sending `u` to `(1 - u)⁻¹`. -/
theorem exceptionalCycleEquiv_sq_eq {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    exceptionalCycleEquiv R (exceptionalCycleEquiv R u) =
      exceptionalInvEquiv R (exceptionalComplementEquiv R u) := by
  apply Subtype.ext
  apply Units.ext
  let v : Rˣ := (exceptionalComplementEquiv R u).val
  have hv : (v : R) = 1 - (u.val : R) := exceptionalComplementEquiv_val u
  let w : Rˣ := (exceptionalCycleEquiv R u).val
  have hw : (w : R) = 1 - (↑u.val⁻¹ : R) := exceptionalCycleEquiv_val u
  have hwu : (w : R) * (u.val : R) = -(v : R) := by
    rw [hw, hv, sub_mul, one_mul, Units.inv_mul]
    ring
  have hw_inv : (↑w⁻¹ : R) = -(u.val : R) * (↑v⁻¹ : R) := by
    calc (↑w⁻¹ : R) = (↑w⁻¹ : R) * ((v : R) * (↑v⁻¹ : R)) := by rw [v.mul_inv, mul_one]
      _ = (↑w⁻¹ : R) * (-((w : R) * (u.val : R)) * (↑v⁻¹ : R)) := by rw [hwu, neg_neg]
      _ = ((↑w⁻¹ : R) * (w : R)) * (-(u.val : R) * (↑v⁻¹ : R)) := by ring
      _ = -(u.val : R) * (↑v⁻¹ : R) := by rw [w.inv_mul, one_mul]
  change (((exceptionalCycleEquiv R (exceptionalCycleEquiv R u)).val : Rˣ) : R) =
    (((exceptionalInvEquiv R (exceptionalComplementEquiv R u)).val : Rˣ) : R)
  rw [exceptionalCycleEquiv_val, exceptionalInvEquiv_val]
  change 1 - (↑w⁻¹ : R) = (↑v⁻¹ : R)
  rw [hw_inv]
  calc 1 - -(u.val : R) * (↑v⁻¹ : R)
    _ = ((v : R) + (u.val : R)) * (↑v⁻¹ : R) := by rw [← v.mul_inv]; ring
    _ = (↑v⁻¹ : R) := by rw [hv, sub_add_cancel, one_mul]

/-- On underlying ring elements, `(exceptionalCycleEquiv R)^[2] u` equals `(1 - u)⁻¹`. -/
theorem exceptionalCycleEquiv_iterate_two_val {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    ((((exceptionalCycleEquiv R)^[2] u).val : Rˣ) : R) =
      (↑((exceptionalComplementEquiv R u).val)⁻¹ : R) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [exceptionalCycleEquiv_sq_eq, exceptionalInvEquiv_val]

/-- The anharmonic cycle `σ = τ ∘ ι` has order dividing `3`: `σ^[3] u = u`. -/
@[simp] theorem exceptionalCycleEquiv_iterate_three {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    (exceptionalCycleEquiv R)^[3] u = u := by
  have h2 := exceptionalCycleEquiv_sq_eq u
  change exceptionalCycleEquiv R (exceptionalCycleEquiv R (exceptionalCycleEquiv R u)) = u
  rw [h2, exceptionalCycleEquiv_apply,
    exceptionalInvEquiv_apply_apply, exceptionalComplementEquiv_apply_apply]

/-- Symmetric-group $S_3$ braid relation `τ ∘ ι ∘ τ = ι ∘ τ ∘ ι` on exceptional units. -/
theorem exceptionalComplementEquiv_inv_complement {R : Type*} [CommRing R]
    (u : {u : Rˣ // IsExceptional u}) :
    exceptionalComplementEquiv R (exceptionalInvEquiv R (exceptionalComplementEquiv R u)) =
      exceptionalInvEquiv R (exceptionalComplementEquiv R (exceptionalInvEquiv R u)) := by
  have hsq := exceptionalCycleEquiv_sq_eq (exceptionalInvEquiv R u)
  rw [exceptionalCycleEquiv_apply, exceptionalCycleEquiv_apply,
    exceptionalInvEquiv_apply_apply] at hsq
  exact hsq

end Units

namespace Ring

/-- Over a division ring `F`, an element `x : F` is an exceptional unit if and only if
`x ≠ 0` and `x ≠ 1`. -/
theorem isExceptionalUnit_divisionRing_iff {F : Type*} [DivisionRing F] {x : F} :
    IsExceptionalUnit x ↔ x ≠ 0 ∧ x ≠ 1 := by
  rw [isExceptionalUnit_def, isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero,
    ne_comm (a := (1 : F))]

/-- Over a division ring `F`, the exceptional unit set is `F \ {0, 1}`. -/
theorem exceptionalUnitSet_divisionRing (F : Type*) [DivisionRing F] :
    exceptionalUnitSet F = ({0, 1} : Set F)ᶜ := by
  ext x
  rw [mem_exceptionalUnitSet, isExceptionalUnit_divisionRing_iff]
  simp [not_or]

/-- Over a finite field `F`, adding the two excluded elements `0` and `1` to the exceptional units
recovers `Fintype.card F`. -/
theorem natCard_exceptionalUnit_add_two_of_field (F : Type*) [Field F] [Fintype F] :
    Nat.card {x : F // IsExceptionalUnit x} + 2 = Fintype.card F := by
  classical
  have hcard : Nat.card {x : F // IsExceptionalUnit x} =
      ((Finset.univ : Finset F) \ {0, 1}).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ((Finset.univ : Finset F) \ {0, 1})]
    intro x
    rw [isExceptionalUnit_divisionRing_iff]
    simp [not_or]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({0, 1} : Finset F))
  rwa [Finset.card_univ, Finset.card_pair zero_ne_one, ← hcard] at hsdiff

/-- Over a finite field `F` of cardinality `q`, there are `q - 2` exceptional units. -/
theorem natCard_exceptionalUnit_of_field (F : Type*) [Field F] [Fintype F] :
    Nat.card {x : F // IsExceptionalUnit x} = Fintype.card F - 2 := by
  have h := natCard_exceptionalUnit_add_two_of_field F
  omega

/-- No rational integer `n : ℤ` is an exceptional unit. -/
theorem not_isExceptionalUnit_int (n : ℤ) : ¬ IsExceptionalUnit n := by
  rintro ⟨hn, h1n⟩
  rcases Int.isUnit_eq_one_or hn with rfl | rfl
  · simp at h1n
  · have h2 : IsUnit (2 : ℤ) := by simpa using h1n
    rcases Int.isUnit_eq_one_or h2 with h | h <;> omega

/-- The exceptional unit set of `ℤ` is empty: `E(ℤ) = ∅`. -/
@[simp] theorem exceptionalUnitSet_int : exceptionalUnitSet ℤ = ∅ :=
  Set.eq_empty_of_forall_notMem not_isExceptionalUnit_int

/-! ### 3. Lenstra Unit Cliques, Proper-Ideal Residue Bounds, and Modular Formulas -/

section LenstraCliques

variable {R : Type*} [CommRing R]

/-- Explicit affine normalization equivalence `α(x) = (x - ω₀) * u₀⁻¹` associated to a basepoint
`ω₀ : R` and a unit step `u₀ : Rˣ`, with inverse `y ↦ ω₀ + u₀ * y`. -/
def cliqueNormalizeEquiv (ω₀ : R) (u₀ : Rˣ) : R ≃ R where
  toFun x := (x - ω₀) * (↑u₀⁻¹ : R)
  invFun y := ω₀ + (u₀ : R) * y
  left_inv x := by
    calc ω₀ + (u₀ : R) * ((x - ω₀) * (↑u₀⁻¹ : R))
      _ = ω₀ + (x - ω₀) * ((u₀ : R) * (↑u₀⁻¹ : R)) := by ring
      _ = x := by rw [u₀.mul_inv]; ring
  right_inv y := by
    calc (ω₀ + (u₀ : R) * y - ω₀) * (↑u₀⁻¹ : R)
      _ = y * ((u₀ : R) * (↑u₀⁻¹ : R)) := by ring
      _ = y := by rw [u₀.mul_inv, mul_one]

/-- Forward evaluation of `Ring.cliqueNormalizeEquiv`. -/
@[simp] theorem cliqueNormalizeEquiv_apply (ω₀ : R) (u₀ : Rˣ) (x : R) :
    cliqueNormalizeEquiv ω₀ u₀ x = (x - ω₀) * (↑u₀⁻¹ : R) := rfl

/-- Inverse evaluation of `Ring.cliqueNormalizeEquiv`. -/
@[simp] theorem cliqueNormalizeEquiv_symm_apply (ω₀ : R) (u₀ : Rˣ) (y : R) :
    (cliqueNormalizeEquiv ω₀ u₀).symm y = ω₀ + (u₀ : R) * y := rfl

/-- Evaluating `Ring.cliqueNormalizeEquiv ω₀ u₀` at the basepoint `ω₀` gives `0`. -/
theorem cliqueNormalizeEquiv_self (ω₀ : R) (u₀ : Rˣ) : cliqueNormalizeEquiv ω₀ u₀ ω₀ = 0 := by
  simp

/-- Evaluating `cliqueNormalizeEquiv ω₀ u₀` at `ω₁` yields `1` when `(u₀ : R) = ω₁ - ω₀`. -/
theorem cliqueNormalizeEquiv_apply_eq_one {ω₀ ω₁ : R} {u₀ : Rˣ} (hu₀ : (u₀ : R) = ω₁ - ω₀) :
    cliqueNormalizeEquiv ω₀ u₀ ω₁ = 1 := by
  rw [cliqueNormalizeEquiv_apply, ← hu₀, u₀.mul_inv]

/-- Affine normalization preserves exceptional cliques. -/
theorem IsExceptionalClique.image_cliqueNormalizeEquiv {C : Set R} (hC : IsExceptionalClique C)
    (ω₀ : R) (u₀ : Rˣ) :
    IsExceptionalClique (cliqueNormalizeEquiv ω₀ u₀ '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (cliqueNormalizeEquiv ω₀ u₀) h)
  have hdiff : cliqueNormalizeEquiv ω₀ u₀ x - cliqueNormalizeEquiv ω₀ u₀ y =
      (x - y) * (↑u₀⁻¹ : R) := by
    simp only [cliqueNormalizeEquiv_apply]
    ring
  rw [hdiff]
  exact (hC hx hy hxy).mul u₀⁻¹.isUnit

/-- Lenstra's affine normalization: if `C` is an exceptional clique containing `ω₀` and `ω₁` with
`(u₀ : R) = ω₁ - ω₀`, then `C' := cliqueNormalizeEquiv ω₀ u₀ '' C` is an exceptional clique
containing `0` and `1` whose remaining elements `C' \ {0, 1}` all lie in `exceptionalUnitSet R`. -/
theorem IsExceptionalClique.normalize_mem_and_sdiff_subset {C : Set R}
    (hC : IsExceptionalClique C) {ω₀ ω₁ : R} (hω₀ : ω₀ ∈ C) (hω₁ : ω₁ ∈ C)
    {u₀ : Rˣ} (hu₀ : (u₀ : R) = ω₁ - ω₀) :
    0 ∈ cliqueNormalizeEquiv ω₀ u₀ '' C ∧
      1 ∈ cliqueNormalizeEquiv ω₀ u₀ '' C ∧
      (cliqueNormalizeEquiv ω₀ u₀ '' C) \ {0, 1} ⊆ exceptionalUnitSet R := by
  have hC' : IsExceptionalClique (cliqueNormalizeEquiv ω₀ u₀ '' C) :=
    hC.image_cliqueNormalizeEquiv ω₀ u₀
  have h0 : 0 ∈ cliqueNormalizeEquiv ω₀ u₀ '' C :=
    ⟨ω₀, hω₀, cliqueNormalizeEquiv_self ω₀ u₀⟩
  have h1 : 1 ∈ cliqueNormalizeEquiv ω₀ u₀ '' C :=
    ⟨ω₁, hω₁, cliqueNormalizeEquiv_apply_eq_one hu₀⟩
  refine ⟨h0, h1, fun z hz ↦ ?_⟩
  rcases hz with ⟨hzC', hz01⟩
  have hz0 : z ≠ 0 := fun h ↦ hz01 (by simp [h])
  have hz1 : z ≠ 1 := fun h ↦ hz01 (by simp [h])
  rw [mem_exceptionalUnitSet, isExceptionalUnit_iff]
  exact ⟨by simpa using hC' hzC' h0 hz0, by simpa using hC' h1 hzC' hz1.symm⟩

/-- Conversely, for any exceptional clique `D ⊆ E(R)` in a nontrivial commutative ring `R`,
neither `0` nor `1` lies in `D`, and `insert 0 (insert 1 D)` is an exceptional clique of `R`. -/
theorem IsExceptionalClique.insert_zero_insert_one [Nontrivial R] {D : Set R}
    (hD : IsExceptionalClique D) (hDE : D ⊆ exceptionalUnitSet R) :
    0 ∉ D ∧ 1 ∉ D ∧ IsExceptionalClique (insert (0 : R) (insert (1 : R) D)) := by
  have h0D : (0 : R) ∉ D := fun h0 ↦ not_isExceptionalUnit_zero (hDE h0)
  have h1D : (1 : R) ∉ D := fun h1 ↦ not_isExceptionalUnit_one (hDE h1)
  refine ⟨h0D, h1D, fun x hx y hy hxy ↦ ?_⟩
  rcases hx with rfl | rfl | hxD <;> rcases hy with rfl | rfl | hyD
  · exact (hxy rfl).elim
  · simp
  · simpa using (hDE hyD).isUnit.neg
  · simp
  · exact (hxy rfl).elim
  · exact (hDE hyD).isUnit_one_sub
  · simpa using (hDE hxD).isUnit
  · have hneg : x - 1 = -(1 - x) := by ring
    rw [hneg]
    exact (hDE hxD).isUnit_one_sub.neg
  · exact hD hxD hyD hxy

/-- Set cardinality formula `ncard (insert 0 (insert 1 D)) = D.ncard + 2` for any finite subset
`D ⊆ E(R)` in a nontrivial ring `R` (requiring no `[DecidableEq R]`). -/
theorem ncard_insert_zero_insert_one_of_subset_exceptionalUnitSet [Nontrivial R] {D : Set R}
    (hDfin : D.Finite) (hDE : D ⊆ exceptionalUnitSet R) :
    (insert (0 : R) (insert (1 : R) D)).ncard = D.ncard + 2 := by
  have h1D : (1 : R) ∉ D := fun h1 ↦ not_isExceptionalUnit_one (hDE h1)
  have h01D : (0 : R) ∉ insert (1 : R) D := by
    rintro (h01 | h0D)
    · exact zero_ne_one h01
    · exact not_isExceptionalUnit_zero (hDE h0D)
  rw [Set.ncard_insert_of_notMem h01D (hDfin.insert 1), Set.ncard_insert_of_notMem h1D hDfin]

/-- Finset cardinality formula `(insert 0 (insert 1 (s : Set R))).ncard = s.card + 2` when
`(s : Set R) ⊆ exceptionalUnitSet R` in a nontrivial commutative ring `R`, without requiring
`[DecidableEq R]` in the signature. -/
theorem ncard_insert_zero_insert_one_coe_of_subset_exceptionalUnitSet [Nontrivial R]
    {s : Finset R} (hs : (s : Set R) ⊆ exceptionalUnitSet R) :
    (insert (0 : R) (insert (1 : R) (s : Set R))).ncard = s.card + 2 := by
  rw [ncard_insert_zero_insert_one_of_subset_exceptionalUnitSet s.finite_toSet hs,
    Set.ncard_coe_finset]

/-- Finset cardinality formula `(insert 0 (insert 1 s)).card = s.card + 2` when
`(s : Set R) ⊆ exceptionalUnitSet R` in a nontrivial commutative ring `R`. -/
theorem card_insert_zero_insert_one_of_subset_exceptionalUnitSet [Nontrivial R] [DecidableEq R]
    {s : Finset R} (hs : (s : Set R) ⊆ exceptionalUnitSet R) :
    (insert (0 : R) (insert (1 : R) s)).card = s.card + 2 := by
  have h := ncard_insert_zero_insert_one_coe_of_subset_exceptionalUnitSet hs
  simpa only [← Finset.coe_insert, Set.ncard_coe_finset] using h

/-- Over a nontrivial commutative ring `R`, a finite exceptional clique of cardinality at least `3`
exists if and only if `exceptionalUnitSet R` is nonempty. -/
theorem exists_finset_card_ge_three_isExceptionalClique_iff [Nontrivial R] :
    (∃ s : Finset R, 3 ≤ s.card ∧ IsExceptionalClique (s : Set R)) ↔
      (exceptionalUnitSet R).Nonempty := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs3, hC⟩
    have hlt : 2 < s.card := by omega
    obtain ⟨ω₀, hω₀, ω₁, hω₁, ω₂, hω₂, h01, h02, h12⟩ := Finset.two_lt_card.mp hlt
    let u₀ : Rˣ := (hC hω₁ hω₀ h01.symm).unit
    have hu₀ : (u₀ : R) = ω₁ - ω₀ := (hC hω₁ hω₀ h01.symm).unit_spec
    have hnorm := hC.normalize_mem_and_sdiff_subset hω₀ hω₁ hu₀
    have hz0 : cliqueNormalizeEquiv ω₀ u₀ ω₂ ≠ 0 :=
      cliqueNormalizeEquiv_self ω₀ u₀ ▸ (cliqueNormalizeEquiv ω₀ u₀).injective.ne h02.symm
    have hz1 : cliqueNormalizeEquiv ω₀ u₀ ω₂ ≠ 1 :=
      cliqueNormalizeEquiv_apply_eq_one hu₀ ▸ (cliqueNormalizeEquiv ω₀ u₀).injective.ne h12.symm
    exact ⟨cliqueNormalizeEquiv ω₀ u₀ ω₂, hnorm.2.2 ⟨⟨ω₂, hω₂, rfl⟩,
      fun h01' ↦ h01'.elim hz0 hz1⟩⟩
  · rintro ⟨u, hu⟩
    have hsub : (({u} : Finset R) : Set R) ⊆ exceptionalUnitSet R := by simp [hu]
    refine ⟨insert 0 (insert 1 ({u} : Finset R)), ?_, ?_⟩
    · simpa using (card_insert_zero_insert_one_of_subset_exceptionalUnitSet hsub).ge
    · simpa using ((isExceptionalClique_singleton u).insert_zero_insert_one
        (Set.singleton_subset_iff.mpr hu)).2.2

  -- Proper-ideal residue bounds and index-2 obstructions

/-- For every proper ideal `I ≠ ⊤` of `R` and every exceptional clique `C ⊆ R`, the quotient
homomorphism `Ideal.Quotient.mk I : R →+* R ⧸ I` is injective on `C`. -/
theorem IsExceptionalClique.injOn_quotient_mk {I : Ideal R} (hI : I ≠ ⊤) {C : Set R}
    (hC : IsExceptionalClique C) :
    Set.InjOn (Ideal.Quotient.mk I) C := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact hC.injOn_ringHom (Ideal.Quotient.mk I)

/-- Proper-ideal residue bound: if `I ≠ ⊤` is a proper ideal of `R` with finite quotient `R ⧸ I`,
every finite exceptional clique `s : Finset R` satisfies `s.card ≤ Fintype.card (R ⧸ I)`. -/
theorem IsExceptionalClique.card_le_quotient {I : Ideal R} (hI : I ≠ ⊤) [Fintype (R ⧸ I)]
    {s : Finset R} (hs : IsExceptionalClique (s : Set R)) :
    s.card ≤ Fintype.card (R ⧸ I) := by
  classical
  have hinj : Set.InjOn (Ideal.Quotient.mk I) (s : Set R) := hs.injOn_quotient_mk hI
  calc
    s.card = (s.image (Ideal.Quotient.mk I)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (R ⧸ I) := Finset.card_le_univ _

/-- Index-`2` residue obstruction (clique bound): if `R` admits an ideal `I` with
`Fintype.card (R ⧸ I) = 2`, every finite exceptional clique `s : Finset R` has `s.card ≤ 2`. -/
theorem IsExceptionalClique.card_le_two_of_card_quotient_eq_two {I : Ideal R} [Fintype (R ⧸ I)]
    (hcard : Fintype.card (R ⧸ I) = 2) {s : Finset R} (hs : IsExceptionalClique (s : Set R)) :
    s.card ≤ 2 := by
  have hnt : Nontrivial (R ⧸ I) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hI : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp hnt
  exact hcard ▸ hs.card_le_quotient hI

/-- Index-`2` residue obstruction for exceptional units: if `R` admits an ideal `I` with
`Fintype.card (R ⧸ I) = 2`, then `exceptionalUnitSet R = ∅`. -/
theorem exceptionalUnitSet_eq_empty_of_card_quotient_eq_two {I : Ideal R} [Fintype (R ⧸ I)]
    (hcard : Fintype.card (R ⧸ I) = 2) :
    exceptionalUnitSet R = ∅ := by
  have hnt_quot : Nontrivial (R ⧸ I) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnt_R : Nontrivial R := RingHom.domain_nontrivial (Ideal.Quotient.mk I)
  by_contra hne
  have hnonempty : (exceptionalUnitSet R).Nonempty := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨s, hs3, hC⟩ := exists_finset_card_ge_three_isExceptionalClique_iff.mpr hnonempty
  have hs2 : s.card ≤ 2 := hC.card_le_two_of_card_quotient_eq_two hcard
  omega

end LenstraCliques

/-- Over `ZMod p` for a prime `p`, an element `x` is an exceptional unit iff `x ≠ 0` and `x ≠ 1`. -/
theorem isExceptionalUnit_zmod_prime_iff {p : ℕ} (hp : Nat.Prime p) {x : ZMod p} :
    IsExceptionalUnit x ↔ x ≠ 0 ∧ x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact isExceptionalUnit_divisionRing_iff

/-- Lifting units from `ZMod p` to `ZMod (p ^ k)` (`1 ≤ k`): `x : ZMod (p ^ k)` is a unit iff its
reduction modulo `p` is nonzero. -/
private lemma isUnit_zmod_pow_iff_castHom_ne_zero {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpk : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact isUnit_iff_ne_zero.mp (hx.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)))
  · rw [← ZMod.natCast_zmod_val x] at hx ⊢
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
    exact hx

/-- For a prime `p` and exponent `k ≥ 1`, an element `x : ZMod (p ^ k)` is an exceptional unit if
and only if its reduction modulo `p` via `ZMod.castHom` is neither `0` nor `1`. -/
theorem isExceptionalUnit_zmod_prime_pow_iff {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    {x : ZMod (p ^ k)} :
    IsExceptionalUnit x ↔
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ≠ 0 ∧
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ≠ 1 := by
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  rw [isExceptionalUnit_iff, isUnit_zmod_pow_iff_castHom_ne_zero hp hk x,
    isUnit_zmod_pow_iff_castHom_ne_zero hp hk (1 - x)]
  change π x ≠ 0 ∧ π (1 - x) ≠ 0 ↔ π x ≠ 0 ∧ π x ≠ 1
  rw [map_sub, map_one, sub_ne_zero, ne_comm (a := (1 : ZMod p))]

/-- Digit decomposition equivalence `ZMod (p ^ k) ≃ ZMod p × Fin (p ^ (k - 1))` sending `x` to
`(ZMod.castHom ... x, x.val / p)`. -/
private def zmodPrimePowEquiv {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    ZMod (p ^ k) ≃ ZMod p × Fin (p ^ (k - 1)) :=
  have : Fact p.Prime := ⟨hp⟩
  have hpk_ne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpow : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  { toFun := fun x ↦
      (π x, ⟨x.val / p, by
        rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, hpow]
        exact ZMod.val_lt x⟩)
    invFun := fun ⟨a, j⟩ ↦ ((a.val + p * j.val : ℕ) : ZMod (p ^ k))
    left_inv := fun x ↦ by
      have hπx : (π x).val = x.val % p := by
        have h1 : π x = (x.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast π x.val
        rw [h1, ZMod.val_natCast]
      dsimp only
      rw [hπx, Nat.mod_add_div x.val p, ZMod.natCast_zmod_val]
    right_inv := fun ⟨a, j⟩ ↦ by
      have ha_lt : a.val < p := ZMod.val_lt a
      have hlt_pk : a.val + p * j.val < p ^ k := calc
        a.val + p * j.val < p + p * j.val := Nat.add_lt_add_right ha_lt _
        _ = p * (j.val + 1) := by ring
        _ ≤ p ^ k := hpow ▸ Nat.mul_le_mul_left p j.isLt
      apply Prod.ext
      · dsimp only
        rw [map_natCast π, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val]
      · apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt_pk, add_comm, Nat.mul_add_div hp.pos,
          Nat.div_eq_of_lt ha_lt, add_zero] }

/-- Subtraction-free prime-power counting identity: for a prime `p` and `1 ≤ k`,
`Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} + 2 * p ^ (k - 1) = p ^ k`. -/
theorem natCard_exceptionalUnit_zmod_prime_pow_add {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} + 2 * p ^ (k - 1) = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  let e := zmodPrimePowEquiv hp hk
  let subEquiv : {x : ZMod (p ^ k) // IsExceptionalUnit x} ≃
      {a : ZMod p // IsExceptionalUnit a} × Fin (p ^ (k - 1)) :=
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨(e x).1, by
          rw [isExceptionalUnit_zmod_prime_iff hp]
          exact (isExceptionalUnit_zmod_prime_pow_iff hp hk).mp hx⟩, (e x).2)
      invFun := fun ⟨⟨a, ha⟩, j⟩ ↦
        ⟨e.symm (a, j), by
          rw [isExceptionalUnit_zmod_prime_pow_iff hp hk]
          have hfst : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (e.symm (a, j)) = a :=
            congrArg Prod.fst (e.apply_symm_apply (a, j))
          rw [hfst]
          exact (isExceptionalUnit_zmod_prime_iff hp).mp ha⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨⟨a, _⟩, j⟩ ↦ by
        have h := e.apply_symm_apply (a, j)
        have h1 : (e (e.symm (a, j))).1 = a := congrArg Prod.fst h
        have h2 : (e (e.symm (a, j))).2 = j := congrArg Prod.snd h
        dsimp only
        exact Prod.ext (Subtype.ext h1) h2 }
  have hcard : Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} =
      Nat.card {a : ZMod p // IsExceptionalUnit a} * p ^ (k - 1) := by
    rw [Nat.card_congr subEquiv, Nat.card_prod, Nat.card_fin]
  have hp_add : Nat.card {a : ZMod p // IsExceptionalUnit a} + 2 = p := by
    simpa [ZMod.card] using natCard_exceptionalUnit_add_two_of_field (ZMod p)
  have hpow : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  calc Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} + 2 * p ^ (k - 1)
    _ = (Nat.card {a : ZMod p // IsExceptionalUnit a} + 2) * p ^ (k - 1) := by rw [hcard]; ring
    _ = p ^ k := by rw [hp_add, hpow]

/-- Exact count of exceptional units in `ZMod (p ^ k)` for a prime `p` and `1 ≤ k`:
`Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} = p ^ (k - 1) * (p - 2)`. -/
theorem natCard_exceptionalUnit_zmod_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} = p ^ (k - 1) * (p - 2) := by
  have hadd := natCard_exceptionalUnit_zmod_prime_pow_add hp hk
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hsub : p ^ (k - 1) * (p - 2) + 2 * p ^ (k - 1) = p ^ k := by
    calc p ^ (k - 1) * (p - 2) + 2 * p ^ (k - 1) = p ^ (k - 1) * (p - 2 + 2) := by ring
      _ = p ^ k := by rw [Nat.sub_add_cancel hp2, ← hpow]
  omega

private lemma natCard_exceptionalUnit_zmod_pos_of_odd :
    ∀ m : ℕ, 1 < m → ¬ 2 ∣ m → 0 < Nat.card {x : ZMod m // IsExceptionalUnit x} := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmodd
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hm1)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by have := hp.two_le; have : p ≠ 2 := fun h2 ↦ hmodd (h2 ▸ hpm); omega
    let k : ℕ := m.factorization p
    have hk : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpm
    let q : ℕ := m / p ^ k
    have hmul : p ^ k * q = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hcop : (p ^ k).Coprime q := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hpk_pos : 0 < Nat.card {x : ZMod (p ^ k) // IsExceptionalUnit x} := by
      rw [natCard_exceptionalUnit_zmod_prime_pow hp hk]
      exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
    rcases eq_or_ne q 1 with hq1 | hq_ne1
    · exact (show p ^ k = m by rw [← hmul, hq1, mul_one]) ▸ hpk_pos
    · have hq_ne0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hmul; omega
      have hq_lt : q < m := by
        have hpk1 : 1 < p ^ k := one_lt_pow₀ (by omega) (by omega)
        simpa [hmul] using Nat.mul_lt_mul_of_pos_right hpk1 (Nat.pos_of_ne_zero hq_ne0)
      have hq_pos := ih q hq_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq_ne0, hq_ne1⟩)
        fun h2q ↦ hmodd (hmul ▸ dvd_mul_of_dvd_right h2q _)
      rw [← hmul, (ZMod.chineseRemainder hcop).natCard_exceptionalUnit_eq,
        natCard_exceptionalUnit_prod]
      exact Nat.mul_pos hpk_pos hq_pos

/-- Over `ZMod n` for `n ≠ 1`, `exceptionalUnitSet (ZMod n)` is nonempty if and only if `¬ 2 ∣ n`
(including `n = 0`, where `ZMod 0 = ℤ`, `2 ∣ 0`, and `E(ℤ) = ∅`; by contrast `ZMod 1` is trivial
and has `0 ∈ E(ZMod 1)`). -/
theorem nonempty_exceptionalUnitSet_zmod_iff_of_ne_one {n : ℕ} (hn1 : n ≠ 1) :
    (exceptionalUnitSet (ZMod n)).Nonempty ↔ ¬ 2 ∣ n := by
  refine ⟨fun ⟨x, hx⟩ h2 ↦ ?_, fun hodd ↦ ?_⟩
  · have hx2 := hx.map (ZMod.castHom h2 (ZMod 2))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard : Nat.card {y : ZMod 2 // IsExceptionalUnit y} = 0 := by
      simpa using natCard_exceptionalUnit_of_field (ZMod 2)
    have hpos : 0 < Nat.card {y : ZMod 2 // IsExceptionalUnit y} :=
      Nat.card_pos_iff.mpr ⟨⟨ZMod.castHom h2 (ZMod 2) x, hx2⟩, inferInstance⟩
    omega
  · have hn0 : n ≠ 0 := fun h0 ↦ hodd (h0 ▸ dvd_zero 2)
    have hgt1 : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn0, hn1⟩
    obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp (natCard_exceptionalUnit_zmod_pos_of_odd n hgt1 hodd)
    exact ⟨x, hx⟩

/-- Over `ZMod n` for `2 ≤ n`, `exceptionalUnitSet (ZMod n)` is nonempty if and only if
`¬ 2 ∣ n`. -/
theorem nonempty_exceptionalUnitSet_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (exceptionalUnitSet (ZMod n)).Nonempty ↔ ¬ 2 ∣ n :=
  nonempty_exceptionalUnitSet_zmod_iff_of_ne_one (Nat.ne_of_gt hn)

/-- Over `ZMod n` for `2 ≤ n`, `exceptionalUnitSet (ZMod n) = ∅` if and only if `2 ∣ n`. -/
theorem exceptionalUnitSet_zmod_eq_empty_iff {n : ℕ} (hn : 2 ≤ n) :
    exceptionalUnitSet (ZMod n) = ∅ ↔ 2 ∣ n := by
  have h := (nonempty_exceptionalUnitSet_zmod_iff hn).not
  simpa only [Set.not_nonempty_iff_eq_empty, Classical.not_not] using h

/-! ### 4. Explicit Non-Vacuity and Non-Tautology Witnesses on `ZMod 5` and `ℚ` -/

/-- In `ZMod 5`, `2` is an exceptional unit (`2 * 3 = 1` and `(1 - 2) * 4 = (-1) * (-1) = 1`). -/
theorem isExceptionalUnit_two_zmod_five : IsExceptionalUnit (2 : ZMod 5) := by
  have hp5 : Nat.Prime 5 := by decide
  rw [isExceptionalUnit_zmod_prime_iff hp5]
  decide

/-- In `ZMod 5`, `1` is a unit that is not exceptional. -/
theorem not_isExceptionalUnit_one_zmod_five : ¬ IsExceptionalUnit (1 : ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_isExceptionalUnit_one

/-- Both positive and negative witnesses for `IsExceptionalUnit` exist on `ZMod 5`. -/
theorem exists_isExceptionalUnit_and_not_zmod_five :
    (∃ u : ZMod 5, IsExceptionalUnit u) ∧ (∃ u : ZMod 5, ¬ IsExceptionalUnit u) :=
  ⟨⟨2, isExceptionalUnit_two_zmod_five⟩, ⟨1, not_isExceptionalUnit_one_zmod_five⟩⟩

/-- In `ZMod 6` (which admits the index-`2` residue ring `ZMod 2`), `E(ZMod 6) = ∅`. -/
theorem exceptionalUnitSet_zmod_six_eq_empty : exceptionalUnitSet (ZMod 6) = ∅ :=
  (exceptionalUnitSet_zmod_eq_empty_iff (by norm_num)).mpr (by norm_num)

/-- Over `ℚ`, `1 / 2` is an exceptional unit (`1 - 1 / 2 = 1 / 2 ∈ ℚˣ`). -/
theorem isExceptionalUnit_half_rat : IsExceptionalUnit (1 / 2 : ℚ) := by
  rw [isExceptionalUnit_divisionRing_iff]
  norm_num

/-- Over `ℚ`, `1` is not an exceptional unit. -/
theorem not_isExceptionalUnit_one_rat : ¬ IsExceptionalUnit (1 : ℚ) := not_isExceptionalUnit_one

/-- In `ℚˣ`, `Units.mk0 (1 / 2) (by norm_num)` belongs to `Units.exceptionalSet ℚ`. -/
theorem mem_exceptionalSet_half_rat :
    Units.mk0 (1 / 2 : ℚ) (by norm_num) ∈ Units.exceptionalSet ℚ := by
  rw [Units.mem_exceptionalSet, ← Units.isExceptionalUnit_val_iff, Units.val_mk0]
  exact isExceptionalUnit_half_rat

/-- Both positive and negative witnesses for `IsExceptionalUnit` exist on `ℚ`. -/
theorem exists_isExceptionalUnit_and_not_rat :
    (∃ u : ℚ, IsExceptionalUnit u) ∧ (∃ u : ℚ, ¬ IsExceptionalUnit u) :=
  ⟨⟨1 / 2, isExceptionalUnit_half_rat⟩, ⟨1, not_isExceptionalUnit_one_rat⟩⟩

/-- Both positive and negative witnesses for `Units.IsExceptional` exist on `ℚˣ`. -/
theorem exists_isExceptional_and_not_rat :
    (∃ u : ℚˣ, Units.IsExceptional u) ∧ (∃ u : ℚˣ, ¬ Units.IsExceptional u) :=
  ⟨⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), Units.mem_exceptionalSet.mp mem_exceptionalSet_half_rat⟩,
    ⟨1, Units.not_isExceptional_one⟩⟩

/-- Over `ℚ`, `{0, 1, 1 / 2}` is a `3`-element exceptional clique. -/
theorem isExceptionalClique_zero_one_half_rat :
    IsExceptionalClique ({0, 1, (1 / 2 : ℚ)} : Set ℚ) := by
  have hset : ({0, 1, (1 / 2 : ℚ)} : Set ℚ) = insert 0 (insert 1 ({(1 / 2 : ℚ)} : Set ℚ)) := by
    ext x
    simp
  rw [hset]
  exact ((isExceptionalClique_singleton (1 / 2 : ℚ)).insert_zero_insert_one
    (Set.singleton_subset_iff.mpr isExceptionalUnit_half_rat)).2.2

/-- Non-tautology witness for `Ring.IsExceptionalClique` on `ℤ`: `{0, 2}` is not an exceptional
clique because `2 - 0 = 2` is not a unit in `ℤ`. -/
theorem not_isExceptionalClique_zero_two_int : ¬ IsExceptionalClique ({0, 2} : Set ℤ) := by
  intro h
  have h2 : IsUnit (2 - 0 : ℤ) := h (by simp) (by simp) (by norm_num)
  rw [sub_zero] at h2
  rcases Int.isUnit_eq_one_or h2 with h1 | h1 <;> omega

end Ring

end
