/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Pi.Units

/-!
# Quadratic Residue Units, Solution Fibers, and Direct Products

This module develops reusable, universe-polymorphic definitions and transport/product APIs for
quadratic residue units `Ring.quadResUnits R`, square-root solution fibers `Ring.sqSolutions R a`,
and two-sided ideal square-coset preimages `Ideal.sqCosetPreimage N a`, together with unit-group
fiber partitions, square-root fiber equinumerosity across quadratic residue units, direct-product
decompositions, and concrete examples over `ZMod 5` and `ZMod 8`.

## Main definitions

* `Ring.quadResUnits`: the set `{a : R | IsSquare a ∧ IsUnit a}` of quadratic residue units in a
  monoid `R`.
* `Ring.sqSolutions`: the square-root solution fiber `{x : R | x ^ 2 = a}` of an element `a` in a
  monoid `R`.
* `Ring.unitsEquivSigmaSqSolutions`: partition equivalence
  `Aˣ ≃ Σ c : Ring.quadResUnits A, Ring.sqSolutions A c.1` for a monoid `A`.
* `Ring.sqSolutionsEquivOne`: fiber equinumerosity equivalence
  `Ring.sqSolutions A 1 ≃ Ring.sqSolutions A c` for `c ∈ Ring.quadResUnits A`.
* `RingEquiv.quadResUnitsEquiv`, `RingEquiv.sqSolutionsEquiv`: transport equivalences induced by
  a ring isomorphism `e : R ≃+* S`.
* `Ideal.sqCosetPreimage`: the preimage
  `{y : R | Ideal.Quotient.mk N (y ^ 2) = Ideal.Quotient.mk N a}` of a coset modulo a two-sided
  ideal `N` under squaring.
* `Pi.sqSolutionsEquiv`, `Pi.quadResUnitsEquiv`: componentwise equivalences over direct products
  of monoids.

## Main results

* `Ring.mem_quadResUnits_iff_exists_isUnit`, `Ring.quadResUnits.mul_mem`,
  `Ring.quadResUnits.pow_mem`: unit-square characterization and multiplicative closure of
  `Ring.quadResUnits R`.
* `Ring.card_units_eq_sum_card_sqSolutions`,
  `Ring.card_sqSolutions_eq_one_of_mem_quadResUnits`: unit-group cardinality partition and constant
  fiber cardinality across quadratic residue units.
* `RingEquiv.map_quadResUnits_iff`, `RingEquiv.card_sqSolutions_eq`: invariance of quadratic
  residue units and solution fiber cardinalities under ring isomorphisms.
* `Ideal.mem_sqCosetPreimage_iff_sub_mem`, `Ideal.sqCosetPreimage_eq_biUnion_sqSolutions`,
  `Ideal.sqCosetPreimage_disjoint`: difference characterization, fiber union decomposition, and
  disjointness of square-coset preimages modulo a two-sided ideal.
* `Pi.mem_quadResUnits_iff`, `Pi.card_sqSolutions`, `Pi.card_quadResUnits`: componentwise
  characterization and cardinality multiplicativity over finite direct products.
* `Ring.one_mem_quadResUnits_zmod_five`, `Ring.not_two_mem_quadResUnits_zmod_five`,
  `Ring.card_sqSolutions_one_zmod_five`, `Ring.card_sqSolutions_one_zmod_eight`: concrete modular
  examples over `ZMod 5` and `ZMod 8`.

## References

* S. Lang, *Algebra*, 3rd ed., Springer, New York, 2002. DOI: `10.1007/978-1-4613-0041-0`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998. ISBN: `3-540-64243-9`.
* Fernanda D. de Melo Hernández, Cesar A. Hernández Melo, Horacio Tapia-Recillas, *About
  quadratic residues in a class of rings*, arXiv:2207.04002 (2022) (source licensed under CC BY
  4.0).

## Tags

quadratic residue, unit group, square root, ideal quotient, direct product
-/

public section

namespace Ring

/-! ### Quadratic residue units -/

section Monoid

/-- The set of quadratic residue units in a monoid `R`, consisting of all units of `R` that are
squares in `R`. -/
def quadResUnits (R : Type*) [Monoid R] : Set R :=
  {a : R | IsSquare a ∧ IsUnit a}

/-- Definitional expansion of `Ring.quadResUnits R`. -/
theorem quadResUnits_def (R : Type*) [Monoid R] :
    quadResUnits R = {a : R | IsSquare a ∧ IsUnit a} := by
  rfl

/-- Membership characterization for `Ring.quadResUnits R`. -/
@[simp, grind =]
theorem mem_quadResUnits_iff {R : Type*} [Monoid R] {a : R} :
    a ∈ quadResUnits R ↔ IsSquare a ∧ IsUnit a :=
  Iff.rfl

/-- The multiplicative identity `1` belongs to `Ring.quadResUnits R`. -/
theorem one_mem_quadResUnits {R : Type*} [Monoid R] : (1 : R) ∈ quadResUnits R :=
  ⟨IsSquare.one, isUnit_one⟩

end Monoid

section CommMonoid

variable {R : Type*} [CommMonoid R]

/-- The square of any unit in a commutative monoid belongs to `Ring.quadResUnits R`. -/
theorem IsUnit.sq_mem_quadResUnits {x : R} (hx : IsUnit x) : x ^ 2 ∈ quadResUnits R :=
  ⟨IsSquare.sq x, hx.pow 2⟩

/-- In a commutative monoid `R`, an element belongs to `Ring.quadResUnits R` if and only if it is
the square of a unit of `R`. -/
theorem mem_quadResUnits_iff_exists_isUnit {a : R} :
    a ∈ quadResUnits R ↔ ∃ u : R, IsUnit u ∧ u ^ 2 = a :=
  ⟨fun ⟨⟨u, hu⟩, hua⟩ ↦ ⟨u, isUnit_of_mul_isUnit_left (hu ▸ hua), by rw [pow_two, hu]⟩,
    fun ⟨u, hu, hua⟩ ↦ hua ▸ IsUnit.sq_mem_quadResUnits hu⟩

/-- `Ring.quadResUnits R` is closed under multiplication in a commutative monoid `R`. -/
theorem quadResUnits.mul_mem {a b : R} (ha : a ∈ quadResUnits R) (hb : b ∈ quadResUnits R) :
    a * b ∈ quadResUnits R :=
  ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩

/-- `Ring.quadResUnits R` is closed under natural-number powers in a commutative monoid `R`. -/
theorem quadResUnits.pow_mem {a : R} (ha : a ∈ quadResUnits R) (n : ℕ) :
    a ^ n ∈ quadResUnits R :=
  ⟨ha.1.pow n, ha.2.pow n⟩

end CommMonoid

/-! ### Square-root solution fibers and unit partitions -/

section SqSolutions

/-- The set of square roots of `a` in a monoid `R`, `{x : R | x ^ 2 = a}`. -/
def sqSolutions (R : Type*) [Monoid R] (a : R) : Set R :=
  {x : R | x ^ 2 = a}

/-- Definitional expansion of `Ring.sqSolutions R a`. -/
theorem sqSolutions_def (R : Type*) [Monoid R] (a : R) :
    sqSolutions R a = {x : R | x ^ 2 = a} := by
  rfl

/-- Membership characterization for `Ring.sqSolutions R a`. -/
@[simp, grind =]
theorem mem_sqSolutions_iff {R : Type*} [Monoid R] {a x : R} :
    x ∈ sqSolutions R a ↔ x ^ 2 = a :=
  Iff.rfl

/-- `Ring.sqSolutions R a` is nonempty if and only if `a` is a square in `R`. -/
theorem sqSolutions_nonempty_iff {R : Type*} [Monoid R] {a : R} :
    (sqSolutions R a).Nonempty ↔ IsSquare a := by
  simp only [Set.Nonempty, mem_sqSolutions_iff, isSquare_iff_exists_sq, eq_comm]

/-- Partition equivalence `Aˣ ≃ Σ c : Ring.quadResUnits A, Ring.sqSolutions A c.1` grouping
units of a commutative monoid `A` by their squares. -/
noncomputable def unitsEquivSigmaSqSolutions (A : Type*) [CommMonoid A] :
    Aˣ ≃ Σ c : Ring.quadResUnits A, Ring.sqSolutions A c.val where
  toFun u :=
    ⟨⟨(u : A) ^ 2, Ring.IsUnit.sq_mem_quadResUnits u.isUnit⟩,
      ⟨(u : A), mem_sqSolutions_iff.mpr rfl⟩⟩
  invFun p :=
    (isUnit_of_mul_isUnit_left (x := (p.2 : A)) (y := (p.2 : A))
      (by rw [← sq, Ring.mem_sqSolutions_iff.mp p.2.property]; exact p.1.property.2)).unit
  left_inv u := Units.ext rfl
  right_inv p := by
    rcases p with ⟨⟨c, _⟩, ⟨x, hx⟩⟩
    obtain rfl : x ^ 2 = c := hx
    rfl

/-- Evaluation of `Ring.unitsEquivSigmaSqSolutions` on `u : Aˣ`. -/
@[simp]
theorem unitsEquivSigmaSqSolutions_apply {A : Type*} [CommMonoid A] (u : Aˣ) :
    Ring.unitsEquivSigmaSqSolutions A u =
      ⟨⟨(u : A) ^ 2, Ring.IsUnit.sq_mem_quadResUnits u.isUnit⟩,
        ⟨(u : A), mem_sqSolutions_iff.mpr rfl⟩⟩ := by
  rfl

/-- For any finite commutative monoid `A`,
`Nat.card Aˣ = ∑ᶠ c : Ring.quadResUnits A, Nat.card (Ring.sqSolutions A c.1)`. -/
theorem card_units_eq_sum_card_sqSolutions (A : Type*) [CommMonoid A] [Finite A] :
    Nat.card Aˣ = ∑ᶠ c : Ring.quadResUnits A, Nat.card (Ring.sqSolutions A c.val) := by
  classical
  let _ := Fintype.ofFinite (Ring.quadResUnits A)
  rw [Nat.card_congr (Ring.unitsEquivSigmaSqSolutions A), Nat.card_sigma, finsum_eq_sum_of_fintype]

/-- In any commutative monoid `A`, multiplication by a square root of `c ∈ Ring.quadResUnits A`
induces an equivalence `Ring.sqSolutions A 1 ≃ Ring.sqSolutions A c`. -/
noncomputable def sqSolutionsEquivOne {A : Type*} [CommMonoid A] {c : A}
    (hc : c ∈ Ring.quadResUnits A) :
    Ring.sqSolutions A 1 ≃ Ring.sqSolutions A c :=
  let hex := Ring.mem_quadResUnits_iff_exists_isUnit.mp hc
  let u : Aˣ := hex.choose_spec.1.unit
  { toFun := fun w ↦ ⟨(w : A) * (u : A), by
      rw [Ring.mem_sqSolutions_iff, mul_pow, Ring.mem_sqSolutions_iff.mp w.property, one_mul,
        hex.choose_spec.1.unit_spec, hex.choose_spec.2]⟩
    invFun := fun x ↦ ⟨(x : A) * (u⁻¹ : Aˣ), by
      have hu2 : (u : A) ^ 2 = c := hex.choose_spec.2
      rw [Ring.mem_sqSolutions_iff, mul_pow, Ring.mem_sqSolutions_iff.mp x.property, ← hu2,
        ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]⟩
    left_inv := fun w ↦ Subtype.ext (Units.mul_inv_cancel_right (w : A) u)
    right_inv := fun x ↦ Subtype.ext (Units.inv_mul_cancel_right (x : A) u) }

/-- In any commutative monoid `A`, every `c ∈ Ring.quadResUnits A` has the same square-root
solution fiber cardinality as `1`. -/
theorem card_sqSolutions_eq_one_of_mem_quadResUnits {A : Type*} [CommMonoid A] {c : A}
    (hc : c ∈ Ring.quadResUnits A) :
    Nat.card (Ring.sqSolutions A c) = Nat.card (Ring.sqSolutions A 1) :=
  (Nat.card_congr (Ring.sqSolutionsEquivOne hc)).symm

end SqSolutions

end Ring

/-! ### Transport across ring isomorphisms -/

namespace RingEquiv

variable {R S : Type*} [Semiring R] [Semiring S]

private lemma map_isSquare_iff (e : R ≃+* S) {a : R} : IsSquare (e a) ↔ IsSquare a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective ?_⟩, fun h ↦ h.map e⟩
  rw [map_mul, e.apply_symm_apply, hy]

/-- A ring isomorphism `e : R ≃+* S` preserves and reflects membership in `Ring.quadResUnits`. -/
theorem map_quadResUnits_iff (e : R ≃+* S) {a : R} :
    e a ∈ Ring.quadResUnits S ↔ a ∈ Ring.quadResUnits R := by
  simp only [Ring.mem_quadResUnits_iff, map_isSquare_iff, isUnit_map_iff]

/-- Equivalence between `Ring.quadResUnits R` and `Ring.quadResUnits S` induced by a ring
isomorphism `e : R ≃+* S`. -/
noncomputable def quadResUnitsEquiv (e : R ≃+* S) :
    Ring.quadResUnits R ≃ Ring.quadResUnits S where
  toFun x := ⟨e x, (map_quadResUnits_iff e).mpr x.property⟩
  invFun y := ⟨e.symm y, (map_quadResUnits_iff e).mp (by simp)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

/-- Evaluation of `RingEquiv.quadResUnitsEquiv` on `x : Ring.quadResUnits R`. -/
@[simp]
theorem quadResUnitsEquiv_apply (e : R ≃+* S) (x : Ring.quadResUnits R) :
    (quadResUnitsEquiv e x : S) = e (x : R) := by
  rfl

/-- Evaluation of `(RingEquiv.quadResUnitsEquiv e).symm` on `y : Ring.quadResUnits S`. -/
@[simp]
theorem quadResUnitsEquiv_symm_apply (e : R ≃+* S) (y : Ring.quadResUnits S) :
    ((quadResUnitsEquiv e).symm y : R) = e.symm (y : S) := by
  rfl

/-- Equivalence between `Ring.sqSolutions R a` and `Ring.sqSolutions S (e a)` induced by a ring
isomorphism `e : R ≃+* S`. -/
noncomputable def sqSolutionsEquiv (e : R ≃+* S) (a : R) :
    Ring.sqSolutions R a ≃ Ring.sqSolutions S (e a) where
  toFun x := ⟨e x, by rw [Ring.mem_sqSolutions_iff, ← map_pow, x.property]⟩
  invFun y := ⟨e.symm y, by
    rw [Ring.mem_sqSolutions_iff]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

/-- Evaluation of `RingEquiv.sqSolutionsEquiv` on `x : Ring.sqSolutions R a`. -/
@[simp]
theorem sqSolutionsEquiv_apply (e : R ≃+* S) (a : R) (x : Ring.sqSolutions R a) :
    (sqSolutionsEquiv e a x : S) = e (x : R) := by
  rfl

/-- Evaluation of `(RingEquiv.sqSolutionsEquiv e a).symm` on `y : Ring.sqSolutions S (e a)`. -/
@[simp]
theorem sqSolutionsEquiv_symm_apply (e : R ≃+* S) (a : R) (y : Ring.sqSolutions S (e a)) :
    ((sqSolutionsEquiv e a).symm y : R) = e.symm (y : S) := by
  rfl

/-- A ring isomorphism `e : R ≃+* S` preserves the cardinality of square-root solution fibers. -/
theorem card_sqSolutions_eq (e : R ≃+* S) (a : R) :
    Nat.card (Ring.sqSolutions R a) = Nat.card (Ring.sqSolutions S (e a)) :=
  Nat.card_congr (sqSolutionsEquiv e a)

end RingEquiv

/-! ### Ideal square-coset preimages -/

namespace Ideal

section Ring

variable {R : Type*} [Ring R]

/-- The preimage in `R` of the coset of `a` modulo a two-sided ideal `N` under the squaring map
`y ↦ y ^ 2`. -/
def sqCosetPreimage (N : Ideal R) [N.IsTwoSided] (a : R) : Set R :=
  {y : R | Ideal.Quotient.mk N (y ^ 2) = Ideal.Quotient.mk N a}

/-- Definitional expansion of `Ideal.sqCosetPreimage N a`. -/
theorem sqCosetPreimage_def (N : Ideal R) [N.IsTwoSided] (a : R) :
    sqCosetPreimage N a = {y : R | Ideal.Quotient.mk N (y ^ 2) = Ideal.Quotient.mk N a} := by
  rfl

/-- Membership characterization for `Ideal.sqCosetPreimage N a`. -/
@[simp, grind =]
theorem mem_sqCosetPreimage_iff {N : Ideal R} [N.IsTwoSided] {a y : R} :
    y ∈ sqCosetPreimage N a ↔ Ideal.Quotient.mk N (y ^ 2) = Ideal.Quotient.mk N a :=
  Iff.rfl

/-- Difference membership characterization for `Ideal.sqCosetPreimage N a`. -/
theorem mem_sqCosetPreimage_iff_sub_mem {N : Ideal R} [N.IsTwoSided] {a y : R} :
    y ∈ sqCosetPreimage N a ↔ y ^ 2 - a ∈ N := by
  rw [mem_sqCosetPreimage_iff, Ideal.Quotient.mk_eq_mk_iff_sub_mem]

/-- Decomposition of `Ideal.sqCosetPreimage N a` as the union of `Ring.sqSolutions R b` over all
`b` in the coset `Ideal.Quotient.mk N ⁻¹' {Ideal.Quotient.mk N a}`. -/
theorem sqCosetPreimage_eq_biUnion_sqSolutions {N : Ideal R} [N.IsTwoSided] {a : R} :
    sqCosetPreimage N a =
      ⋃ b ∈ Ideal.Quotient.mk N ⁻¹' {Ideal.Quotient.mk N a}, Ring.sqSolutions R b := by
  ext y
  simp only [mem_sqCosetPreimage_iff, Set.mem_iUnion, Set.mem_preimage,
    Set.mem_singleton_iff, Ring.mem_sqSolutions_iff, exists_prop]
  exact ⟨fun h ↦ ⟨y ^ 2, h, rfl⟩, fun ⟨_, hb, hyb⟩ ↦ hyb ▸ hb⟩

/-- Square-coset preimages modulo `N` corresponding to distinct quotient cosets are disjoint. -/
theorem sqCosetPreimage_disjoint {N : Ideal R} [N.IsTwoSided] {a₁ a₂ : R}
    (h : Ideal.Quotient.mk N a₁ ≠ Ideal.Quotient.mk N a₂) :
    Disjoint (sqCosetPreimage N a₁) (sqCosetPreimage N a₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_sqCosetPreimage_iff] at hy₁ hy₂
  exact h (hy₁.symm.trans hy₂)

end Ring

end Ideal

/-! ### Direct products -/

namespace Pi

section Monoid

variable {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)]

private lemma isSquare_iff {a : ∀ i, R i} : IsSquare a ↔ ∀ i, IsSquare (a i) :=
  ⟨fun ⟨r, hr⟩ i ↦ ⟨r i, congr_fun hr i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec⟩⟩

/-- Componentwise membership characterization for `Ring.quadResUnits` in a direct product of
monoids. -/
theorem mem_quadResUnits_iff {a : ∀ i, R i} :
    a ∈ Ring.quadResUnits (∀ i, R i) ↔ ∀ i, a i ∈ Ring.quadResUnits (R i) := by
  simp only [Ring.mem_quadResUnits_iff, isSquare_iff, Pi.isUnit_iff, forall_and]

/-- Equivalence between square-root solution fibers in a direct product of monoids and dependent
tuples of coordinatewise square-root solutions. -/
def sqSolutionsEquiv {a : ∀ i, R i} :
    Ring.sqSolutions (∀ i, R i) a ≃ ∀ i, Ring.sqSolutions (R i) (a i) where
  toFun x i := ⟨x.val i, by simpa using congr_fun x.property i⟩
  invFun y := ⟨fun i ↦ (y i).val, Ring.mem_sqSolutions_iff.mpr (funext fun i ↦ (y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Pi.sqSolutionsEquiv`. -/
@[simp]
theorem sqSolutionsEquiv_apply {a : ∀ i, R i} (x : Ring.sqSolutions (∀ i, R i) a) (i : ι) :
    (sqSolutionsEquiv x i : R i) = x.val i := by
  rfl

/-- Evaluation of `Pi.sqSolutionsEquiv.symm`. -/
@[simp]
theorem sqSolutionsEquiv_symm_apply {a : ∀ i, R i} (y : ∀ i, Ring.sqSolutions (R i) (a i))
    (i : ι) :
    (sqSolutionsEquiv.symm y : ∀ j, R j) i = (y i : R i) := by
  rfl

/-- Multiplicativity of square-root solution fiber cardinalities over a finite direct product of
monoids. -/
theorem card_sqSolutions [Fintype ι] {a : ∀ i, R i} :
    Nat.card (Ring.sqSolutions (∀ i, R i) a) =
      ∏ i, Nat.card (Ring.sqSolutions (R i) (a i)) := by
  rw [Nat.card_congr sqSolutionsEquiv, Nat.card_pi]

/-- Equivalence between quadratic residue units in a direct product of monoids and dependent
tuples of coordinatewise quadratic residue units. -/
def quadResUnitsEquiv :
    Ring.quadResUnits (∀ i, R i) ≃ ∀ i, Ring.quadResUnits (R i) where
  toFun x i := ⟨x.val i, mem_quadResUnits_iff.mp x.property i⟩
  invFun y := ⟨fun i ↦ (y i).val, mem_quadResUnits_iff.mpr fun i ↦ (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Pi.quadResUnitsEquiv`. -/
@[simp]
theorem quadResUnitsEquiv_apply (x : Ring.quadResUnits (∀ i, R i)) (i : ι) :
    (quadResUnitsEquiv x i : R i) = x.val i := by
  rfl

/-- Evaluation of `Pi.quadResUnitsEquiv.symm`. -/
@[simp]
theorem quadResUnitsEquiv_symm_apply (y : ∀ i, Ring.quadResUnits (R i)) (i : ι) :
    (quadResUnitsEquiv.symm y : ∀ j, R j) i = (y i : R i) := by
  rfl

/-- Multiplicativity of quadratic residue unit cardinalities over a finite direct product of
monoids. -/
theorem card_quadResUnits [Fintype ι] :
    Nat.card (Ring.quadResUnits (∀ i, R i)) = ∏ i, Nat.card (Ring.quadResUnits (R i)) := by
  rw [Nat.card_congr quadResUnitsEquiv, Nat.card_pi]

end Monoid

end Pi

/-! ### Concrete witnesses on `ZMod 5` and `ZMod 8` -/

namespace Ring

/-- `1` is a quadratic residue unit in `ZMod 5`. -/
theorem one_mem_quadResUnits_zmod_five : (1 : ZMod 5) ∈ quadResUnits (ZMod 5) :=
  one_mem_quadResUnits

/-- `2` is not a quadratic residue unit in `ZMod 5`. -/
theorem not_two_mem_quadResUnits_zmod_five : (2 : ZMod 5) ∉ quadResUnits (ZMod 5) := by
  rw [mem_quadResUnits_iff]
  rintro ⟨⟨x, hx⟩, -⟩
  have h : ∀ y : ZMod 5, (2 : ZMod 5) ≠ y * y := by decide
  exact h x hx

/-- The equation `x ^ 2 = 1` has `2` solutions in `ZMod 5`. -/
theorem card_sqSolutions_one_zmod_five : Nat.card (sqSolutions (ZMod 5) 1) = 2 := by
  rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 5)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
  decide

/-- The equation `x ^ 2 = 1` has `4` solutions in `ZMod 8`. -/
theorem card_sqSolutions_one_zmod_eight : Nat.card (sqSolutions (ZMod 8) 1) = 4 := by
  rw [Nat.subtype_card ((Finset.univ : Finset (ZMod 8)).filter (fun x ↦ x ^ 2 = 1)) (by simp)]
  decide

end Ring
