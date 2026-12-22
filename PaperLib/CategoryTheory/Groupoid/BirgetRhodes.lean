/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Birget–Rhodes Expansion of an Algebraic Partial Groupoid

For a finite Lawson partial groupoid `𝒢 : CategoryTheory.PartialGroupoid G`, this module constructs
the Birget–Rhodes expansion `CategoryTheory.PartialGroupoid.birgetRhodes 𝒢` on
`CategoryTheory.PartialGroupoid.BirgetRhodesElem 𝒢` (Gilbert 2005, Proposition 3.1).

Each element of `BirgetRhodesElem 𝒢` is a pair `(A, g)` where `g : G` and `A : Finset G` is a
subset of the domain fiber `Y_g = {h : G | 𝒢.ran h = 𝒢.dom g}` containing both `𝒢.dom g` and
`𝒢.inv g`. Partial multiplication is defined when `𝒢.Comp g h` and `A = h B`, yielding `(B, g h)`,
with inverse `(A, g)⁻¹ = (g A, g⁻¹)`, domain `d(A, g) = (A, d(g))`, and range
`r(A, g) = (g A, r(g))`.

## Main definitions

* `CategoryTheory.PartialGroupoid.ranFiber`: range fiber `X_g = {h : G | 𝒢.ran h = 𝒢.ran g}`.
* `CategoryTheory.PartialGroupoid.domFiber`: domain fiber `Y_g = {h : G | 𝒢.ran h = 𝒢.dom g}`.
* `CategoryTheory.PartialGroupoid.leftMulSet`: left translation `g B` of `B : Finset G` by `g : G`.
* `CategoryTheory.PartialGroupoid.BirgetRhodesElem`: carrier type `{(A, g) | d(g), g⁻¹ ∈ A ⊆ Y_g}`.
* `CategoryTheory.PartialGroupoid.BirgetRhodesElem.invElem`,
  `CategoryTheory.PartialGroupoid.BirgetRhodesElem.mulElem`,
  `CategoryTheory.PartialGroupoid.BirgetRhodesElem.domElem`,
  `CategoryTheory.PartialGroupoid.BirgetRhodesElem.ranElem`: inversion, partial product, domain,
  and range operations on `BirgetRhodesElem 𝒢`.
* `CategoryTheory.PartialGroupoid.birgetRhodes`: `PartialGroupoid (BirgetRhodesElem 𝒢)`.

## Main results

* `CategoryTheory.PartialGroupoid.leftMulSet_dom_of_subset`,
  `CategoryTheory.PartialGroupoid.leftMulSet_mul`,
  `CategoryTheory.PartialGroupoid.leftMulSet_inv_leftMulSet`,
  `CategoryTheory.PartialGroupoid.leftMulSet_injOn`: unit, associativity, inversion, and
  injectivity laws for left translation on domain fibers.
* `CategoryTheory.PartialGroupoid.birgetRhodes_comp_iff`,
  `CategoryTheory.PartialGroupoid.birgetRhodes_mul`,
  `CategoryTheory.PartialGroupoid.birgetRhodes_inv`,
  `CategoryTheory.PartialGroupoid.birgetRhodes_dom`,
  `CategoryTheory.PartialGroupoid.birgetRhodes_ran`,
  `CategoryTheory.PartialGroupoid.birgetRhodes_isIdentity_iff`: structural characterization of
  composition, inversion, domain, range, and partial identities in `birgetRhodes 𝒢`.
* `CategoryTheory.PartialGroupoid.card_birgetRhodes_pair_unit`: cardinality of the expansion of
  the trivial one-object pair groupoid (`Fintype.card = 1`).

## References

* N. D. Gilbert, *Actions and expansions of ordered groupoids*, J. Pure Appl. Algebra **198**
  (2005), no. 1–3, 175–195, Proposition 3.1.
* M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific, 1998,
  Ch. 3.
* J. Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Math. **793**, Springer,
  Berlin, 1980, Def. 1.1.
* Wesley G. Lautenschlaeger, Thaísa Tamusiunas, *Partial groupoid representations and a relation
  with the Birget-Rhodes expansion*, arXiv:2304.00191 (2023) (source licensed under CC BY 4.0).

## Tags

partial groupoid, Birget-Rhodes expansion, ordered groupoid, inverse semigroup
-/

public section

namespace CategoryTheory
namespace PartialGroupoid

universe u

section Fibers

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G]

/-- The range fiber `X_g = {h : G | 𝒢.ran h = 𝒢.ran g}` of `g` in `𝒢`. -/
@[expose] noncomputable def ranFiber (g : G) : Finset G :=
  by classical exact Finset.univ.filter fun h ↦ 𝒢.ran h = 𝒢.ran g

@[simp, grind =]
lemma mem_ranFiber_iff {g h : G} : h ∈ ranFiber 𝒢 g ↔ 𝒢.ran h = 𝒢.ran g := by
  classical simp [ranFiber]

@[simp]
lemma ranFiber_ran (g : G) : ranFiber 𝒢 (𝒢.ran g) = ranFiber 𝒢 g := by
  ext h
  simp

/-- Every element lies in its own range fiber. -/
lemma self_mem_ranFiber (g : G) : g ∈ ranFiber 𝒢 g := by
  simp

/-- The range identity `𝒢.ran g` lies in `ranFiber 𝒢 g`. -/
lemma ran_mem_ranFiber (g : G) : 𝒢.ran g ∈ ranFiber 𝒢 g := by
  simp

/-- The domain fiber `Y_g = {h : G | 𝒢.ran h = 𝒢.dom g}` of `g` in `𝒢`. -/
@[expose] noncomputable def domFiber (g : G) : Finset G :=
  by classical exact Finset.univ.filter fun h ↦ 𝒢.ran h = 𝒢.dom g

@[simp, grind =]
lemma mem_domFiber_iff {g h : G} : h ∈ domFiber 𝒢 g ↔ 𝒢.ran h = 𝒢.dom g := by
  classical simp [domFiber]

/-- The domain fiber `Y_g` coincides with the range fiber of `𝒢.dom g`. -/
lemma domFiber_eq_ranFiber_dom (g : G) : domFiber 𝒢 g = ranFiber 𝒢 (𝒢.dom g) := by
  ext h
  simp

/-- The domain fiber `Y_g` coincides with the range fiber of `𝒢.inv g`. -/
lemma domFiber_eq_ranFiber_inv (g : G) : domFiber 𝒢 g = ranFiber 𝒢 (𝒢.inv g) := by
  ext h
  simp

/-- The domain identity `𝒢.dom g` lies in `domFiber 𝒢 g`. -/
lemma dom_mem_domFiber (g : G) : 𝒢.dom g ∈ domFiber 𝒢 g := by
  simp

/-- The inverse `𝒢.inv g` lies in `domFiber 𝒢 g`. -/
lemma inv_mem_domFiber (g : G) : 𝒢.inv g ∈ domFiber 𝒢 g := by
  simp

end Fibers

section LeftMulSet

variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- Left translation `g B = {g h | h ∈ B, 𝒢.Comp g h}` of a finite subset `B : Finset G` by
`g : G`. -/
@[expose] noncomputable def leftMulSet (g : G) (B : Finset G) : Finset G :=
  by
    classical
    exact B.biUnion fun h ↦
      match 𝒢.mul? g h with
      | some x => {x}
      | none => ∅

@[simp]
lemma mem_leftMulSet_iff {g x : G} {B : Finset G} :
    x ∈ leftMulSet 𝒢 g B ↔ ∃ h ∈ B, 𝒢.mul? g h = some x := by
  classical
  simp only [leftMulSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨h, hh, hx⟩
    cases hm : 𝒢.mul? g h with
    | none => simp [hm] at hx
    | some y =>
      simp only [hm, Finset.mem_singleton] at hx
      exact ⟨h, hh, hx ▸ hm⟩
  · rintro ⟨h, hh, hm⟩
    exact ⟨h, hh, by simp [hm]⟩

/-- Membership in `leftMulSet 𝒢 g B` expressed in terms of `𝒢.Comp` and `𝒢.mul`. -/
lemma mem_leftMulSet_iff_comp {g x : G} {B : Finset G} :
    x ∈ leftMulSet 𝒢 g B ↔ ∃ h ∈ B, ∃ hgh : 𝒢.Comp g h, 𝒢.mul g h hgh = x := by
  simp only [mem_leftMulSet_iff, 𝒢.mul?_eq_some_iff]

/-- Every left translate `g B` is contained in the range fiber `ranFiber 𝒢 g`. -/
lemma leftMulSet_subset_ranFiber [Fintype G] (g : G) (B : Finset G) :
    leftMulSet 𝒢 g B ⊆ ranFiber 𝒢 g := by
  intro x hx
  obtain ⟨h, _, hgh, rfl⟩ := (mem_leftMulSet_iff_comp 𝒢).mp hx
  simp

/-- Left translation by `𝒢.dom g` acts identically on subsets of `domFiber 𝒢 g`. -/
lemma leftMulSet_dom_of_subset [Fintype G] {g : G} {B : Finset G} (hB : B ⊆ domFiber 𝒢 g) :
    leftMulSet 𝒢 (𝒢.dom g) B = B := by
  ext x
  rw [mem_leftMulSet_iff]
  constructor
  · rintro ⟨h, hh, hm⟩
    have hc : 𝒢.Comp (𝒢.dom g) h := 𝒢.comp_iff_isSome.mpr (by simp [hm])
    have heq := (𝒢.mul_left_of_isIdentity (𝒢.isIdentity_dom g) hc).symm.trans
      (𝒢.mul_eq_of_mul?_eq_some hm hc)
    exact heq ▸ hh
  · intro hx
    have hdom : 𝒢.dom (𝒢.dom g) = 𝒢.ran x := by
      rw [𝒢.dom_dom, (mem_domFiber_iff 𝒢).mp (hB hx)]
    have hc : 𝒢.Comp (𝒢.dom g) x := 𝒢.comp_iff_dom_eq_ran.mpr hdom
    refine ⟨x, hx, ?_⟩
    rw [𝒢.mul?_eq_some hc, 𝒢.mul_left_of_isIdentity (𝒢.isIdentity_dom g) hc]

/-- Left translation is associative on composable pairs: `(g h) B = g (h B)`. -/
lemma leftMulSet_mul {g h : G} (hgh : 𝒢.Comp g h) (B : Finset G) :
    leftMulSet 𝒢 (𝒢.mul g h hgh) B = leftMulSet 𝒢 g (leftMulSet 𝒢 h B) := by
  ext x
  simp only [mem_leftMulSet_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    have hcomp : 𝒢.Comp (𝒢.mul g h hgh) k := 𝒢.comp_iff_isSome.mpr (by simp [hm])
    have hcomp' : ((𝒢.mul? g h).bind (𝒢.mul? · k)).isSome := by
      rw [𝒢.comp_iff_isSome] at hcomp
      simpa [𝒢.mul?_eq_some hgh] using hcomp
    have hhk : 𝒢.Comp h k := ((𝒢.comp_assoc_left_iff g h k).mp hcomp').2
    refine ⟨𝒢.mul h k hhk, ⟨k, hk, 𝒢.mul?_eq_some hhk⟩, ?_⟩
    have hassoc := 𝒢.mul_assoc hgh hhk
    rw [𝒢.mul?_eq_some (𝒢.comp_mul_right hgh hhk), hassoc]
    congr 1
    exact 𝒢.mul_eq_of_mul?_eq_some hm hcomp
  · rintro ⟨y, ⟨k, hk, hmy⟩, hmx⟩
    have hhk : 𝒢.Comp h k := 𝒢.comp_iff_isSome.mpr (by simp [hmy])
    have hgy : 𝒢.Comp g y := 𝒢.comp_iff_isSome.mpr (by simp [hmx])
    have hcomp : 𝒢.Comp (𝒢.mul g h hgh) k := 𝒢.comp_mul_left hgh hhk
    refine ⟨k, hk, ?_⟩
    rw [𝒢.mul?_eq_some hcomp, ← 𝒢.mul_assoc hgh hhk]
    have hy : 𝒢.mul h k hhk = y := 𝒢.mul_eq_of_mul?_eq_some hmy hhk
    have hx : 𝒢.mul g y hgy = x := 𝒢.mul_eq_of_mul?_eq_some hmx hgy
    congr 1
    subst hy
    exact hx

/-- Left translation by `𝒢.inv g` inverts left translation by `g` on subsets of `domFiber 𝒢 g`. -/
lemma leftMulSet_inv_leftMulSet [Fintype G] {g : G} {B : Finset G} (hB : B ⊆ domFiber 𝒢 g) :
    leftMulSet 𝒢 (𝒢.inv g) (leftMulSet 𝒢 g B) = B := by
  rw [← leftMulSet_mul 𝒢 (𝒢.comp_inv_self g) B, 𝒢.mul_inv_self g, leftMulSet_dom_of_subset 𝒢 hB]

/-- Left translation by `g` is injective on subsets of `domFiber 𝒢 g`. -/
lemma leftMulSet_injOn [Fintype G] (g : G) :
    Set.InjOn (leftMulSet 𝒢 g) {B : Finset G | B ⊆ domFiber 𝒢 g} := by
  intro B₁ hB₁ B₂ hB₂ heq
  rw [← leftMulSet_inv_leftMulSet 𝒢 hB₁, heq, leftMulSet_inv_leftMulSet 𝒢 hB₂]

/-- If `𝒢.inv g ∈ B`, then `𝒢.ran g ∈ leftMulSet 𝒢 g B`. -/
lemma ran_mem_leftMulSet_of_inv_mem {g : G} {B : Finset G} (hinv : 𝒢.inv g ∈ B) :
    𝒢.ran g ∈ leftMulSet 𝒢 g B :=
  (mem_leftMulSet_iff 𝒢).mpr ⟨𝒢.inv g, hinv, 𝒢.mul?_self_inv g⟩

/-- If `𝒢.dom g ∈ B`, then `g ∈ leftMulSet 𝒢 g B`. -/
lemma self_mem_leftMulSet_of_dom_mem {g : G} {B : Finset G} (hdom : 𝒢.dom g ∈ B) :
    g ∈ leftMulSet 𝒢 g B :=
  (mem_leftMulSet_iff 𝒢).mpr ⟨𝒢.dom g, hdom, 𝒢.mul?_dom g⟩

/-- Every element `h` of a subset `B ⊆ domFiber 𝒢 g` is composable with `g` and satisfies
`𝒢.mul g h _ ∈ leftMulSet 𝒢 g B`. -/
lemma mem_leftMulSet_of_subset_domFiber [Fintype G] {g h : G} {B : Finset G}
    (hB : B ⊆ domFiber 𝒢 g) (hh : h ∈ B) :
    ∃ hgh : 𝒢.Comp g h, 𝒢.mul g h hgh ∈ leftMulSet 𝒢 g B := by
  have hgh : 𝒢.Comp g h := 𝒢.comp_iff_dom_eq_ran.mpr ((mem_domFiber_iff 𝒢).mp (hB hh)).symm
  exact ⟨hgh, (mem_leftMulSet_iff_comp 𝒢).mpr ⟨h, hh, hgh, rfl⟩⟩

end LeftMulSet

section BirgetRhodes

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G]

/-- An element `(A, g)` of the Birget–Rhodes expansion `𝒢^{BR}` of `𝒢`, consisting of `g : G` and
a subset `A ⊆ Y_g = {h : G | 𝒢.ran h = 𝒢.dom g}` containing `𝒢.dom g` and `𝒢.inv g`. -/
@[ext]
structure BirgetRhodesElem where
  /-- The subset component `A ⊆ Y_g`. -/
  subset : Finset G
  /-- The morphism component `g : G`. -/
  mor : G
  /-- Containment `A ⊆ Y_g`. -/
  subset_domFiber : subset ⊆ domFiber 𝒢 mor
  /-- Membership of the domain identity `d(g) ∈ A`. -/
  dom_mem : 𝒢.dom mor ∈ subset
  /-- Membership of the inverse `g⁻¹ ∈ A`. -/
  inv_mem : 𝒢.inv mor ∈ subset

namespace BirgetRhodesElem

variable {𝒢}

noncomputable instance instFintype : Fintype (BirgetRhodesElem 𝒢) := by
  classical
  exact Fintype.ofEquiv
    {p : Finset G × G // p.1 ⊆ domFiber 𝒢 p.2 ∧ 𝒢.dom p.2 ∈ p.1 ∧ 𝒢.inv p.2 ∈ p.1}
    { toFun := fun p ↦ ⟨p.val.1, p.val.2, p.property.1, p.property.2.1, p.property.2.2⟩
      invFun := fun x ↦ ⟨(x.subset, x.mor), x.subset_domFiber, x.dom_mem, x.inv_mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Inversion `(A, g) ↦ (g A, g⁻¹)` on `BirgetRhodesElem 𝒢`. -/
@[expose] noncomputable def invElem (x : BirgetRhodesElem 𝒢) : BirgetRhodesElem 𝒢 where
  subset := leftMulSet 𝒢 x.mor x.subset
  mor := 𝒢.inv x.mor
  subset_domFiber := by
    rw [domFiber_eq_ranFiber_dom, 𝒢.dom_inv, ranFiber_ran]
    exact leftMulSet_subset_ranFiber 𝒢 x.mor x.subset
  dom_mem := by
    rw [𝒢.dom_inv]
    exact ran_mem_leftMulSet_of_inv_mem 𝒢 x.inv_mem
  inv_mem := by
    rw [𝒢.inv_inv]
    exact self_mem_leftMulSet_of_dom_mem 𝒢 x.dom_mem

@[simp]
lemma invElem_subset (x : BirgetRhodesElem 𝒢) :
    (invElem x).subset = leftMulSet 𝒢 x.mor x.subset := rfl

@[simp]
lemma invElem_mor (x : BirgetRhodesElem 𝒢) :
    (invElem x).mor = 𝒢.inv x.mor := rfl

@[simp]
lemma invElem_invElem (x : BirgetRhodesElem 𝒢) : invElem (invElem x) = x := by
  ext1
  · exact leftMulSet_inv_leftMulSet 𝒢 x.subset_domFiber
  · exact 𝒢.inv_inv x.mor

/-- Composition `(A, g) · (B, h) = (B, g h)` when `𝒢.Comp g h` and `A = h B`. -/
@[expose] noncomputable def mulElem (x y : BirgetRhodesElem 𝒢) (hgh : 𝒢.Comp x.mor y.mor)
    (hset : x.subset = leftMulSet 𝒢 y.mor y.subset) : BirgetRhodesElem 𝒢 where
  subset := y.subset
  mor := 𝒢.mul x.mor y.mor hgh
  subset_domFiber := by
    intro k hk
    rw [mem_domFiber_iff, 𝒢.dom_mul hgh]
    exact (mem_domFiber_iff 𝒢).mp (y.subset_domFiber hk)
  dom_mem := by
    rw [𝒢.dom_mul hgh]
    exact y.dom_mem
  inv_mem := by
    have hxinv : 𝒢.inv x.mor ∈ leftMulSet 𝒢 y.mor y.subset := hset ▸ x.inv_mem
    obtain ⟨b, hb, hm⟩ := (mem_leftMulSet_iff 𝒢).mp hxinv
    have hcomp : 𝒢.Comp (𝒢.inv y.mor) (𝒢.inv x.mor) := 𝒢.comp_inv_iff.mpr hgh
    have hleft := 𝒢.mul?_inv_mul_left_of_eq hm
    rw [𝒢.inv_mul hgh]
    have heq : 𝒢.mul (𝒢.inv y.mor) (𝒢.inv x.mor) hcomp = b :=
      𝒢.mul_eq_of_mul?_eq_some hleft hcomp
    exact heq ▸ hb

@[simp]
lemma mulElem_subset (x y : BirgetRhodesElem 𝒢) (hgh : 𝒢.Comp x.mor y.mor)
    (hset : x.subset = leftMulSet 𝒢 y.mor y.subset) :
    (mulElem x y hgh hset).subset = y.subset := rfl

@[simp]
lemma mulElem_mor (x y : BirgetRhodesElem 𝒢) (hgh : 𝒢.Comp x.mor y.mor)
    (hset : x.subset = leftMulSet 𝒢 y.mor y.subset) :
    (mulElem x y hgh hset).mor = 𝒢.mul x.mor y.mor hgh := rfl

/-- Domain element `(A, d(g))` of `(A, g) : BirgetRhodesElem 𝒢`. -/
@[expose] noncomputable def domElem (x : BirgetRhodesElem 𝒢) : BirgetRhodesElem 𝒢 where
  subset := x.subset
  mor := 𝒢.dom x.mor
  subset_domFiber := fun k hk ↦ by
    rw [mem_domFiber_iff, 𝒢.dom_dom]
    exact (mem_domFiber_iff 𝒢).mp (x.subset_domFiber hk)
  dom_mem := by
    rw [𝒢.dom_dom]
    exact x.dom_mem
  inv_mem := by
    rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_dom x.mor)]
    exact x.dom_mem

@[simp]
lemma domElem_subset (x : BirgetRhodesElem 𝒢) : (domElem x).subset = x.subset := rfl

@[simp]
lemma domElem_mor (x : BirgetRhodesElem 𝒢) : (domElem x).mor = 𝒢.dom x.mor := rfl

/-- Range element `(g A, r(g))` of `(A, g) : BirgetRhodesElem 𝒢`. -/
@[expose] noncomputable def ranElem (x : BirgetRhodesElem 𝒢) : BirgetRhodesElem 𝒢 where
  subset := leftMulSet 𝒢 x.mor x.subset
  mor := 𝒢.ran x.mor
  subset_domFiber := fun k hk ↦ by
    rw [mem_domFiber_iff, 𝒢.dom_ran]
    exact (mem_ranFiber_iff 𝒢).mp (leftMulSet_subset_ranFiber 𝒢 x.mor x.subset hk)
  dom_mem := by
    rw [𝒢.dom_ran]
    exact ran_mem_leftMulSet_of_inv_mem 𝒢 x.inv_mem
  inv_mem := by
    rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran x.mor)]
    exact ran_mem_leftMulSet_of_inv_mem 𝒢 x.inv_mem

@[simp]
lemma ranElem_subset (x : BirgetRhodesElem 𝒢) :
    (ranElem x).subset = leftMulSet 𝒢 x.mor x.subset := rfl

@[simp]
lemma ranElem_mor (x : BirgetRhodesElem 𝒢) : (ranElem x).mor = 𝒢.ran x.mor := rfl

end BirgetRhodesElem

section GroupoidInst

open BirgetRhodesElem

private lemma isSome_dite_some_none {P : Prop} [Decidable P] {α : Type*} (f : P → α) :
    (if h : P then some (f h) else none).isSome = true ↔ P := by
  by_cases h : P <;> simp [h]

private lemma dite_some_none_eq_some {P : Prop} [Decidable P] {α : Type*} (f : P → α) (y : α) :
    (if h : P then some (f h) else none) = some y ↔ ∃ h : P, f h = y := by
  by_cases h : P <;> simp [h]

private lemma dite_some_none_eq_some_of_pos {P : Prop} [Decidable P] {α : Type*} (f : P → α)
    (h : P) : (if h' : P then some (f h') else none) = some (f h) :=
  (dite_some_none_eq_some f (f h)).mpr ⟨h, rfl⟩

/-- The Birget–Rhodes expansion `𝒢^{BR}` equipped with its canonical Lawson partial groupoid
structure (Gilbert 2005, Proposition 3.1). -/
@[expose] noncomputable def birgetRhodes : PartialGroupoid (BirgetRhodesElem 𝒢) :=
  ofRenaultGroupoid
    { mul? := fun x y ↦ by
        classical
        exact if h : 𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset then
          some (mulElem x y h.1 h.2)
        else
          none
      inv := invElem
      inv_inv := invElem_invElem
      mul?_assoc_of_comp := fun x y z hxy hyz ↦ by
        classical
        rw [isSome_dite_some_none] at hxy hyz
        have hxyz : 𝒢.Comp x.mor (𝒢.mul y.mor z.mor hyz.1) :=
          𝒢.comp_mul_right hxy.1 hyz.1
        have hset1 : x.subset = leftMulSet 𝒢 (𝒢.mul y.mor z.mor hyz.1) z.subset := by
          rw [leftMulSet_mul 𝒢 hyz.1, ← hyz.2, hxy.2]
        have hxyz' : 𝒢.Comp (𝒢.mul x.mor y.mor hxy.1) z.mor :=
          𝒢.comp_mul_left hxy.1 hyz.1
        have hset2 : (mulElem x y hxy.1 hxy.2).subset = leftMulSet 𝒢 z.mor z.subset := hyz.2
        rw [dite_some_none_eq_some_of_pos _ hyz, dite_some_none_eq_some_of_pos _ hxy,
          Option.bind_some, Option.bind_some]
        refine ⟨(isSome_dite_some_none _).mpr ⟨hxyz, hset1⟩, ?_⟩
        rw [dite_some_none_eq_some_of_pos _ ⟨hxyz, hset1⟩,
          dite_some_none_eq_some_of_pos _ ⟨hxyz', hset2⟩]
        congr 1
        ext1
        · rfl
        · exact 𝒢.mul_assoc hxy.1 hyz.1
      comp_inv_self := fun x ↦ by
        classical
        rw [isSome_dite_some_none]
        exact ⟨𝒢.comp_inv_self x.mor, rfl⟩
      inv_mul_cancel_left := fun x y hxy ↦ by
        classical
        rw [isSome_dite_some_none] at hxy
        have hcomp : 𝒢.Comp (𝒢.inv x.mor) (𝒢.mul x.mor y.mor hxy.1) :=
          𝒢.comp_iff_isSome.mpr (by simp [𝒢.mul?_inv_mul_left hxy.1])
        have hset : (invElem x).subset = leftMulSet 𝒢 (𝒢.mul x.mor y.mor hxy.1) y.subset := by
          rw [invElem_subset, leftMulSet_mul 𝒢 hxy.1]
          exact congrArg (leftMulSet 𝒢 x.mor) hxy.2
        rw [dite_some_none_eq_some_of_pos _ hxy, Option.bind_some, dite_some_none_eq_some]
        refine ⟨⟨hcomp, hset⟩, ?_⟩
        ext1
        · rfl
        · exact 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_inv_mul_left hxy.1) hcomp
      comp_self_inv := fun x ↦ by
        classical
        rw [isSome_dite_some_none]
        exact ⟨𝒢.comp_self_inv x.mor, (leftMulSet_inv_leftMulSet 𝒢 x.subset_domFiber).symm⟩
      mul_inv_cancel_right := fun x y hxy ↦ by
        classical
        rw [isSome_dite_some_none] at hxy
        have hcomp : 𝒢.Comp (𝒢.mul x.mor y.mor hxy.1) (𝒢.inv y.mor) :=
          𝒢.comp_iff_isSome.mpr (by simp [𝒢.mul?_mul_inv_right hxy.1])
        have hset : (mulElem x y hxy.1 hxy.2).subset =
            leftMulSet 𝒢 (𝒢.inv y.mor) (invElem y).subset := by
          rw [mulElem_subset, invElem_subset, leftMulSet_inv_leftMulSet 𝒢 y.subset_domFiber]
        rw [dite_some_none_eq_some_of_pos _ hxy, Option.bind_some, dite_some_none_eq_some]
        refine ⟨⟨hcomp, hset⟩, ?_⟩
        ext1
        · exact hxy.2.symm
        · exact 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_mul_inv_right hxy.1) hcomp }

variable {𝒢}

/-- Partial multiplication formula on `birgetRhodes 𝒢` for composable elements. -/
lemma birgetRhodes_mul?_of_comp {x y : BirgetRhodesElem 𝒢} (hgh : 𝒢.Comp x.mor y.mor)
    (hset : x.subset = leftMulSet 𝒢 y.mor y.subset) :
    (birgetRhodes 𝒢).mul? x y = some (mulElem x y hgh hset) := by
  classical
  change (if h : 𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset then
    some (mulElem x y h.1 h.2) else none) = some (mulElem x y hgh hset)
  exact dite_some_none_eq_some_of_pos _ ⟨hgh, hset⟩

/-- Partial multiplication in `birgetRhodes 𝒢` is `none` outside composable pairs. -/
lemma birgetRhodes_mul?_of_not_comp {x y : BirgetRhodesElem 𝒢}
    (h : ¬ (𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset)) :
    (birgetRhodes 𝒢).mul? x y = none := by
  classical
  change (if h' : 𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset then
    some (mulElem x y h'.1 h'.2) else none) = none
  by_cases h' : 𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset
  · exact False.elim (h h')
  · exact dite_eq_right_of_eq_false (eq_false h')

/-- Composability in `birgetRhodes 𝒢`: `(A, g)` and `(B, h)` are composable iff `𝒢.Comp g h` and
`A = h B`. -/
@[simp, grind =]
lemma birgetRhodes_comp_iff {x y : BirgetRhodesElem 𝒢} :
    (birgetRhodes 𝒢).Comp x y ↔
      𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset := by
  by_cases h : 𝒢.Comp x.mor y.mor ∧ x.subset = leftMulSet 𝒢 y.mor y.subset
  · exact iff_of_true
      ((birgetRhodes 𝒢).comp_iff_isSome.mpr (by rw [birgetRhodes_mul?_of_comp h.1 h.2]; rfl)) h
  · exact iff_of_false
      (by rw [(birgetRhodes 𝒢).comp_iff_isSome, birgetRhodes_mul?_of_not_comp h]; simp) h

@[simp]
lemma birgetRhodes_mul {x y : BirgetRhodesElem 𝒢} (hxy : (birgetRhodes 𝒢).Comp x y) :
    (birgetRhodes 𝒢).mul x y hxy =
      mulElem x y (birgetRhodes_comp_iff.mp hxy).1 (birgetRhodes_comp_iff.mp hxy).2 := by
  have hc := birgetRhodes_comp_iff.mp hxy
  exact (birgetRhodes 𝒢).mul_eq_of_mul?_eq_some (birgetRhodes_mul?_of_comp hc.1 hc.2) hxy

@[simp, grind =]
lemma birgetRhodes_inv (x : BirgetRhodesElem 𝒢) :
    (birgetRhodes 𝒢).inv x = invElem x :=
  ofRenaultGroupoid_inv _ x

@[simp, grind =]
lemma birgetRhodes_dom (x : BirgetRhodesElem 𝒢) :
    (birgetRhodes 𝒢).dom x = domElem x := by
  have hm : (birgetRhodes 𝒢).mul? ((birgetRhodes 𝒢).inv x) x = some (domElem x) := by
    rw [birgetRhodes_inv, birgetRhodes_mul?_of_comp (𝒢.comp_inv_self x.mor) rfl]
    congr 1
    ext1
    · rfl
    · exact 𝒢.mul_inv_self x.mor
  have hd := (birgetRhodes 𝒢).mul?_inv_self x
  rw [hm] at hd
  exact Option.some.inj hd.symm

@[simp, grind =]
lemma birgetRhodes_ran (x : BirgetRhodesElem 𝒢) :
    (birgetRhodes 𝒢).ran x = ranElem x := by
  have hm : (birgetRhodes 𝒢).mul? x ((birgetRhodes 𝒢).inv x) = some (ranElem x) := by
    rw [birgetRhodes_inv, birgetRhodes_mul?_of_comp (𝒢.comp_self_inv x.mor)
      (leftMulSet_inv_leftMulSet 𝒢 x.subset_domFiber).symm]
    congr 1
    ext1
    · rfl
    · exact 𝒢.mul_self_inv x.mor
  have hr := (birgetRhodes 𝒢).mul?_self_inv x
  rw [hm] at hr
  exact Option.some.inj hr.symm

/-- Partial identities in `birgetRhodes 𝒢` are precisely elements `(A, e)` with
`𝒢.IsIdentity e`. -/
@[simp, grind =]
lemma birgetRhodes_isIdentity_iff {x : BirgetRhodesElem 𝒢} :
    (birgetRhodes 𝒢).IsIdentity x ↔ 𝒢.IsIdentity x.mor := by
  rw [(birgetRhodes 𝒢).isIdentity_iff_eq_dom, BirgetRhodesElem.ext_iff, birgetRhodes_dom]
  simp [𝒢.isIdentity_iff_eq_dom]

end GroupoidInst

/-- The Birget–Rhodes expansion of the trivial one-object pair groupoid
`PartialGroupoid.pair Unit` has cardinality `1`. -/
theorem card_birgetRhodes_pair_unit :
    Fintype.card (BirgetRhodesElem (PartialGroupoid.pair Unit)) = 1 := by
  classical
  let 𝒢 := PartialGroupoid.pair Unit
  let e : Unit × Unit := ((), ())
  have hdomFiber : domFiber 𝒢 e = {e} := by
    ext x
    simp [mem_domFiber_iff, 𝒢, e]
  let x₀ : BirgetRhodesElem 𝒢 :=
    ⟨{e}, e, by rw [hdomFiber], by simp [𝒢, e], by simp [𝒢, e]⟩
  have huniv : (Finset.univ : Finset (BirgetRhodesElem 𝒢)) = {x₀} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases z with ⟨A, g, hA, hdom, _⟩
    have hg : g = e := rfl
    subst hg
    rw [hdomFiber] at hA
    have heA : e ∈ A := by simpa [𝒢, e] using hdom
    ext1
    · ext y
      simp only [x₀, Finset.mem_singleton]
      exact ⟨fun hyA ↦ Finset.mem_singleton.mp (hA hyA), fun hy ↦ hy ▸ heA⟩
    · rfl
  rw [← Finset.card_univ, huniv, Finset.card_singleton]

end BirgetRhodes
end PartialGroupoid
end CategoryTheory
