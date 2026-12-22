/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.ResiduatedSemigroupSubalgebra
public import Mathlib.Basic.Rel

import Mathlib.Basic.Finite.Prod

/-!
# Representable Partially Ordered Residuated Semigroups

This module develops relational powerset residuated semigroups $\mathcal{P}(W)$ over transitive
binary relations $W \subseteq V \times V$, representability, square representability, and reflexive
representability classes, universe invariance via Skolem hulls, finite representability, term
and implication semantics, finite base properties, and concrete finite square witnesses on `Bool`.
All results are proved under standard Lean axioms.

## Main definitions

* `ResiduatedSemigroup.relField`: the relational field `W.dom ∪ W.cod` of a binary relation `W`.
* `ResiduatedSemigroup.RelPower`: the relational powerset `{x : SetRel V V // x ⊆ W}` equipped with
  relativized composition `relMul` and residuals `relLDiv`, `relRDiv`, forming a
  `ResiduatedSemigroup` whenever `W` is transitive (`RelPower.instResiduatedSemigroup`).
* `ResiduatedSemigroup.IsRepresentedBy`, `ResiduatedSemigroup.IsRepresentable`,
  `ResiduatedSemigroup.IsSquareRepresentable`, `ResiduatedSemigroup.IsReflRepresentable`,
  `ResiduatedSemigroup.IsFinitelyRepresentable`,
  `ResiduatedSemigroup.IsSquareFinitelyRepresentable`: relational representability classes.
* `ResiduatedSemigroup.HasFiniteRepresentationProperty`: the Finite Representation Property (FRP)
  for representable partially ordered residuated semigroups.
* `ResiduatedSemigroup.Term`, `ResiduatedSemigroup.AtomicFormula`,
  `ResiduatedSemigroup.Implication`, `ResiduatedSemigroup.HasFiniteBasePropertyImplications`,
  `ResiduatedSemigroup.HasFiniteBasePropertyAtomic`: first-order term/implication syntax,
  semantics, and finite base properties.

## Main results

* `ResiduatedSemigroup.eq_relField_iff_smallest`: `relField W` is the smallest set whose Cartesian
  square contains `W`.
* `ResiduatedSemigroup.RelPower.isoOfFieldEquiv`: a relation-preserving bijection between
  relational fields induces an isomorphism of relational powerset residuated semigroups.
* `ResiduatedSemigroup.isRepresentedBy_iff`: functional embedding characterization of relational
  representations.
* `ResiduatedSemigroup.isRepresentable_of_isRepresentedBy`,
  `ResiduatedSemigroup.isSquareRepresentable_of_isSquareRepresentedBy`,
  `ResiduatedSemigroup.isReflRepresentable_of_isReflRepresentedBy`: universe-polymorphic Skolem
  hull downward transfer for representable, square representable, and reflexively representable
  residuated semigroups.
* `ResiduatedSemigroup.isFinitelyRepresentable_iff_exists_fin`,
  `ResiduatedSemigroup.isFinitelyRepresentable_iff_exists_relField_finite`,
  `ResiduatedSemigroup.isSquareFinitelyRepresentable_iff_exists_fin`,
  `ResiduatedSemigroup.isSquareFinitelyRepresentable_iff_field_prod`: canonical characterizations
  of finite and square finite representability.
* `ResiduatedSemigroup.Term.map_eval`, `ResiduatedSemigroup.AtomicFormula.holds_iso`,
  `ResiduatedSemigroup.Implication.validIn_of_iso`,
  `ResiduatedSemigroup.hasFiniteBasePropertyAtomic_of_hasFiniteBasePropertyImplications`:
  homomorphism naturality, isomorphism invariance of Horn implication validity, and reduction of
  the finite base property from implications to atomic inequalities.
* `ResiduatedSemigroup.boolSquare_isSquareRepresentable_and_finite`,
  `ResiduatedSemigroup.boolSquare_isSquareFinitelyRepresentable`: concrete finite square
  representability witness on `Bool`.

## References

* H. Andréka and S. Mikulás, *Axiomatizability of positive algebras of binary relations*,
  Algebra Universalis (2011), `doi:10.1007/s00012-011-0142-3`.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier (2007),
  `doi:10.1016/s0049-237x(07)x8002-9`.
* D. Rogozin, *The finite representation property for representable residuated semigroups*,
  `arXiv:2007.13079` (2020).
* Szabolcs Mikulás, *Finite Model Properties for Residuated Semigroups*, arXiv:2211.11685 (2022)
  (source licensed under CC BY 4.0).

## Tags

residuated semigroup, relational representation, powerset algebra, Skolem hull,
finite representation property, finite base property
-/

public section

namespace ResiduatedSemigroup

open scoped SetRel ResiduatedSemigroup

universe u v w

section RelationalField

/-- The relational base (field) `W.dom ∪ W.cod` of a binary relation `W : SetRel V V`. -/
@[expose] def relField {V : Type*} (W : SetRel V V) : Set V := W.dom ∪ W.cod

/-- Definitional unfolding of `relField W` as `W.dom ∪ W.cod`. -/
theorem relField_def {V : Type*} (W : SetRel V V) : relField W = W.dom ∪ W.cod := rfl

/-- Membership characterization for `relField W`. -/
@[simp] theorem mem_relField_iff {V : Type*} {W : SetRel V V} {v : V} :
    v ∈ relField W ↔ (∃ u, v ~[W] u) ∨ (∃ u, u ~[W] v) := Iff.rfl

/-- Every binary relation `W` is contained in the Cartesian square of its relational field. -/
theorem subset_relField_prod_relField {V : Type*} (W : SetRel V V) :
    W ⊆ relField W ×ˢ relField W :=
  fun ⟨u, v⟩ huv ↦ ⟨Or.inl ⟨v, huv⟩, Or.inr ⟨u, huv⟩⟩

/-- Any subset `S` whose Cartesian square contains `W` must contain `relField W`. -/
theorem relField_subset_of_subset_prod {V : Type*} {W : SetRel V V} {S : Set V}
    (h : W ⊆ S ×ˢ S) : relField W ⊆ S := by
  rintro v (⟨u, huv⟩ | ⟨u, huv⟩); exacts [(h huv).1, (h huv).2]

/-- `relField W` is the smallest subset `S : Set V` satisfying `W ⊆ S ×ˢ S`. -/
theorem eq_relField_iff_smallest {V : Type*} (W : SetRel V V) (S : Set V) :
    S = relField W ↔ W ⊆ S ×ˢ S ∧ ∀ T : Set V, W ⊆ T ×ˢ T → S ⊆ T := by
  refine ⟨fun h ↦ ?_, fun ⟨hW, hmin⟩ ↦ ?_⟩
  · subst h; exact ⟨subset_relField_prod_relField W, fun _ hT ↦ relField_subset_of_subset_prod hT⟩
  · exact Set.Subset.antisymm (hmin (relField W) (subset_relField_prod_relField W))
      (relField_subset_of_subset_prod hW)

/-- The relational field of the empty relation is empty. -/
@[simp] theorem relField_empty {V : Type*} : relField (∅ : SetRel V V) = ∅ := by ext v; simp

/-- The relational field of the universal relation is `Set.univ`. -/
@[simp] theorem relField_univ {V : Type*} : relField (Set.univ : SetRel V V) = Set.univ := by
  ext v; exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨v, trivial⟩⟩

end RelationalField

/-- The full relational powerset `{x : SetRel V V // x ⊆ W}` over `W : SetRel V V`. -/
@[expose] def RelPower {V : Type u} (W : SetRel V V) : Type u := {x : SetRel V V // x ⊆ W}

namespace RelPower

section Basic

variable {V : Type u} {W : SetRel V V}

/-- Definitional unfolding of `RelPower W` as the subtype `{x : SetRel V V // x ⊆ W}`. -/
theorem relPower_def (W : SetRel V V) : RelPower W = {x : SetRel V V // x ⊆ W} := rfl

instance instSetLike (W : SetRel V V) : SetLike (RelPower W) (V × V) where
  coe x := x.val
  coe_injective _ _ h := Subtype.ext h

/-- Two elements of `RelPower W` are equal if they contain the same pairs. -/
@[ext] theorem ext {x y : RelPower W} (h : ∀ p : V × V, p ∈ x ↔ p ∈ y) : x = y := SetLike.ext h

/-- Construct an element of `RelPower W` from a subrelation `x ⊆ W`. -/
@[expose] def mk (x : SetRel V V) (hx : x ⊆ W) : RelPower W := ⟨x, hx⟩

@[simp] theorem coe_mk (x : SetRel V V) (hx : x ⊆ W) :
    ((mk x hx : RelPower W) : SetRel V V) = x := rfl

@[simp] theorem mem_mk (x : SetRel V V) (hx : x ⊆ W) (p : V × V) : p ∈ mk x hx ↔ p ∈ x := Iff.rfl

instance instPartialOrder (W : SetRel V V) : PartialOrder (RelPower W) :=
  PartialOrder.ofSetLike (RelPower W)

instance instBoundedOrder (W : SetRel V V) : BoundedOrder (RelPower W) where
  bot := ⟨∅, Set.empty_subset W⟩
  bot_le _ _ hp := False.elim hp
  top := ⟨W, Set.Subset.rfl⟩
  le_top x _ hp := x.property hp

/-- Order in `RelPower W` is subset inclusion of the underlying binary relations. -/
theorem le_iff {x y : RelPower W} : x ≤ y ↔ (x : SetRel V V) ⊆ (y : SetRel V V) := Iff.rfl

@[simp] theorem coe_bot (W : SetRel V V) : ((⊥ : RelPower W) : SetRel V V) = ∅ := rfl

@[simp] theorem coe_top (W : SetRel V V) : ((⊤ : RelPower W) : SetRel V V) = W := rfl

@[simp] theorem notMem_bot (p : V × V) : p ∉ (⊥ : RelPower W) := id

@[simp] theorem mem_top_iff (p : V × V) : p ∈ (⊤ : RelPower W) ↔ p ∈ W := Iff.rfl

/-- Every pair in an element of `RelPower W` belongs to the ambient relation `W`. -/
theorem mem_unit {x : RelPower W} {p : V × V} (hp : p ∈ x) : p ∈ W := x.property hp

/-- Every element of `RelPower W` is contained in `relField W ×ˢ relField W`. -/
theorem subset_relField_prod_relField (x : RelPower W) :
    (x : SetRel V V) ⊆ relField W ×ˢ relField W :=
  x.property.trans (ResiduatedSemigroup.subset_relField_prod_relField W)

/-- Relativized relational composition `(x ○ y) ∩ W` in `RelPower W`. -/
@[expose] def relMul (x y : RelPower W) : RelPower W :=
  ⟨((x : SetRel V V) ○ (y : SetRel V V)) ∩ W, Set.inter_subset_right⟩

/-- Relativized left division `{(u, v) ∈ W | ∀ w, (w, u) ∈ x → (w, v) ∈ y}`. -/
@[expose] def relLDiv (x y : RelPower W) : RelPower W :=
  ⟨{p ∈ W | ∀ w : V, (w, p.1) ∈ x → (w, p.2) ∈ y}, Set.sep_subset W _⟩

/-- Relativized right division `{(u, v) ∈ W | ∀ w, (v, w) ∈ y → (u, w) ∈ x}`. -/
@[expose] def relRDiv (x y : RelPower W) : RelPower W :=
  ⟨{p ∈ W | ∀ w : V, (p.2, w) ∈ y → (p.1, w) ∈ x}, Set.sep_subset W _⟩

/-- Membership characterization for relativized composition `relMul x y`. -/
@[simp] theorem mem_relMul_iff (x y : RelPower W) (p : V × V) :
    p ∈ relMul x y ↔ p ∈ W ∧ ∃ w : V, (p.1, w) ∈ x ∧ (w, p.2) ∈ y := by
  rcases p with ⟨u, v⟩
  exact ⟨fun ⟨⟨w, huw, hwv⟩, huv⟩ ↦ ⟨huv, w, huw, hwv⟩,
    fun ⟨huv, w, huw, hwv⟩ ↦ ⟨⟨w, huw, hwv⟩, huv⟩⟩

/-- Membership characterization for relativized left division `relLDiv x y`. -/
@[simp] theorem mem_relLDiv_iff (x y : RelPower W) (p : V × V) :
    p ∈ relLDiv x y ↔ p ∈ W ∧ ∀ w : V, (w, p.1) ∈ x → (w, p.2) ∈ y := Iff.rfl

/-- Membership characterization for relativized right division `relRDiv x y`. -/
@[simp] theorem mem_relRDiv_iff (x y : RelPower W) (p : V × V) :
    p ∈ relRDiv x y ↔ p ∈ W ∧ ∀ w : V, (p.2, w) ∈ y → (p.1, w) ∈ x := Iff.rfl

end Basic

section Transitive

variable {V : Type u} {W : SetRel V V} [W.IsTrans]

/-- When `W` is transitive, the underlying relation of `relMul x y` equals `x ○ y`. -/
theorem relMul_val_eq_comp (x y : RelPower W) :
    ((relMul x y : RelPower W) : SetRel V V) = (x : SetRel V V) ○ (y : SetRel V V) :=
  Set.Subset.antisymm Set.inter_subset_left fun ⟨_, _⟩ ⟨w, huw, hwv⟩ ↦
    ⟨⟨w, huw, hwv⟩, W.trans (x.property huw) (y.property hwv)⟩

/-- Partially ordered residuated semigroup structure on `RelPower W` when `W` is transitive. -/
instance instResiduatedSemigroup : ResiduatedSemigroup (RelPower W) where
  mul := relMul
  mul_assoc x y z := by
    apply SetLike.coe_injective
    change ((relMul (relMul x y) z : RelPower W) : SetRel V V) =
      ((relMul x (relMul y z) : RelPower W) : SetRel V V)
    rw [relMul_val_eq_comp, relMul_val_eq_comp, relMul_val_eq_comp, relMul_val_eq_comp]
    exact SetRel.comp_assoc (x : SetRel V V) (y : SetRel V V) (z : SetRel V V)
  ldiv := relLDiv
  rdiv := relRDiv
  mul_le_iff_le_rdiv x y z := by
    refine ⟨fun h ⟨u, v⟩ huv ↦ (mem_relRDiv_iff z y (u, v)).mpr ⟨x.property huv, fun w hvw ↦
      h ((mem_relMul_iff x y (u, w)).mpr ⟨W.trans (x.property huv) (y.property hvw), v, huv, hvw⟩)⟩,
      fun h ⟨u, v⟩ huv ↦ ?_⟩
    rcases (mem_relMul_iff x y (u, v)).mp huv with ⟨_, w, huw, hwv⟩
    exact ((mem_relRDiv_iff z y (u, w)).mp (h huw)).2 v hwv
  mul_le_iff_le_ldiv x y z := by
    refine ⟨fun h ⟨u, v⟩ huv ↦ (mem_relLDiv_iff x z (u, v)).mpr ⟨y.property huv, fun w hwu ↦
      h ((mem_relMul_iff x y (w, v)).mpr ⟨W.trans (x.property hwu) (y.property huv), u, hwu, huv⟩)⟩,
      fun h ⟨u, v⟩ huv ↦ ?_⟩
    rcases (mem_relMul_iff x y (u, v)).mp huv with ⟨_, w, huw, hwv⟩
    exact ((mem_relLDiv_iff x z (w, v)).mp (h hwv)).2 u huw

/-- When `W` is transitive, multiplication in `RelPower W` coincides with relational composition. -/
@[simp] theorem coe_mul (x y : RelPower W) :
    ((x * y : RelPower W) : SetRel V V) = (x : SetRel V V) ○ (y : SetRel V V) :=
  relMul_val_eq_comp x y

/-- Membership characterization for multiplication in `RelPower W` when `W` is transitive. -/
@[simp] theorem mem_mul_iff (x y : RelPower W) (p : V × V) :
    p ∈ x * y ↔ ∃ w : V, (p.1, w) ∈ x ∧ (w, p.2) ∈ y := by
  change p ∈ ((x * y : RelPower W) : SetRel V V) ↔ _
  rw [coe_mul]; rcases p with ⟨u, v⟩; exact SetRel.mem_comp

/-- Membership characterization for left division in `RelPower W` when `W` is transitive. -/
@[simp] theorem mem_ldiv_iff (x y : RelPower W) (p : V × V) :
    p ∈ ldiv x y ↔ p ∈ W ∧ ∀ w : V, (w, p.1) ∈ x → (w, p.2) ∈ y := mem_relLDiv_iff x y p

/-- Membership characterization for right division in `RelPower W` when `W` is transitive. -/
@[simp] theorem mem_rdiv_iff (x y : RelPower W) (p : V × V) :
    p ∈ rdiv x y ↔ p ∈ W ∧ ∀ w : V, (p.2, w) ∈ y → (p.1, w) ∈ x := mem_relRDiv_iff x y p

/-- When `W` is irreflexive, no diagonal pair `(v, v)` belongs to `ldiv x x`. -/
theorem not_diag_mem_ldiv_self_of_isIrrefl [W.IsIrrefl] (x : RelPower W) (v : V) :
    (v, v) ∉ ldiv x x := fun h ↦ W.irrefl v ((mem_ldiv_iff x x (v, v)).mp h).1

/-- When `W` is irreflexive, no diagonal pair `(v, v)` belongs to `rdiv x x`. -/
theorem not_diag_mem_rdiv_self_of_isIrrefl [W.IsIrrefl] (x : RelPower W) (v : V) :
    (v, v) ∉ rdiv x x := fun h ↦ W.irrefl v ((mem_rdiv_iff x x (v, v)).mp h).1

/-- If `W` is reflexive on `S`, every diagonal pair `(v, v)` with `v ∈ S` lies in `ldiv x x`. -/
theorem diag_mem_ldiv_self_of_reflOn {S : Set V} (hrefl : ∀ v ∈ S, (v, v) ∈ W)
    (x : RelPower W) {v : V} (hv : v ∈ S) : (v, v) ∈ ldiv x x :=
  (mem_ldiv_iff x x (v, v)).mpr ⟨hrefl v hv, fun _ h ↦ h⟩

/-- If `W` is reflexive on `S`, every diagonal pair `(v, v)` with `v ∈ S` lies in `rdiv x x`. -/
theorem diag_mem_rdiv_self_of_reflOn {S : Set V} (hrefl : ∀ v ∈ S, (v, v) ∈ W)
    (x : RelPower W) {v : V} (hv : v ∈ S) : (v, v) ∈ rdiv x x :=
  (mem_rdiv_iff x x (v, v)).mpr ⟨hrefl v hv, fun _ h ↦ h⟩

private def mapField {V₁ : Type u} {V₂ : Type v} {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂}
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x : RelPower W₁) : RelPower W₂ where
  val := {p : V₂ × V₂ | ∃ u v : relField W₁,
    (e u : V₂) = p.1 ∧ (e v : V₂) = p.2 ∧ ((u : V₁), (v : V₁)) ∈ x}
  property := by rintro ⟨_, _⟩ ⟨u, v, rfl, rfl, huv⟩; exact (he u v).mp (x.property huv)

private theorem mem_mapField_apply {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂}
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x : RelPower W₁) (u v : relField W₁) :
    ((e u : V₂), (e v : V₂)) ∈ mapField e he x ↔ ((u : V₁), (v : V₁)) ∈ x := by
  refine ⟨fun ⟨u₀, v₀, hu, hv, huv⟩ ↦ ?_, fun huv ↦ ⟨u, v, rfl, rfl, huv⟩⟩
  obtain rfl : u₀ = u := e.injective (Subtype.ext hu)
  obtain rfl : v₀ = v := e.injective (Subtype.ext hv); exact huv

private theorem mapField_left_inv {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂}
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (he' : ∀ u v : relField W₂,
      ((u : V₂), (v : V₂)) ∈ W₂ ↔ ((e.symm u : V₁), (e.symm v : V₁)) ∈ W₁)
    (x : RelPower W₁) : mapField e.symm he' (mapField e he x) = x := by
  ext ⟨a, b⟩
  refine ⟨fun ⟨u', v', ha, hb, u, v, hu, hv, huv⟩ ↦ ?_, fun hab ↦ ?_⟩
  · dsimp only at ha hb hu hv
    obtain rfl : u' = e u := (Subtype.ext hu).symm
    obtain rfl : v' = e v := (Subtype.ext hv).symm
    rw [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply]; exact huv
  · refine ⟨e ⟨a, Or.inl ⟨b, x.property hab⟩⟩, e ⟨b, Or.inr ⟨a, x.property hab⟩⟩, ?_, ?_,
      ⟨a, Or.inl ⟨b, x.property hab⟩⟩, ⟨b, Or.inr ⟨a, x.property hab⟩⟩, rfl, rfl, hab⟩ <;>
      exact congrArg Subtype.val (e.symm_apply_apply _)

private theorem mapField_le_iff {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂}
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x y : RelPower W₁) : mapField e he x ≤ mapField e he y ↔ x ≤ y := by
  refine ⟨fun h ⟨a, b⟩ hab ↦ ?_, fun h ⟨_, _⟩ ⟨u, v, ha, hb, huv⟩ ↦ ⟨u, v, ha, hb, h huv⟩⟩
  exact (mem_mapField_apply e he y ⟨a, Or.inl ⟨b, x.property hab⟩⟩ ⟨b, Or.inr ⟨a, x.property
      hab⟩⟩).mp
    (h ((mem_mapField_apply e he x ⟨a, Or.inl ⟨b, x.property hab⟩⟩ ⟨b, Or.inr ⟨a, x.property
        hab⟩⟩).mpr hab))

private theorem mapField_mul {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂} [W₁.IsTrans] [W₂.IsTrans]
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x y : RelPower W₁) : mapField e he (x * y) = mapField e he x * mapField e he y := by
  ext ⟨a', b'⟩
  rw [mem_mul_iff]
  refine ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ?_,
    fun ⟨w', ⟨u₁, w₁, hu₁, hw₁, huw⟩, ⟨w₂, v₂, hw₂, hv₂, hwv⟩⟩ ↦ ?_⟩
  · rcases (mem_mul_iff x y ((u : V₁), (v : V₁))).mp huv with ⟨w, huw, hwv⟩
    have hw : w ∈ relField W₁ := Or.inr ⟨(u : V₁), x.property huw⟩
    exact ⟨(e ⟨w, hw⟩ : V₂), hu ▸ (mem_mapField_apply e he x u ⟨w, hw⟩).mpr huw,
      hv ▸ (mem_mapField_apply e he y ⟨w, hw⟩ v).mpr hwv⟩
  · obtain rfl : w₁ = w₂ := e.injective (Subtype.ext (hw₁.trans hw₂.symm))
    exact ⟨u₁, v₂, hu₁, hv₂, (mem_mul_iff x y ((u₁ : V₁), (v₂ : V₁))).mpr ⟨(w₁ : V₁), huw, hwv⟩⟩

private theorem mapField_ldiv {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂} [W₁.IsTrans] [W₂.IsTrans]
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x y : RelPower W₁) :
    mapField e he (ldiv x y) = ldiv (mapField e he x) (mapField e he y) := by
  ext ⟨a', b'⟩
  rw [mem_ldiv_iff]
  refine ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ?_, fun ⟨hab, hfor⟩ ↦ ?_⟩
  · rcases (mem_ldiv_iff x y ((u : V₁), (v : V₁))).mp huv with ⟨huvW, hfor⟩
    dsimp only at hu hv
    refine ⟨by rw [← hu, ← hv]; exact (he u v).mp huvW, fun w' ⟨w₀, u₀, hw₀, hu₀, hwu⟩ ↦ ?_⟩
    dsimp only at hw₀ hu₀; obtain rfl : u₀ = u := e.injective (Subtype.ext (hu₀.trans hu.symm))
    rw [← hw₀, ← hv]; exact (mem_mapField_apply e he y w₀ v).mpr (hfor (w₀ : V₁) hwu)
  · let u := e.symm ⟨a', Or.inl ⟨b', hab⟩⟩
    let v := e.symm ⟨b', Or.inr ⟨a', hab⟩⟩
    have hu : (e u : V₂) = a' := congrArg Subtype.val (e.apply_symm_apply _)
    have hv : (e v : V₂) = b' := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨u, v, hu, hv, (mem_ldiv_iff x y ((u : V₁), (v : V₁))).mpr
      ⟨(he u v).mpr (by rw [hu, hv]; exact hab), fun w hwu ↦ ?_⟩⟩
    have hw : w ∈ relField W₁ := Or.inl ⟨(u : V₁), x.property hwu⟩
    have h2 := hfor (e ⟨w, hw⟩ : V₂) ⟨⟨w, hw⟩, u, rfl, hu, hwu⟩
    dsimp only at h2; rw [← hv] at h2; exact (mem_mapField_apply e he y ⟨w, hw⟩ v).mp h2

private theorem mapField_rdiv {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂} [W₁.IsTrans] [W₂.IsTrans]
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (x y : RelPower W₁) :
    mapField e he (rdiv x y) = rdiv (mapField e he x) (mapField e he y) := by
  ext ⟨a', b'⟩
  rw [mem_rdiv_iff]
  refine ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ?_, fun ⟨hab, hfor⟩ ↦ ?_⟩
  · rcases (mem_rdiv_iff x y ((u : V₁), (v : V₁))).mp huv with ⟨huvW, hfor⟩
    dsimp only at hu hv
    refine ⟨by rw [← hu, ← hv]; exact (he u v).mp huvW, fun w' ⟨v₀, w₀, hv₀, hw₀, hvw⟩ ↦ ?_⟩
    dsimp only at hv₀ hw₀; obtain rfl : v₀ = v := e.injective (Subtype.ext (hv₀.trans hv.symm))
    rw [← hu, ← hw₀]; exact (mem_mapField_apply e he x u w₀).mpr (hfor (w₀ : V₁) hvw)
  · let u := e.symm ⟨a', Or.inl ⟨b', hab⟩⟩
    let v := e.symm ⟨b', Or.inr ⟨a', hab⟩⟩
    have hu : (e u : V₂) = a' := congrArg Subtype.val (e.apply_symm_apply _)
    have hv : (e v : V₂) = b' := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨u, v, hu, hv, (mem_rdiv_iff x y ((u : V₁), (v : V₁))).mpr
      ⟨(he u v).mpr (by rw [hu, hv]; exact hab), fun w hvw ↦ ?_⟩⟩
    have hw : w ∈ relField W₁ := Or.inr ⟨(v : V₁), y.property hvw⟩
    have h2 := hfor (e ⟨w, hw⟩ : V₂) ⟨v, ⟨w, hw⟩, hv, rfl, hvw⟩
    dsimp only at h2; rw [← hu] at h2; exact (mem_mapField_apply e he x u ⟨w, hw⟩).mp h2

/-- An equivalence between the relational bases of `W₁` and `W₂` preserving and reflecting `W₁`
and `W₂` induces an isomorphism `Iso (RelPower W₁) (RelPower W₂)`. -/
def isoOfFieldEquiv {V₁ : Type u} {V₂ : Type v}
    {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂} [W₁.IsTrans] [W₂.IsTrans]
    (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂) :
    Iso (RelPower W₁) (RelPower W₂) := by
  have he' : ∀ u' v' : relField W₂,
      ((u' : V₂), (v' : V₂)) ∈ W₂ ↔ ((e.symm u' : V₁), (e.symm v' : V₁)) ∈ W₁ := fun u' v' ↦ by
    simpa only [e.apply_symm_apply] using (he (e.symm u') (e.symm v')).symm
  let eqv : RelPower W₁ ≃ RelPower W₂ :=
    { toFun := mapField e he, invFun := mapField e.symm he'
      left_inv := mapField_left_inv e he he'
      right_inv := mapField_left_inv e.symm he' (fun u v ↦ by
        simpa only [Equiv.symm_symm] using he u v) }
  exact Iso.mk eqv (isIso_iff.mpr ⟨mapField_le_iff e he, mapField_mul e he,
    mapField_ldiv e he, mapField_rdiv e he⟩)

end Transitive

end RelPower

section Representability

/-- A partially ordered residuated semigroup `A` is represented by a transitive relation `W`
if `A` is isomorphic to a subalgebra of `RelPower W`. -/
def IsRepresentedBy (A : Type u) [ResiduatedSemigroup A] {V : Type v}
    (W : SetRel V V) [W.IsTrans] : Prop :=
  ∃ S : Subalgebra (RelPower W), Nonempty (Iso A S)

/-- Functional characterization of representation: `A` is represented by `W` iff there exists an
order-embedding homomorphism `f : A → RelPower W`. -/
theorem isRepresentedBy_iff {A : Type u} [ResiduatedSemigroup A] {V : Type v}
    (W : SetRel V V) [W.IsTrans] :
    IsRepresentedBy A W ↔
      ∃ f : A → RelPower W, (∀ x y : A, f x ≤ f y ↔ x ≤ y) ∧ (∀ x y : A, f (x * y) = f x * f y) ∧
        (∀ x y : A, f (ldiv x y) = ldiv (f x) (f y)) ∧
        (∀ x y : A, f (rdiv x y) = rdiv (f x) (f y)) := by
  refine ⟨fun ⟨S, ⟨e⟩⟩ ↦ ⟨fun a ↦ (e a : RelPower W), fun _ _ ↦ e.map_le_iff,
    fun x y ↦ (congrArg Subtype.val (e.map_mul x y)).trans (Subalgebra.coe_mul (e x) (e y)),
    fun x y ↦ (congrArg Subtype.val (e.map_ldiv x y)).trans (Subalgebra.coe_ldiv (e x) (e y)),
    fun x y ↦ (congrArg Subtype.val (e.map_rdiv x y)).trans (Subalgebra.coe_rdiv (e x) (e y))⟩,
    fun ⟨f, hle, hmul, hldiv, hrdiv⟩ ↦ ?_⟩
  let S : Subalgebra (RelPower W) :=
    { carrier := Set.range f
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, hmul x y⟩
      ldiv_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨ldiv x y, hldiv x y⟩
      rdiv_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨rdiv x y, hrdiv x y⟩ }
  have hinj : Function.Injective f := fun x y h ↦
    le_antisymm ((hle x y).mp (le_of_eq h)) ((hle y x).mp (le_of_eq h.symm))
  let eqv : A ≃ S :=
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, invFun := fun y ↦ Classical.choose y.property
      left_inv := fun x ↦ hinj (Classical.choose_spec (⟨x, rfl⟩ : f x ∈ S))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property) }
  exact ⟨S, ⟨Iso.mk eqv (isIso_iff.mpr ⟨fun x y ↦ hle x y, fun x y ↦ Subtype.ext (hmul x y),
    fun x y ↦ Subtype.ext (hldiv x y), fun x y ↦ Subtype.ext (hrdiv x y)⟩)⟩⟩

/-- Representation by a fixed transitive relation `W` is invariant under isomorphism. -/
theorem isRepresentedBy_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B] {V : Type w} {W : SetRel V V} [W.IsTrans]
    (e : Iso A B) (hA : IsRepresentedBy A W) : IsRepresentedBy B W := by
  rcases hA with ⟨S, ⟨i⟩⟩; exact ⟨S, ⟨e.symm.trans i⟩⟩

/-- Transporting a representation along a relation-preserving equivalence of relational fields. -/
theorem isRepresentedBy_of_fieldEquiv {A : Type u} [ResiduatedSemigroup A]
    {V₁ : Type v} {V₂ : Type w} {W₁ : SetRel V₁ V₁} {W₂ : SetRel V₂ V₂}
    [W₁.IsTrans] [W₂.IsTrans] (e : relField W₁ ≃ relField W₂)
    (he : ∀ u v : relField W₁, ((u : V₁), (v : V₁)) ∈ W₁ ↔ ((e u : V₂), (e v : V₂)) ∈ W₂)
    (hA : IsRepresentedBy A W₁) : IsRepresentedBy A W₂ := by
  rcases hA with ⟨S, ⟨i⟩⟩; let φ := RelPower.isoOfFieldEquiv e he
  exact ⟨φ.mapSubalgebra S, ⟨i.trans (φ.subalgebraMapIso S)⟩⟩

/-- A partially ordered residuated semigroup `A : Type u` is *representable* if it is represented
by some transitive binary relation `W` on a base type `V : Type u`. -/
def IsRepresentable (A : Type u) [ResiduatedSemigroup A] : Prop :=
  ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans), IsRepresentedBy A W

/-- Definitional unfolding of `IsRepresentable A`. -/
theorem isRepresentable_iff (A : Type u) [ResiduatedSemigroup A] :
    IsRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans), IsRepresentedBy A W := Iff.rfl

private inductive SkolemIdx (A : Type u) : Type u
  | sepL : A → A → SkolemIdx A
  | sepR : A → A → SkolemIdx A
  | mulWit : A → A → SkolemIdx A → SkolemIdx A → SkolemIdx A
  | ldivWit : A → A → SkolemIdx A → SkolemIdx A → SkolemIdx A
  | rdivWit : A → A → SkolemIdx A → SkolemIdx A → SkolemIdx A

private def skolemVal {A : Type u} {V : Type v} (sep : A → A → V × V)
    (mulS ldivS rdivS : A → A → V → V → V) : SkolemIdx A → V
  | .sepL a b => (sep a b).1
  | .sepR a b => (sep a b).2
  | .mulWit a b i j =>
      mulS a b (skolemVal sep mulS ldivS rdivS i) (skolemVal sep mulS ldivS rdivS j)
  | .ldivWit a b i j =>
      ldivS a b (skolemVal sep mulS ldivS rdivS i) (skolemVal sep mulS ldivS rdivS j)
  | .rdivWit a b i j =>
      rdivS a b (skolemVal sep mulS ldivS rdivS i) (skolemVal sep mulS ldivS rdivS j)

private noncomputable def skolemWit {α : Type*} (d : α) (P : α → Prop) : α := by
  classical exact if h : ∃ x, P x then Classical.choose h else d

private theorem skolemWit_spec {α : Type*} {d : α} {P : α → Prop} (h : ∃ x, P x) :
    P (skolemWit d P) := by
  classical dsimp only [skolemWit]; split_ifs; exact Classical.choose_spec h

private theorem isRepresentedBy_skolem {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} {W : SetRel V V} [W.IsTrans] (v₀ : V) (hA : IsRepresentedBy A W) :
    ∃ val : SkolemIdx A → V, IsRepresentedBy A (Prod.map val val ⁻¹' W) := by
  rcases (isRepresentedBy_iff W).mp hA with ⟨f, hle, hmul, hldiv, hrdiv⟩
  let sep (a b : A) := skolemWit (v₀, v₀) fun p : V × V ↦ p ∈ f a ∧ p ∉ f b
  let mulS (a b : A) (u v : V) := skolemWit v₀ fun w : V ↦ (u, w) ∈ f a ∧ (w, v) ∈ f b
  let ldivS (a b : A) (u v : V) := skolemWit v₀ fun w : V ↦ (w, u) ∈ f a ∧ (w, v) ∉ f b
  let rdivS (a b : A) (u v : V) := skolemWit v₀ fun w : V ↦ (v, w) ∈ f b ∧ (u, w) ∉ f a
  let val := skolemVal sep mulS ldivS rdivS
  let W' : SetRel (SkolemIdx A) (SkolemIdx A) := Prod.map val val ⁻¹' W
  let g (a : A) : RelPower W' :=
      ⟨Prod.map val val ⁻¹' (f a : SetRel V V), fun _ hp ↦ (f a).property hp⟩
  have hg : ∀ (a : A) (i j : SkolemIdx A), (i, j) ∈ g a ↔ (val i, val j) ∈ f a :=
    fun _ _ _ ↦ Iff.rfl
  refine ⟨val, (isRepresentedBy_iff W').mpr ⟨g, fun a b ↦ ?_, fun a b ↦ ?_,
    fun a b ↦ ?_, fun a b ↦ ?_⟩⟩
  -- Step 1: order preservation and reflection via separation Skolem witnesses.
  · refine ⟨fun h ↦ Classical.byContradiction fun hab ↦ ?_, fun h ⟨_, _⟩ hij ↦ (hle a b).mpr h hij⟩
    have hs := skolemWit_spec (d := (v₀, v₀))
      (Set.not_subset.mp fun hs ↦ hab ((hle a b).mp hs))
    exact hs.2 ((hg b (.sepL a b) (.sepR a b)).mp (h ((hg a (.sepL a b) (.sepR a b)).mpr hs.1)))
  -- Step 2: preservation of relational composition via `mulWit`.
  · ext ⟨i, j⟩; simp only [RelPower.mem_mul_iff, hg]
    exact ⟨fun hij ↦ ⟨.mulWit a b i j, skolemWit_spec (d := v₀)
      ((RelPower.mem_mul_iff (f a) (f b) (val i, val j)).mp (hmul a b ▸ hij))⟩,
      fun ⟨k, hik, hkj⟩ ↦ hmul a b ▸ (RelPower.mem_mul_iff (f a) (f b) (val i, val j)).mpr
        ⟨val k, hik, hkj⟩⟩
  -- Step 3: preservation of left division via `ldivWit`.
  · ext ⟨i, j⟩; simp only [RelPower.mem_ldiv_iff, hg]
    refine ⟨fun hij ↦ ⟨(f (ldiv a b)).property hij, fun k hki ↦
      ((RelPower.mem_ldiv_iff (f a) (f b) (val i, val j)).mp (hldiv a b ▸ hij)).2 (val k) hki⟩,
      fun ⟨hijW, hfor⟩ ↦ Classical.byContradiction fun hnot ↦ ?_⟩
    have hex : ∃ w : V, (w, val i) ∈ f a ∧ (w, val j) ∉ f b := by
      have h' : (val i, val j) ∉ ldiv (f a) (f b) := by rwa [← hldiv a b]
      rw [RelPower.mem_ldiv_iff] at h'; push Not at h'; exact h' hijW
    have hw := skolemWit_spec (d := v₀) hex
    exact hw.2 (hfor (.ldivWit a b i j) hw.1)
  -- Step 4: preservation of right division via `rdivWit`.
  · ext ⟨i, j⟩; simp only [RelPower.mem_rdiv_iff, hg]
    refine ⟨fun hij ↦ ⟨(f (rdiv a b)).property hij, fun k hjk ↦
      ((RelPower.mem_rdiv_iff (f a) (f b) (val i, val j)).mp (hrdiv a b ▸ hij)).2 (val k) hjk⟩,
      fun ⟨hijW, hfor⟩ ↦ Classical.byContradiction fun hnot ↦ ?_⟩
    have hex : ∃ w : V, (val j, w) ∈ f b ∧ (val i, w) ∉ f a := by
      have h' : (val i, val j) ∉ rdiv (f a) (f b) := by rwa [← hrdiv a b]
      rw [RelPower.mem_rdiv_iff] at h'; push Not at h'; exact h' hijW
    have hw := skolemWit_spec (d := v₀) hex
    exact hw.2 (hfor (.rdivWit a b i j) hw.1)

private theorem isRepresentedBy_empty_ulift {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans] [IsEmpty (relField W)]
    (W₀ : SetRel (ULift.{u} Empty) (ULift.{u} Empty)) [W₀.IsTrans]
    (hA : IsRepresentedBy A W) : IsRepresentedBy A W₀ := by
  have : IsEmpty (relField W₀) := ⟨fun x ↦ x.val.down.elim⟩
  exact isRepresentedBy_of_fieldEquiv (Equiv.equivOfIsEmpty (relField W) (relField W₀))
    (fun x ↦ IsEmpty.elim' inferInstance x) hA

private theorem isRepresentedBy_univ_relField {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hW : W = relField W ×ˢ relField W) (hrep : IsRepresentedBy A W) :
    IsRepresentedBy A (Set.univ : SetRel (relField W) (relField W)) := by
  let e : relField W ≃ relField (Set.univ : SetRel (relField W) (relField W)) :=
    { toFun := fun x ↦ ⟨x, Or.inl ⟨x, trivial⟩⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : ∀ x y : relField W, ((x : V), (y : V)) ∈ W ↔
      ((e x : relField W), (e y : relField W)) ∈ (Set.univ : SetRel (relField W) (relField W)) :=
    fun x y ↦ iff_of_true (by
      have hm : ((x : V), (y : V)) ∈ relField W ×ˢ relField W := ⟨x.property, y.property⟩
      rwa [← hW] at hm) trivial
  exact isRepresentedBy_of_fieldEquiv e he hrep

/-- Universe-polymorphic Skolem-hull downward transfer: if `A : Type u` is represented by a
transitive relation `W` on `V : Type v`, then `A` is representable over a base in `Type u`. -/
theorem isRepresentable_of_isRepresentedBy {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans] (hA : IsRepresentedBy A W) :
    IsRepresentable A := by
  by_cases hV : Nonempty V
  · rcases hV with ⟨v₀⟩; rcases isRepresentedBy_skolem v₀ hA with ⟨val, hrep⟩
    exact ⟨SkolemIdx A, Prod.map val val ⁻¹' W, inferInstance, hrep⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (relField W) := ⟨fun x ↦ IsEmpty.false x.val⟩
    exact ⟨ULift.{u} Empty, ∅, inferInstance, isRepresentedBy_empty_ulift W ∅ hA⟩

/-- Representability is invariant under isomorphism of residuated semigroups. -/
theorem isRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsRepresentable A) : IsRepresentable B := by
  rcases hA with ⟨V, W, _, hrep⟩
  exact isRepresentable_of_isRepresentedBy W (isRepresentedBy_of_iso e hrep)

/-- A partially ordered residuated semigroup `A : Type u` is *square representable* if it is
represented by `Set.univ` on some base type `U : Type u`. -/
def IsSquareRepresentable (A : Type u) [ResiduatedSemigroup A] : Prop :=
  ∃ U : Type u, IsRepresentedBy A (Set.univ : SetRel U U)

/-- Definitional unfolding of `IsSquareRepresentable A`. -/
theorem isSquareRepresentable_iff (A : Type u) [ResiduatedSemigroup A] :
    IsSquareRepresentable A ↔ ∃ U : Type u, IsRepresentedBy A (Set.univ : SetRel U U) := Iff.rfl

/-- `A` is square representable iff it is represented by some transitive relation `W` equal to the
Cartesian square of its relational field. -/
theorem isSquareRepresentable_iff_field_prod (A : Type u) [ResiduatedSemigroup A] :
    IsSquareRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        W = relField W ×ˢ relField W ∧ IsRepresentedBy A W :=
  ⟨fun ⟨U, hU⟩ ↦ ⟨U, Set.univ, SetRel.isTrans_univ,
      by rw [relField_univ, Set.univ_prod_univ], hU⟩,
    fun ⟨_, _, _, hW, hrep⟩ ↦ ⟨_, isRepresentedBy_univ_relField hW hrep⟩⟩

/-- Every square representable residuated semigroup is representable. -/
theorem isRepresentable_of_isSquareRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsSquareRepresentable A) : IsRepresentable A := by
  rcases hA with ⟨U, hU⟩; exact ⟨U, Set.univ, SetRel.isTrans_univ, hU⟩

/-- Universe-polymorphic downward transfer for square representability via Skolem hulls. -/
theorem isSquareRepresentable_of_isSquareRepresentedBy {A : Type u} [ResiduatedSemigroup A]
    {U : Type v} (hA : IsRepresentedBy A (Set.univ : SetRel U U)) :
    IsSquareRepresentable A := by
  by_cases hU : Nonempty U
  · rcases hU with ⟨u₀⟩
    rcases isRepresentedBy_skolem (W := (Set.univ : SetRel U U)) u₀ hA with ⟨_, hrep⟩
    exact ⟨SkolemIdx A, hrep⟩
  · have : IsEmpty U := not_nonempty_iff.mp hU
    have : IsEmpty (relField (Set.univ : SetRel U U)) := ⟨fun x ↦ IsEmpty.false x.val⟩
    exact ⟨ULift.{u} Empty, isRepresentedBy_empty_ulift (Set.univ : SetRel U U) Set.univ hA⟩

/-- Square representability is invariant under isomorphism of residuated semigroups. -/
theorem isSquareRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsSquareRepresentable A) : IsSquareRepresentable B := by
  rcases hA with ⟨U, hrep⟩
  exact isSquareRepresentable_of_isSquareRepresentedBy (isRepresentedBy_of_iso e hrep)

/-- A partially ordered residuated semigroup `A : Type u` is *reflexively representable* if it is
represented by a transitive binary relation `W` on a base type `V : Type u` that is reflexive on
its relational field `relField W`. -/
def IsReflRepresentable (A : Type u) [ResiduatedSemigroup A] : Prop :=
  ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
    (∀ v ∈ relField W, (v, v) ∈ W) ∧ IsRepresentedBy A W

/-- Definitional unfolding of `IsReflRepresentable A`. -/
theorem isReflRepresentable_iff (A : Type u) [ResiduatedSemigroup A] :
    IsReflRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        (∀ v ∈ relField W, (v, v) ∈ W) ∧ IsRepresentedBy A W := Iff.rfl

/-- Universe-polymorphic downward transfer for reflexive representability via Skolem hulls. -/
theorem isReflRepresentable_of_isReflRepresentedBy {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans]
    (hrefl : ∀ v ∈ relField W, (v, v) ∈ W) (hA : IsRepresentedBy A W) :
    IsReflRepresentable A := by
  rcases Set.eq_empty_or_nonempty (relField W) with hempty | ⟨v₀, _⟩
  · have : IsEmpty (relField W) := ⟨fun ⟨_, hv⟩ ↦ by rw [hempty] at hv; exact hv⟩
    exact ⟨ULift.{u} Empty, ∅, inferInstance, fun v _ ↦ False.elim v.down.elim,
      isRepresentedBy_empty_ulift W ∅ hA⟩
  · rcases isRepresentedBy_skolem v₀ hA with ⟨val, hrep⟩
    refine ⟨SkolemIdx A, Prod.map val val ⁻¹' W, inferInstance, fun i hi ↦ ?_, hrep⟩
    rcases hi with ⟨j, hij⟩ | ⟨j, hji⟩
    · exact hrefl (val i) (Or.inl ⟨val j, hij⟩)
    · exact hrefl (val i) (Or.inr ⟨val j, hji⟩)

/-- Reflexive representability is invariant under isomorphism of residuated semigroups. -/
theorem isReflRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsReflRepresentable A) : IsReflRepresentable B := by
  rcases hA with ⟨V, W, _, hrefl, hrep⟩
  exact isReflRepresentable_of_isReflRepresentedBy W hrefl (isRepresentedBy_of_iso e hrep)

/-- Every square representable residuated semigroup is reflexively representable. -/
theorem isReflRepresentable_of_isSquareRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsSquareRepresentable A) : IsReflRepresentable A := by
  rcases hA with ⟨U, hrep⟩
  exact ⟨U, Set.univ, SetRel.isTrans_univ, fun _ _ ↦ trivial, hrep⟩

/-- Every reflexively representable residuated semigroup is representable. -/
theorem isRepresentable_of_isReflRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsReflRepresentable A) : IsRepresentable A := by
  rcases hA with ⟨V, W, htrans, _, hrep⟩
  exact ⟨V, W, htrans, hrep⟩

/-- A partially ordered residuated semigroup `A : Type u` is *finitely representable* if it is
represented by a transitive relation on a finite base type `V : Type u`. -/
def IsFinitelyRepresentable (A : Type u) [ResiduatedSemigroup A] : Prop :=
  ∃ (V : Type u) (_ : Finite V) (W : SetRel V V) (_ : W.IsTrans), IsRepresentedBy A W

/-- Definitional unfolding of `IsFinitelyRepresentable A`. -/
theorem isFinitelyRepresentable_iff (A : Type u) [ResiduatedSemigroup A] :
    IsFinitelyRepresentable A ↔
      ∃ (V : Type u) (_ : Finite V) (W : SetRel V V) (_ : W.IsTrans), IsRepresentedBy A W :=
  Iff.rfl

private theorem isRepresentedBy_of_equiv {A : Type u} [ResiduatedSemigroup A]
    {V₁ : Type v} {V₂ : Type w} (e : V₁ ≃ V₂)
    (W : SetRel V₁ V₁) [W.IsTrans] (hA : IsRepresentedBy A W) :
    IsRepresentedBy A (Prod.map e.symm e.symm ⁻¹' W) := by
  let W' : SetRel V₂ V₂ := Prod.map e.symm e.symm ⁻¹' W
  let eF : relField W ≃ relField W' :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
        rcases hv with ⟨u, huv⟩ | ⟨u, huv⟩
        · exact Or.inl ⟨e u, by
            simpa only [W', Set.mem_preimage, Prod.map_apply, e.symm_apply_apply] using huv⟩
        · exact Or.inr ⟨e u, by
            simpa only [W', Set.mem_preimage, Prod.map_apply, e.symm_apply_apply] using huv⟩⟩
      invFun := fun ⟨v', hv'⟩ ↦ ⟨e.symm v', by
        rcases hv' with ⟨u', huv'⟩ | ⟨u', huv'⟩
        · exact Or.inl ⟨e.symm u', huv'⟩
        · exact Or.inr ⟨e.symm u', huv'⟩⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨v', _⟩ ↦ Subtype.ext (e.apply_symm_apply v') }
  exact isRepresentedBy_of_fieldEquiv eF (fun ⟨x, _⟩ ⟨y, _⟩ ↦ by
    simp only [W', eF, Equiv.coe_fn_mk, Set.mem_preimage, Prod.map_apply, e.symm_apply_apply]) hA

/-- Universe transfer for finite representability: any representation over a finite base in an
arbitrary universe yields a finite representation in the universe of `A`. -/
theorem isFinitelyRepresentable_of_isRepresentedBy_finite {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} [Finite V] (W : SetRel V V) [W.IsTrans] (hA : IsRepresentedBy A W) :
    IsFinitelyRepresentable A := by
  rcases Finite.exists_equiv_fin V with ⟨n, ⟨e₀⟩⟩
  let V' := ULift.{u} (Fin n)
  have : Finite V' := Finite.of_equiv (Fin n) Equiv.ulift.symm
  let e : V ≃ V' := e₀.trans Equiv.ulift.symm
  exact ⟨V', inferInstance, Prod.map e.symm e.symm ⁻¹' W, inferInstance,
    isRepresentedBy_of_equiv e W hA⟩

/-- Finite representability is invariant under isomorphism of residuated semigroups. -/
theorem isFinitelyRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsFinitelyRepresentable A) : IsFinitelyRepresentable B := by
  rcases hA with ⟨V, _, W, _, hrep⟩
  exact isFinitelyRepresentable_of_isRepresentedBy_finite W (isRepresentedBy_of_iso e hrep)

/-- Every finitely representable residuated semigroup is representable. -/
theorem isRepresentable_of_isFinitelyRepresentable {A : Type u} [ResiduatedSemigroup A]
    (hA : IsFinitelyRepresentable A) : IsRepresentable A := by
  rcases hA with ⟨V, _, W, htrans, hrep⟩; exact ⟨V, W, htrans, hrep⟩

/-- `A` is finitely representable iff it is represented by a transitive relation on `Fin n` for
some `n : ℕ`. -/
theorem isFinitelyRepresentable_iff_exists_fin (A : Type u) [ResiduatedSemigroup A] :
    IsFinitelyRepresentable A ↔
      ∃ (n : ℕ) (W : SetRel (Fin n) (Fin n)) (_ : W.IsTrans), IsRepresentedBy A W := by
  refine ⟨?_, fun ⟨n, W, _, hrep⟩ ↦ isFinitelyRepresentable_of_isRepresentedBy_finite W hrep⟩
  rintro ⟨V, _, W, _, hrep⟩; rcases Finite.exists_equiv_fin V with ⟨n, ⟨e⟩⟩
  exact ⟨n, Prod.map e.symm e.symm ⁻¹' W, inferInstance, isRepresentedBy_of_equiv e W hrep⟩

/-- A representation over a transitive relation with finite relational field yields finite
representability. -/
theorem isFinitelyRepresentable_of_relField_finite {A : Type u} [ResiduatedSemigroup A]
    {V : Type v} (W : SetRel V V) [W.IsTrans] (hfin : (relField W).Finite)
    (hA : IsRepresentedBy A W) : IsFinitelyRepresentable A := by
  let W' : SetRel (relField W) (relField W) := Prod.map Subtype.val Subtype.val ⁻¹' W
  have : Finite (relField W) := hfin.to_subtype
  let e : relField W ≃ relField W' :=
    { toFun := fun x ↦ ⟨x, by
        rcases x.property with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨⟨u, Or.inr ⟨x.val, hu⟩⟩, hu⟩
        · exact Or.inr ⟨⟨u, Or.inl ⟨x.val, hu⟩⟩, hu⟩⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact isFinitelyRepresentable_of_isRepresentedBy_finite W'
    (isRepresentedBy_of_fieldEquiv e (fun _ _ ↦ Iff.rfl) hA)

/-- `A` is finitely representable iff it is represented by a transitive relation with finite
relational field. -/
theorem isFinitelyRepresentable_iff_exists_relField_finite (A : Type u) [ResiduatedSemigroup A] :
    IsFinitelyRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        (relField W).Finite ∧ IsRepresentedBy A W :=
  ⟨fun ⟨V, _, W, htrans, hrep⟩ ↦ ⟨V, W, htrans, Set.toFinite (relField W), hrep⟩,
    fun ⟨_, W, _, hfin, hrep⟩ ↦ isFinitelyRepresentable_of_relField_finite W hfin hrep⟩

/-- A partially ordered residuated semigroup `A : Type u` is *square finitely representable* if
it is represented by `Set.univ` on a finite base type `U : Type u`. -/
def IsSquareFinitelyRepresentable (A : Type u) [ResiduatedSemigroup A] : Prop :=
  ∃ (U : Type u) (_ : Finite U), IsRepresentedBy A (Set.univ : SetRel U U)

/-- Definitional unfolding of `IsSquareFinitelyRepresentable A`. -/
theorem isSquareFinitelyRepresentable_iff (A : Type u) [ResiduatedSemigroup A] :
    IsSquareFinitelyRepresentable A ↔
      ∃ (U : Type u) (_ : Finite U), IsRepresentedBy A (Set.univ : SetRel U U) := Iff.rfl

/-- Universe transfer for square finite representability from an arbitrary finite base type `U`. -/
theorem isSquareFinitelyRepresentable_of_isSquareRepresentedBy_finite
    {A : Type u} [ResiduatedSemigroup A] {U : Type v} [Finite U]
    (hA : IsRepresentedBy A (Set.univ : SetRel U U)) :
    IsSquareFinitelyRepresentable A := by
  rcases Finite.exists_equiv_fin U with ⟨n, ⟨e₀⟩⟩
  let U' := ULift.{u} (Fin n)
  have : Finite U' := Finite.of_equiv (Fin n) Equiv.ulift.symm
  let e : U ≃ U' := e₀.trans Equiv.ulift.symm
  exact ⟨U', inferInstance, isRepresentedBy_of_equiv e (Set.univ : SetRel U U) hA⟩

/-- Square finite representability is invariant under isomorphism of residuated semigroups. -/
theorem isSquareFinitelyRepresentable_of_iso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (hA : IsSquareFinitelyRepresentable A) :
    IsSquareFinitelyRepresentable B := by
  rcases hA with ⟨U, _, hrep⟩
  exact isSquareFinitelyRepresentable_of_isSquareRepresentedBy_finite
    (isRepresentedBy_of_iso e hrep)

/-- Every square finitely representable residuated semigroup is square representable. -/
theorem isSquareRepresentable_of_isSquareFinitelyRepresentable {A : Type u}
    [ResiduatedSemigroup A] (hA : IsSquareFinitelyRepresentable A) :
    IsSquareRepresentable A := by
  rcases hA with ⟨U, _, hrep⟩; exact ⟨U, hrep⟩

/-- Every square finitely representable residuated semigroup is finitely representable. -/
theorem isFinitelyRepresentable_of_isSquareFinitelyRepresentable {A : Type u}
    [ResiduatedSemigroup A] (hA : IsSquareFinitelyRepresentable A) :
    IsFinitelyRepresentable A := by
  rcases hA with ⟨U, hfin, hrep⟩; exact ⟨U, hfin, Set.univ, SetRel.isTrans_univ, hrep⟩

/-- `A` is square finitely representable iff it is represented by the universal relation on `Fin n`
for some `n : ℕ`. -/
theorem isSquareFinitelyRepresentable_iff_exists_fin (A : Type u) [ResiduatedSemigroup A] :
    IsSquareFinitelyRepresentable A ↔
      ∃ n : ℕ, IsRepresentedBy A (Set.univ : SetRel (Fin n) (Fin n)) := by
  refine ⟨?_, fun ⟨n, hrep⟩ ↦ isSquareFinitelyRepresentable_of_isSquareRepresentedBy_finite hrep⟩
  rintro ⟨U, _, hrep⟩; rcases Finite.exists_equiv_fin U with ⟨n, ⟨e⟩⟩
  exact ⟨n, isRepresentedBy_of_equiv e (Set.univ : SetRel U U) hrep⟩

/-- `A` is square finitely representable iff it is represented by some transitive relation `W`
with finite relational field satisfying `W = relField W ×ˢ relField W`. -/
theorem isSquareFinitelyRepresentable_iff_field_prod (A : Type u) [ResiduatedSemigroup A] :
    IsSquareFinitelyRepresentable A ↔
      ∃ (V : Type u) (W : SetRel V V) (_ : W.IsTrans),
        (relField W).Finite ∧ W = relField W ×ˢ relField W ∧ IsRepresentedBy A W :=
  ⟨fun ⟨U, _, hU⟩ ↦ ⟨U, Set.univ, SetRel.isTrans_univ, Set.toFinite _,
      by rw [relField_univ, Set.univ_prod_univ], hU⟩,
    fun ⟨_, _, _, hfin, hW, hrep⟩ ↦
      ⟨_, hfin.to_subtype, isRepresentedBy_univ_relField hW hrep⟩⟩

/-- The class of representable partially ordered residuated semigroups has the *Finite
Representation Property* (FRP) if every finite representable residuated semigroup is finitely
representable. -/
def HasFiniteRepresentationProperty : Prop :=
  ∀ (A : Type) [ResiduatedSemigroup A] [Finite A],
    IsRepresentable A → IsFinitelyRepresentable A

/-- Definitional unfolding of `HasFiniteRepresentationProperty`. -/
theorem hasFiniteRepresentationProperty_iff :
    HasFiniteRepresentationProperty ↔
      ∀ (A : Type) [ResiduatedSemigroup A] [Finite A],
        IsRepresentable A → IsFinitelyRepresentable A := Iff.rfl

end Representability

section SyntaxAndFiniteBase

variable {α : Type*}

/-- First-order algebraic terms in the signature `(·, \, /)` over variables in `α`. -/
inductive Term (α : Type u) : Type u
  | var : α → Term α
  | mul : Term α → Term α → Term α
  | ldiv : Term α → Term α → Term α
  | rdiv : Term α → Term α → Term α

namespace Term

/-- Evaluate a term `t : Term α` in `A` under valuation `ρ : α → A`. -/
@[expose] def eval {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) : Term α → A
  | .var a => ρ a
  | .mul t₁ t₂ => eval ρ t₁ * eval ρ t₂
  | .ldiv t₁ t₂ => ResiduatedSemigroup.ldiv (eval ρ t₁) (eval ρ t₂)
  | .rdiv t₁ t₂ => ResiduatedSemigroup.rdiv (eval ρ t₁) (eval ρ t₂)

@[simp] theorem eval_var {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (a : α) :
    eval ρ (.var a) = ρ a := rfl

@[simp] theorem eval_mul {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (t₁ t₂ : Term α) :
    eval ρ (.mul t₁ t₂) = eval ρ t₁ * eval ρ t₂ := rfl

@[simp] theorem eval_ldiv {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (t₁ t₂ : Term α) :
    eval ρ (.ldiv t₁ t₂) = ResiduatedSemigroup.ldiv (eval ρ t₁) (eval ρ t₂) := rfl

@[simp] theorem eval_rdiv {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (t₁ t₂ : Term α) :
    eval ρ (.rdiv t₁ t₂) = ResiduatedSemigroup.rdiv (eval ρ t₁) (eval ρ t₂) := rfl

/-- Residuated semigroup homomorphisms commute with term evaluation. -/
theorem map_eval {A B : Type*} [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    {f : A → B} (hf : IsHom f) (ρ : α → A) (t : Term α) :
    f (t.eval ρ) = t.eval (f ∘ ρ) := by
  rcases isHom_iff.mp hf with ⟨_, hmul, hldiv, hrdiv⟩
  induction t with
  | var a => rfl
  | mul t₁ t₂ ih₁ ih₂ => simp only [eval_mul, hmul, ih₁, ih₂]
  | ldiv t₁ t₂ ih₁ ih₂ => simp only [eval_ldiv, hldiv, ih₁, ih₂]
  | rdiv t₁ t₂ ih₁ ih₂ => simp only [eval_rdiv, hrdiv, ih₁, ih₂]

end Term

/-- An atomic inequality `lhs ≤ rhs` between residuated semigroup terms. -/
@[ext]
structure AtomicFormula (α : Type u) : Type u where
  /-- Left-hand side term of the inequality `lhs ≤ rhs`. -/
  lhs : Term α
  /-- Right-hand side term of the inequality `lhs ≤ rhs`. -/
  rhs : Term α

namespace AtomicFormula

/-- Satisfaction of an atomic inequality `φ` in `A` under valuation `ρ : α → A`. -/
def Holds {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (φ : AtomicFormula α) : Prop :=
  φ.lhs.eval ρ ≤ φ.rhs.eval ρ

@[simp] theorem holds_iff {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (φ : AtomicFormula α) :
    φ.Holds ρ ↔ φ.lhs.eval ρ ≤ φ.rhs.eval ρ := Iff.rfl

/-- Universal validity of an atomic inequality `φ` in a residuated semigroup `A`. -/
def ValidIn (A : Type*) [ResiduatedSemigroup A] (φ : AtomicFormula α) : Prop :=
  ∀ ρ : α → A, φ.Holds ρ

@[simp] theorem validIn_iff (A : Type*) [ResiduatedSemigroup A] (φ : AtomicFormula α) :
    φ.ValidIn A ↔ ∀ ρ : α → A, φ.Holds ρ := Iff.rfl

/-- Satisfaction of an atomic inequality is preserved and reflected by isomorphisms. -/
theorem holds_iso {A B : Type*} [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) (ρ : α → A) (φ : AtomicFormula α) :
    φ.Holds (e ∘ ρ) ↔ φ.Holds ρ := by
  have he : IsHom (e : A → B) := e.property.isHom
  rw [holds_iff, holds_iff, ← Term.map_eval he, ← Term.map_eval he, e.map_le_iff]

end AtomicFormula

/-- A Horn implication (quasi-inequality) `premises → conclusion` of atomic inequalities. -/
@[ext]
structure Implication (α : Type u) : Type u where
  /-- List of atomic inequality premises. -/
  premises : List (AtomicFormula α)
  /-- Conclusion atomic inequality. -/
  conclusion : AtomicFormula α

namespace Implication

/-- Satisfaction of an implication `ψ` in `A` under valuation `ρ : α → A`. -/
def Holds {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (ψ : Implication α) : Prop :=
  (∀ φ ∈ ψ.premises, φ.Holds ρ) → ψ.conclusion.Holds ρ

@[simp] theorem holds_iff {A : Type*} [ResiduatedSemigroup A] (ρ : α → A) (ψ : Implication α) :
    ψ.Holds ρ ↔ (∀ φ ∈ ψ.premises, φ.Holds ρ) → ψ.conclusion.Holds ρ := Iff.rfl

/-- Universal validity of an implication `ψ` in a residuated semigroup `A`. -/
def ValidIn (A : Type*) [ResiduatedSemigroup A] (ψ : Implication α) : Prop :=
  ∀ ρ : α → A, ψ.Holds ρ

@[simp] theorem validIn_iff (A : Type*) [ResiduatedSemigroup A] (ψ : Implication α) :
    ψ.ValidIn A ↔ ∀ ρ : α → A, ψ.Holds ρ := Iff.rfl

/-- Universal validity of a Horn implication is invariant under isomorphism. -/
theorem validIn_of_iso {A B : Type*} [ResiduatedSemigroup A] [ResiduatedSemigroup B]
    (e : Iso A B) {ψ : Implication α} (hA : ψ.ValidIn A) : ψ.ValidIn B := by
  intro ρ hprem
  have hprem' : ∀ φ ∈ ψ.premises, φ.Holds (e.symm ∘ ρ) := fun φ hφ ↦
    (AtomicFormula.holds_iso e.symm ρ φ).mpr (hprem φ hφ)
  exact (AtomicFormula.holds_iso e.symm ρ ψ.conclusion).mp (hA (e.symm ∘ ρ) hprem')

end Implication

/-- The class of representable residuated semigroups has the *Finite Base Property for
Implications* if every implication valid in all finitely representable residuated semigroups is
valid in all representable residuated semigroups. -/
def HasFiniteBasePropertyImplications : Prop :=
  ∀ {α : Type} (ψ : Implication α),
    (∀ (A : Type) [ResiduatedSemigroup A], IsFinitelyRepresentable A → ψ.ValidIn A) →
      ∀ (A : Type) [ResiduatedSemigroup A], IsRepresentable A → ψ.ValidIn A

/-- Biconditional characterization of `HasFiniteBasePropertyImplications`. -/
theorem hasFiniteBasePropertyImplications_iff :
    HasFiniteBasePropertyImplications ↔
      ∀ {α : Type} (ψ : Implication α),
        (∀ (A : Type) [ResiduatedSemigroup A], IsRepresentable A → ψ.ValidIn A) ↔
          ∀ (A : Type) [ResiduatedSemigroup A], IsFinitelyRepresentable A → ψ.ValidIn A :=
  ⟨fun h _ ψ ↦ ⟨fun hrep A _ hfin ↦ hrep A (isRepresentable_of_isFinitelyRepresentable hfin),
    h ψ⟩, fun h _ ψ ↦ (h ψ).mpr⟩

/-- The class of representable residuated semigroups has the *Finite Base Property for Atomic
Formulas* if every atomic inequality valid in all finitely representable residuated semigroups is
valid in all representable residuated semigroups. -/
def HasFiniteBasePropertyAtomic : Prop :=
  ∀ {α : Type} (φ : AtomicFormula α),
    (∀ (A : Type) [ResiduatedSemigroup A], IsFinitelyRepresentable A → φ.ValidIn A) →
      ∀ (A : Type) [ResiduatedSemigroup A], IsRepresentable A → φ.ValidIn A

/-- Biconditional characterization of `HasFiniteBasePropertyAtomic`. -/
theorem hasFiniteBasePropertyAtomic_iff :
    HasFiniteBasePropertyAtomic ↔
      ∀ {α : Type} (φ : AtomicFormula α),
        (∀ (A : Type) [ResiduatedSemigroup A], IsRepresentable A → φ.ValidIn A) ↔
          ∀ (A : Type) [ResiduatedSemigroup A], IsFinitelyRepresentable A → φ.ValidIn A :=
  ⟨fun h _ φ ↦ ⟨fun hrep A _ hfin ↦ hrep A (isRepresentable_of_isFinitelyRepresentable hfin),
    h φ⟩, fun h _ φ ↦ (h φ).mpr⟩

/-- The finite base property for implications implies the finite base property for atomic
inequalities by viewing `φ` as the premise-free implication `⟨[], φ⟩`. -/
theorem hasFiniteBasePropertyAtomic_of_hasFiniteBasePropertyImplications
    (h : HasFiniteBasePropertyImplications) : HasFiniteBasePropertyAtomic := by
  intro α φ hfin A _ hrep ρ
  exact h ⟨[], φ⟩ (fun B _ hB ρ' _ ↦ hfin B hB ρ') A hrep ρ
    (fun _ hmem ↦ False.elim (List.not_mem_nil hmem))

end SyntaxAndFiniteBase

section ConcreteWitness

/-- The full square relational powerset `RelPower (Set.univ : SetRel Bool Bool)` over `Bool` is
both square representable and finite. -/
theorem boolSquare_isSquareRepresentable_and_finite :
    IsSquareRepresentable (RelPower (Set.univ : SetRel Bool Bool)) ∧
      Finite (RelPower (Set.univ : SetRel Bool Bool)) := by
  refine ⟨⟨Bool, Subalgebra.topSubalgebra _, ⟨Iso.isoTopSubalgebra _⟩⟩, ?_⟩
  classical
  let eqv : (Bool × Bool → Bool) ≃ RelPower (Set.univ : SetRel Bool Bool) :=
    { toFun := fun f ↦ ⟨{p | f p = true}, fun _ _ ↦ trivial⟩
      invFun := fun x p ↦ decide (p ∈ x)
      left_inv := fun f ↦ by ext p; exact Bool.eq_iff_iff.mpr decide_eq_true_iff
      right_inv := fun x ↦ by ext p; exact decide_eq_true_iff }
  exact Finite.of_equiv (Bool × Bool → Bool) eqv

/-- The full square relational powerset `RelPower (Set.univ : SetRel Bool Bool)` over `Bool` is
square finitely representable. -/
theorem boolSquare_isSquareFinitelyRepresentable :
    IsSquareFinitelyRepresentable (RelPower (Set.univ : SetRel Bool Bool)) :=
  ⟨Bool, inferInstance, Subalgebra.topSubalgebra _, ⟨Iso.isoTopSubalgebra _⟩⟩

end ConcreteWitness

end ResiduatedSemigroup
