/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Logic.NonClassical.RelationAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Atom Structures, Complex Algebras, and Finite Qualitative Representations

Under standard Lean axioms, this module formalizes Maddux's relational atom structures and complex
nonassociative relation algebras, the canonical atom-structure embedding and complete-atomic
isomorphism, Maddux's structural representation theorem for Peircean atom structures, and the
`3 * |At(A)|^3` finite qualitative representation base-size bound.

## Main definitions

* `RelationAlgebra.AtomStructure`: relational atom structure `(α, conv, idAtoms, triples)`.
* `RelationAlgebra.AtomStructure.IsPeircean`: Maddux's Peircean conditions on an atom structure.
* `RelationAlgebra.AtomStructure.Iso`: isomorphism of relational atom structures.
* `RelationAlgebra.ComplexAlgebra`: powerset complex algebra over an `AtomStructure`.
* `RelationAlgebra.ComplexAlgebra.nonAssocRelAlg`: canonical `NonAssocRelAlg` instance on
  `ComplexAlgebra X` when `X.IsPeircean`.
* `RelationAlgebra.atomStructureOf`: canonical atom structure `At(A)` of a `NonAssocRelAlg A`.
* `RelationAlgebra.toComplexAlgebra`, `RelationAlgebra.toComplexAlgebraOrderEmbedding`,
  `RelationAlgebra.fromComplexAlgebra`, `RelationAlgebra.toComplexAlgebraOrderIso`: canonical
  embedding and complete-atomic isomorphism `A ≃o ComplexAlgebra (atomStructureOf A)`.
* `RelationAlgebra.atomStructureOfComplexAlgebraIso`: canonical isomorphism
  `X ≅ atomStructureOf (ComplexAlgebra X)` for Peircean `X`.

## Main results

* `RelationAlgebra.AtomStructure.isPeircean_iff_complexAlgebra`: `X` is Peircean iff
  `ComplexAlgebra X` satisfies the `NonAssocRelAlg` axioms.
* `RelationAlgebra.atomStructureOf_isPeircean`: the atom structure of an atomic `NonAssocRelAlg`
  is Peircean.
* `RelationAlgebra.AtomStructure.isPeircean_iff_exists_nonAssocRelAlg`,
  `RelationAlgebra.AtomStructure.isPeircean_iff_exists_complete_nonAssocRelAlg`: Maddux's
  structural characterization of Peircean atom structures.
* `RelationAlgebra.exists_finite_qualRep_card_le`: every finite qualitatively representable
  `NonAssocRelAlg A` admits a qualitative representation on a base of size at most `3 * |At(A)|^3`.

## References

* R. Maddux, *Some varieties containing relation algebras*, Transactions of the American
  Mathematical Society **272** (1982), 501–526, doi:10.1090/s0002-9947-1982-0662049-7.
* B. Jónsson and A. Tarski, *Boolean algebras with operators. Part I*, American Journal of
  Mathematics **73** (1951), 891–939, doi:10.2307/2372123.
* R. Hirsch and I. Hodkinson, *Relation Algebras by Games*, Studies in Logic and the Foundations
  of Mathematics **147**, Elsevier, 2002, ISBN 978-0-444-50932-1.
* R. D. Maddux, *Relation Algebras*, Studies in Logic and the Foundations of Mathematics **150**,
  Elsevier, 2006, ISBN 0-444-52013-9.
* R. Hirsch, M. Jackson, and T. Kowalski, *Algebraic foundations for qualitative calculi and
  networks*, Theoretical Computer Science **768** (2019), 99–116, doi:10.1016/j.tcs.2019.02.033.
* A. Tarski (1941), On the calculus of relations, J. Symbolic Logic 6, 73-89, doi:10.2307/2268577.
* Badriah Al Juaid, Marcel Jackson, James Koussas, Tomasz Kowalski, *Qualitative representations
  of chromatic algebras*, arXiv:2201.03098 (2022) (source licensed under CC BY 4.0).

## Tags

relation algebra, nonassociative relation algebra, atom structure, complex algebra, Peircean,
qualitative representation
-/

public section

namespace RelationAlgebra

universe u v w

/-! ### Atom structures and complex algebras (Maddux 1982) -/

section AtomStructures

open scoped RelationAlgebra

/-- A relational atom structure `(α, conv, idAtoms, triples)` consisting of an atom set `α`,
unary converse map `conv`, subidentity subset `idAtoms ⊆ α`, and consistent triples
`triples ⊆ α × α × α`. -/
structure AtomStructure (α : Type u) where
  /-- Converse operation on atoms. -/
  conv : α → α
  /-- Set of subidentity atoms `I ⊆ α`. -/
  idAtoms : Set α
  /-- Set of consistent triples `T ⊆ α × α × α`. -/
  triples : Set (α × α × α)

/-- Maddux's necessary and sufficient Peircean conditions for an `AtomStructure` to be the atom
structure of a nonassociative relation algebra. -/
structure AtomStructure.IsPeircean {α : Type u} (X : AtomStructure α) : Prop where
  /-- Involution law on atoms: `conv (conv a) = a`. -/
  conv_conv : ∀ a : α, X.conv (X.conv a) = a
  /-- Subidentity characterization: `b = c ↔ ∃ e ∈ I, (e, b, c) ∈ T`. -/
  id_iff : ∀ b c : α, b = c ↔ ∃ e ∈ X.idAtoms, (e, b, c) ∈ X.triples
  /-- First Peircean rotation: `(a, b, c) ∈ T → (c⌣, a, b⌣) ∈ T`. -/
  peirce_rot₁ : ∀ {a b c : α}, (a, b, c) ∈ X.triples → (X.conv c, a, X.conv b) ∈ X.triples
  /-- Second Peircean rotation: `(a, b, c) ∈ T → (b⌣, a⌣, c⌣) ∈ T`. -/
  peirce_rot₂ : ∀ {a b c : α}, (a, b, c) ∈ X.triples → (X.conv b, X.conv a, X.conv c) ∈ X.triples

/-- An isomorphism between relational atom structures `X` and `Y` is a bijection preserving
converse, subidentity atoms, and consistent triples. -/
structure AtomStructure.Iso {α : Type u} {β : Type v}
    (X : AtomStructure α) (Y : AtomStructure β) : Type (max u v) where
  /-- Underlying bijection between atom sets. -/
  toEquiv : α ≃ β
  /-- Preservation of converse. -/
  map_conv' : ∀ a : α, toEquiv (X.conv a) = Y.conv (toEquiv a)
  /-- Preservation and reflection of subidentity atoms. -/
  mem_idAtoms_iff' : ∀ a : α, toEquiv a ∈ Y.idAtoms ↔ a ∈ X.idAtoms
  /-- Preservation and reflection of consistent triples. -/
  mem_triples_iff' : ∀ a b c : α,
    (toEquiv a, toEquiv b, toEquiv c) ∈ Y.triples ↔ (a, b, c) ∈ X.triples

/-- Extensionality for `AtomStructure.Iso`. -/
@[ext] theorem AtomStructure.Iso.ext {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} {e₁ e₂ : X.Iso Y}
    (h : e₁.toEquiv = e₂.toEquiv) : e₁ = e₂ := by
  cases e₁; cases e₂; cases h; rfl

@[simp] lemma AtomStructure.Iso.map_conv {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} (e : X.Iso Y) (a : α) :
    e.toEquiv (X.conv a) = Y.conv (e.toEquiv a) :=
  e.map_conv' a

@[simp] lemma AtomStructure.Iso.mem_idAtoms_iff {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} (e : X.Iso Y) (a : α) :
    e.toEquiv a ∈ Y.idAtoms ↔ a ∈ X.idAtoms :=
  e.mem_idAtoms_iff' a

@[simp] lemma AtomStructure.Iso.mem_triples_iff {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} (e : X.Iso Y) (a b c : α) :
    (e.toEquiv a, e.toEquiv b, e.toEquiv c) ∈ Y.triples ↔ (a, b, c) ∈ X.triples :=
  e.mem_triples_iff' a b c

/-- Identity atom-structure isomorphism. -/
def AtomStructure.Iso.refl {α : Type u} (X : AtomStructure α) : X.Iso X where
  toEquiv := Equiv.refl α
  map_conv' _ := rfl
  mem_idAtoms_iff' _ := Iff.rfl
  mem_triples_iff' _ _ _ := Iff.rfl

/-- Inverse of an atom-structure isomorphism. -/
def AtomStructure.Iso.symm {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} (e : X.Iso Y) : Y.Iso X where
  toEquiv := e.toEquiv.symm
  map_conv' b := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_conv, e.toEquiv.apply_symm_apply]
  mem_idAtoms_iff' b := by
    simpa only [e.toEquiv.apply_symm_apply] using (e.mem_idAtoms_iff (e.toEquiv.symm b)).symm
  mem_triples_iff' a b c := by
    simpa only [e.toEquiv.apply_symm_apply] using
      (e.mem_triples_iff (e.toEquiv.symm a) (e.toEquiv.symm b) (e.toEquiv.symm c)).symm

/-- Composition of atom-structure isomorphisms. -/
def AtomStructure.Iso.trans {α : Type u} {β : Type v} {γ : Type w}
    {X : AtomStructure α} {Y : AtomStructure β} {Z : AtomStructure γ}
    (e₁ : X.Iso Y) (e₂ : Y.Iso Z) : X.Iso Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_conv' a := by simp
  mem_idAtoms_iff' a := by simp
  mem_triples_iff' a b c := by simp

/-- Being Peircean transfers backward along an atom-structure isomorphism. -/
lemma AtomStructure.IsPeircean.of_iso {α : Type u} {β : Type v}
    {X : AtomStructure α} {Y : AtomStructure β} (e : X.Iso Y) (hY : Y.IsPeircean) :
    X.IsPeircean where
  conv_conv a := by
    apply e.toEquiv.injective
    rw [e.map_conv, e.map_conv, hY.conv_conv]
  id_iff b c := by
    rw [← e.toEquiv.apply_eq_iff_eq, hY.id_iff]
    constructor
    · rintro ⟨f, hf, htri⟩
      refine ⟨e.toEquiv.symm f, (e.mem_idAtoms_iff _).mp ?_, (e.mem_triples_iff _ _ _).mp ?_⟩
      · simpa only [e.toEquiv.apply_symm_apply] using hf
      · simpa only [e.toEquiv.apply_symm_apply] using htri
    · rintro ⟨f, hf, htri⟩
      exact ⟨e.toEquiv f, (e.mem_idAtoms_iff f).mpr hf, (e.mem_triples_iff f b c).mpr htri⟩
  peirce_rot₁ {a b c} h := by
    rw [← e.mem_triples_iff, e.map_conv, e.map_conv]
    exact hY.peirce_rot₁ ((e.mem_triples_iff a b c).mpr h)
  peirce_rot₂ {a b c} h := by
    rw [← e.mem_triples_iff, e.map_conv, e.map_conv, e.map_conv]
    exact hY.peirce_rot₂ ((e.mem_triples_iff a b c).mpr h)

section PeirceanDerived

lemma AtomStructure.IsPeircean.peirce_all {α : Type u} {X : AtomStructure α}
    (hX : X.IsPeircean) {a b c : α} (h : (a, b, c) ∈ X.triples) :
    (X.conv a, c, b) ∈ X.triples ∧ (c, X.conv b, a) ∈ X.triples ∧
    (b, X.conv c, X.conv a) ∈ X.triples ∧ (X.conv c, a, X.conv b) ∈ X.triples ∧
    (X.conv b, X.conv a, X.conv c) ∈ X.triples := by
  have h1 := hX.peirce_rot₁ h
  have h2 := hX.peirce_rot₂ h
  have h3 := hX.peirce_rot₁ h1
  rw [hX.conv_conv] at h3
  have h4 := hX.peirce_rot₂ h1
  rw [hX.conv_conv, hX.conv_conv] at h4
  have h5 := hX.peirce_rot₁ h2
  rw [hX.conv_conv, hX.conv_conv] at h5
  exact ⟨h4, h5, h3, h1, h2⟩

private lemma AtomStructure.IsPeircean.conv_mem_idAtoms {α : Type u} {X : AtomStructure α}
    (hX : X.IsPeircean) {e : α} (he : e ∈ X.idAtoms) : X.conv e ∈ X.idAtoms := by
  obtain ⟨e', he', hee⟩ := (hX.id_iff e e).mp rfl
  have h1 := (hX.peirce_all hee).2.1
  have h2 := (hX.id_iff (X.conv e) e').mpr ⟨e, he, h1⟩
  exact h2 ▸ he'

end PeirceanDerived

/-- The complex algebra `ComplexAlgebra X` of an atom structure `X` has subsets of `α` as
elements, wrapped in a dedicated structure to carry a canonical `NonAssocRelAlg` instance. -/
@[ext]
structure ComplexAlgebra {α : Type u} (X : AtomStructure α) : Type u where
  /-- Underlying subset of `α`. -/
  carrier : Set α

namespace ComplexAlgebra

variable {α : Type u} {X : AtomStructure α}

instance : SetLike (ComplexAlgebra X) α where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; cases h; rfl

/-- Membership in a `ComplexAlgebra` element reduces to membership in its `carrier`. -/
@[simp] lemma mem_carrier {a : α} {S : ComplexAlgebra X} : a ∈ S.carrier ↔ a ∈ S := Iff.rfl

/-- Boolean operations and complete lattice on `ComplexAlgebra X` via `Set α`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (ComplexAlgebra X) where
  sup S T := ⟨S.carrier ∪ T.carrier⟩
  le S T := S.carrier ⊆ T.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := ComplexAlgebra.ext (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  inf S T := ⟨S.carrier ∩ T.carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  top := ⟨Set.univ⟩
  le_top _ _ _ := trivial
  bot := ⟨∅⟩
  bot_le _ _ h := False.elim h
  compl S := ⟨S.carrierᶜ⟩
  sdiff S T := ⟨S.carrier \ T.carrier⟩
  himp S T := ⟨T.carrier ∪ S.carrierᶜ⟩
  le_sup_inf S T R x hx := by
    rcases hx with ⟨hS | hT, hS' | hR⟩
    · exact Or.inl hS
    · exact Or.inl hS
    · exact Or.inl hS'
    · exact Or.inr ⟨hT, hR⟩
  inf_compl_le_bot S x hx := hx.2 hx.1
  top_le_sup_compl S x _ := em (x ∈ S.carrier)
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  sSup 𝒮 := ⟨⋃ S ∈ 𝒮, S.carrier⟩
  sInf 𝒮 := ⟨⋂ S ∈ 𝒮, S.carrier⟩
  isLUB_sSup _ :=
    ⟨fun _ hS _ hx ↦ Set.mem_biUnion hS hx, fun _ hT _ hx ↦ by
      obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp hx
      exact hT hS hxS⟩
  isGLB_sInf _ :=
    ⟨fun _ hS _ hx ↦ Set.mem_iInter₂.mp hx _ hS, fun _ hT _ hx ↦
      Set.mem_iInter₂.mpr fun S hS ↦ hT hS hx⟩

@[simp] lemma mem_sup {a : α} {S T : ComplexAlgebra X} : a ∈ S ⊔ T ↔ a ∈ S ∨ a ∈ T := Iff.rfl

@[simp] lemma mem_inf {a : α} {S T : ComplexAlgebra X} : a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp] lemma mem_compl {a : α} {S : ComplexAlgebra X} : a ∈ Sᶜ ↔ a ∉ S := Iff.rfl

@[simp] lemma mem_bot {a : α} : a ∈ (⊥ : ComplexAlgebra X) ↔ False := Iff.rfl

@[simp] lemma mem_top {a : α} : a ∈ (⊤ : ComplexAlgebra X) ↔ True := Iff.rfl

@[simp] lemma le_iff_subset {S T : ComplexAlgebra X} : S ≤ T ↔ (S : Set α) ⊆ T := Iff.rfl

/-- Relative composition on `ComplexAlgebra X`: `u ∈ S ; T ↔ ∃ s ∈ S, ∃ t ∈ T, (s, t, u) ∈ T_X`.
-/
@[expose] def relComp (S T : ComplexAlgebra X) : ComplexAlgebra X :=
  ⟨{u : α | ∃ s ∈ S, ∃ t ∈ T, (s, t, u) ∈ X.triples}⟩

/-- Converse on `ComplexAlgebra X`: `u ∈ S⌣ ↔ ∃ s ∈ S, X.conv s = u`. -/
@[expose] def conv (S : ComplexAlgebra X) : ComplexAlgebra X :=
  ⟨X.conv '' S.carrier⟩

/-- Identity element on `ComplexAlgebra X`: `X.idAtoms`. -/
@[expose] def relId (X : AtomStructure α) : ComplexAlgebra X := ⟨X.idAtoms⟩

@[simp] lemma mem_relComp {S T : ComplexAlgebra X} {u : α} :
    u ∈ relComp S T ↔ ∃ s ∈ S, ∃ t ∈ T, (s, t, u) ∈ X.triples := Iff.rfl

@[simp] lemma mem_conv {S : ComplexAlgebra X} {u : α} :
    u ∈ conv S ↔ ∃ s ∈ S, X.conv s = u := Iff.rfl

@[simp] lemma mem_relId {u : α} : u ∈ relId X ↔ u ∈ X.idAtoms := Iff.rfl

/-- Singleton atom `{a}` inside `ComplexAlgebra X`. -/
@[expose] def singleton (X : AtomStructure α) (a : α) : ComplexAlgebra X := ⟨{a}⟩

@[simp] lemma mem_singleton {a b : α} : b ∈ singleton X a ↔ b = a := Iff.rfl

@[simp] lemma conv_singleton (X : AtomStructure α) (a : α) :
    conv (singleton X a) = singleton X (X.conv a) := by
  ext u; simp [mem_conv, mem_singleton, eq_comm]

private lemma eq_bot_of_carrier_eq_empty {S : ComplexAlgebra X} (h : S.carrier = ∅) :
    S = ⊥ := by
  ext x
  simp only [mem_carrier, mem_bot, iff_false]
  rw [← mem_carrier, h]
  exact id

private lemma carrier_nonempty_of_ne_bot {S : ComplexAlgebra X} (hS : S ≠ ⊥) :
    S.carrier.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  exact fun he ↦ hS (eq_bot_of_carrier_eq_empty he)

private lemma singleton_ne_bot (X : AtomStructure α) (a : α) : singleton X a ≠ ⊥ :=
  fun hb ↦ mem_bot.mp (hb ▸ (mem_singleton.mpr rfl : a ∈ singleton X a))

private lemma singleton_le_iff {a : α} {S : ComplexAlgebra X} : singleton X a ≤ S ↔ a ∈ S :=
  ⟨fun h ↦ h (mem_singleton.mpr rfl), fun ha _ hx ↦ (mem_singleton.mp hx) ▸ ha⟩

private lemma isAtom_singleton (X : AtomStructure α) (a : α) : IsAtom (singleton X a) := by
  refine ⟨singleton_ne_bot X a, fun b hba ↦ ?_⟩
  by_contra hbot
  obtain ⟨y, hy⟩ := carrier_nonempty_of_ne_bot hbot
  have ha_b : a ∈ b := (mem_singleton.mp (le_iff_subset.mp hba.le hy)) ▸ hy
  exact hba.ne (le_antisymm hba.le (singleton_le_iff.mpr ha_b))

/-- Every `ComplexAlgebra X` is atomic, with atoms exactly the singletons `{a}`. -/
instance instIsAtomic : IsAtomic (ComplexAlgebra X) where
  eq_bot_or_exists_atom_le S := by
    by_cases h : S.carrier.Nonempty
    · obtain ⟨a, ha⟩ := h
      exact Or.inr ⟨singleton X a, isAtom_singleton X a, singleton_le_iff.mpr ha⟩
    · exact Or.inl (eq_bot_of_carrier_eq_empty (Set.not_nonempty_iff_eq_empty.mp h))

/-- Atoms of `ComplexAlgebra X` are precisely singletons. -/
lemma isAtom_iff_eq_singleton {S : ComplexAlgebra X} :
    IsAtom S ↔ ∃ a : α, S = singleton X a := by
  constructor
  · intro hS
    obtain ⟨a, ha⟩ := carrier_nonempty_of_ne_bot hS.ne_bot
    exact ⟨a, ((hS.le_iff_eq (singleton_ne_bot X a)).mp (singleton_le_iff.mpr ha)).symm⟩
  · rintro ⟨a, rfl⟩
    exact isAtom_singleton X a

/-- Bundled `NonAssocRelAlg` structure on `ComplexAlgebra X` when `X.IsPeircean`. -/
@[instance_reducible]
def nonAssocRelAlg (hX : X.IsPeircean) : NonAssocRelAlg (ComplexAlgebra X) where
  relComp := relComp
  conv := conv
  relId := relId X
  relId_comp S := by
    ext u; simp only [mem_carrier, mem_relComp, mem_relId]
    constructor
    · rintro ⟨e, he, s, hs, het⟩
      exact ((hX.id_iff s u).mpr ⟨e, he, het⟩) ▸ hs
    · intro hu
      obtain ⟨e, he, het⟩ := (hX.id_iff u u).mp rfl
      exact ⟨e, he, u, hu, het⟩
  comp_relId S := by
    ext u; simp only [mem_carrier, mem_relComp, mem_relId]
    constructor
    · rintro ⟨s, hs, e, he, hse⟩
      have h1 := (hX.peirce_all hse).2.2.1
      have h2 := (hX.id_iff (X.conv u) (X.conv s)).mpr ⟨e, he, h1⟩
      have h3 := congrArg X.conv h2
      rw [hX.conv_conv, hX.conv_conv] at h3
      exact h3 ▸ hs
    · intro hu
      obtain ⟨e, he, het⟩ := (hX.id_iff (X.conv u) (X.conv u)).mp rfl
      have h1 := (hX.peirce_all het).2.2.2.2
      rw [hX.conv_conv] at h1
      exact ⟨u, hu, X.conv e, hX.conv_mem_idAtoms he, h1⟩
  conv_conv S := by
    ext u; simp only [mem_carrier, mem_conv]
    exact ⟨fun ⟨t, ⟨s, hs, hst⟩, htu⟩ ↦ htu ▸ hst ▸ (hX.conv_conv s).symm ▸ hs,
      fun hu ↦ ⟨X.conv u, ⟨u, hu, rfl⟩, hX.conv_conv u⟩⟩
  comp_sup_left S T R := by
    ext u; simp only [mem_carrier, mem_relComp, mem_sup]
    constructor
    · rintro ⟨s, hs, t, ht | ht, hst⟩
      · exact Or.inl ⟨s, hs, t, ht, hst⟩
      · exact Or.inr ⟨s, hs, t, ht, hst⟩
    · rintro (⟨s, hs, t, ht, hst⟩ | ⟨s, hs, t, ht, hst⟩)
      · exact ⟨s, hs, t, Or.inl ht, hst⟩
      · exact ⟨s, hs, t, Or.inr ht, hst⟩
  comp_sup_right S T R := by
    ext u; simp only [mem_carrier, mem_relComp, mem_sup]
    constructor
    · rintro ⟨s, hs | hs, t, ht, hst⟩
      · exact Or.inl ⟨s, hs, t, ht, hst⟩
      · exact Or.inr ⟨s, hs, t, ht, hst⟩
    · rintro (⟨s, hs, t, ht, hst⟩ | ⟨s, hs, t, ht, hst⟩)
      · exact ⟨s, Or.inl hs, t, ht, hst⟩
      · exact ⟨s, Or.inr hs, t, ht, hst⟩
  comp_bot S := by ext u; simp [mem_relComp]
  bot_comp S := by ext u; simp [mem_relComp]
  conv_sup S T := by
    ext u; simp only [mem_carrier, mem_conv, mem_sup]
    constructor
    · rintro ⟨s, hs | hs, hsu⟩
      · exact Or.inl ⟨s, hs, hsu⟩
      · exact Or.inr ⟨s, hs, hsu⟩
    · rintro (⟨s, hs, hsu⟩ | ⟨s, hs, hsu⟩)
      · exact ⟨s, Or.inl hs, hsu⟩
      · exact ⟨s, Or.inr hs, hsu⟩
  conv_bot := by ext u; simp [mem_conv]
  peirce_left' S T R := by
    constructor <;> intro h <;> ext u <;>
      simp only [mem_carrier, mem_inf, mem_relComp, mem_conv, mem_bot, iff_false]
    · rintro ⟨⟨s, ⟨s', hs', hss'⟩, r, hr, hsr⟩, hu⟩
      rw [← hss'] at hsr
      have htri := (hX.peirce_all hsr).1
      rw [hX.conv_conv] at htri
      have h0 := congrArg (fun Z ↦ r ∈ Z) h
      simp only [mem_inf, mem_relComp, mem_bot] at h0
      exact h0.mp ⟨⟨s', hs', u, hu, htri⟩, hr⟩
    · rintro ⟨⟨s, hs, t, ht, hst⟩, hu⟩
      have h0 := congrArg (fun Z ↦ t ∈ Z) h
      simp only [mem_inf, mem_relComp, mem_conv, mem_bot] at h0
      exact h0.mp ⟨⟨X.conv s, ⟨s, hs, rfl⟩, u, hu, (hX.peirce_all hst).1⟩, ht⟩
  peirce_right' S T R := by
    constructor <;> intro h <;> ext u <;>
      simp only [mem_carrier, mem_inf, mem_relComp, mem_conv, mem_bot, iff_false]
    · rintro ⟨⟨r, hr, t, ⟨t', ht', htt'⟩, hrt⟩, hu⟩
      rw [← htt'] at hrt
      have htri := (hX.peirce_all hrt).2.1
      rw [hX.conv_conv] at htri
      have h0 := congrArg (fun Z ↦ r ∈ Z) h
      simp only [mem_inf, mem_relComp, mem_bot] at h0
      exact h0.mp ⟨⟨u, hu, t', ht', htri⟩, hr⟩
    · rintro ⟨⟨s, hs, t, ht, hst⟩, hu⟩
      have h0 := congrArg (fun Z ↦ s ∈ Z) h
      simp only [mem_inf, mem_relComp, mem_conv, mem_bot] at h0
      exact h0.mp ⟨⟨u, hu, X.conv t, ⟨t, ht, rfl⟩, (hX.peirce_all hst).2.1⟩, hs⟩

@[simp] lemma nonAssocRelAlg_relComp (hX : X.IsPeircean) (S T : ComplexAlgebra X) :
    @NonAssocRelAlg.relComp (ComplexAlgebra X) _ (nonAssocRelAlg hX) S T = relComp S T := by
  unfold nonAssocRelAlg; rfl

@[simp] lemma nonAssocRelAlg_conv (hX : X.IsPeircean) (S : ComplexAlgebra X) :
    @NonAssocRelAlg.conv (ComplexAlgebra X) _ (nonAssocRelAlg hX) S = conv S := by
  unfold nonAssocRelAlg; rfl

@[simp] lemma nonAssocRelAlg_relId (hX : X.IsPeircean) :
    @NonAssocRelAlg.relId (ComplexAlgebra X) _ (nonAssocRelAlg hX) = relId X := by
  unfold nonAssocRelAlg; rfl

end ComplexAlgebra

private lemma ComplexAlgebra.mem_triples_iff_singleton_inf_ne_bot {α : Type u}
    {X : AtomStructure α} {a b c : α} :
    (a, b, c) ∈ X.triples ↔
      relComp (singleton X a) (singleton X b) ⊓ singleton X c ≠ ⊥ := by
  constructor
  · intro h hbot
    have hc : c ∈ (⊥ : ComplexAlgebra X) := hbot ▸ mem_inf.mpr
      ⟨mem_relComp.mpr ⟨a, mem_singleton.mpr rfl, b, mem_singleton.mpr rfl, h⟩,
        mem_singleton.mpr rfl⟩
    exact mem_bot.mp hc
  · intro hne
    by_contra hnot
    apply hne
    ext u
    simp only [mem_carrier, mem_inf, mem_relComp, mem_singleton, mem_bot, iff_false]
    rintro ⟨⟨_, rfl, _, rfl, htri⟩, rfl⟩
    exact hnot htri

/-- Maddux's characterization of atom structures: `X` is Peircean if and only if
`ComplexAlgebra X` (with `relComp`, `conv`, `relId`) satisfies the `NonAssocRelAlg` axioms. -/
theorem AtomStructure.isPeircean_iff_complexAlgebra {α : Type u} (X : AtomStructure α) :
    X.IsPeircean ↔
      (∀ x : α, X.conv (X.conv x) = x) ∧
      (∀ S : ComplexAlgebra X, ComplexAlgebra.relComp (ComplexAlgebra.relId X) S = S) ∧
      (∀ S : ComplexAlgebra X, ComplexAlgebra.relComp S (ComplexAlgebra.relId X) = S) ∧
      (∀ S T R : ComplexAlgebra X,
        ComplexAlgebra.relComp S T ⊓ R = ⊥ ↔
          ComplexAlgebra.relComp (ComplexAlgebra.conv S) R ⊓ T = ⊥) ∧
      (∀ S T R : ComplexAlgebra X,
        ComplexAlgebra.relComp S T ⊓ R = ⊥ ↔
          ComplexAlgebra.relComp R (ComplexAlgebra.conv T) ⊓ S = ⊥) := by
  constructor
  · intro hX
    let inst := ComplexAlgebra.nonAssocRelAlg hX
    exact ⟨hX.conv_conv, inst.relId_comp, inst.comp_relId, inst.peirce_left', inst.peirce_right'⟩
  · rintro ⟨hcc, hidl, _, hpl, hpr⟩
    have hrot₁ : ∀ {a b c : α}, (a, b, c) ∈ X.triples → (X.conv c, a, X.conv b) ∈ X.triples := by
      intro a b c h
      rw [ComplexAlgebra.mem_triples_iff_singleton_inf_ne_bot,
        ← ComplexAlgebra.conv_singleton, ne_eq, ← hpl]
      intro hbot
      exact ComplexAlgebra.mem_triples_iff_singleton_inf_ne_bot.mp h
        (by rw [hpr, ComplexAlgebra.conv_singleton]; exact hbot)
    refine ⟨hcc, fun b c ↦ ?_, hrot₁, fun {a b c} h ↦ ?_⟩
    · constructor
      · rintro rfl
        have hb : b ∈ ComplexAlgebra.relComp (ComplexAlgebra.relId X)
            (ComplexAlgebra.singleton X b) := by
          rw [hidl]; exact ComplexAlgebra.mem_singleton.mpr rfl
        simpa [ComplexAlgebra.mem_relComp, ComplexAlgebra.mem_relId,
          ComplexAlgebra.mem_singleton] using hb
      · rintro ⟨e, he, heb⟩
        have hb : c ∈ ComplexAlgebra.relComp (ComplexAlgebra.relId X)
            (ComplexAlgebra.singleton X b) :=
          ComplexAlgebra.mem_relComp.mpr
            ⟨e, ComplexAlgebra.mem_relId.mpr he, b, ComplexAlgebra.mem_singleton.mpr rfl, heb⟩
        rw [hidl, ComplexAlgebra.mem_singleton] at hb
        exact hb.symm
    · have hcab := ComplexAlgebra.mem_triples_iff_singleton_inf_ne_bot.mp (hrot₁ h)
      rw [ComplexAlgebra.mem_triples_iff_singleton_inf_ne_bot]
      nth_rw 2 [← ComplexAlgebra.conv_singleton]
      intro hbot
      exact hcab (by rw [hpr]; exact hbot)

/-- The atom structure `At(A)` of a `NonAssocRelAlg A`, on subtype `{a : A // IsAtom a}`. -/
@[expose] noncomputable def atomStructureOf (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] :
    AtomStructure {a : A // IsAtom a} where
  conv a := ⟨a.val⌣, by
    refine ⟨fun h ↦ a.property.ne_bot ?_, fun b hba ↦ ?_⟩
    · have := congrArg NonAssocRelAlg.conv h
      simpa [NonAssocRelAlg.conv_conv, NonAssocRelAlg.conv_bot] using this
    · have hlt : b⌣ < a.val := by
        refine lt_of_le_of_ne (conv_le_iff.mpr hba.le) fun heq ↦ hba.ne ?_
        have := congrArg NonAssocRelAlg.conv heq
        simpa [NonAssocRelAlg.conv_conv] using this
      have hb0 := a.property.lt_iff.mp hlt
      have := congrArg NonAssocRelAlg.conv hb0
      simpa [NonAssocRelAlg.conv_conv, NonAssocRelAlg.conv_bot] using this⟩
  idAtoms := {a | a.val ≤ NonAssocRelAlg.relId}
  triples := {t | t.2.2.val ≤ t.1.val ;ᵣ t.2.1.val}

@[simp] lemma atomStructureOf_conv {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]
    (a : {a : A // IsAtom a}) : ((atomStructureOf A).conv a).val = a.val⌣ := rfl

@[simp] lemma mem_atomStructureOf_idAtoms {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]
    (a : {a : A // IsAtom a}) : a ∈ (atomStructureOf A).idAtoms ↔ a.val ≤ NonAssocRelAlg.relId :=
  Iff.rfl

@[simp] lemma mem_atomStructureOf_triples {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]
    (a b c : {a : A // IsAtom a}) : (a, b, c) ∈ (atomStructureOf A).triples ↔
        c.val ≤ a.val ;ᵣ b.val :=
  Iff.rfl

/-- The atom structure of an atomic `NonAssocRelAlg` is Peircean. -/
lemma atomStructureOf_isPeircean (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] [IsAtomic A] :
    (atomStructureOf A).IsPeircean where
  conv_conv a := Subtype.ext (NonAssocRelAlg.conv_conv a.val)
  id_iff b c := by
    constructor
    · rintro rfl
      by_contra hnot
      push Not at hnot
      have hne : (b.val ;ᵣ b.val⌣) ⊓ NonAssocRelAlg.relId ≠ ⊥ := by
        rw [ne_eq, ← peirce_right, NonAssocRelAlg.relId_comp, inf_idem]
        exact b.property.ne_bot
      obtain ⟨e, he, hele⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hne
      refine hnot ⟨e, he⟩ (hele.trans inf_le_right) ?_
      rw [mem_atomStructureOf_triples]
      have hne2 : (e ;ᵣ b.val) ⊓ b.val ≠ ⊥ := by
        rw [ne_eq, peirce_right, inf_of_le_right (hele.trans inf_le_left)]
        exact he.ne_bot
      exact b.property.not_disjoint_iff_le.mp (fun hd ↦ hne2 (disjoint_iff.mp hd.symm))
    · rintro ⟨e, he, heb⟩
      rw [mem_atomStructureOf_idAtoms] at he
      rw [mem_atomStructureOf_triples] at heb
      have hle : c.val ≤ NonAssocRelAlg.relId ;ᵣ b.val :=
        heb.trans (comp_mono_left b.val he)
      rw [NonAssocRelAlg.relId_comp] at hle
      exact Subtype.ext ((b.property.le_iff_eq c.property.ne_bot).mp hle).symm
  peirce_rot₁ {a b c} h := by
    rw [mem_atomStructureOf_triples] at h ⊢
    rw [atomStructureOf_conv, atomStructureOf_conv]
    have hne : (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := by
      rw [inf_of_le_right h]; exact c.property.ne_bot
    rw [ne_eq, peirce_right, peirce_left] at hne
    have hdisj : ¬ Disjoint (b.val⌣) (c.val⌣ ;ᵣ a.val) := fun hd ↦ hne (disjoint_iff.mp hd.symm)
    exact ((atomStructureOf A).conv b).property.not_disjoint_iff_le.mp hdisj
  peirce_rot₂ {a b c} h := by
    rw [mem_atomStructureOf_triples] at h ⊢
    rw [atomStructureOf_conv, atomStructureOf_conv, atomStructureOf_conv]
    have hne : (a.val ;ᵣ b.val) ⊓ c.val ≠ ⊥ := by rw [inf_of_le_right h]; exact c.property.ne_bot
    have hne' : (b.val⌣ ;ᵣ a.val⌣) ⊓ c.val⌣ ≠ ⊥ := by
      rw [ne_eq, peirce_left, NonAssocRelAlg.conv_conv, ← peirce_right, ← peirce_left]
      exact hne
    exact ((atomStructureOf A).conv c).property.not_disjoint_iff_le.mp
      (fun hd ↦ hne' (disjoint_iff.mp hd.symm))

/-- Canonical map `A → ComplexAlgebra (atomStructureOf A)` sending `x` to `{a | a ≤ x}`. -/
@[expose] def toComplexAlgebra (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] (x : A) :
    ComplexAlgebra (atomStructureOf A) :=
  ⟨{a | a.val ≤ x}⟩

@[simp] lemma mem_toComplexAlgebra {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] {x : A}
    {a : {t : A // IsAtom t}} : a ∈ toComplexAlgebra A x ↔ a.val ≤ x := Iff.rfl

private lemma le_of_toComplexAlgebra_le (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] {x y : A} (hxy : toComplexAlgebra A x ≤ toComplexAlgebra A y) : x ≤ y := by
  by_contra hn
  have hdiff : x ⊓ yᶜ ≠ ⊥ := fun h0 ↦ hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr h0))
  obtain ⟨a, ha, hale⟩ := (IsAtomic.eq_bot_or_exists_atom_le (x ⊓ yᶜ)).resolve_left hdiff
  have ha_y : ⟨a, ha⟩ ∈ toComplexAlgebra A y := hxy (hale.trans inf_le_left)
  exact ha.ne_bot
    (le_bot_iff.mp ((le_inf ha_y (hale.trans inf_le_right)).trans inf_compl_eq_bot'.le))

/-- `toComplexAlgebra` is injective whenever `A` is atomic. -/
lemma toComplexAlgebra_injective (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] [IsAtomic A] :
    Function.Injective (toComplexAlgebra A) := fun _ _ hxy ↦
  le_antisymm (le_of_toComplexAlgebra_le A hxy.le) (le_of_toComplexAlgebra_le A hxy.symm.le)

/-- `toComplexAlgebra` preserves `⊥`. -/
@[simp] lemma toComplexAlgebra_bot (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] :
    toComplexAlgebra A ⊥ = ⊥ := by
  ext a
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, ComplexAlgebra.mem_bot,
    le_bot_iff]
  exact iff_false_intro a.property.ne_bot

/-- `toComplexAlgebra` preserves `⊤`. -/
@[simp] lemma toComplexAlgebra_top (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] :
    toComplexAlgebra A ⊤ = ⊤ := by
  ext a; simp

/-- `toComplexAlgebra` preserves binary meets `⊓`. -/
@[simp] lemma toComplexAlgebra_inf (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    (x y : A) :
    toComplexAlgebra A (x ⊓ y) = toComplexAlgebra A x ⊓ toComplexAlgebra A y := by
  ext a; simp

/-- `toComplexAlgebra` preserves complements `ᶜ`. -/
@[simp] lemma toComplexAlgebra_compl (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    (x : A) :
    toComplexAlgebra A xᶜ = (toComplexAlgebra A x)ᶜ := by
  ext a
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, ComplexAlgebra.mem_compl]
  exact ⟨fun hle hx ↦ a.property.ne_bot (le_bot_iff.mp
      ((le_inf hx hle).trans inf_compl_eq_bot'.le)),
    fun hnle ↦ le_compl_iff_disjoint_right.mpr (a.property.not_le_iff_disjoint.mp hnle)⟩

/-- `toComplexAlgebra` preserves binary joins `⊔`. -/
@[simp] lemma toComplexAlgebra_sup (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    (x y : A) :
    toComplexAlgebra A (x ⊔ y) = toComplexAlgebra A x ⊔ toComplexAlgebra A y := by
  ext a
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, ComplexAlgebra.mem_sup]
  exact BooleanAlgebra.isAtom_le_sup_iff a.property

/-- `toComplexAlgebra` preserves `relId`. -/
@[simp] lemma toComplexAlgebra_relId (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A] :
    toComplexAlgebra A NonAssocRelAlg.relId = ComplexAlgebra.relId (atomStructureOf A) :=
  rfl

/-- `toComplexAlgebra` preserves converse `⌣`. -/
@[simp] lemma toComplexAlgebra_conv (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    (x : A) :
    toComplexAlgebra A (x⌣) = ComplexAlgebra.conv (toComplexAlgebra A x) := by
  ext a
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, ComplexAlgebra.mem_conv]
  constructor
  · intro ha
    refine ⟨(atomStructureOf A).conv a, conv_le_iff.mpr ha, ?_⟩
    exact Subtype.ext (NonAssocRelAlg.conv_conv a.val)
  · rintro ⟨s, hs, hsa⟩
    have h1 : a.val = s.val⌣ := by rw [← hsa]; rfl
    rw [h1]
    exact conv_mono hs

/-- `toComplexAlgebra` preserves relative composition `;ᵣ` whenever `A` is atomic. -/
@[simp] lemma toComplexAlgebra_relComp (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] (x y : A) :
    toComplexAlgebra A (x ;ᵣ y) =
      ComplexAlgebra.relComp (toComplexAlgebra A x) (toComplexAlgebra A y) := by
  ext c
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, ComplexAlgebra.mem_relComp,
    mem_atomStructureOf_triples]
  constructor
  · intro hc
    have hne₁ : (x ;ᵣ y) ⊓ c.val ≠ ⊥ := by
      rw [inf_of_le_right hc]
      exact c.property.ne_bot
    rw [ne_eq, peirce_right] at hne₁
    obtain ⟨a, ha, hale⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hne₁
    have ha_comp : a ≤ c.val ;ᵣ y⌣ := hale.trans inf_le_left
    have ha_x : a ≤ x := hale.trans inf_le_right
    have hne₂ : (a ;ᵣ y) ⊓ c.val ≠ ⊥ := by
      rw [ne_eq, peirce_right, inf_of_le_right ha_comp]
      exact ha.ne_bot
    rw [ne_eq, peirce_left] at hne₂
    obtain ⟨b, hb, hble⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hne₂
    have hb_comp : b ≤ a⌣ ;ᵣ c.val := hble.trans inf_le_left
    have hb_y : b ≤ y := hble.trans inf_le_right
    have hne₃ : (a ;ᵣ b) ⊓ c.val ≠ ⊥ := by
      rw [ne_eq, peirce_left, inf_of_le_right hb_comp]
      exact hb.ne_bot
    have hcle : c.val ≤ a ;ᵣ b :=
      c.property.not_disjoint_iff_le.mp (fun hd ↦ hne₃ (disjoint_iff.mp hd.symm))
    exact ⟨⟨a, ha⟩, ha_x, ⟨b, hb⟩, hb_y, hcle⟩
  · rintro ⟨a, hax, b, hby, hcab⟩
    exact hcab.trans (comp_mono hax hby)

/-- Order preservation and reflection for `toComplexAlgebra` when `A` is atomic. -/
lemma toComplexAlgebra_le_iff (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] {x y : A} :
    toComplexAlgebra A x ≤ toComplexAlgebra A y ↔ x ≤ y :=
  ⟨le_of_toComplexAlgebra_le A, fun hle _ ha ↦ ha.trans hle⟩

/-- Canonical order embedding of an atomic `NonAssocRelAlg A` into
`ComplexAlgebra (atomStructureOf A)`. -/
def toComplexAlgebraOrderEmbedding (A : Type u) [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] : A ↪o ComplexAlgebra (atomStructureOf A) where
  toFun := toComplexAlgebra A
  inj' := toComplexAlgebra_injective A
  map_rel_iff' := toComplexAlgebra_le_iff A

@[simp] lemma toComplexAlgebraOrderEmbedding_apply (A : Type u) [BooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (x : A) :
    toComplexAlgebraOrderEmbedding A x = toComplexAlgebra A x := by
  unfold toComplexAlgebraOrderEmbedding; rfl

/-- Inverse join map `ComplexAlgebra (atomStructureOf A) → A` when `A` is complete, sending a
set of atoms to its supremum in `A`. -/
noncomputable def fromComplexAlgebra (A : Type u) [CompleteBooleanAlgebra A] [NonAssocRelAlg A]
    (S : ComplexAlgebra (atomStructureOf A)) : A :=
  ⨆ a ∈ S.carrier, a.val

@[simp] lemma toComplexAlgebra_fromComplexAlgebra (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] (S : ComplexAlgebra (atomStructureOf A)) :
    toComplexAlgebra A (fromComplexAlgebra A S) = S := by
  ext b
  simp only [ComplexAlgebra.mem_carrier, mem_toComplexAlgebra, fromComplexAlgebra]
  constructor
  · intro hle
    by_contra hbS
    have hdisj : (⨆ a ∈ S.carrier, a.val) ≤ b.valᶜ := iSup₂_le fun a ha ↦ by
      have hne : a ≠ b := fun heq ↦ hbS (heq ▸ ha)
      exact le_compl_iff_disjoint_right.mpr
        ((BooleanAlgebra.disjoint_coe_atom_iff_ne (a := a) (b := b)).mpr hne)
    exact b.property.ne_bot
      (le_bot_iff.mp ((le_inf le_rfl (hle.trans hdisj)).trans inf_compl_eq_bot'.le))
  · intro hbS
    exact le_iSup₂_of_le b hbS le_rfl

@[simp] lemma fromComplexAlgebra_toComplexAlgebra (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (x : A) :
    fromComplexAlgebra A (toComplexAlgebra A x) = x :=
  toComplexAlgebra_injective A (toComplexAlgebra_fromComplexAlgebra A (toComplexAlgebra A x))

/-- For a complete atomic `NonAssocRelAlg A`, `toComplexAlgebra A` is surjective. -/
lemma toComplexAlgebra_surjective (A : Type u) [CompleteBooleanAlgebra A] [NonAssocRelAlg A] :
    Function.Surjective (toComplexAlgebra A) :=
  fun S ↦ ⟨fromComplexAlgebra A S, toComplexAlgebra_fromComplexAlgebra A S⟩

/-- For a complete atomic `NonAssocRelAlg A`, `toComplexAlgebra A` is bijective. -/
lemma toComplexAlgebra_bijective (A : Type u) [CompleteBooleanAlgebra A] [NonAssocRelAlg A]
    [IsAtomic A] :
    Function.Bijective (toComplexAlgebra A) :=
  ⟨toComplexAlgebra_injective A, toComplexAlgebra_surjective A⟩

/-- Canonical order isomorphism `A ≃o ComplexAlgebra (atomStructureOf A)` for a complete atomic
nonassociative relation algebra `A`. -/
noncomputable def toComplexAlgebraOrderIso (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] : A ≃o ComplexAlgebra (atomStructureOf A) where
  toFun := toComplexAlgebra A
  invFun := fromComplexAlgebra A
  left_inv := fromComplexAlgebra_toComplexAlgebra A
  right_inv := toComplexAlgebra_fromComplexAlgebra A
  map_rel_iff' := toComplexAlgebra_le_iff A

@[simp] lemma toComplexAlgebraOrderIso_apply (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (x : A) :
    toComplexAlgebraOrderIso A x = toComplexAlgebra A x := by
  unfold toComplexAlgebraOrderIso; rfl

@[simp] lemma toComplexAlgebraOrderIso_symm_apply (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (S : ComplexAlgebra (atomStructureOf A)) :
    (toComplexAlgebraOrderIso A).symm S = fromComplexAlgebra A S := by
  unfold toComplexAlgebraOrderIso; rfl

@[simp] lemma fromComplexAlgebra_relId (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] :
    fromComplexAlgebra A (ComplexAlgebra.relId (atomStructureOf A)) = NonAssocRelAlg.relId :=
  toComplexAlgebra_injective A (by simp)

@[simp] lemma fromComplexAlgebra_conv (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (S : ComplexAlgebra (atomStructureOf A)) :
    fromComplexAlgebra A (ComplexAlgebra.conv S) = (fromComplexAlgebra A S)⌣ :=
  toComplexAlgebra_injective A (by simp)

@[simp] lemma fromComplexAlgebra_relComp (A : Type u) [CompleteBooleanAlgebra A]
    [NonAssocRelAlg A] [IsAtomic A] (S T : ComplexAlgebra (atomStructureOf A)) :
    fromComplexAlgebra A (ComplexAlgebra.relComp S T) =
      fromComplexAlgebra A S ;ᵣ fromComplexAlgebra A T :=
  toComplexAlgebra_injective A (by simp)

/-- Canonical atom-structure isomorphism `X ≅ atomStructureOf (ComplexAlgebra X)` sending
`a : α` to the singleton atom `{a}` whenever `X` is Peircean. -/
noncomputable def atomStructureOfComplexAlgebraIso {α : Type u} (X : AtomStructure α)
    (hX : X.IsPeircean) :
    X.Iso (@atomStructureOf (ComplexAlgebra X) _ (ComplexAlgebra.nonAssocRelAlg hX)) :=
  let _ : NonAssocRelAlg (ComplexAlgebra X) := ComplexAlgebra.nonAssocRelAlg hX
  { toEquiv :=
      { toFun := fun a ↦
          ⟨ComplexAlgebra.singleton X a,
            ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨a, rfl⟩⟩
        invFun := fun S ↦ (ComplexAlgebra.isAtom_iff_eq_singleton.mp S.property).choose
        left_inv := fun a ↦ by
          have ha : IsAtom (ComplexAlgebra.singleton X a) :=
            ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨a, rfl⟩
          have hspec := (ComplexAlgebra.isAtom_iff_eq_singleton.mp ha).choose_spec
          have hmem : a ∈ ComplexAlgebra.singleton X
              (ComplexAlgebra.isAtom_iff_eq_singleton.mp ha).choose := by
            rw [← hspec]
            exact ComplexAlgebra.mem_singleton.mpr rfl
          exact (ComplexAlgebra.mem_singleton.mp hmem).symm
        right_inv := fun S ↦
          Subtype.ext (ComplexAlgebra.isAtom_iff_eq_singleton.mp S.property).choose_spec.symm }
    map_conv' := fun a ↦ Subtype.ext <| by
      change ComplexAlgebra.singleton X (X.conv a) =
        ComplexAlgebra.conv (ComplexAlgebra.singleton X a)
      exact (ComplexAlgebra.conv_singleton X a).symm
    mem_idAtoms_iff' := fun a ↦ by
      change ComplexAlgebra.singleton X a ≤ ComplexAlgebra.relId X ↔ a ∈ X.idAtoms
      exact ⟨fun h ↦ h (ComplexAlgebra.mem_singleton.mpr rfl),
        fun ha x hx ↦ (ComplexAlgebra.mem_singleton.mp hx) ▸ ha⟩
    mem_triples_iff' := fun a b c ↦ by
      change ComplexAlgebra.singleton X c ≤
          ComplexAlgebra.relComp (ComplexAlgebra.singleton X a) (ComplexAlgebra.singleton X b) ↔
        (a, b, c) ∈ X.triples
      exact ⟨fun h ↦ by
          obtain ⟨s, hs, t, ht, hst⟩ := h (ComplexAlgebra.mem_singleton.mpr rfl)
          rw [ComplexAlgebra.mem_singleton.mp hs, ComplexAlgebra.mem_singleton.mp ht] at hst
          exact hst,
        fun htri u hu ↦ (ComplexAlgebra.mem_singleton.mp hu) ▸
          ⟨a, ComplexAlgebra.mem_singleton.mpr rfl,
           b, ComplexAlgebra.mem_singleton.mpr rfl, htri⟩⟩ }

/-- Maddux's structural characterization of atom structures: `X` is Peircean if and only if
`X` is isomorphic to `atomStructureOf A` for some atomic nonassociative relation algebra `A`. -/
theorem AtomStructure.isPeircean_iff_exists_nonAssocRelAlg {α : Type u} (X : AtomStructure α) :
    X.IsPeircean ↔
      ∃ (A : Type u) (_ : BooleanAlgebra A) (_ : NonAssocRelAlg A) (_ : IsAtomic A),
        Nonempty (X.Iso (atomStructureOf A)) := by
  constructor
  · intro hX
    exact ⟨ComplexAlgebra X, inferInstance, ComplexAlgebra.nonAssocRelAlg hX, inferInstance,
      ⟨atomStructureOfComplexAlgebraIso X hX⟩⟩
  · rintro ⟨A, _, _, _, ⟨e⟩⟩
    exact (atomStructureOf_isPeircean A).of_iso e

/-- Complete atomic variant of Maddux's structural characterization of Peircean atom structures. -/
theorem AtomStructure.isPeircean_iff_exists_complete_nonAssocRelAlg {α : Type u}
    (X : AtomStructure α) :
    X.IsPeircean ↔
      ∃ (A : Type u) (_ : CompleteBooleanAlgebra A) (_ : NonAssocRelAlg A) (_ : IsAtomic A),
        Nonempty (X.Iso (atomStructureOf A)) := by
  constructor
  · intro hX
    exact ⟨ComplexAlgebra X, inferInstance, ComplexAlgebra.nonAssocRelAlg hX, inferInstance,
      ⟨atomStructureOfComplexAlgebraIso X hX⟩⟩
  · rintro ⟨A, _, _, _, ⟨e⟩⟩
    exact (atomStructureOf_isPeircean A).of_iso e

end AtomStructures

/-! ### Finite qualitative representation bound `3 * |At(A)|^3` -/

section FiniteQualBound

open scoped RelationAlgebra SetRel

/-- Every finite qualitatively representable `NonAssocRelAlg A` admits a qualitative
representation on a finite base type `V : Type 0` of cardinality at most `3 * |At(A)|^3`
(the sharp bound corresponding to HJK19 Lemma 13). -/
theorem exists_finite_qualRep_card_le {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A] [Finite A]
    (hrep : ∃ (U : Type v) (φ : A → SetRel U U), IsQualRep φ) :
    ∃ (V : Type) (_ : Fintype V) (ψ : A → SetRel V V),
      IsQualRep ψ ∧ Fintype.card V ≤ 3 * (Nat.card {a : A // IsAtom a}) ^ 3 := by
  classical
  -- Step 1: Handle the subsingleton algebra on the empty base.
  by_cases hsub : Subsingleton A
  · refine ⟨Empty, inferInstance, fun _ ↦ ∅, ?_, by simp⟩
    rw [isQualRep_iff]
    refine ⟨⟨fun a b _ ↦ Subsingleton.elim a b, rfl, ?_, ?_, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ rfl⟩, fun a b c ↦ by
        simp [Subsingleton.elim (a ;ᵣ b) c]⟩
    · ext ⟨x, _⟩; exact x.elim
    · ext ⟨x, _⟩; exact x.elim
    · ext ⟨x, _⟩; exact x.elim
  -- Step 2: Collect three witness points per consistent atom triple into a finite base `W`.
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨U, φ, hφ⟩ := hrep
    let _ : Fintype {a : A // IsAtom a} := Fintype.ofFinite _
    let At := {a : A // IsAtom a}
    let T : Finset (At × At × At) :=
      Finset.univ.filter fun t ↦ (t.1.val ;ᵣ t.2.1.val) ⊓ t.2.2.val ≠ ⊥
    have hq2 := (satisfiesQualAtomCond_iff).mp hφ.satisfiesQualAtomCond
    have hwit : ∀ t : At × At × At, t ∈ T →
        ∃ w : U × U × U, (w.1, w.2.2) ∈ φ t.1.val ∧ (w.2.2, w.2.1) ∈ φ t.2.1.val ∧
          (w.1, w.2.1) ∈ φ t.2.2.val := fun t ht ↦ by
      obtain ⟨x, y, z, hxz, hzy, hxy⟩ := (hq2 t.1 t.2.1 t.2.2).mp (Finset.mem_filter.mp ht).2
      exact ⟨(x, y, z), hxz, hzy, hxy⟩
    let pick : At × At × At → Finset U := fun t ↦
      if ht : t ∈ T then
        let w := (hwit t ht).choose
        {w.1, w.2.1, w.2.2}
      else ∅
    let W : Finset U := T.biUnion pick
    let e : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let f : Fin W.card → U := fun i ↦ (e i).val
    have hf_inj : Function.Injective f := fun i j hij ↦ e.injective (Subtype.ext hij)
    let ψ : A → SetRel (Fin W.card) (Fin W.card) := fun a ↦ Prod.map f f ⁻¹' (φ a)
    -- Step 3: Verify that the restriction `ψ` to `Fin W.card` is a herd embedding.
    have hψ_herd : IsHerdMap ψ := by
      refine
        { injective := fun a b hab ↦ ?_
          map_bot := by simp [ψ, hφ.isHerdMap.map_bot]
          map_top := by simp [ψ, hφ.isHerdMap.map_top]
          map_relId := by
            ext ⟨i, j⟩
            simp only [ψ, Set.mem_preimage, Prod.map_apply, hφ.isHerdMap.map_relId, SetRel.mem_id]
            exact hf_inj.eq_iff
          map_sup := fun a b ↦ by ext ⟨i, j⟩; simp [ψ, hφ.isHerdMap.map_sup]
          map_inf := fun a b ↦ by ext ⟨i, j⟩; simp [ψ, hφ.isHerdMap.map_inf]
          map_compl := fun a ↦ by ext ⟨i, j⟩; simp [ψ, hφ.isHerdMap.map_compl]
          map_conv := fun a ↦ by ext ⟨i, j⟩; simp [ψ, hφ.isHerdMap.map_conv] }
      by_contra hne
      have hne_sym : (a ⊓ bᶜ) ⊔ (b ⊓ aᶜ) ≠ ⊥ := by
        intro h0
        have h1 : a ⊓ bᶜ = ⊥ := le_bot_iff.mp (le_sup_left.trans_eq h0)
        have h2 : b ⊓ aᶜ = ⊥ := le_bot_iff.mp (le_sup_right.trans_eq h0)
        exact hne (le_antisymm (disjoint_compl_right_iff.mp (disjoint_iff.mpr h1))
          (disjoint_compl_right_iff.mp (disjoint_iff.mpr h2)))
      obtain ⟨c, hc, hcle⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hne_sym
      have hc_id : (c ;ᵣ c⌣) ⊓ NonAssocRelAlg.relId ≠ ⊥ := by
        rw [ne_eq, ← peirce_right, NonAssocRelAlg.relId_comp, inf_idem]
        exact hc.ne_bot
      obtain ⟨e₀, he₀, he₀_le⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hc_id
      have hc_comp : (e₀ ;ᵣ c) ⊓ c ≠ ⊥ := by
        rw [ne_eq, peirce_right, inf_of_le_right (he₀_le.trans inf_le_left)]
        exact he₀.ne_bot
      let t₀ : At × At × At := (⟨e₀, he₀⟩, ⟨c, hc⟩, ⟨c, hc⟩)
      have ht₀ : t₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_comp⟩
      have hw := (hwit t₀ ht₀).choose_spec
      let w := (hwit t₀ ht₀).choose
      have hw1 : w.1 ∈ W := Finset.mem_biUnion.mpr ⟨t₀, ht₀, by simp [pick, ht₀, w]⟩
      have hw2 : w.2.1 ∈ W := Finset.mem_biUnion.mpr ⟨t₀, ht₀, by simp [pick, ht₀, w]⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨w.1, hw1⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨w.2.1, hw2⟩
      have hfi : f i = w.1 := congrArg Subtype.val hi
      have hfj : f j = w.2.1 := congrArg Subtype.val hj
      have hsep : ∀ {x y : A}, ψ x = ψ y → c ≤ x ⊓ yᶜ → False := fun {x y} hxy hcx ↦ by
        have hx : (w.1, w.2.1) ∈ φ x := hφ.isHerdMap.le_iff.mpr (hcx.trans inf_le_left) hw.2.2
        have hyc : (w.1, w.2.1) ∈ φ yᶜ := hφ.isHerdMap.le_iff.mpr (hcx.trans inf_le_right) hw.2.2
        rw [hφ.isHerdMap.map_compl, Set.mem_compl_iff] at hyc
        have hij : (i, j) ∈ ψ x := by simpa [ψ, f, hfi, hfj] using hx
        rw [hxy] at hij
        exact hyc (by simpa [ψ, f, hfi, hfj] using hij)
      rcases (BooleanAlgebra.isAtom_le_sup_iff hc).mp hcle with hca | hcb
      · exact hsep hab hca
      · exact hsep hab.symm hcb
    -- Step 4: Verify the atom-level qualitative representation condition on `Fin W.card`.
    have hψ_qual : IsQualRep ψ := by
      have hcov : IsAtomCovering ψ := hψ_herd.isAtomCovering_of_finite
      rw [qualRep_iff_atoms_of_wellFoundedLT hψ_herd hcov, satisfiesQualAtomCond_iff]
      intro a b c
      constructor
      · intro hne
        let t : At × At × At := (a, b, c)
        have ht : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hw := (hwit t ht).choose_spec
        let w := (hwit t ht).choose
        have hw1 : w.1 ∈ W := Finset.mem_biUnion.mpr ⟨t, ht, by simp [pick, ht, w]⟩
        have hw21 : w.2.1 ∈ W := Finset.mem_biUnion.mpr ⟨t, ht, by simp [pick, ht, w]⟩
        have hw22 : w.2.2 ∈ W := Finset.mem_biUnion.mpr ⟨t, ht, by simp [pick, ht, w]⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨w.1, hw1⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨w.2.1, hw21⟩
        obtain ⟨k, hk⟩ := e.surjective ⟨w.2.2, hw22⟩
        refine ⟨i, j, k, ?_, ?_, ?_⟩
        · simpa [ψ, f, congrArg Subtype.val hi, congrArg Subtype.val hk] using hw.1
        · simpa [ψ, f, congrArg Subtype.val hk, congrArg Subtype.val hj] using hw.2.1
        · simpa [ψ, f, congrArg Subtype.val hi, congrArg Subtype.val hj] using hw.2.2
      · rintro ⟨i, j, k, hik, hkj, hij⟩
        exact (hq2 a b c).mpr ⟨f i, f j, f k, hik, hkj, hij⟩
    -- Step 5: Bound `W.card ≤ 3 * |At(A)|^3`.
    refine ⟨Fin W.card, inferInstance, ψ, hψ_qual, ?_⟩
    calc Fintype.card (Fin W.card) = W.card := Fintype.card_fin W.card
      _ ≤ ∑ t ∈ T, (pick t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, 3 := Finset.sum_le_sum fun t _ ↦ by
        by_cases ht : t ∈ T
        · simp only [pick, ht, ↓reduceDIte]
          have h1 := Finset.card_insert_le (hwit t ht).choose.1
            {(hwit t ht).choose.2.1, (hwit t ht).choose.2.2}
          have h2 := Finset.card_insert_le (hwit t ht).choose.2.1 {(hwit t ht).choose.2.2}
          simp only [Finset.card_singleton] at h2
          omega
        · simp [pick, ht]
      _ = 3 * T.card := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ 3 * (Nat.card {a : A // IsAtom a}) ^ 3 := by
        rw [Nat.card_eq_fintype_card]
        gcongr
        calc T.card ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = (Fintype.card At) ^ 3 := by simp [Fintype.card_prod, pow_succ, mul_assoc]

end FiniteQualBound

end RelationAlgebra
