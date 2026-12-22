module

public import PaperLib.CategoryTheory.Operad.Basic

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coordinate-Free Species, Operadic Congruences, Quotient Operads, and Syntax Trees

This module develops coordinate-free species (`CategoryTheory.Species`) and `forgetToSpecies`;
operadic congruences (`CategoryTheory.OperadCon`), their explicit `CompleteLattice`, congruence
generation, kernels, and quotient operads (`Operad.quotient`) with their natural universal
bijection; and formal planar syntax trees (`Operad.SyntaxTree`), strict grafting with leaf
bijections (`graft`, `graftLeavesEquiv`), recursive evaluation (`eval`), and the planar-generator
operad (`planarFree`) with `planarFreeHomEquiv`.

## Main declarations

- `CategoryTheory.Species`, `Species.reindexEquiv`, `Species.Hom`, `Species.instCategory`,
  `Species.isoMk`, `Operad.toSpecies`, `Operad.forgetToSpecies`,
  `Operad.instFaithfulForgetToSpecies`.
- `CategoryTheory.OperadCon`, `OperadCon.setoid`, `OperadCon.instPartialOrder`,
  `OperadCon.instCompleteLattice`, `OperadCon.generate`, `OperadCon.ker`.
- `Operad.quotient`, `Operad.quotientMk`, `Operad.quotientMk_app_surjective`,
  `Operad.ker_quotientMk`, `Operad.quotientDesc`, `Operad.quotientHomEquiv`.
- `Operad.SyntaxTree`, `SyntaxTree.corolla`, `SyntaxTree.Leaves`, `SyntaxTree.graft`,
  `SyntaxTree.graftLeavesEquiv`, `SyntaxTree.eval`, `SyntaxTree.eval_graft`, `Operad.planarFree`,
  `Operad.planarFreeCorolla`, `Operad.planarFreeHomEquiv`.
-/

@[expose] public section

namespace CategoryTheory

universe v

/-- A coordinate-free combinatorial species in `Type v`, assigning `Obj I : Type v` to each finite
set `I : Type` with contravariant bijection reindexing satisfying identity and composition laws. -/
structure Species : Type (v + 1) where
  /-- Component type of structures on a finite set `I`. -/
  Obj : (I : Type) → [Finite I] → Type v
  /-- Contravariant reindexing along a bijection `e : I' ≃ I`. -/
  reindex : {I I' : Type} → [Finite I] → [Finite I'] → (I' ≃ I) → Obj I → Obj I'
  /-- Reindexing along the identity bijection is the identity. -/
  reindex_refl : ∀ {I : Type} [Finite I] (s : Obj I), reindex (Equiv.refl I) s = s
  /-- Reindexing along a composite bijection composes contravariantly. -/
  reindex_trans : ∀ {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (s : Obj I₃),
    reindex (e₁.trans e₂) s = reindex e₁ (reindex e₂ s)

attribute [simp, grind =] Species.reindex_refl

namespace Species

/-- Reindexing along `e` followed by `e.symm` recovers the original structure. -/
@[simp, grind =] theorem reindex_symm_reindex (S : Species.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) (s : S.Obj I) : S.reindex e.symm (S.reindex e s) = s := by
  rw [← S.reindex_trans, Equiv.symm_trans_self, S.reindex_refl]

/-- Reindexing along `e.symm` followed by `e` recovers the original structure. -/
@[simp, grind =] theorem reindex_reindex_symm (S : Species.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) (s : S.Obj I') : S.reindex e (S.reindex e.symm s) = s :=
  S.reindex_symm_reindex e.symm s

/-- Contravariant reindexing along `e : I' ≃ I` packaged as an equivalence `S.Obj I ≃ S.Obj I'`. -/
def reindexEquiv (S : Species.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    S.Obj I ≃ S.Obj I' :=
  ⟨S.reindex e, S.reindex e.symm, S.reindex_symm_reindex e, S.reindex_reindex_symm e⟩

/-- Definitional expansion of `Species.reindexEquiv`. -/
lemma reindexEquiv_def (S : Species.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    S.reindexEquiv e =
      ⟨S.reindex e, S.reindex e.symm, S.reindex_symm_reindex e, S.reindex_reindex_symm e⟩ := rfl

/-- Forward application of `Species.reindexEquiv`. -/
@[simp, grind =] lemma reindexEquiv_apply (S : Species.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (s : S.Obj I) : S.reindexEquiv e s = S.reindex e s := rfl

/-- Inverse equivalence of `Species.reindexEquiv e` is `S.reindexEquiv e.symm`. -/
@[simp, grind =] lemma reindexEquiv_symm (S : Species.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) : (S.reindexEquiv e).symm = S.reindexEquiv e.symm := rfl

/-- Reindexing equivalence along `Equiv.refl I` is `Equiv.refl (S.Obj I)`. -/
@[simp, grind =] lemma reindexEquiv_refl (S : Species.{v}) (I : Type) [Finite I] :
    S.reindexEquiv (Equiv.refl I) = Equiv.refl (S.Obj I) := by ext s; simp

/-- Contravariant functoriality of `Species.reindexEquiv` under composition of bijections. -/
theorem reindexEquiv_trans (S : Species.{v}) {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    S.reindexEquiv (e₁.trans e₂) = (S.reindexEquiv e₂).trans (S.reindexEquiv e₁) := by
  ext s; exact S.reindex_trans e₁ e₂ s

/-- Standard `n`-ary structures of `S`, evaluated on `Fin n`. -/
abbrev arity (S : Species.{v}) (n : ℕ) : Type v := S.Obj (Fin n)

/-- Definitional expansion of `Species.arity`. -/
lemma arity_def (S : Species.{v}) (n : ℕ) : S.arity n = S.Obj (Fin n) := rfl

/-- Morphisms of coordinate-free species, natural with respect to all bijection reindexings. -/
@[ext]
structure Hom (S₁ S₂ : Species.{v}) : Type (max 1 v) where
  /-- Component maps across all finite index sets. -/
  app : {I : Type} → [Finite I] → S₁.Obj I → S₂.Obj I
  /-- Equivariance under bijection reindexing. -/
  map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (s : S₁.Obj I),
    app (S₁.reindex e s) = S₂.reindex e (app s)

attribute [simp, grind =] Hom.map_reindex

/-- Category structure on `Species.{v}` with componentwise identity and composition. -/
instance instCategory : Category.{max 1 v} Species.{v} where
  Hom := Hom
  id _ := { app := fun s ↦ s, map_reindex := fun _ _ ↦ rfl }
  comp f g := { app := fun s ↦ g.app (f.app s), map_reindex := fun _ _ ↦ by simp }

/-- Componentwise extensionality for morphisms of species. -/
@[ext] lemma hom_ext {S₁ S₂ : Species.{v}} {f g : S₁ ⟶ S₂}
    (h : ∀ {I : Type} [Finite I] (s : S₁.Obj I), f.app s = g.app s) : f = g :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun s ↦ h s)

/-- Component map of the identity morphism in `Species.{v}`. -/
@[simp, grind =] lemma id_app (S : Species.{v}) {I : Type} [Finite I] (s : S.Obj I) :
    Hom.app (𝟙 S) s = s := rfl

/-- Component map of a composite morphism in `Species.{v}`. -/
@[simp, grind =] lemma comp_app {S₁ S₂ S₃ : Species.{v}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
    {I : Type} [Finite I] (s : S₁.Obj I) : (f ≫ g).app s = g.app (f.app s) := rfl

/-- Two morphisms of species agree as soon as they agree on `Fin n` for all `n : ℕ`. -/
theorem Hom.ext_arity {S₁ S₂ : Species.{v}} {f g : S₁ ⟶ S₂}
    (h : ∀ n : ℕ, f.app (I := Fin n) = g.app (I := Fin n)) : f = g := by
  ext I _ s; let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  calc
    f.app s = S₂.reindex e (f.app (S₁.reindex e.symm s)) := by
      rw [← f.map_reindex, S₁.reindex_reindex_symm]
    _ = S₂.reindex e (g.app (S₁.reindex e.symm s)) := by rw [h (Nat.card I)]
    _ = g.app s := by rw [← g.map_reindex, S₁.reindex_reindex_symm]

/-- Construct `S₁ ≅ S₂` in `Species.{v}` from reindexing-compatible componentwise equivalences. -/
def isoMk {S₁ S₂ : Species.{v}} (e : ∀ {I : Type} [Finite I], S₁.Obj I ≃ S₂.Obj I)
    (map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (s : S₁.Obj I),
      e (S₁.reindex σ s) = S₂.reindex σ (e s)) : S₁ ≅ S₂ where
  hom := { app := fun s ↦ e s, map_reindex := map_reindex }
  inv := { app := fun s ↦ e.symm s, map_reindex := fun σ s ↦ e.injective (by simp [map_reindex]) }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Forward component of `Species.isoMk`. -/
@[simp, grind =] lemma isoMk_hom_app {S₁ S₂ : Species.{v}}
    (e : ∀ {I : Type} [Finite I], S₁.Obj I ≃ S₂.Obj I)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (s : S₁.Obj I),
      e (S₁.reindex σ s) = S₂.reindex σ (e s))
    {I : Type} [Finite I] (s : S₁.Obj I) : (isoMk e hr).hom.app s = e s := rfl

/-- Inverse component of `Species.isoMk`. -/
@[simp, grind =] lemma isoMk_inv_app {S₁ S₂ : Species.{v}}
    (e : ∀ {I : Type} [Finite I], S₁.Obj I ≃ S₂.Obj I)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (s : S₁.Obj I),
      e (S₁.reindex σ s) = S₂.reindex σ (e s))
    {I : Type} [Finite I] (s : S₂.Obj I) : (isoMk e hr).inv.app s = e.symm s := rfl

end Species

namespace Operad

section ForgetToSpecies

/-- Underlying coordinate-free species of a symmetric operad `O`. -/
def toSpecies (O : Operad.{v}) : Species.{v} := ⟨O.Op, O.reindex, O.reindex_refl, O.reindex_trans⟩

/-- Definitional expansion of `Operad.toSpecies`. -/
lemma toSpecies_def (O : Operad.{v}) :
    O.toSpecies = ⟨O.Op, O.reindex, O.reindex_refl, O.reindex_trans⟩ := rfl

/-- Component type of `O.toSpecies` on a finite set `I`. -/
@[simp, grind =] lemma toSpecies_obj (O : Operad.{v}) (I : Type) [Finite I] :
    O.toSpecies.Obj I = O.Op I := rfl

/-- Reindexing action of `O.toSpecies` along a bijection `e`. -/
@[simp, grind =] lemma toSpecies_reindex (O : Operad.{v}) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : O.Op I) : O.toSpecies.reindex e θ = O.reindex e θ := rfl

/-- Forgetful functor `Operad.{v} ⥤ Species.{v}` forgetting units and simultaneous compositions. -/
def forgetToSpecies : Operad.{v} ⥤ Species.{v} where
  obj O := O.toSpecies
  map f := { app := f.app, map_reindex := f.map_reindex }

/-- Definitional expansion of `Operad.forgetToSpecies`. -/
lemma forgetToSpecies_def :
    forgetToSpecies.{v} =
      ⟨toSpecies, fun f ↦ ⟨f.app, f.map_reindex⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Object action of `Operad.forgetToSpecies`. -/
@[simp, grind =] lemma forgetToSpecies_obj (O : Operad.{v}) :
    forgetToSpecies.obj O = O.toSpecies := rfl

/-- Morphism component of `Operad.forgetToSpecies.map f`. -/
@[simp, grind =] lemma forgetToSpecies_map_app {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    {I : Type} [Finite I] (θ : O₁.Op I) : (forgetToSpecies.map f).app θ = f.app θ := rfl

/-- The forgetful functor `Operad.forgetToSpecies : Operad.{v} ⥤ Species.{v}` is faithful. -/
instance instFaithfulForgetToSpecies : (forgetToSpecies.{v}).Faithful where
  map_injective h := hom_ext fun θ ↦ congrArg (fun k ↦ k.app θ) h

/-- The forgetful functor `Operad.forgetToSpecies` reflects isomorphisms. -/
instance instReflectsIsomorphismsForgetToSpecies :
    (forgetToSpecies.{v}).ReflectsIsomorphisms where
  reflects f _ := (isIso_iff_bijective_arity f).mpr fun _ ↦
    ⟨fun x y hxy ↦ by
      have h1 : (inv (forgetToSpecies.map f)).app (f.app x) = x :=
        congrArg (fun k ↦ k.app x) (IsIso.hom_inv_id (forgetToSpecies.map f))
      have h2 : (inv (forgetToSpecies.map f)).app (f.app y) = y :=
        congrArg (fun k ↦ k.app y) (IsIso.hom_inv_id (forgetToSpecies.map f))
      rw [← h1, ← h2, hxy],
     fun y ↦ ⟨(inv (forgetToSpecies.map f)).app y,
      congrArg (fun k ↦ k.app y) (IsIso.inv_hom_id (forgetToSpecies.map f))⟩⟩

end ForgetToSpecies

end Operad

section OperadicCongruence

/-- An operadic congruence on a symmetric operad `O`, assigning an equivalence relation on `O.Op I`
for every finite set `I` closed under bijection reindexing and simultaneous composition. -/
@[ext]
structure OperadCon (O : Operad.{v}) : Type (max 1 v) where
  /-- Component binary relation on `I`-ary operations. -/
  rel : {I : Type} → [Finite I] → O.Op I → O.Op I → Prop
  /-- Equivalence-relation proofs on every finite input set `I`. -/
  iseqv : ∀ (I : Type) [Finite I], _root_.Equivalence (rel (I := I))
  /-- Closure of `rel` under contravariant bijection reindexing. -/
  reindex_rel : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ θ' : O.Op I},
    rel θ θ' → rel (O.reindex e θ) (O.reindex e θ')
  /-- Closure of `rel` under simultaneous operadic composition. -/
  comp_rel : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {θ θ' : O.Op I} {φ φ' : ∀ i, O.Op (J i)},
    rel θ θ' → (∀ i, rel (φ i) (φ' i)) → rel (O.comp θ φ) (O.comp θ' φ')

namespace OperadCon

/-- Extensionality for operadic congruences in terms of levelwise equivalence of relations. -/
@[ext] lemma ext_rel {O : Operad.{v}} {R₁ R₂ : OperadCon O}
    (h : ∀ {I : Type} [Finite I] (x y : O.Op I), R₁.rel x y ↔ R₂.rel x y) : R₁ = R₂ :=
  OperadCon.ext (funext fun _ ↦ funext fun _ ↦ funext fun x ↦ funext fun y ↦ propext (h x y))

/-- Reflexivity of an operadic congruence `R` on `O.Op I`. -/
@[simp] lemma refl {O : Operad.{v}} (R : OperadCon O) {I : Type} [Finite I] (x : O.Op I) :
    R.rel x x := (R.iseqv I).refl x

/-- Symmetry of an operadic congruence `R` on `O.Op I`. -/
lemma symm {O : Operad.{v}} (R : OperadCon O) {I : Type} [Finite I] {x y : O.Op I}
    (h : R.rel x y) : R.rel y x := (R.iseqv I).symm h

/-- Transitivity of an operadic congruence `R` on `O.Op I`. -/
lemma trans {O : Operad.{v}} (R : OperadCon O) {I : Type} [Finite I] {x y z : O.Op I}
    (h₁ : R.rel x y) (h₂ : R.rel y z) : R.rel x z := (R.iseqv I).trans h₁ h₂

/-- Bijection reindexing preserves and reflects an operadic congruence `R`. -/
@[grind =] lemma reindex_rel_iff {O : Operad.{v}} (R : OperadCon O)
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ θ' : O.Op I} :
    R.rel (O.reindex e θ) (O.reindex e θ') ↔ R.rel θ θ' :=
  ⟨fun h ↦ by simpa using R.reindex_rel e.symm h, R.reindex_rel e⟩

/-- The `Setoid` on `O.Op I` induced by an operadic congruence `R`. -/
@[instance_reducible]
def setoid {O : Operad.{v}} (R : OperadCon O) (I : Type) [Finite I] : Setoid (O.Op I) :=
  ⟨R.rel, R.iseqv I⟩

/-- Definitional expansion of `OperadCon.setoid`. -/
lemma setoid_def {O : Operad.{v}} (R : OperadCon O) (I : Type) [Finite I] :
    R.setoid I = ⟨R.rel, R.iseqv I⟩ := rfl

/-- Levelwise inclusion partial order on operadic congruences of `O`. -/
instance instPartialOrder (O : Operad.{v}) : PartialOrder (OperadCon O) where
  le R₁ R₂ := ∀ {I : Type} [Finite I] (x y : O.Op I), R₁.rel x y → R₂.rel x y
  le_refl _ {I} [Finite I] _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ {I} [Finite I] x y h := h₂₃ x y (h₁₂ x y h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_rel fun x y ↦ ⟨h₁₂ x y, h₂₁ x y⟩

/-- Characterization of `R₁ ≤ R₂` by levelwise implication of congruence relations. -/
lemma le_def {O : Operad.{v}} {R₁ R₂ : OperadCon O} :
    R₁ ≤ R₂ ↔ ∀ {I : Type} [Finite I] (x y : O.Op I), R₁.rel x y → R₂.rel x y := Iff.rfl

/-- Infimum of a set of operadic congruences on `O`, given by levelwise intersection. -/
instance instInfSet (O : Operad.{v}) : InfSet (OperadCon O) where
  sInf S :=
    { rel := fun {I} [Finite I] x y ↦ ∀ R ∈ S, R.rel x y
      iseqv := fun _ ↦ ⟨fun x R _ ↦ R.refl x, fun {_ _} h R hR ↦ R.symm (h R hR),
        fun {_ _ _} h₁ h₂ R hR ↦ R.trans (h₁ R hR) (h₂ R hR)⟩
      reindex_rel := fun {I I'} [Finite I] [Finite I'] e {_ _} h R hR ↦ R.reindex_rel e (h R hR)
      comp_rel := fun {I} [Finite I] {J} [∀ i, Finite (J i)] {_ _ _ _} hθ hφ R hR ↦
        R.comp_rel (hθ R hR) (fun i ↦ hφ i R hR) }

/-- Complete lattice structure on `OperadCon O`, constructed explicitly via levelwise infima,
equality as bottom, and the universal relation as top. -/
instance instCompleteLattice (O : Operad.{v}) : CompleteLattice (OperadCon O) where
  sup R₁ R₂ := sInf { T : OperadCon O | R₁ ≤ T ∧ R₂ ≤ T }
  le_sup_left _ _ {I} [Finite I] x y h _ hT := hT.1 x y h
  le_sup_right _ _ {I} [Finite I] x y h _ hT := hT.2 x y h
  sup_le _ _ B h₁ h₂ {I} [Finite I] _ _ h := h B ⟨h₁, h₂⟩
  inf R₁ R₂ :=
    { rel := fun {I} [Finite I] x y ↦ R₁.rel x y ∧ R₂.rel x y
      iseqv := fun _ ↦ ⟨fun x ↦ ⟨R₁.refl x, R₂.refl x⟩, fun h ↦ ⟨R₁.symm h.1, R₂.symm h.2⟩,
        fun h₁ h₂ ↦ ⟨R₁.trans h₁.1 h₂.1, R₂.trans h₁.2 h₂.2⟩⟩
      reindex_rel := fun {I I'} [Finite I] [Finite I'] e {_ _} h ↦
        ⟨R₁.reindex_rel e h.1, R₂.reindex_rel e h.2⟩
      comp_rel := fun {I} [Finite I] {J} [∀ i, Finite (J i)] {_ _ _ _} hθ hφ ↦
        ⟨R₁.comp_rel hθ.1 (fun i ↦ (hφ i).1), R₂.comp_rel hθ.2 (fun i ↦ (hφ i).2)⟩ }
  inf_le_left _ _ {I} [Finite I] _ _ h := h.1
  inf_le_right _ _ {I} [Finite I] _ _ h := h.2
  le_inf _ _ _ h₁ h₂ {I} [Finite I] x y h := ⟨h₁ x y h, h₂ x y h⟩
  sSup S := sInf { T : OperadCon O | ∀ R ∈ S, R ≤ T }
  isLUB_sSup _ :=
    ⟨fun R hR {I} [Finite I] x y h _ hT ↦ hT R hR x y h, fun B hB {I} [Finite I] _ _ h ↦ h B hB⟩
  isGLB_sInf _ :=
    ⟨fun R hR {I} [Finite I] _ _ h ↦ h R hR, fun _ hB {I} [Finite I] x y h _ hR ↦ hB hR x y h⟩
  top :=
    { rel := fun {I} [Finite I] _ _ ↦ True
      iseqv := fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      reindex_rel := fun {I I'} [Finite I] [Finite I'] _ {_ _} _ ↦ trivial
      comp_rel := fun {I} [Finite I] {J} [∀ i, Finite (J i)] {_ _ _ _} _ _ ↦ trivial }
  le_top _ {I} [Finite I] _ _ _ := trivial
  bot :=
    { rel := fun {I} [Finite I] x y ↦ x = y
      iseqv := fun _ ↦ eq_equivalence
      reindex_rel := fun {I I'} [Finite I] [Finite I'] e {_ _} h ↦ congrArg (O.reindex e) h
      comp_rel := fun {I} [Finite I] {J} [∀ i, Finite (J i)] {_ _ _ _} hθ hφ ↦
        hθ ▸ congrArg (O.comp _) (funext hφ) }
  bot_le R {I} [Finite I] x _ h := h ▸ R.refl x

/-- The bottom operadic congruence `⊥` is equality. -/
@[simp, grind =] lemma bot_rel {O : Operad.{v}} {I : Type} [Finite I] (x y : O.Op I) :
    (⊥ : OperadCon O).rel x y ↔ x = y := Iff.rfl

/-- The top operadic congruence `⊤` relates every pair of operations. -/
@[simp] lemma top_rel {O : Operad.{v}} {I : Type} [Finite I] (x y : O.Op I) :
    (⊤ : OperadCon O).rel x y := trivial

/-- Relation of the meet `R₁ ⊓ R₂` of two operadic congruences. -/
@[simp, grind =] lemma inf_rel {O : Operad.{v}} (R₁ R₂ : OperadCon O)
    {I : Type} [Finite I] (x y : O.Op I) :
    (R₁ ⊓ R₂).rel x y ↔ R₁.rel x y ∧ R₂.rel x y := Iff.rfl

/-- Relation of the infimum `sInf S` of a set of operadic congruences. -/
@[grind =] lemma sInf_rel {O : Operad.{v}} (S : Set (OperadCon O))
    {I : Type} [Finite I] (x y : O.Op I) : (sInf S).rel x y ↔ ∀ R ∈ S, R.rel x y := Iff.rfl

/-- Relation of an indexed infimum `⨅ i, f i` of operadic congruences. -/
@[grind =] lemma iInf_rel {O : Operad.{v}} {ι : Sort*} (f : ι → OperadCon O)
    {I : Type} [Finite I] (x y : O.Op I) :
    (⨅ i, f i).rel x y ↔ ∀ i, (f i).rel x y := by simp [iInf, sInf_rel]

/-- The smallest operadic congruence on `O` containing a family of binary relations `r`. -/
def generate {O : Operad.{v}}
    (r : ∀ {I : Type} [Finite I], O.Op I → O.Op I → Prop) : OperadCon O :=
  sInf { R : OperadCon O | ∀ {I : Type} [Finite I] (x y : O.Op I), r x y → R.rel x y }

/-- Definitional expansion of `OperadCon.generate`. -/
lemma generate_def {O : Operad.{v}} (r : ∀ {I : Type} [Finite I], O.Op I → O.Op I → Prop) :
    generate r =
      sInf { R : OperadCon O | ∀ {I : Type} [Finite I] (x y : O.Op I), r x y → R.rel x y } := rfl

/-- Every generating pair `r x y` belongs to `OperadCon.generate r`. -/
theorem le_generate {O : Operad.{v}} {r : ∀ {I : Type} [Finite I], O.Op I → O.Op I → Prop}
    {I : Type} [Finite I] {x y : O.Op I} (h : r x y) : (generate r).rel x y :=
  fun _ hR ↦ hR x y h

/-- `OperadCon.generate r` is below `R` if and only if `R` contains all pairs of `r`. -/
@[grind =] theorem generate_le_iff {O : Operad.{v}}
    {r : ∀ {I : Type} [Finite I], O.Op I → O.Op I → Prop} {R : OperadCon O} :
    generate r ≤ R ↔ ∀ {I : Type} [Finite I] (x y : O.Op I), r x y → R.rel x y :=
  ⟨fun h {I} [Finite I] x y hxy ↦ h x y (le_generate hxy),
   fun h {I} [Finite I] _ _ hgen ↦ hgen R h⟩

/-- The kernel congruence `ker f` of an operad morphism `f : O ⟶ P`. -/
def ker {O P : Operad.{v}} (f : O ⟶ P) : OperadCon O where
  rel {I} [Finite I] x y := f.app x = f.app y
  iseqv _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  reindex_rel {I I'} [Finite I] [Finite I'] e {_ _} h := by rw [f.map_reindex, f.map_reindex, h]
  comp_rel {I} [Finite I] {J} [∀ i, Finite (J i)] {_ _ _ _} hθ hφ := by
    rw [f.map_comp, f.map_comp, hθ, funext hφ]

/-- Definitional expansion of `OperadCon.ker`. -/
lemma ker_def {O P : Operad.{v}} (f : O ⟶ P) :
    ker f = ⟨fun {I} [Finite I] x y ↦ f.app x = f.app y,
      (ker f).iseqv, (ker f).reindex_rel, (ker f).comp_rel⟩ := rfl

/-- Two operations are related by `OperadCon.ker f` iff they have the same image under `f.app`. -/
@[simp, grind =] lemma ker_rel {O P : Operad.{v}} (f : O ⟶ P) {I : Type} [Finite I]
    (x y : O.Op I) : (ker f).rel x y ↔ f.app x = f.app y := Iff.rfl

/-- The kernel congruence of the identity morphism `𝟙 O` is `⊥`. -/
@[simp, grind =] lemma ker_id (O : Operad.{v}) : ker (𝟙 O) = ⊥ := by ext; rfl

/-- Postcomposition enlarges the kernel congruence: `ker f ≤ ker (f ≫ g)`. -/
lemma ker_comp {O P Q : Operad.{v}} (f : O ⟶ P) (g : P ⟶ Q) : ker f ≤ ker (f ≫ g) :=
  fun {I} [Finite I] _ _ h ↦ congrArg g.app h

/-- For any nontrivial carrier `X`, the complete lattice `OperadCon (Operad.typeEnd X)` is
nontrivial. -/
instance instNontrivialOperadConTypeEnd (X : Type v) [Nontrivial X] :
    Nontrivial (OperadCon (Operad.typeEnd X)) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩; obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  have hrel : (⊥ : OperadCon (Operad.typeEnd X)).rel (I := Fin 0) (fun _ ↦ x₀) (fun _ ↦ x₁) := by
    rw [h]; exact trivial
  exact hx (congrFun hrel Fin.elim0)

/-- Induced reindexing map `Quotient (R.setoid I) → Quotient (R.setoid I')` along `e : I' ≃ I`. -/
def quotientReindex {O : Operad.{v}} (R : OperadCon O)
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    Quotient (R.setoid I) → Quotient (R.setoid I') :=
  Quotient.lift (fun θ ↦ Quotient.mk (R.setoid I') (O.reindex e θ))
    fun _ _ h ↦ Quotient.sound (R.reindex_rel e h)

/-- A chosen representative of `R.quotientReindex e q` is `R`-equivalent to `O.reindex e q.out`. -/
lemma quotientReindex_out_rel {O : Operad.{v}} (R : OperadCon O)
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (q : Quotient (R.setoid I)) :
    R.rel (R.quotientReindex e q).out (O.reindex e q.out) := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact @Quotient.mk_out _ (R.setoid I') (O.reindex e q.out)

/-- Composing chosen representatives of quotient classes represents the quotient class of the
composite operation. -/
lemma quotient_mk_comp_out {O : Operad.{v}} (R : OperadCon O) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : O.Op I) (φ : ∀ i, O.Op (J i)) :
    Quotient.mk (R.setoid (Σ i, J i))
      (O.comp (Quotient.mk (R.setoid I) θ).out (fun i ↦ (Quotient.mk (R.setoid (J i)) (φ i)).out)) =
      Quotient.mk (R.setoid (Σ i, J i)) (O.comp θ φ) :=
  Quotient.sound (R.comp_rel (@Quotient.mk_out _ (R.setoid I) θ)
    fun i ↦ @Quotient.mk_out _ (R.setoid (J i)) (φ i))

end OperadCon

end OperadicCongruence

namespace Operad

section Quotient

/-- Quotient symmetric operad `O.quotient R` modulo an operadic congruence `R : OperadCon O`, with
operations `(O.quotient R).Op I = Quotient (R.setoid I)`. -/
noncomputable def quotient {O : Operad.{v}} (R : OperadCon O) : Operad.{v} where
  Op I := Quotient (R.setoid I)
  unit := Quotient.mk (R.setoid PUnit) O.unit
  reindex e := R.quotientReindex e
  comp {I _ J _} qθ qφ :=
    Quotient.mk (R.setoid (Σ i, J i)) (O.comp qθ.out (fun i ↦ (qφ i).out))
  reindex_refl := Quotient.ind fun θ ↦ congrArg (Quotient.mk _) (O.reindex_refl θ)
  reindex_trans e₁ e₂ := Quotient.ind fun θ ↦ congrArg (Quotient.mk _) (O.reindex_trans e₁ e₂ θ)
  unit_comp := Quotient.ind fun φ ↦
    (congrArg (R.quotientReindex _) (R.quotient_mk_comp_out O.unit (fun _ ↦ φ))).trans
      (congrArg (Quotient.mk _) (O.unit_comp φ))
  comp_unit := Quotient.ind fun θ ↦
    (congrArg (R.quotientReindex _) (R.quotient_mk_comp_out θ (fun _ ↦ O.unit))).trans
      (congrArg (Quotient.mk _) (O.comp_unit θ))
  reindex_comp {I I' _ _} σ {J _} qθ qφ :=
    (Quotient.sound (s := R.setoid (Σ i', J (σ i')))
      (R.comp_rel (R.quotientReindex_out_rel σ qθ) fun _ ↦ R.refl _)).trans
      (congrArg (Quotient.mk _) (O.reindex_comp σ qθ.out (fun i ↦ (qφ i).out)))
  comp_reindex {I _ J J' _ _} τ qθ qφ :=
    (Quotient.sound (s := R.setoid (Σ i, J' i))
      (R.comp_rel (R.refl _) fun i ↦ R.quotientReindex_out_rel (τ i) (qφ i))).trans
      (congrArg (Quotient.mk _) (O.comp_reindex τ qθ.out (fun i ↦ (qφ i).out)))
  comp_assoc {I _ J _ K _} qθ qφ qψ := by
    let S₁ := R.setoid (Σ p : Σ i, J i, K p.1 p.2); let S₂ := R.setoid (Σ i, Σ j, K i j)
    have lhs_eq : Quotient.mk S₁
        (O.comp (Quotient.mk (R.setoid (Σ i, J i)) (O.comp qθ.out (fun i ↦ (qφ i).out))).out
          (fun p ↦ (qψ p.1 p.2).out)) =
        Quotient.mk S₁ (O.comp (O.comp qθ.out (fun i ↦ (qφ i).out)) (fun p ↦ (qψ p.1 p.2).out)) :=
      Quotient.sound (R.comp_rel (@Quotient.mk_out _ (R.setoid (Σ i, J i)) _) fun _ ↦ R.refl _)
    have rhs_eq : Quotient.mk S₂
        (O.comp qθ.out (fun i ↦ (Quotient.mk (R.setoid (Σ j, K i j))
          (O.comp (qφ i).out (fun j ↦ (qψ i j).out))).out)) =
        Quotient.mk S₂ (O.comp qθ.out (fun i ↦ O.comp (qφ i).out (fun j ↦ (qψ i j).out))) :=
      Quotient.sound (R.comp_rel (R.refl _) fun i ↦ @Quotient.mk_out _ (R.setoid (Σ j, K i j)) _)
    exact lhs_eq.trans ((congrArg (Quotient.mk S₁)
      (O.comp_assoc qθ.out (fun i ↦ (qφ i).out) (fun i j ↦ (qψ i j).out))).trans
      (congrArg (R.quotientReindex (Equiv.sigmaAssoc K)) rhs_eq.symm))

/-- Operations of `O.quotient R` on a finite set `I` are quotient classes modulo `R.setoid I`. -/
lemma quotient_op {O : Operad.{v}} (R : OperadCon O) (I : Type) [Finite I] :
    (O.quotient R).Op I = Quotient (R.setoid I) := rfl

/-- Unit operation of `O.quotient R` is the quotient class of `O.unit`. -/
@[simp, grind =] lemma quotient_unit {O : Operad.{v}} (R : OperadCon O) :
    (O.quotient R).unit = Quotient.mk (R.setoid PUnit) O.unit := rfl

/-- Reindexing a quotient class in `O.quotient R` applies `O.reindex` to the representative. -/
@[simp, grind =] lemma quotient_reindex_mk {O : Operad.{v}} (R : OperadCon O)
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I) :
    (O.quotient R).reindex e (Quotient.mk (R.setoid I) θ) =
      Quotient.mk (R.setoid I') (O.reindex e θ) := rfl

/-- Composition of quotient classes in `O.quotient R` equals the quotient class of `O.comp`. -/
@[simp] lemma quotient_comp_mk {O : Operad.{v}} (R : OperadCon O) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : O.Op I) (φ : ∀ i, O.Op (J i)) :
    (O.quotient R).comp (Quotient.mk (R.setoid I) θ)
      (fun i ↦ Quotient.mk (R.setoid (J i)) (φ i)) =
      Quotient.mk (R.setoid (Σ i, J i)) (O.comp θ φ) := R.quotient_mk_comp_out θ φ

/-- Canonical projection morphism `O ⟶ O.quotient R`. -/
noncomputable def quotientMk {O : Operad.{v}} (R : OperadCon O) : O ⟶ O.quotient R where
  app {I _} θ := Quotient.mk (R.setoid I) θ
  map_unit := rfl
  map_reindex _ _ := rfl
  map_comp θ φ := (quotient_comp_mk R θ φ).symm

/-- Component map of `O.quotientMk R` sends an operation `θ` to its quotient class. -/
@[simp, grind =] lemma quotientMk_app {O : Operad.{v}} (R : OperadCon O)
    {I : Type} [Finite I] (θ : O.Op I) :
    (O.quotientMk R).app θ = Quotient.mk (R.setoid I) θ := rfl

/-- Each component `(O.quotientMk R).app` of the canonical quotient projection is surjective. -/
theorem quotientMk_app_surjective {O : Operad.{v}} (R : OperadCon O) (I : Type) [Finite I] :
    Function.Surjective ((O.quotientMk R).app (I := I)) := Quotient.exists_rep

/-- Two morphisms out of `O.quotient R` agree if their precompositions with `quotientMk` agree. -/
theorem quotient_hom_ext {O P : Operad.{v}} {R : OperadCon O} {g₁ g₂ : O.quotient R ⟶ P}
    (h : O.quotientMk R ≫ g₁ = O.quotientMk R ≫ g₂) : g₁ = g₂ := by
  ext I _ q; obtain ⟨θ, rfl⟩ := quotientMk_app_surjective R I q; exact congrArg (fun k ↦ k.app θ) h

/-- The canonical quotient projection `O.quotientMk R` is an epimorphism in `Operad.{v}`. -/
instance instEpiQuotientMk {O : Operad.{v}} (R : OperadCon O) : Epi (O.quotientMk R) where
  left_cancellation _ _ := quotient_hom_ext

/-- The kernel congruence of `O.quotientMk R` recovers `R`. -/
@[simp, grind =] theorem ker_quotientMk {O : Operad.{v}} (R : OperadCon O) :
    OperadCon.ker (O.quotientMk R) = R := by ext I _ x y; exact Quotient.eq (r := R.setoid I)

/-- Descend `f : O ⟶ P` satisfying `R ≤ OperadCon.ker f` to `O.quotient R ⟶ P`. -/
noncomputable def quotientDesc {O P : Operad.{v}} (R : OperadCon O) (f : O ⟶ P)
    (hf : R ≤ OperadCon.ker f) : O.quotient R ⟶ P where
  app {I} [Finite I] := Quotient.lift f.app fun x y hxy ↦ hf x y hxy
  map_unit := f.map_unit
  map_reindex e := Quotient.ind fun θ ↦ f.map_reindex e θ
  map_comp {I _ J _} qθ qφ := by
    obtain ⟨θ, rfl⟩ := Quotient.exists_rep qθ
    have hφ : qφ = fun i ↦ Quotient.mk (R.setoid (J i)) (qφ i).out :=
      funext fun i ↦ (Quotient.out_eq (qφ i)).symm
    rw [hφ, quotient_comp_mk]; exact f.map_comp θ (fun i ↦ (qφ i).out)

/-- Evaluating `O.quotientDesc R f hf` on a quotient class recovers `f.app θ`. -/
@[simp, grind =] lemma quotientDesc_app_mk {O P : Operad.{v}} (R : OperadCon O) (f : O ⟶ P)
    (hf : R ≤ OperadCon.ker f) {I : Type} [Finite I] (θ : O.Op I) :
    (O.quotientDesc R f hf).app (Quotient.mk (R.setoid I) θ) = f.app θ := rfl

/-- Precomposing `O.quotientDesc R f hf` with `O.quotientMk R` recovers `f`. -/
@[simp, grind =] lemma quotientMk_comp_quotientDesc {O P : Operad.{v}} (R : OperadCon O)
    (f : O ⟶ P) (hf : R ≤ OperadCon.ker f) :
    O.quotientMk R ≫ O.quotientDesc R f hf = f := by ext; rfl

/-- Universal property of `O.quotient R`: precomposition with `O.quotientMk R` gives an equivalence
`(O.quotient R ⟶ P) ≃ { f : O ⟶ P // R ≤ OperadCon.ker f }`. -/
noncomputable def quotientHomEquiv {O : Operad.{v}} (R : OperadCon O) (P : Operad.{v}) :
    (O.quotient R ⟶ P) ≃ { f : O ⟶ P // R ≤ OperadCon.ker f } where
  toFun g := ⟨O.quotientMk R ≫ g, fun {I} [Finite I] _ _ hxy ↦
    congrArg g.app (Quotient.sound (s := R.setoid I) hxy)⟩
  invFun f := O.quotientDesc R f.val f.property
  left_inv _ := quotient_hom_ext (quotientMk_comp_quotientDesc R _ _)
  right_inv f := Subtype.ext (quotientMk_comp_quotientDesc R f.val f.property)

/-- Definitional expansion of `Operad.quotientHomEquiv`. -/
lemma quotientHomEquiv_def {O : Operad.{v}} (R : OperadCon O) (P : Operad.{v}) :
    O.quotientHomEquiv R P = ⟨(O.quotientHomEquiv R P).toFun, (O.quotientHomEquiv R P).invFun,
      (O.quotientHomEquiv R P).left_inv, (O.quotientHomEquiv R P).right_inv⟩ := rfl

/-- Underlying morphism of `O.quotientHomEquiv R P g` is `O.quotientMk R ≫ g`. -/
@[simp, grind =] lemma quotientHomEquiv_apply_coe {O : Operad.{v}} (R : OperadCon O)
    (P : Operad.{v}) (g : O.quotient R ⟶ P) :
    ((O.quotientHomEquiv R P g : { f : O ⟶ P // R ≤ OperadCon.ker f }) : O ⟶ P) =
      O.quotientMk R ≫ g := rfl

/-- Inverse application of `Operad.quotientHomEquiv`. -/
@[simp, grind =] lemma quotientHomEquiv_symm_apply {O : Operad.{v}} (R : OperadCon O)
    (P : Operad.{v}) (f : { f : O ⟶ P // R ≤ OperadCon.ker f }) :
    (O.quotientHomEquiv R P).symm f = O.quotientDesc R f.val f.property := rfl

/-- Naturality of `Operad.quotientHomEquiv` in the target operad `P` under postcomposition. -/
theorem quotientHomEquiv_naturality {O : Operad.{v}} (R : OperadCon O) {P Q : Operad.{v}}
    (h : P ⟶ Q) (g : O.quotient R ⟶ P) :
    ((O.quotientHomEquiv R Q (g ≫ h) : { f : O ⟶ Q // R ≤ OperadCon.ker f }) : O ⟶ Q) =
      (O.quotientHomEquiv R P g : O ⟶ P) ≫ h :=
  (Category.assoc (O.quotientMk R) g h).symm

/-- Naturality of `Operad.quotientDesc` under postcomposition with `h : P ⟶ Q`. -/
theorem quotientDesc_comp {O P Q : Operad.{v}} (R : OperadCon O) (f : O ⟶ P)
    (hf : R ≤ OperadCon.ker f) (h : P ⟶ Q) :
    O.quotientDesc R f hf ≫ h =
      O.quotientDesc R (f ≫ h) (hf.trans (OperadCon.ker_comp f h)) :=
  quotient_hom_ext (by rw [← Category.assoc, quotientMk_comp_quotientDesc,
    quotientMk_comp_quotientDesc])

end Quotient

section SyntaxTrees

/-- Formal planar operadic syntax trees generated by an `ℕ`-graded family `G : ℕ → Type v`. -/
inductive SyntaxTree (G : ℕ → Type v) : Type v
  /-- The trivial unary leaf tree. -/
  | leaf : SyntaxTree G
  /-- Rooted node labelled by `g : G n` with planar child subtrees `Fin n → SyntaxTree G`. -/
  | node {n : ℕ} (g : G n) (children : Fin n → SyntaxTree G) : SyntaxTree G

namespace SyntaxTree

/-- The `n`-corolla associated to `g : G n`, having `leaf` at every input slot. -/
def corolla {G : ℕ → Type v} {n : ℕ} (g : G n) : SyntaxTree G := .node g (fun _ ↦ .leaf)

/-- Definitional expansion of `SyntaxTree.corolla`. -/
lemma corolla_def {G : ℕ → Type v} {n : ℕ} (g : G n) :
    corolla g = .node g (fun _ ↦ .leaf) := rfl

/-- Finite leaf-interface type of `t : SyntaxTree G`, defined recursively by `PUnit` at `leaf` and
`Σ k : Fin n, (children k).Leaves` at `node g children`. -/
def Leaves {G : ℕ → Type v} : SyntaxTree G → Type
  | .leaf => PUnit
  | .node _ children => Σ k, (children k).Leaves

/-- The leaf interface of `SyntaxTree.leaf` is `PUnit`. -/
@[simp, grind =] lemma leaves_leaf {G : ℕ → Type v} :
    (SyntaxTree.leaf : SyntaxTree G).Leaves = PUnit := rfl

/-- The leaf interface of `SyntaxTree.node g children` is `Σ k : Fin n, (children k).Leaves`. -/
@[simp, grind =] lemma leaves_node {G : ℕ → Type v} {n : ℕ} (g : G n)
    (children : Fin n → SyntaxTree G) :
    (SyntaxTree.node g children).Leaves = (Σ k : Fin n, (children k).Leaves) := rfl

/-- Canonical leaf bijection `Fin n ≃ (corolla g).Leaves` sending `k` to `⟨k, PUnit.unit⟩`. -/
def corollaLeavesEquiv {G : ℕ → Type v} {n : ℕ} (g : G n) : Fin n ≃ (corolla g).Leaves :=
  (Equiv.sigmaPUnit (Fin n)).symm

/-- Definitional expansion of `SyntaxTree.corollaLeavesEquiv`. -/
lemma corollaLeavesEquiv_def {G : ℕ → Type v} {n : ℕ} (g : G n) :
    corollaLeavesEquiv g = (Equiv.sigmaPUnit (Fin n)).symm := rfl

/-- Forward application of `SyntaxTree.corollaLeavesEquiv`. -/
@[simp, grind =] lemma corollaLeavesEquiv_apply {G : ℕ → Type v} {n : ℕ} (g : G n) (k : Fin n) :
    corollaLeavesEquiv g k = ⟨k, (PUnit.unit : SyntaxTree.leaf.Leaves)⟩ := rfl

/-- Inverse application of `SyntaxTree.corollaLeavesEquiv`. -/
@[simp, grind =] lemma corollaLeavesEquiv_symm_apply {G : ℕ → Type v} {n : ℕ} (g : G n)
    (ℓ : (corolla g).Leaves) : (corollaLeavesEquiv g).symm ℓ = ℓ.1 := rfl

/-- Every formal planar syntax tree has a finite leaf interface. -/
instance instFiniteLeaves {G : ℕ → Type v} : (t : SyntaxTree G) → Finite t.Leaves
  | .leaf => inferInstanceAs (Finite PUnit)
  | .node _ children =>
    have : ∀ k, Finite (children k).Leaves := fun k ↦ instFiniteLeaves (children k)
    inferInstanceAs (Finite (Σ k, (children k).Leaves))

/-- Strict simultaneous grafting of `u : (ℓ : t.Leaves) → SyntaxTree G` onto the leaves of `t`. -/
def graft {G : ℕ → Type v} :
    (t : SyntaxTree G) → ((ℓ : t.Leaves) → SyntaxTree G) → SyntaxTree G
  | .leaf, u => u PUnit.unit
  | .node g children, u => .node g (fun k ↦ (children k).graft (fun ℓ ↦ u ⟨k, ℓ⟩))

/-- Left unit law for tree grafting: grafting `u` onto `leaf` returns `u PUnit.unit`. -/
@[simp, grind =] theorem leaf_graft {G : ℕ → Type v}
    (u : (SyntaxTree.leaf : SyntaxTree G).Leaves → SyntaxTree G) :
    (SyntaxTree.leaf : SyntaxTree G).graft u = u PUnit.unit := rfl

/-- Grafting onto a rooted node grafts recursively onto each child subtree. -/
@[simp, grind =] lemma node_graft {G : ℕ → Type v} {n : ℕ} (g : G n)
    (children : Fin n → SyntaxTree G) (u : (SyntaxTree.node g children).Leaves → SyntaxTree G) :
    (SyntaxTree.node g children).graft u =
      .node g (fun k ↦ (children k).graft (fun ℓ ↦ u ⟨k, ℓ⟩)) := rfl

/-- Grafting `u` onto `corolla g` builds the rooted node `node g` with children `u ⟨k, ()⟩`. -/
@[simp, grind =] lemma corolla_graft {G : ℕ → Type v} {n : ℕ} (g : G n)
    (u : (corolla g).Leaves → SyntaxTree G) :
    (corolla g).graft u = .node g (fun k ↦ u ⟨k, PUnit.unit⟩) := rfl

/-- Right unit law for tree grafting: grafting `leaf` onto every leaf of `t` recovers `t`. -/
@[simp, grind =] theorem graft_leaf {G : ℕ → Type v} :
    (t : SyntaxTree G) → t.graft (fun _ ↦ .leaf) = t
  | .leaf => rfl
  | .node g children => congrArg (SyntaxTree.node g) (funext fun k ↦ graft_leaf (children k))

/-- Canonical leaf-interface bijection `(t.graft u).Leaves ≃ Σ ℓ : t.Leaves, (u ℓ).Leaves`. -/
def graftLeavesEquiv {G : ℕ → Type v} :
    (t : SyntaxTree G) → (u : (ℓ : t.Leaves) → SyntaxTree G) →
      (t.graft u).Leaves ≃ Σ ℓ : t.Leaves, (u ℓ).Leaves
  | .leaf, u => (Equiv.uniqueSigma (α := PUnit) (fun ℓ ↦ (u ℓ).Leaves)).symm
  | .node _ children, u =>
    (Equiv.sigmaCongrRight (fun k ↦
      graftLeavesEquiv (children k) (fun ℓ ↦ u ⟨k, ℓ⟩))).trans
      (Equiv.sigmaAssoc (fun k ℓ ↦ (u ⟨k, ℓ⟩).Leaves)).symm

/-- Left-unit leaf-interface coherence: `graftLeavesEquiv` at `leaf` equals the inverse singleton
unitor `(Equiv.uniqueSigma ...).symm`. -/
@[simp, grind =] theorem graftLeavesEquiv_leaf {G : ℕ → Type v}
    (u : (SyntaxTree.leaf : SyntaxTree G).Leaves → SyntaxTree G) :
    SyntaxTree.leaf.graftLeavesEquiv u =
      (Equiv.uniqueSigma (α := PUnit) (fun ℓ ↦ (u ℓ).Leaves)).symm := rfl

/-- Recursive formula for `SyntaxTree.graftLeavesEquiv` on a rooted node. -/
@[simp, grind =] lemma graftLeavesEquiv_node {G : ℕ → Type v} {n : ℕ} (g : G n)
    (children : Fin n → SyntaxTree G) (u : (SyntaxTree.node g children).Leaves → SyntaxTree G) :
    (SyntaxTree.node g children).graftLeavesEquiv u =
      (Equiv.sigmaCongrRight (fun k ↦
        graftLeavesEquiv (children k) (fun ℓ ↦ u ⟨k, ℓ⟩))).trans
        (Equiv.sigmaAssoc (fun k ℓ ↦ (u ⟨k, ℓ⟩).Leaves)).symm := rfl

/-- Strict associativity of syntax-tree grafting along `(t.graftLeavesEquiv u).symm`. -/
theorem graft_assoc {G : ℕ → Type v} :
    (t : SyntaxTree G) → (u : (ℓ : t.Leaves) → SyntaxTree G) →
      (w : (q : (t.graft u).Leaves) → SyntaxTree G) →
      (t.graft u).graft w =
        t.graft (fun ℓ ↦ (u ℓ).graft (fun r ↦ w ((t.graftLeavesEquiv u).symm ⟨ℓ, r⟩)))
  | .leaf, _, _ => rfl
  | .node g children, u, w =>
    congrArg (SyntaxTree.node g) (funext fun k ↦
      graft_assoc (children k) (fun ℓ ↦ u ⟨k, ℓ⟩) (fun q ↦ w ⟨k, q⟩))

private lemma cast_leaves_node {G : ℕ → Type v} {n : ℕ} {g : G n}
    {c₁ c₂ : Fin n → SyntaxTree G} (hc : c₁ = c₂)
    (h : SyntaxTree.node g c₁ = SyntaxTree.node g c₂) (k : Fin n) (q : (c₁ k).Leaves) :
    cast (congrArg Leaves h) (⟨k, q⟩ : (SyntaxTree.node g c₁).Leaves) =
      (⟨k, cast (congrArg Leaves (congrFun hc k)) q⟩ : (SyntaxTree.node g c₂).Leaves) := by
  subst hc; rfl

/-- Elementwise right-unit leaf-interface coherence for `t.graftLeavesEquiv (fun _ ↦ .leaf)`. -/
theorem cast_graft_leaf_leaves {G : ℕ → Type v} :
    (t : SyntaxTree G) → (q : (t.graft (fun _ ↦ .leaf)).Leaves) →
      t.graftLeavesEquiv (fun _ ↦ .leaf) q =
        ⟨cast (congrArg Leaves t.graft_leaf) q, (PUnit.unit : SyntaxTree.leaf.Leaves)⟩
  | .leaf, _ => rfl
  | .node g children, ⟨k, q⟩ => by
    have ih := cast_graft_leaf_leaves (children k) q
    have hc := cast_leaves_node (funext fun k' ↦ (children k').graft_leaf)
      (SyntaxTree.node g children).graft_leaf k q
    exact Sigma.ext ((congrArg (fun z : (children k).Leaves ↦
      (⟨k, z⟩ : (SyntaxTree.node g children).Leaves)) (congrArg Sigma.fst ih)).trans hc.symm)
      (heq_of_eq rfl)

/-- Bundled right-unit leaf-interface coherence: `t.graftLeavesEquiv (fun _ ↦ .leaf)` factors as
`Equiv.cast (congrArg Leaves t.graft_leaf)` followed by `(Equiv.sigmaPUnit t.Leaves).symm`. -/
theorem graftLeavesEquiv_graft_leaf {G : ℕ → Type v} (t : SyntaxTree G) :
    t.graftLeavesEquiv (fun _ ↦ .leaf) =
      (Equiv.cast (congrArg Leaves t.graft_leaf)).trans (Equiv.sigmaPUnit t.Leaves).symm :=
  Equiv.ext (cast_graft_leaf_leaves t)

/-- Associativity coherence for leaf-interface bijections along `t.graft_assoc u w`. -/
theorem cast_graft_assoc_graftLeavesEquiv_symm {G : ℕ → Type v} :
    (t : SyntaxTree G) → (u : (ℓ : t.Leaves) → SyntaxTree G) →
      (w : (q : (t.graft u).Leaves) → SyntaxTree G) →
      (ℓ : t.Leaves) → (r : (u ℓ).Leaves) →
      (s : (w ((t.graftLeavesEquiv u).symm ⟨ℓ, r⟩)).Leaves) →
      cast (congrArg Leaves (t.graft_assoc u w))
        (((t.graft u).graftLeavesEquiv w).symm ⟨(t.graftLeavesEquiv u).symm ⟨ℓ, r⟩, s⟩) =
        (t.graftLeavesEquiv
          (fun ℓ' ↦ (u ℓ').graft (fun r' ↦ w ((t.graftLeavesEquiv u).symm ⟨ℓ', r'⟩)))).symm
          ⟨ℓ, ((u ℓ).graftLeavesEquiv
            (fun r' ↦ w ((t.graftLeavesEquiv u).symm ⟨ℓ, r'⟩))).symm ⟨r, s⟩⟩
  | .leaf, _, _, ⟨⟩, _, _ => rfl
  | .node g children, u, w, ⟨k, ℓ⟩, r, s => by
    let u' : (p : (SyntaxTree.node g children).Leaves) → SyntaxTree G := fun p ↦
      (u p).graft (fun r' ↦ w (((SyntaxTree.node g children).graftLeavesEquiv u).symm ⟨p, r'⟩))
    have hc := cast_leaves_node
      (funext fun k' ↦ (children k').graft_assoc (fun ℓ' ↦ u ⟨k', ℓ'⟩) (fun q ↦ w ⟨k', q⟩))
      ((SyntaxTree.node g children).graft_assoc u w) k
      ((((children k).graft (fun ℓ' ↦ u ⟨k, ℓ'⟩)).graftLeavesEquiv (fun q ↦ w ⟨k, q⟩)).symm
        ⟨((children k).graftLeavesEquiv (fun ℓ' ↦ u ⟨k, ℓ'⟩)).symm ⟨ℓ, r⟩, s⟩)
    exact hc.trans (congrArg
      (fun z : ((children k).graft (fun ℓ' ↦ u' ⟨k, ℓ'⟩)).Leaves ↦
        (⟨k, z⟩ : ((SyntaxTree.node g children).graft u').Leaves))
      (cast_graft_assoc_graftLeavesEquiv_symm
        (children k) (fun ℓ' ↦ u ⟨k, ℓ'⟩) (fun q ↦ w ⟨k, q⟩) ℓ r s))

/-- Composite leaf-interface bijection for simultaneous composition of labelled syntax trees. -/
def compLeavesEquiv {G : ℕ → Type v} {I : Type} {J : I → Type}
    (t : SyntaxTree G) (b : I ≃ t.Leaves) (φ : ∀ i, (u : SyntaxTree G) × (J i ≃ u.Leaves)) :
    (Σ i, J i) ≃ (t.graft (fun ℓ ↦ (φ (b.symm ℓ)).1)).Leaves :=
  (((Equiv.sigmaCongrLeft b.symm).symm.trans
    (Equiv.sigmaCongrRight fun ℓ ↦ (φ (b.symm ℓ)).2)).trans
    (t.graftLeavesEquiv fun ℓ ↦ (φ (b.symm ℓ)).1).symm)

/-- Inverse application of `SyntaxTree.compLeavesEquiv` on a grafted leaf `⟨ℓ, r⟩`. -/
@[simp] lemma compLeavesEquiv_symm_graftLeavesEquiv_symm {G : ℕ → Type v} {I : Type}
    {J : I → Type} (t : SyntaxTree G) (b : I ≃ t.Leaves)
    (φ : ∀ i, (u : SyntaxTree G) × (J i ≃ u.Leaves))
    (ℓ : t.Leaves) (r : ((φ (b.symm ℓ)).1).Leaves) :
    (t.compLeavesEquiv b φ).symm
      ((t.graftLeavesEquiv (fun ℓ' ↦ (φ (b.symm ℓ')).1)).symm ⟨ℓ, r⟩) =
      ⟨b.symm ℓ, ((φ (b.symm ℓ)).2).symm r⟩ := by
  dsimp only [compLeavesEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]
  rw [(t.graftLeavesEquiv (fun ℓ' ↦ (φ (b.symm ℓ')).1)).apply_symm_apply]; rfl

/-- Recursive operadic evaluation of `t : SyntaxTree G` in `P` along `ξ`. -/
def eval {G : ℕ → Type v} {P : Operad.{v}} (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) :
    (t : SyntaxTree G) → P.Op t.Leaves
  | .leaf => P.unit
  | .node g children => P.comp (ξ _ g) (fun k ↦ eval ξ (children k))

/-- Evaluation of `SyntaxTree.leaf` yields the operad unit `P.unit`. -/
@[simp, grind =] lemma eval_leaf {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) : eval ξ (.leaf : SyntaxTree G) = P.unit := rfl

/-- Evaluation of `SyntaxTree.node g children` composes `ξ n g` with child evaluations. -/
@[simp, grind =] lemma eval_node {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) {n : ℕ} (g : G n) (children : Fin n → SyntaxTree G) :
    eval ξ (.node g children) = P.comp (ξ n g) (fun k ↦ eval ξ (children k)) := rfl

/-- Reindexing the evaluation of `corolla g` along `corollaLeavesEquiv g` recovers `ξ n g`. -/
@[simp, grind =] lemma reindex_corollaLeavesEquiv_eval {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) {n : ℕ} (g : G n) :
    P.reindex (corollaLeavesEquiv g) (eval ξ (corolla g)) = ξ n g := P.comp_unit (ξ n g)

/-- Operadic evaluation commutes with tree grafting up to `t.graftLeavesEquiv u`. -/
theorem eval_graft {G : ℕ → Type v} {P : Operad.{v}} (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) :
    (t : SyntaxTree G) → (u : (ℓ : t.Leaves) → SyntaxTree G) →
      eval ξ (t.graft u) =
        P.reindex (t.graftLeavesEquiv u) (P.comp (eval ξ t) (fun ℓ ↦ eval ξ (u ℓ)))
  | .leaf, u => (P.unit_comp (eval ξ (u PUnit.unit))).symm
  | .node g children, u => by
    have ih : (fun k ↦ eval ξ ((children k).graft (fun ℓ ↦ u ⟨k, ℓ⟩))) =
        (fun k ↦ P.reindex ((children k).graftLeavesEquiv (fun ℓ ↦ u ⟨k, ℓ⟩))
          (P.comp (eval ξ (children k)) (fun ℓ ↦ eval ξ (u ⟨k, ℓ⟩)))) :=
      funext fun k ↦ eval_graft ξ (children k) _
    change P.comp (ξ _ g) (fun k ↦ eval ξ ((children k).graft (fun ℓ ↦ u ⟨k, ℓ⟩))) =
      P.reindex ((Equiv.sigmaCongrRight fun k ↦
          (children k).graftLeavesEquiv (fun ℓ ↦ u ⟨k, ℓ⟩)).trans
        (Equiv.sigmaAssoc fun k ℓ ↦ (u ⟨k, ℓ⟩).Leaves).symm)
        (P.comp (P.comp (ξ _ g) (fun k ↦ eval ξ (children k))) (fun p ↦ eval ξ (u p)))
    rw [ih, P.comp_reindex, P.reindex_trans,
      P.comp_assoc (ξ _ g) (fun k ↦ eval ξ (children k)) (fun k ℓ ↦ eval ξ (u ⟨k, ℓ⟩)),
      P.reindex_symm_reindex]

end SyntaxTree

/-- Extensionality for operations `⟨t, b⟩` of `planarFree G` via equality of trees and inverse
leaf bijections along `cast`. -/
lemma planarFreeOp_ext {G : ℕ → Type v} {I : Type}
    {t₁ t₂ : SyntaxTree G} {b₁ : I ≃ t₁.Leaves} {b₂ : I ≃ t₂.Leaves} (ht : t₁ = t₂)
    (hb : ∀ q : t₁.Leaves, b₂.symm (cast (congrArg SyntaxTree.Leaves ht) q) = b₁.symm q) :
    (⟨t₁, b₁⟩ : (t : SyntaxTree G) × (I ≃ t.Leaves)) = ⟨t₂, b₂⟩ := by
  subst ht; exact congrArg (Sigma.mk t₁) (Equiv.symm_bijective.injective (Equiv.ext hb).symm)

/-- Transitivity of `cast` along `congrArg SyntaxTree.Leaves`. -/
lemma cast_leaves_trans {G : ℕ → Type v} {t₁ t₂ t₃ : SyntaxTree G}
    (h₁ : t₁ = t₂) (h₂ : t₂ = t₃) (x : t₁.Leaves) :
    cast (congrArg SyntaxTree.Leaves (h₁.trans h₂)) x =
      cast (congrArg SyntaxTree.Leaves h₂) (cast (congrArg SyntaxTree.Leaves h₁) x) := by
  subst h₁; subst h₂; rfl

/-- Transport lemma comparing grafted leaf coordinates across equal index maps `idx₁ = idx₂`. -/
lemma planarFree_reindex_comp_aux {G : ℕ → Type v} {I : Type} {J : I → Type} (t : SyntaxTree G)
    (φ : ∀ i, (u : SyntaxTree G) × (J i ≃ u.Leaves)) {idx₁ idx₂ : t.Leaves → I} (hidx : idx₁ = idx₂)
    (ht : t.graft (fun ℓ ↦ (φ (idx₁ ℓ)).1) = t.graft (fun ℓ ↦ (φ (idx₂ ℓ)).1))
    (q : (t.graft (fun ℓ ↦ (φ (idx₁ ℓ)).1)).Leaves) :
    (let p := t.graftLeavesEquiv (fun ℓ ↦ (φ (idx₁ ℓ)).1) q;
      (⟨idx₁ p.1, ((φ (idx₁ p.1)).2).symm p.2⟩ : Σ i, J i)) =
    (let p := t.graftLeavesEquiv (fun ℓ ↦ (φ (idx₂ ℓ)).1) (cast (congrArg SyntaxTree.Leaves ht) q);
      (⟨idx₂ p.1, ((φ (idx₂ p.1)).2).symm p.2⟩ : Σ i, J i)) := by subst hidx; rfl

/-- Transport lemma computing the nested inverse leaf bijection in the associativity proof for
`planarFree G`. -/
lemma cast_comp_assoc_aux {G : ℕ → Type v} {I : Type} {J : I → Type} {K : ∀ i, J i → Type}
    (t : SyntaxTree G) (b : I ≃ t.Leaves) (φ : ∀ i, (t : SyntaxTree G) × (J i ≃ t.Leaves))
    (ψ : ∀ i j, (t : SyntaxTree G) × (K i j ≃ t.Leaves))
    {p₁ : (ℓ : t.Leaves) → ((φ (b.symm ℓ)).1).Leaves → Σ i, J i}
    (hp : p₁ = fun ℓ r ↦ ⟨b.symm ℓ, ((φ (b.symm ℓ)).2).symm r⟩)
    (ht₂ : t.graft (fun ℓ ↦ (φ (b.symm ℓ)).1.graft (fun r ↦ (ψ (p₁ ℓ r).1 (p₁ ℓ r).2).1)) =
      t.graft (fun ℓ ↦ (φ (b.symm ℓ)).1.graft
        (fun r ↦ (ψ (b.symm ℓ) (((φ (b.symm ℓ)).2).symm r)).1)))
    (ℓ : t.Leaves) (r : ((φ (b.symm ℓ)).1).Leaves) (s : ((ψ (p₁ ℓ r).1 (p₁ ℓ r).2).1).Leaves) :
    (t.compLeavesEquiv b (fun i ↦ ⟨(φ i).1.graft (fun r' ↦ (ψ i (((φ i).2).symm r')).1),
      (φ i).1.compLeavesEquiv (φ i).2 (ψ i)⟩)).symm
      (cast (congrArg SyntaxTree.Leaves ht₂)
        ((t.graftLeavesEquiv (fun ℓ' ↦
          (φ (b.symm ℓ')).1.graft (fun r' ↦ (ψ (p₁ ℓ' r').1 (p₁ ℓ' r').2).1))).symm
          ⟨ℓ, ((φ (b.symm ℓ)).1.graftLeavesEquiv
            (fun r' ↦ (ψ (p₁ ℓ r').1 (p₁ ℓ r').2).1)).symm ⟨r, s⟩⟩)) =
    ⟨(p₁ ℓ r).1, ⟨(p₁ ℓ r).2, ((ψ (p₁ ℓ r).1 (p₁ ℓ r).2).2).symm s⟩⟩ := by
  subst hp; dsimp only [cast_eq]
  rw [SyntaxTree.compLeavesEquiv_symm_graftLeavesEquiv_symm,
    SyntaxTree.compLeavesEquiv_symm_graftLeavesEquiv_symm]

/-- The planar-generator symmetric operad `planarFree G` on `G : ℕ → Type v`, whose `I`-ary
operations are pairs `⟨t, b⟩` of `t : SyntaxTree G` and `b : I ≃ t.Leaves`. -/
def planarFree (G : ℕ → Type v) : Operad.{v} where
  Op I := (t : SyntaxTree G) × (I ≃ t.Leaves)
  unit := ⟨.leaf, Equiv.refl _⟩
  reindex e θ := ⟨θ.1, e.trans θ.2⟩
  comp θ φ := ⟨θ.1.graft (fun ℓ ↦ (φ (θ.2.symm ℓ)).1), θ.1.compLeavesEquiv θ.2 φ⟩
  reindex_refl _ := planarFreeOp_ext rfl fun _ ↦ rfl
  reindex_trans _ _ _ := planarFreeOp_ext rfl fun _ ↦ rfl
  unit_comp _ := planarFreeOp_ext rfl fun _ ↦ rfl
  comp_unit θ := planarFreeOp_ext θ.1.graft_leaf fun q ↦ by
    change θ.2.symm (cast (congrArg SyntaxTree.Leaves θ.1.graft_leaf) q) =
      (Equiv.sigmaPUnit _) (Equiv.sigmaCongrLeft θ.2.symm
        ((Equiv.sigmaCongrRight fun _ ↦ Equiv.refl SyntaxTree.leaf.Leaves).symm
          (θ.1.graftLeavesEquiv (fun _ ↦ .leaf) q)))
    rw [θ.1.cast_graft_leaf_leaves q]; rfl
  comp_reindex _ _ _ := planarFreeOp_ext rfl fun _ ↦ rfl
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦ by
    have hidx : (fun ℓ ↦ σ (σ.symm (θ.2.symm ℓ))) = (fun ℓ ↦ θ.2.symm ℓ) :=
      funext fun ℓ ↦ σ.apply_symm_apply _
    let ht := congrArg (fun idx ↦ θ.1.graft (fun ℓ ↦ (φ (idx ℓ)).1)) hidx
    refine planarFreeOp_ext ht fun q ↦ (Equiv.sigmaCongrLeft σ).injective ?_
    change Equiv.sigmaCongrLeft σ ((Equiv.sigmaCongrLeft σ).symm _) = _
    rw [Equiv.apply_symm_apply]; exact (planarFree_reindex_comp_aux θ.1 φ hidx ht q).symm
  comp_assoc {I _ J _ K _} θ φ ψ := by
    let u : (ℓ : θ.1.Leaves) → SyntaxTree G := fun ℓ ↦ (φ (θ.2.symm ℓ)).1
    let c₁ := θ.1.compLeavesEquiv θ.2 φ
    let w : (q : (θ.1.graft u).Leaves) → SyntaxTree G := fun q ↦ (ψ (c₁.symm q).1 (c₁.symm q).2).1
    let p₁ : (ℓ : θ.1.Leaves) → (u ℓ).Leaves → Σ i, J i :=
      fun ℓ r ↦ c₁.symm ((θ.1.graftLeavesEquiv u).symm ⟨ℓ, r⟩)
    have hp : p₁ = fun ℓ r ↦ ⟨θ.2.symm ℓ, ((φ (θ.2.symm ℓ)).2).symm r⟩ := funext fun ℓ ↦
      funext fun r ↦ SyntaxTree.compLeavesEquiv_symm_graftLeavesEquiv_symm θ.1 θ.2 φ ℓ r
    let ht₁ := θ.1.graft_assoc u w
    let ht₂ : θ.1.graft (fun ℓ ↦ (u ℓ).graft (fun r ↦ (ψ (p₁ ℓ r).1 (p₁ ℓ r).2).1)) =
        θ.1.graft (fun ℓ ↦ (u ℓ).graft
          (fun r ↦ (ψ (θ.2.symm ℓ) (((φ (θ.2.symm ℓ)).2).symm r)).1)) :=
      congrArg (fun p : (ℓ : θ.1.Leaves) → (u ℓ).Leaves → Σ i, J i ↦
        θ.1.graft (fun ℓ ↦ (u ℓ).graft (fun r ↦ (ψ (p ℓ r).1 (p ℓ r).2).1))) hp
    let c₂ : (Σ i, Σ j, K i j) ≃
        (θ.1.graft (fun ℓ ↦ (u ℓ).graft
          (fun r ↦ (ψ (θ.2.symm ℓ) (((φ (θ.2.symm ℓ)).2).symm r)).1))).Leaves :=
      θ.1.compLeavesEquiv θ.2 (fun i ↦
        ⟨(φ i).1.graft (fun r ↦ (ψ i (((φ i).2).symm r)).1), (φ i).1.compLeavesEquiv (φ i).2 (ψ i)⟩)
    refine planarFreeOp_ext (ht₁.trans ht₂) fun z ↦ (Equiv.sigmaAssoc K).injective ?_
    change c₂.symm (cast (congrArg SyntaxTree.Leaves (ht₁.trans ht₂)) z) =
      Equiv.sigmaAssoc K (((θ.1.graft u).compLeavesEquiv c₁ (fun p ↦ ψ p.1 p.2)).symm z)
    obtain ⟨⟨q, s⟩, rfl⟩ := ((θ.1.graft u).graftLeavesEquiv w).symm.surjective z
    obtain ⟨⟨ℓ, r⟩, rfl⟩ := (θ.1.graftLeavesEquiv u).symm.surjective q
    refine (congrArg c₂.symm ((cast_leaves_trans ht₁ ht₂ _).trans
      (congrArg (cast (congrArg SyntaxTree.Leaves ht₂))
        (θ.1.cast_graft_assoc_graftLeavesEquiv_symm u w ℓ r s)))).trans
      ((cast_comp_assoc_aux θ.1 θ.2 φ ψ hp ht₂ ℓ r s).trans (congrArg (Equiv.sigmaAssoc K)
        (SyntaxTree.compLeavesEquiv_symm_graftLeavesEquiv_symm (θ.1.graft u) c₁
          (fun p ↦ ψ p.1 p.2) ((θ.1.graftLeavesEquiv u).symm ⟨ℓ, r⟩) s).symm))

/-- Operations of `planarFree G` on a finite set `I` are leaf-labelled syntax trees. -/
lemma planarFree_op (G : ℕ → Type v) (I : Type) [Finite I] :
    (planarFree G).Op I = ((t : SyntaxTree G) × (I ≃ t.Leaves)) := rfl

/-- Construct an `I`-ary operation of `planarFree G` from `t` and `b : I ≃ t.Leaves`. -/
def planarFreeMk {G : ℕ → Type v} {I : Type} [Finite I] (t : SyntaxTree G) (b : I ≃ t.Leaves) :
    (planarFree G).Op I := ⟨t, b⟩

/-- Unit operation of `planarFree G` is the leaf tree with the identity bijection. -/
@[simp, grind =] lemma planarFree_unit (G : ℕ → Type v) :
    (planarFree G).unit = ⟨.leaf, Equiv.refl _⟩ := rfl

/-- Reindexing in `planarFree G` precomposes the leaf bijection with `e`. -/
@[simp, grind =] lemma planarFree_reindex (G : ℕ → Type v) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (planarFree G).Op I) : (planarFree G).reindex e θ = ⟨θ.1, e.trans θ.2⟩ := rfl

/-- Simultaneous composition in `planarFree G` grafts syntax trees and composes leaf bijections. -/
@[simp, grind =] lemma planarFree_comp (G : ℕ → Type v) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : (planarFree G).Op I)
    (φ : ∀ i, (planarFree G).Op (J i)) :
    (planarFree G).comp θ φ =
      ⟨θ.1.graft (fun ℓ ↦ (φ (θ.2.symm ℓ)).1), θ.1.compLeavesEquiv θ.2 φ⟩ := rfl

/-- Canonical `n`-ary corolla operation in `(planarFree G).Op (Fin n)` associated to `g : G n`. -/
def planarFreeCorolla {G : ℕ → Type v} {n : ℕ} (g : G n) : (planarFree G).Op (Fin n) :=
  ⟨SyntaxTree.corolla g, SyntaxTree.corollaLeavesEquiv g⟩

/-- Definitional expansion of `Operad.planarFreeCorolla`. -/
lemma planarFreeCorolla_def {G : ℕ → Type v} {n : ℕ} (g : G n) :
    planarFreeCorolla g = ⟨SyntaxTree.corolla g, SyntaxTree.corollaLeavesEquiv g⟩ := rfl

/-- Underlying syntax tree of `planarFreeCorolla g` is `SyntaxTree.corolla g`. -/
@[simp, grind =] lemma planarFreeCorolla_fst {G : ℕ → Type v} {n : ℕ} (g : G n) :
    (planarFreeCorolla g).1 = SyntaxTree.corolla g := rfl

/-- Underlying leaf bijection of `planarFreeCorolla g` is `SyntaxTree.corollaLeavesEquiv g`. -/
@[simp, grind =] lemma planarFreeCorolla_snd {G : ℕ → Type v} {n : ℕ} (g : G n) :
    (planarFreeCorolla g).2 = SyntaxTree.corollaLeavesEquiv g := rfl

/-- Inductive decomposition of `planarFreeMk (.node g children) (Equiv.refl _)` via
`planarFreeCorolla g`. -/
theorem planarFree_comp_corolla {G : ℕ → Type v} {n : ℕ} (g : G n)
    (children : Fin n → SyntaxTree G) :
    (planarFree G).comp (planarFreeCorolla g)
        (fun k ↦ planarFreeMk (children k) (Equiv.refl (children k).Leaves)) =
      planarFreeMk (.node g children) (Equiv.refl (SyntaxTree.node g children).Leaves) :=
  planarFreeOp_ext rfl fun _ ↦ rfl

/-- Compatibility of `SyntaxTree.eval ξ` with simultaneous composition in `planarFree G`. -/
lemma eval_planarFree_comp {G : ℕ → Type v} {P : Operad.{v}} (ξ : ∀ n : ℕ, G n → P.Op (Fin n))
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)] (t : SyntaxTree G) (b : I ≃ t.Leaves)
    (φ : ∀ i, (u : SyntaxTree G) × (J i ≃ u.Leaves)) :
    P.reindex (t.compLeavesEquiv b φ) (SyntaxTree.eval ξ (t.graft (fun ℓ ↦ (φ (b.symm ℓ)).1))) =
      P.comp (P.reindex b (SyntaxTree.eval ξ t))
        (fun i ↦ P.reindex (φ i).2 (SyntaxTree.eval ξ (φ i).1)) := by
  have houter := congrArg (P.reindex (Equiv.sigmaCongrLeft b.symm).symm)
    (P.reindex_comp b.symm (P.reindex b (SyntaxTree.eval ξ t))
      (fun i ↦ P.reindex (φ i).2 (SyntaxTree.eval ξ (φ i).1)))
  rw [P.reindex_symm_reindex, P.reindex_symm_reindex] at houter
  dsimp only [SyntaxTree.compLeavesEquiv]; rw [SyntaxTree.eval_graft, ← P.reindex_trans]
  simp only [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [P.reindex_trans, ← P.comp_reindex, houter]

/-- Universal operad morphism `planarFree G ⟶ P` extending `ξ : ∀ n : ℕ, G n → P.Op (Fin n)`. -/
def planarFreeLift {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) : planarFree G ⟶ P where
  app θ := P.reindex θ.2 (SyntaxTree.eval ξ θ.1)
  map_unit := P.reindex_refl P.unit
  map_reindex e θ := P.reindex_trans e θ.2 (SyntaxTree.eval ξ θ.1)
  map_comp θ φ := eval_planarFree_comp ξ θ.1 θ.2 φ

/-- Component evaluation of `planarFreeLift ξ` on `planarFreeMk t b`. -/
@[simp, grind =] lemma planarFreeLift_app {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) {I : Type} [Finite I]
    (t : SyntaxTree G) (b : I ≃ t.Leaves) :
    (planarFreeLift ξ).app (planarFreeMk t b) = P.reindex b (SyntaxTree.eval ξ t) := rfl

/-- Evaluating `planarFreeLift ξ` on `planarFreeCorolla g` recovers `ξ n g`. -/
@[simp, grind =] lemma planarFreeLift_app_corolla {G : ℕ → Type v} {P : Operad.{v}}
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) {n : ℕ} (g : G n) :
    (planarFreeLift ξ).app (planarFreeCorolla g) = ξ n g :=
  SyntaxTree.reindex_corollaLeavesEquiv_eval ξ g

private lemma hom_app_planarFreeMk_refl {G : ℕ → Type v} {P : Operad.{v}}
    (f : planarFree G ⟶ P) :
    (t : SyntaxTree G) →
      f.app (planarFreeMk t (Equiv.refl t.Leaves)) =
        SyntaxTree.eval (fun _ g ↦ f.app (planarFreeCorolla g)) t
  | .leaf => f.map_unit
  | .node g children =>
    (congrArg (f.app (I := Σ k, (children k).Leaves))
      (planarFree_comp_corolla g children)).symm.trans
      ((f.map_comp (planarFreeCorolla g)
        (fun k ↦ planarFreeMk (children k) (Equiv.refl (children k).Leaves))).trans
        (congrArg (P.comp (f.app (planarFreeCorolla g)))
          (funext fun k ↦ hom_app_planarFreeMk_refl f (children k))))

/-- Two operad morphisms out of `planarFree G` agree if they agree on `planarFreeCorolla g`. -/
theorem planarFree_hom_ext {G : ℕ → Type v} {P : Operad.{v}} {f₁ f₂ : planarFree G ⟶ P}
    (h : ∀ (n : ℕ) (g : G n), f₁.app (planarFreeCorolla g) = f₂.app (planarFreeCorolla g)) :
    f₁ = f₂ := by
  ext I _ ⟨t, b⟩
  have hb : (⟨t, b⟩ : (planarFree G).Op I) =
      (planarFree G).reindex b (planarFreeMk t (Equiv.refl t.Leaves)) :=
    planarFreeOp_ext rfl fun _ ↦ rfl
  rw [hb, f₁.map_reindex, f₂.map_reindex, hom_app_planarFreeMk_refl, hom_app_planarFreeMk_refl]
  have hfn : (fun (m : ℕ) (g : G m) ↦ f₁.app (planarFreeCorolla g)) =
      (fun (m : ℕ) (g : G m) ↦ f₂.app (planarFreeCorolla g)) :=
    funext fun m ↦ funext fun g ↦ h m g
  rw [hfn]

/-- Universal property of `planarFree G`: operad morphisms `planarFree G ⟶ P` correspond
bijectively to `ℕ`-graded generator assignments `∀ n : ℕ, G n → P.Op (Fin n)`. -/
def planarFreeHomEquiv (G : ℕ → Type v) (P : Operad.{v}) :
    (planarFree G ⟶ P) ≃ (∀ n : ℕ, G n → P.Op (Fin n)) where
  toFun f _ g := f.app (planarFreeCorolla g)
  invFun := planarFreeLift
  left_inv _ := planarFree_hom_ext fun _ _ ↦ planarFreeLift_app_corolla _ _
  right_inv ξ := funext fun _ ↦ funext fun g ↦ planarFreeLift_app_corolla ξ g

/-- Definitional expansion of `Operad.planarFreeHomEquiv`. -/
lemma planarFreeHomEquiv_def (G : ℕ → Type v) (P : Operad.{v}) :
    planarFreeHomEquiv G P =
      ⟨(planarFreeHomEquiv G P).toFun, planarFreeLift,
        (planarFreeHomEquiv G P).left_inv, (planarFreeHomEquiv G P).right_inv⟩ := rfl

/-- Forward application of `Operad.planarFreeHomEquiv`. -/
@[simp, grind =] lemma planarFreeHomEquiv_apply (G : ℕ → Type v) (P : Operad.{v})
    (f : planarFree G ⟶ P) (n : ℕ) (g : G n) :
    planarFreeHomEquiv G P f n g = f.app (planarFreeCorolla g) := rfl

/-- Inverse application of `Operad.planarFreeHomEquiv`. -/
@[simp, grind =] lemma planarFreeHomEquiv_symm_apply (G : ℕ → Type v) (P : Operad.{v})
    (ξ : ∀ n : ℕ, G n → P.Op (Fin n)) :
    (planarFreeHomEquiv G P).symm ξ = planarFreeLift ξ := rfl

/-- Naturality of `Operad.planarFreeHomEquiv` in the target operad `P` under postcomposition. -/
theorem planarFreeHomEquiv_naturality (G : ℕ → Type v) {P Q : Operad.{v}}
    (h : P ⟶ Q) (f : planarFree G ⟶ P) (n : ℕ) (g : G n) :
    planarFreeHomEquiv G Q (f ≫ h) n g = h.app (planarFreeHomEquiv G P f n g) := rfl

end SyntaxTrees

end Operad

end CategoryTheory

