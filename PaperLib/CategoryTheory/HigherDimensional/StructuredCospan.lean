/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherCategory.HigherDimensional.PseudoDoubleCategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Baez–Courser Structured Cospans and Their Double Categories

Building on `PaperLib.CategoryTheory.HigherCategory.HigherDimensional.PseudoDoubleCategory`, this
module constructs Baez–Courser structured cospans `L(a) ⟶ x ⟵ L(b)` associated to a functor
`L : A ⥤ X` and their pseudo, symmetric monoidal, and strict double categories under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Structured cospans and squares**:
   `PaperLib.CategoryTheory.StructuredCospan L a b` models a diagram `L.obj a ⟶ apex ⟵ L.obj b`
   in `X` for a functor `L : A ⥤ X`, with commutative double-cospan squares
   `PaperLib.CategoryTheory.StructuredCospan.Sq`, apex isomorphisms
   `PaperLib.CategoryTheory.StructuredCospan.ApexIso`, horizontal units
   `PaperLib.CategoryTheory.StructuredCospan.hId`, and pushout horizontal composition
   `PaperLib.CategoryTheory.StructuredCospan.hComp` when `[Limits.HasPushouts X]`.
2. **Pseudo and symmetric monoidal double categories `ℂsp(L)`**:
   `PaperLib.CategoryTheory.StructuredCospanDouble L` equips `A` with a `PseudoDoubleCategory`
   structure when `[Limits.HasPushouts X]`, and a full `SymmetricMonoidalDoubleCategory` structure
   (including vertical symmetric monoidal coherence, invertible/natural/coherent comparison squares,
   and Shulman's double-functor coherence laws) when
   `[Limits.HasFiniteColimits A] [Limits.HasFiniteColimits X] [Limits.PreservesFiniteColimits L]`
   (in particular, whenever `[L.IsLeftAdjoint]`, and concretely on `Type u`).
3. **Isomorphism-class strict double category `ℂsp_iso(L)`**:
   `PaperLib.CategoryTheory.StructuredCospanIsoDouble L` quotients structured cospans by apex
   isomorphism to form a strict double category
   (`PaperLib.CategoryTheory.StructuredCospanIsoDouble.instStrictDoubleCategory`).

## Main definitions

- `PaperLib.CategoryTheory.StructuredCospan`,
  `PaperLib.CategoryTheory.StructuredCospan.hId`,
  `PaperLib.CategoryTheory.StructuredCospan.hComp`,
  `PaperLib.CategoryTheory.StructuredCospan.Sq`,
  `PaperLib.CategoryTheory.StructuredCospan.ApexIso`:
  structured cospans, horizontal units and pushout composition, commutative-cospan squares, and
  apex isomorphisms.
- `PaperLib.CategoryTheory.StructuredCospanDouble`,
  `PaperLib.CategoryTheory.StructuredCospanDouble.instPseudoDoubleCategory`,
  `PaperLib.CategoryTheory.StructuredCospanDouble.apexIsoEquivGlobularHorIso`,
  `PaperLib.CategoryTheory.StructuredCospanDouble.instSymmetricMonoidalDoubleCategory`,
  `PaperLib.CategoryTheory.StructuredCospanDouble.symmetricMonoidalOfIsLeftAdjoint`:
  the pseudo and symmetric monoidal double categories of structured cospans.
- `PaperLib.CategoryTheory.IsoStructuredCospan`,
  `PaperLib.CategoryTheory.StructuredCospanIsoDouble`,
  `PaperLib.CategoryTheory.StructuredCospanIsoDouble.instStrictDoubleCategory`:
  apex-isomorphism classes of structured cospans and their strict double category.
- `PaperLib.CategoryTheory.TypeStructuredCospanDouble`,
  `PaperLib.CategoryTheory.instSymmetricMonoidalTypeStructuredCospanDouble`:
  concrete symmetric monoidal double category of structured cospans of types.

## References

* J. C. Baez and K. Courser, *Structured cospans*, Theory and Applications of Categories **35**
  (2020), no. 48, 1771–1822, DOI: 10.48550/arxiv.1911.04630.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, DOI: 10.70930/tac/2m83wy59.
* Adittya Chaudhuri, Ralf Köhl, Olaf Wolkenhauer, *A mathematical framework to study organising
  principles in graphical representations of biochemical processes*, arXiv:2410.18024 (2026)
  (source licensed under CC BY 4.0).

## Tags

structured cospan, double category, symmetric monoidal double category, pushout
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe w v₁ v₂ u u₁ u₂

attribute [local simp]
  pushout.inl_desc pushout.inl_desc_assoc
  pushout.inr_desc pushout.inr_desc_assoc
  coprod.inl_desc coprod.inl_desc_assoc
  coprod.inr_desc coprod.inr_desc_assoc
  map_inl_inv_coprodComparison map_inl_inv_coprodComparison_assoc
  map_inr_inv_coprodComparison map_inr_inv_coprodComparison_assoc

/-! ### Baez–Courser structured cospans -/

section StructuredCospan

variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]

/-- An `L`-structured cospan from `a : A` to `b : A` for a functor `L : A ⥤ X` is a cospan diagram
`L.obj a ⟶ apex ⟵ L.obj b` in `X` with apex `apex : X`, left (input) leg `inl`, and right (output)
leg `inr`. -/
structure StructuredCospan (L : A ⥤ X) (a b : A) where
  /-- Apex object in the ambient category `X`. -/
  apex : X
  /-- Left (input) leg `L(a) ⟶ apex` in `X`. -/
  inl : L.obj a ⟶ apex
  /-- Right (output) leg `L(b) ⟶ apex` in `X`. -/
  inr : L.obj b ⟶ apex

namespace StructuredCospan

variable {L : A ⥤ X}

/-- Horizontal unit structured cospan `L(a) ⟶ L(a) ⟵ L(a)` with identity legs. -/
@[simps]
abbrev hId (L : A ⥤ X) (a : A) : StructuredCospan L a a where
  apex := L.obj a
  inl := 𝟙 (L.obj a)
  inr := 𝟙 (L.obj a)

/-- Horizontal composition `M.hComp N` of structured cospans `M : StructuredCospan L a b` and
`N : StructuredCospan L b c` via the pushout `pushout M.inr N.inl` in `X`. -/
@[simps]
noncomputable abbrev hComp [HasPushouts X] {a b c : A}
    (M : StructuredCospan L a b) (N : StructuredCospan L b c) : StructuredCospan L a c where
  apex := pushout M.inr N.inl
  inl := M.inl ≫ pushout.inl M.inr N.inl
  inr := N.inr ≫ pushout.inr M.inr N.inl

/-- A square `Sq M u v M'` between structured cospans `M : StructuredCospan L a b` and
`M' : StructuredCospan L a' b'` over vertical morphisms `u : a ⟶ a'` and `v : b ⟶ b'` in `A` is an
apex morphism `hom : M.apex ⟶ M'.apex` in `X` making both the left and right cospan squares
commute. -/
@[ext]
structure Sq {a b a' b' : A} (M : StructuredCospan L a b) (u : a ⟶ a') (v : b ⟶ b')
    (M' : StructuredCospan L a' b') where
  /-- Apex morphism `M.apex ⟶ M'.apex` in `X`. -/
  hom : M.apex ⟶ M'.apex
  /-- Commutativity of the left cospan square `M.inl ≫ hom = L.map u ≫ M'.inl`. -/
  w_inl : M.inl ≫ hom = L.map u ≫ M'.inl := by cat_disch
  /-- Commutativity of the right cospan square `M.inr ≫ hom = L.map v ≫ M'.inr`. -/
  w_inr : M.inr ≫ hom = L.map v ≫ M'.inr := by cat_disch

attribute [reassoc (attr := simp)] Sq.w_inl Sq.w_inr

namespace Sq

/-- Two structured-cospan squares sharing the same top and bottom structured cospans `M` and `M'`
over equal vertical morphisms `u₁ = u₂` and `v₁ = v₂` are heterogeneously equal whenever their
underlying apex morphisms `M.apex ⟶ M'.apex` are equal. -/
lemma heq_of_hom_eq {a b a' b' : A} {M : StructuredCospan L a b}
    {M' : StructuredCospan L a' b'} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (α : Sq M u₁ v₁ M') (β : Sq M u₂ v₂ M') (h : α.hom = β.hom) :
    HEq α β := by
  subst hu hv
  exact heq_of_eq (Sq.ext h)

/-- Vertical identity square on a structured cospan `M : StructuredCospan L a b`. -/
@[expose, simps]
def vId {a b : A} (M : StructuredCospan L a b) : Sq M (𝟙 a) (𝟙 b) M where
  hom := 𝟙 M.apex

/-- Vertical composition of structured-cospan squares. -/
@[expose, simps]
def vComp {a b a' b' a'' b'' : A}
    {M : StructuredCospan L a b} {M' : StructuredCospan L a' b'} {M'' : StructuredCospan L a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (α : Sq M u v M') (β : Sq M' u' v' M'') : Sq M (u ≫ u') (v ≫ v') M'' where
  hom := α.hom ≫ β.hom
  w_inl := by simp
  w_inr := by simp

/-- Horizontal identity square `U_u` on a vertical morphism `u : a ⟶ a'`. -/
@[expose, simps]
def hId (L : A ⥤ X) {a a' : A} (u : a ⟶ a') :
    Sq (StructuredCospan.hId L a) u u (StructuredCospan.hId L a') where
  hom := L.map u
  w_inl := by simp
  w_inr := by simp

/-- Horizontal composition `α.hComp γ` of structured-cospan squares sharing a middle vertical
morphism `v : b ⟶ b'`, induced by the universal property of `pushout M.inr N.inl`. -/
@[expose, simps]
noncomputable def hComp [HasPushouts X] {a b c a' b' c' : A}
    {M : StructuredCospan L a b} {N : StructuredCospan L b c}
    {M' : StructuredCospan L a' b'} {N' : StructuredCospan L b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    (α : Sq M u v M') (γ : Sq N v w N') :
    Sq (M.hComp N) u w (M'.hComp N') where
  hom := (pushout.desc
    (α.hom ≫ pushout.inl M'.inr N'.inl)
    (γ.hom ≫ pushout.inr M'.inr N'.inl)
    (by rw [w_inr_assoc, pushout.condition, ← Category.assoc, ← γ.w_inl, Category.assoc]) :
      pushout M.inr N.inl ⟶ pushout M'.inr N'.inl)
  w_inl := by simp
  w_inr := by simp

/-- Forward globular square of the horizontal associator `(M ⊙ N) ⊙ P ⟹ M ⊙ (N ⊙ P)` for
structured cospans. -/
@[expose, simps]
noncomputable def hAssocHom [HasPushouts X] {a b c d : A}
    (M : StructuredCospan L a b) (N : StructuredCospan L b c) (P : StructuredCospan L c d) :
    Sq ((M.hComp N).hComp P) (𝟙 a) (𝟙 d) (M.hComp (N.hComp P)) where
  hom := (pushout.desc
    (pushout.desc
      (pushout.inl M.inr (N.inl ≫ pushout.inl N.inr P.inl))
      (pushout.inl N.inr P.inl ≫ pushout.inr M.inr (N.inl ≫ pushout.inl N.inr P.inl))
      (by
        simpa only [Category.assoc] using
          pushout.condition (f := M.inr) (g := N.inl ≫ pushout.inl N.inr P.inl)))
    (pushout.inr N.inr P.inl ≫ pushout.inr M.inr (N.inl ≫ pushout.inl N.inr P.inl))
    (by simp [pushout.condition_assoc]) :
      pushout (N.inr ≫ pushout.inr M.inr N.inl) P.inl ⟶
        pushout M.inr (N.inl ≫ pushout.inl N.inr P.inl))
  w_inl := by simp
  w_inr := by simp

/-- Inverse globular square of the horizontal associator `M ⊙ (N ⊙ P) ⟹ (M ⊙ N) ⊙ P` for
structured cospans. -/
@[expose, simps]
noncomputable def hAssocInv [HasPushouts X] {a b c d : A}
    (M : StructuredCospan L a b) (N : StructuredCospan L b c) (P : StructuredCospan L c d) :
    Sq (M.hComp (N.hComp P)) (𝟙 a) (𝟙 d) ((M.hComp N).hComp P) where
  hom := (pushout.desc
    (pushout.inl M.inr N.inl ≫ pushout.inl (N.inr ≫ pushout.inr M.inr N.inl) P.inl)
    (pushout.desc
      (pushout.inr M.inr N.inl ≫ pushout.inl (N.inr ≫ pushout.inr M.inr N.inl) P.inl)
      (pushout.inr (N.inr ≫ pushout.inr M.inr N.inl) P.inl)
      (by
        simpa only [Category.assoc] using
          pushout.condition (f := N.inr ≫ pushout.inr M.inr N.inl) (g := P.inl)))
    (by simp [pushout.condition_assoc]) :
      pushout M.inr (N.inl ≫ pushout.inl N.inr P.inl) ⟶
        pushout (N.inr ≫ pushout.inr M.inr N.inl) P.inl)
  w_inl := by simp
  w_inr := by simp

/-- Forward globular square of the horizontal left unitor `U_a ⊙ M ⟹ M` for a structured cospan. -/
@[expose, simps]
noncomputable def hLeftUnitorHom [HasPushouts X] {a b : A} (M : StructuredCospan L a b) :
    Sq ((StructuredCospan.hId L a).hComp M) (𝟙 a) (𝟙 b) M where
  hom := (pushout.desc M.inl (𝟙 M.apex) (by simp) : pushout (𝟙 (L.obj a)) M.inl ⟶ M.apex)
  w_inl := by simp
  w_inr := by simp

/-- Inverse globular square of the horizontal left unitor `M ⟹ U_a ⊙ M` for a structured cospan. -/
@[expose, simps]
noncomputable def hLeftUnitorInv [HasPushouts X] {a b : A} (M : StructuredCospan L a b) :
    Sq M (𝟙 a) (𝟙 b) ((StructuredCospan.hId L a).hComp M) where
  hom := pushout.inr (𝟙 (L.obj a)) M.inl
  w_inl := by simp [← pushout.condition]
  w_inr := by simp

/-- Forward globular square of the horizontal right unitor `M ⊙ U_b ⟹ M` for a structured
cospan. -/
@[expose, simps]
noncomputable def hRightUnitorHom [HasPushouts X] {a b : A} (M : StructuredCospan L a b) :
    Sq (M.hComp (StructuredCospan.hId L b)) (𝟙 a) (𝟙 b) M where
  hom := (pushout.desc (𝟙 M.apex) M.inr (by simp) : pushout M.inr (𝟙 (L.obj b)) ⟶ M.apex)
  w_inl := by simp
  w_inr := by simp

/-- Inverse globular square of the horizontal right unitor `M ⟹ M ⊙ U_b` for a structured
cospan. -/
@[expose, simps]
noncomputable def hRightUnitorInv [HasPushouts X] {a b : A} (M : StructuredCospan L a b) :
    Sq M (𝟙 a) (𝟙 b) (M.hComp (StructuredCospan.hId L b)) where
  hom := pushout.inl M.inr (𝟙 (L.obj b))
  w_inl := by simp
  w_inr := by simp [pushout.condition]

end Sq

/-- An apex isomorphism between structured cospans `M, M' : StructuredCospan L a b` is an
isomorphism `iso : M.apex ≅ M'.apex` in `X` commuting with the left and right cospan legs. -/
@[ext]
structure ApexIso {a b : A} (M M' : StructuredCospan L a b) where
  /-- Underlying apex isomorphism `M.apex ≅ M'.apex` in `X`. -/
  iso : M.apex ≅ M'.apex
  /-- Commutativity with the left leg `M.inl ≫ iso.hom = M'.inl`. -/
  w_inl : M.inl ≫ iso.hom = M'.inl := by cat_disch
  /-- Commutativity with the right leg `M.inr ≫ iso.hom = M'.inr`. -/
  w_inr : M.inr ≫ iso.hom = M'.inr := by cat_disch

namespace ApexIso

attribute [reassoc (attr := simp)] w_inl w_inr

@[reassoc (attr := simp)]
lemma w_inl_inv {a b : A} {M M' : StructuredCospan L a b} (e : ApexIso M M') :
    M'.inl ≫ e.iso.inv = M.inl := by
  rw [Iso.comp_inv_eq, e.w_inl]

@[reassoc (attr := simp)]
lemma w_inr_inv {a b : A} {M M' : StructuredCospan L a b} (e : ApexIso M M') :
    M'.inr ≫ e.iso.inv = M.inr := by
  rw [Iso.comp_inv_eq, e.w_inr]

/-- Reflexive apex isomorphism on a structured cospan `M`. -/
@[expose, simps]
def refl {a b : A} (M : StructuredCospan L a b) : ApexIso M M where
  iso := Iso.refl M.apex

/-- Symmetry of apex isomorphisms of structured cospans. -/
@[expose, simps]
def symm {a b : A} {M M' : StructuredCospan L a b} (e : ApexIso M M') : ApexIso M' M where
  iso := e.iso.symm

/-- Transitivity of apex isomorphisms of structured cospans. -/
@[expose, simps]
def trans {a b : A} {M₁ M₂ M₃ : StructuredCospan L a b}
    (e₁ : ApexIso M₁ M₂) (e₂ : ApexIso M₂ M₃) : ApexIso M₁ M₃ where
  iso := e₁.iso ≪≫ e₂.iso

/-- Forward globular square `Sq M (𝟙 a) (𝟙 b) M'` associated to an `ApexIso M M'`. -/
@[expose, simps]
def toSq {a b : A} {M M' : StructuredCospan L a b} (e : ApexIso M M') : Sq M (𝟙 a) (𝟙 b) M' where
  hom := e.iso.hom

end ApexIso

end StructuredCospan

/-- Object wrapper for the Baez–Courser pseudo double category `StructuredCospanDouble L`
(`ℂsp(L)`) of `L`-structured cospans for a functor `L : A ⥤ X`. -/
@[ext]
structure StructuredCospanDouble (L : A ⥤ X) where
  /-- Wrap an object `a : A` as an object of `StructuredCospanDouble L`. -/
  mk ::
  /-- Underlying object in `A`. -/
  as : A

namespace StructuredCospanDouble

@[simp] lemma mk_as {L : A ⥤ X} (a : StructuredCospanDouble L) : mk a.as = a := rfl

/-- Vertical category structure on `StructuredCospanDouble L` inherited from `A`. -/
instance instCategory (L : A ⥤ X) : Category.{v₁} (StructuredCospanDouble L) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v w := Category.assoc u v w

/-- Pseudo double category structure on `StructuredCospanDouble L` when `X` has pushouts. -/
noncomputable instance instPseudoDoubleCategory (L : A ⥤ X) [HasPushouts X] :
    PseudoDoubleCategory.{v₂, v₁, max u₂ v₂} (StructuredCospanDouble L) where
  Pro a b := StructuredCospan L a.as b.as
  hId a := StructuredCospan.hId L a.as
  hComp M N := M.hComp N
  Sq M u v M' := StructuredCospan.Sq M u v M'
  vIdSq M := StructuredCospan.Sq.vId M
  vCompSq α β := α.vComp β
  vIdSq_vCompSq α := StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _)
    _ _ (Category.id_comp α.hom)
  vCompSq_vIdSq α := StructuredCospan.Sq.heq_of_hom_eq (Category.comp_id _) (Category.comp_id _)
    _ _ (Category.comp_id α.hom)
  vCompSq_assoc α β γ := StructuredCospan.Sq.heq_of_hom_eq
    (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ (Category.assoc α.hom β.hom γ.hom)
  hIdSq u := StructuredCospan.Sq.hId L u
  hIdSq_id a := StructuredCospan.Sq.ext (L.map_id a.as)
  hIdSq_comp u u' := StructuredCospan.Sq.ext (L.map_comp u u')
  hCompSq α γ := α.hComp γ
  hCompSq_vIdSq _ _ := StructuredCospan.Sq.ext (by apply pushout.hom_ext <;> simp)
  interchange _ _ _ _ := StructuredCospan.Sq.ext (by apply pushout.hom_ext <;> simp)
  hAssocHom M N P := StructuredCospan.Sq.hAssocHom M N P
  hAssocInv M N P := StructuredCospan.Sq.hAssocInv M N P
  hAssoc_hom_inv_id _ _ _ := by
    refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
    apply pushout.hom_ext; · apply pushout.hom_ext <;> simp
    · simp
  hAssoc_inv_hom_id _ _ _ := by
    refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
    apply pushout.hom_ext; · simp
    · apply pushout.hom_ext <;> simp
  hLeftUnitorHom M := StructuredCospan.Sq.hLeftUnitorHom M
  hLeftUnitorInv M := StructuredCospan.Sq.hLeftUnitorInv M
  hLeftUnitor_hom_inv_id M := by
    refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
    apply pushout.hom_ext
    · simpa using (pushout.condition (f := 𝟙 (L.obj _)) (g := M.inl)).symm
    · simp
  hLeftUnitor_inv_hom_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ (by simp)
  hRightUnitorHom M := StructuredCospan.Sq.hRightUnitorHom M
  hRightUnitorInv M := StructuredCospan.Sq.hRightUnitorInv M
  hRightUnitor_hom_inv_id M := by
    refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
    apply pushout.hom_ext
    · simp
    · simpa using pushout.condition (f := M.inr) (g := 𝟙 (L.obj _))
  hRightUnitor_inv_hom_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ (by simp)
  hAssoc_naturality _ _ _ := by
    refine StructuredCospan.Sq.heq_of_hom_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ ?_
    apply pushout.hom_ext; · apply pushout.hom_ext <;> simp
    · simp
  hLeftUnitor_naturality _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ (by apply pushout.hom_ext <;> simp)
  hRightUnitor_naturality _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ (by apply pushout.hom_ext <;> simp)
  triangle _ _ := by
    refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
    apply pushout.hom_ext; · apply pushout.hom_ext <;> simp [← pushout.condition]
    · simp
  pentagon _ _ _ _ := by
    refine StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _ ?_
    apply pushout.hom_ext
    · apply pushout.hom_ext; · apply pushout.hom_ext <;> simp
      · simp
    · simp

@[simp]
lemma vCompGlobular_hom [HasPushouts X] {L : A ⥤ X} {a b : StructuredCospanDouble L}
    {M₁ M₂ M₃ : StructuredCospan L a.as b.as}
    (α : PseudoDoubleCategory.GlobularHorSq
      (D := StructuredCospanDouble L) (a := a) (b := b) M₁ M₂)
    (β : PseudoDoubleCategory.GlobularHorSq
      (D := StructuredCospanDouble L) (a := a) (b := b) M₂ M₃) :
    (PseudoDoubleCategory.vCompGlobular (D := StructuredCospanDouble L) α β).hom =
      α.hom ≫ β.hom := by
  have h := PseudoDoubleCategory.vCompGlobular_heq (D := StructuredCospanDouble L) α β
  have h2 : HEq (α.vComp β)
      ({ hom := α.hom ≫ β.hom
         w_inl := by
           change M₁.inl ≫ α.hom ≫ β.hom = L.map (𝟙 a.as) ≫ M₃.inl
           have hα : M₁.inl ≫ α.hom = L.map (𝟙 a.as) ≫ M₂.inl := α.w_inl
           have hβ : M₂.inl ≫ β.hom = L.map (𝟙 a.as) ≫ M₃.inl := β.w_inl
           rw [← Category.assoc, hα, Category.assoc, hβ, L.map_id, Category.id_comp]
         w_inr := by
           change M₁.inr ≫ α.hom ≫ β.hom = L.map (𝟙 b.as) ≫ M₃.inr
           have hα : M₁.inr ≫ α.hom = L.map (𝟙 b.as) ≫ M₂.inr := α.w_inr
           have hβ : M₂.inr ≫ β.hom = L.map (𝟙 b.as) ≫ M₃.inr := β.w_inr
           rw [← Category.assoc, hα, Category.assoc, hβ, L.map_id, Category.id_comp] } :
        PseudoDoubleCategory.GlobularHorSq
          (D := StructuredCospanDouble L) (a := a) (b := b) M₁ M₃) :=
    StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ rfl
  exact congrArg StructuredCospan.Sq.hom (eq_of_heq (h.trans h2))

/-- Equivalence between `StructuredCospan.ApexIso M M'` and globular horizontal 2-isomorphisms
`PseudoDoubleCategory.GlobularHorIso M M'` in `StructuredCospanDouble L`. -/
@[expose, simps]
noncomputable def apexIsoEquivGlobularHorIso [HasPushouts X] {L : A ⥤ X} {a b : A}
    (M M' : StructuredCospan L a b) :
    StructuredCospan.ApexIso M M' ≃
      PseudoDoubleCategory.GlobularHorIso (D := StructuredCospanDouble L)
        (a := mk a) (b := mk b) M M' where
  toFun e :=
    PseudoDoubleCategory.GlobularHorIso.mkOfHEq (D := StructuredCospanDouble L)
      (a := mk a) (b := mk b) e.toSq e.symm.toSq
      (StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _
        e.iso.hom_inv_id)
      (StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _
        e.iso.inv_hom_id)
  invFun e :=
    { iso :=
        { hom := e.hom.hom
          inv := e.inv.hom
          hom_inv_id :=
            (vCompGlobular_hom e.hom e.inv).symm.trans
              (congrArg StructuredCospan.Sq.hom e.hom_inv_id)
          inv_hom_id :=
            (vCompGlobular_hom e.inv e.hom).symm.trans
              (congrArg StructuredCospan.Sq.hom e.inv_hom_id) }
      w_inl := by
        have h : M.inl ≫ e.hom.hom = L.map (𝟙 a) ≫ M'.inl := e.hom.w_inl
        simpa using h
      w_inr := by
        have h : M.inr ≫ e.hom.hom = L.map (𝟙 b) ≫ M'.inr := e.hom.w_inr
        simpa using h }
  left_inv e := by ext; rfl
  right_inv e := by ext <;> rfl

section SymmetricMonoidal

variable (L : A ⥤ X) [HasFiniteColimits A] [HasFiniteColimits X] [PreservesFiniteColimits L]

/-- Two morphisms out of `L.obj (a₁ ⨿ a₂)` are equal whenever their precompositions with
`L.map coprod.inl` and `L.map coprod.inr` agree. -/
lemma hom_ext_map_coprod {a₁ a₂ : A} {Z : X} {f g : L.obj (a₁ ⨿ a₂) ⟶ Z}
    (h₁ : L.map coprod.inl ≫ f = L.map coprod.inl ≫ g)
    (h₂ : L.map coprod.inr ≫ f = L.map coprod.inr ≫ g) : f = g := by
  rw [← cancel_epi (coprodComparison L a₁ a₂)]
  ext <;> simpa

omit [HasFiniteColimits X] in
/-- Any two morphisms out of `L.obj (⊥_ A)` are equal because `L` preserves the initial object. -/
lemma hom_ext_map_initial {Z : X} (f g : L.obj (⊥_ A) ⟶ Z) : f = g :=
  (isColimitOfHasInitialOfPreservesColimit L).hom_ext f g

/-- Coproduct tensor product `M₁.tensor M₂` of structured cospans `M₁ : StructuredCospan L a₁ b₁`
and `M₂ : StructuredCospan L a₂ b₂`. -/
@[simps]
noncomputable abbrev tensorPro {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    StructuredCospan L (a₁ ⨿ a₂) (b₁ ⨿ b₂) where
  apex := M₁.apex ⨿ M₂.apex
  inl := inv (coprodComparison L a₁ a₂) ≫ coprod.map M₁.inl M₂.inl
  inr := inv (coprodComparison L b₁ b₂) ≫ coprod.map M₁.inr M₂.inr

@[reassoc (attr := simp)]
lemma map_inl_tensorPro_inl {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    L.map coprod.inl ≫ (tensorPro L M₁ M₂).inl = M₁.inl ≫ coprod.inl := by simp [tensorPro]

@[reassoc (attr := simp)]
lemma map_inr_tensorPro_inl {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    L.map coprod.inr ≫ (tensorPro L M₁ M₂).inl = M₂.inl ≫ coprod.inr := by simp [tensorPro]

@[reassoc (attr := simp)]
lemma map_inl_tensorPro_inr {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    L.map coprod.inl ≫ (tensorPro L M₁ M₂).inr = M₁.inr ≫ coprod.inl := by simp [tensorPro]

@[reassoc (attr := simp)]
lemma map_inr_tensorPro_inr {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    L.map coprod.inr ≫ (tensorPro L M₁ M₂).inr = M₂.inr ≫ coprod.inr := by simp [tensorPro]

/-- Coproduct tensor product `tensorSq L α₁ α₂` of structured-cospan squares. -/
@[expose, simps]
noncomputable def tensorSq {a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' : A}
    {M₁ : StructuredCospan L a₁ b₁} {M₁' : StructuredCospan L a₁' b₁'}
    {M₂ : StructuredCospan L a₂ b₂} {M₂' : StructuredCospan L a₂' b₂'}
    {u₁ : a₁ ⟶ a₁'} {v₁ : b₁ ⟶ b₁'} {u₂ : a₂ ⟶ a₂'} {v₂ : b₂ ⟶ b₂'}
    (α₁ : StructuredCospan.Sq M₁ u₁ v₁ M₁') (α₂ : StructuredCospan.Sq M₂ u₂ v₂ M₂') :
    StructuredCospan.Sq (tensorPro L M₁ M₂) (coprod.map u₁ u₂) (coprod.map v₁ v₂)
      (tensorPro L M₁' M₂') where
  hom := coprod.map α₁.hom α₂.hom
  w_inl := by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
  w_inr := by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]

/-- Monoidal associator square on structured cospans. -/
@[expose, simps]
noncomputable def associatorSq {a₁ b₁ a₂ b₂ a₃ b₃ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂)
    (M₃ : StructuredCospan L a₃ b₃) :
    StructuredCospan.Sq (tensorPro L (tensorPro L M₁ M₂) M₃)
      (coprod.associator a₁ a₂ a₃).hom (coprod.associator b₁ b₂ b₃).hom
      (tensorPro L M₁ (tensorPro L M₂ M₃)) where
  hom := (coprod.associator M₁.apex M₂.apex M₃.apex).hom
  w_inl := by
    apply hom_ext_map_coprod L
    · apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
    · simp [← L.map_comp_assoc]
  w_inr := by
    apply hom_ext_map_coprod L
    · apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
    · simp [← L.map_comp_assoc]

/-- Inverse monoidal associator square on structured cospans. -/
@[expose, simps]
noncomputable def associatorInvSq {a₁ b₁ a₂ b₂ a₃ b₃ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂)
    (M₃ : StructuredCospan L a₃ b₃) :
    StructuredCospan.Sq (tensorPro L M₁ (tensorPro L M₂ M₃))
      (coprod.associator a₁ a₂ a₃).inv (coprod.associator b₁ b₂ b₃).inv
      (tensorPro L (tensorPro L M₁ M₂) M₃) where
  hom := (coprod.associator M₁.apex M₂.apex M₃.apex).inv
  w_inl := by
    apply hom_ext_map_coprod L
    · simp [← L.map_comp_assoc]
    · apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
  w_inr := by
    apply hom_ext_map_coprod L
    · simp [← L.map_comp_assoc]
    · apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]

/-- Monoidal left unitor square on structured cospans. -/
@[expose, simps]
noncomputable def leftUnitorSq {a b : A} (M : StructuredCospan L a b) :
    StructuredCospan.Sq (tensorPro L (StructuredCospan.hId L (⊥_ A)) M)
      (coprod.leftUnitor a).hom (coprod.leftUnitor b).hom M where
  hom := coprod.desc ((isColimitOfHasInitialOfPreservesColimit L).to M.apex) (𝟙 M.apex)
  w_inl := by
    apply hom_ext_map_coprod L; · apply hom_ext_map_initial L
    · simp [← L.map_comp_assoc]
  w_inr := by
    apply hom_ext_map_coprod L; · apply hom_ext_map_initial L
    · simp [← L.map_comp_assoc]

/-- Inverse monoidal left unitor square on structured cospans. -/
@[expose, simps]
noncomputable def leftUnitorInvSq {a b : A} (M : StructuredCospan L a b) :
    StructuredCospan.Sq M (coprod.leftUnitor a).inv (coprod.leftUnitor b).inv
      (tensorPro L (StructuredCospan.hId L (⊥_ A)) M) where
  hom := coprod.inr
  w_inl := by simp
  w_inr := by simp

/-- Monoidal right unitor square on structured cospans. -/
@[expose, simps]
noncomputable def rightUnitorSq {a b : A} (M : StructuredCospan L a b) :
    StructuredCospan.Sq (tensorPro L M (StructuredCospan.hId L (⊥_ A)))
      (coprod.rightUnitor a).hom (coprod.rightUnitor b).hom M where
  hom := coprod.desc (𝟙 M.apex) ((isColimitOfHasInitialOfPreservesColimit L).to M.apex)
  w_inl := by
    apply hom_ext_map_coprod L; · simp [← L.map_comp_assoc]
    · apply hom_ext_map_initial L
  w_inr := by
    apply hom_ext_map_coprod L; · simp [← L.map_comp_assoc]
    · apply hom_ext_map_initial L

/-- Inverse monoidal right unitor square on structured cospans. -/
@[expose, simps]
noncomputable def rightUnitorInvSq {a b : A} (M : StructuredCospan L a b) :
    StructuredCospan.Sq M (coprod.rightUnitor a).inv (coprod.rightUnitor b).inv
      (tensorPro L M (StructuredCospan.hId L (⊥_ A))) where
  hom := coprod.inl
  w_inl := by simp
  w_inr := by simp

/-- Symmetry braiding square on structured cospans. -/
@[expose, simps]
noncomputable def braidingSq {a₁ b₁ a₂ b₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (M₂ : StructuredCospan L a₂ b₂) :
    StructuredCospan.Sq (tensorPro L M₁ M₂)
      (coprod.braiding a₁ a₂).hom (coprod.braiding b₁ b₂).hom
      (tensorPro L M₂ M₁) where
  hom := (coprod.braiding M₁.apex M₂.apex).hom
  w_inl := by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
  w_inr := by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]

/-- Horizontal-monoidal interchange forward square
`(M₁ ⊙ N₁) ⊗ (M₂ ⊙ N₂) ⟹ (M₁ ⊗ M₂) ⊙ (N₁ ⊗ N₂)` for structured cospans. -/
@[expose, simps]
noncomputable def tensorHCompHom {a₁ b₁ c₁ a₂ b₂ c₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (N₁ : StructuredCospan L b₁ c₁)
    (M₂ : StructuredCospan L a₂ b₂) (N₂ : StructuredCospan L b₂ c₂) :
    StructuredCospan.Sq
      (tensorPro L (M₁.hComp N₁) (M₂.hComp N₂))
      (𝟙 (a₁ ⨿ a₂)) (𝟙 (c₁ ⨿ c₂))
      ((tensorPro L M₁ M₂).hComp (tensorPro L N₁ N₂)) where
  hom := coprod.desc
    (pushout.desc
      (coprod.inl ≫ pushout.inl (tensorPro L M₁ M₂).inr (tensorPro L N₁ N₂).inl)
      (coprod.inl ≫ pushout.inr (tensorPro L M₁ M₂).inr (tensorPro L N₁ N₂).inl)
      (by
        have h := L.map coprod.inl ≫=
          pushout.condition (f := (tensorPro L M₁ M₂).inr) (g := (tensorPro L N₁ N₂).inl)
        simpa using h))
    (pushout.desc
      (coprod.inr ≫ pushout.inl (tensorPro L M₁ M₂).inr (tensorPro L N₁ N₂).inl)
      (coprod.inr ≫ pushout.inr (tensorPro L M₁ M₂).inr (tensorPro L N₁ N₂).inl)
      (by
        have h := L.map coprod.inr ≫=
          pushout.condition (f := (tensorPro L M₁ M₂).inr) (g := (tensorPro L N₁ N₂).inl)
        simpa using h))
  w_inl := by apply hom_ext_map_coprod L <;> simp
  w_inr := by apply hom_ext_map_coprod L <;> simp

/-- Horizontal-monoidal interchange inverse square
`(M₁ ⊗ M₂) ⊙ (N₁ ⊗ N₂) ⟹ (M₁ ⊙ N₁) ⊗ (M₂ ⊙ N₂)` for structured cospans. -/
@[expose, simps]
noncomputable def tensorHCompInv {a₁ b₁ c₁ a₂ b₂ c₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (N₁ : StructuredCospan L b₁ c₁)
    (M₂ : StructuredCospan L a₂ b₂) (N₂ : StructuredCospan L b₂ c₂) :
    StructuredCospan.Sq
      ((tensorPro L M₁ M₂).hComp (tensorPro L N₁ N₂))
      (𝟙 (a₁ ⨿ a₂)) (𝟙 (c₁ ⨿ c₂))
      (tensorPro L (M₁.hComp N₁) (M₂.hComp N₂)) where
  hom := pushout.desc
    (coprod.map (pushout.inl M₁.inr N₁.inl) (pushout.inl M₂.inr N₂.inl))
    (coprod.map (pushout.inr M₁.inr N₁.inl) (pushout.inr M₂.inr N₂.inl))
    (by
      apply hom_ext_map_coprod L <;> simp [pushout.condition])
  w_inl := by
    apply hom_ext_map_coprod L <;> (rw [Category.assoc, pushout.inl_desc]; simp)
  w_inr := by
    apply hom_ext_map_coprod L <;> (rw [Category.assoc, pushout.inr_desc]; simp)

/-- Horizontal-monoidal interchange globular 2-isomorphism
`(M₁ ⊙ N₁) ⊗ (M₂ ⊙ N₂) ≅ (M₁ ⊗ M₂) ⊙ (N₁ ⊗ N₂)` in `StructuredCospanDouble L`. -/
@[expose]
noncomputable def tensorHCompIso {a₁ b₁ c₁ a₂ b₂ c₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (N₁ : StructuredCospan L b₁ c₁)
    (M₂ : StructuredCospan L a₂ b₂) (N₂ : StructuredCospan L b₂ c₂) :
    PseudoDoubleCategory.GlobularHorIso (D := StructuredCospanDouble L)
      (a := mk (a₁ ⨿ a₂)) (b := mk (c₁ ⨿ c₂))
      (tensorPro L (M₁.hComp N₁) (M₂.hComp N₂))
      ((tensorPro L M₁ M₂).hComp (tensorPro L N₁ N₂)) :=
  PseudoDoubleCategory.GlobularHorIso.mkOfHEq (D := StructuredCospanDouble L)
    (a := mk (a₁ ⨿ a₂)) (b := mk (c₁ ⨿ c₂))
    (tensorHCompHom L M₁ N₁ M₂ N₂) (tensorHCompInv L M₁ N₁ M₂ N₂)
    (by
      refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
      change (tensorHCompHom L M₁ N₁ M₂ N₂).hom ≫ (tensorHCompInv L M₁ N₁ M₂ N₂).hom = 𝟙 _
      apply coprod.hom_ext <;> apply pushout.hom_ext <;>
        simp [tensorHCompHom, tensorHCompInv, -tensorPro_inl, -tensorPro_inr])
    (by
      refine StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _ ?_
      change (tensorHCompInv L M₁ N₁ M₂ N₂).hom ≫ (tensorHCompHom L M₁ N₁ M₂ N₂).hom = 𝟙 _
      apply pushout.hom_ext <;> apply coprod.hom_ext <;>
        simp [tensorHCompHom, tensorHCompInv, -tensorPro_inl, -tensorPro_inr])

/-- Forward globular square of the horizontal-unit monoidal comparison
`U_{a₁ ⨿ a₂} ⟹ U_{a₁} ⊗ U_{a₂}`. -/
@[expose, simps]
noncomputable def tensorHIdHom (a₁ a₂ : A) :
    StructuredCospan.Sq (StructuredCospan.hId L (a₁ ⨿ a₂))
      (𝟙 (a₁ ⨿ a₂)) (𝟙 (a₁ ⨿ a₂))
      (tensorPro L (StructuredCospan.hId L a₁) (StructuredCospan.hId L a₂)) where
  hom := inv (coprodComparison L a₁ a₂)
  w_inl := by simp
  w_inr := by simp

/-- Inverse globular square of the horizontal-unit monoidal comparison
`U_{a₁} ⊗ U_{a₂} ⟹ U_{a₁ ⨿ a₂}`. -/
@[expose, simps]
noncomputable def tensorHIdInv (a₁ a₂ : A) :
    StructuredCospan.Sq (tensorPro L (StructuredCospan.hId L a₁) (StructuredCospan.hId L a₂))
      (𝟙 (a₁ ⨿ a₂)) (𝟙 (a₁ ⨿ a₂))
      (StructuredCospan.hId L (a₁ ⨿ a₂)) where
  hom := coprodComparison L a₁ a₂
  w_inl := by simp
  w_inr := by simp

/-- Horizontal-unit monoidal comparison globular 2-isomorphism
`U_{a₁ ⨿ a₂} ≅ U_{a₁} ⊗ U_{a₂}` in `StructuredCospanDouble L`. -/
@[expose]
noncomputable def tensorHIdIso (a₁ a₂ : A) :
    PseudoDoubleCategory.GlobularHorIso (D := StructuredCospanDouble L)
      (a := mk (a₁ ⨿ a₂)) (b := mk (a₁ ⨿ a₂))
      (StructuredCospan.hId L (a₁ ⨿ a₂))
      (tensorPro L (StructuredCospan.hId L a₁) (StructuredCospan.hId L a₂)) :=
  PseudoDoubleCategory.GlobularHorIso.mkOfHEq (D := StructuredCospanDouble L)
    (a := mk (a₁ ⨿ a₂)) (b := mk (a₁ ⨿ a₂))
    (tensorHIdHom L a₁ a₂) (tensorHIdInv L a₁ a₂)
    (StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _
      (IsIso.inv_hom_id (coprodComparison L a₁ a₂)))
    (StructuredCospan.Sq.heq_of_hom_eq (Category.id_comp _) (Category.id_comp _) _ _
      (IsIso.hom_inv_id (coprodComparison L a₁ a₂)))

omit [HasFiniteColimits X] [PreservesFiniteColimits L] in
private lemma coprod_map_id_double (a₁ a₂ : StructuredCospanDouble L) :
    coprod.map (C := A) (W := a₁.as) (X := a₂.as) (Y := a₁.as) (Z := a₂.as)
        (𝟙 a₁ : a₁.as ⟶ a₁.as) (𝟙 a₂ : a₂.as ⟶ a₂.as) =
      (𝟙 (mk (L := L) (a₁.as ⨿ a₂.as)) :
        mk (L := L) (a₁.as ⨿ a₂.as) ⟶ mk (L := L) (a₁.as ⨿ a₂.as)) :=
  coprod.map_id_id

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hId_apex_eq (a : StructuredCospanDouble L) :
    (PseudoDoubleCategory.hId (D := StructuredCospanDouble L) a).apex = L.obj a.as := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hId_inl_eq (a : StructuredCospanDouble L) :
    (PseudoDoubleCategory.hId (D := StructuredCospanDouble L) a).inl = 𝟙 (L.obj a.as) := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hId_inr_eq (a : StructuredCospanDouble L) :
    (PseudoDoubleCategory.hId (D := StructuredCospanDouble L) a).inr = 𝟙 (L.obj a.as) := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hComp_apex_eq {a b c : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) (N : StructuredCospan L b.as c.as) :
    (PseudoDoubleCategory.hComp (D := StructuredCospanDouble L) M N).apex =
      pushout M.inr N.inl := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hComp_inl_eq {a b c : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) (N : StructuredCospan L b.as c.as) :
    (PseudoDoubleCategory.hComp (D := StructuredCospanDouble L) M N).inl =
      M.inl ≫ pushout.inl M.inr N.inl := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hAssocHom_hom_eq {a b c d : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) (N : StructuredCospan L b.as c.as)
    (P : StructuredCospan L c.as d.as) :
    (PseudoDoubleCategory.hAssocHom (D := StructuredCospanDouble L) M N P).hom =
      (StructuredCospan.Sq.hAssocHom M N P).hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hLeftUnitorHom_hom_eq {a b : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) :
    (PseudoDoubleCategory.hLeftUnitorHom (D := StructuredCospanDouble L) M).hom =
      (StructuredCospan.Sq.hLeftUnitorHom M).hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hRightUnitorHom_hom_eq {a b : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) :
    (PseudoDoubleCategory.hRightUnitorHom (D := StructuredCospanDouble L) M).hom =
      (StructuredCospan.Sq.hRightUnitorHom M).hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma vIdSq_hom_eq {a b : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) :
    (PseudoDoubleCategory.vIdSq (D := StructuredCospanDouble L) M).hom = 𝟙 M.apex := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma vCompSq_hom_eq {a b a' b' a'' b'' : StructuredCospanDouble L}
    {M : StructuredCospan L a.as b.as} {M' : StructuredCospan L a'.as b'.as}
    {M'' : StructuredCospan L a''.as b''.as} {u : a ⟶ a'} {v : b ⟶ b'}
    {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (α : StructuredCospan.Sq M u v M') (β : StructuredCospan.Sq M' u' v' M'') :
    (PseudoDoubleCategory.vCompSq (D := StructuredCospanDouble L) α β).hom =
      α.hom ≫ β.hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hIdSq_hom_eq {a a' : StructuredCospanDouble L} (u : a ⟶ a') :
    (PseudoDoubleCategory.hIdSq (D := StructuredCospanDouble L) u).hom = L.map u := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hCompSq_hom_eq {a b c a' b' c' : StructuredCospanDouble L}
    {M : StructuredCospan L a.as b.as} {N : StructuredCospan L b.as c.as}
    {M' : StructuredCospan L a'.as b'.as} {N' : StructuredCospan L b'.as c'.as}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    (α : StructuredCospan.Sq M u v M') (γ : StructuredCospan.Sq N v w N') :
    (PseudoDoubleCategory.hCompSq (D := StructuredCospanDouble L) α γ).hom =
      (α.hComp γ).hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hLeftUnitorInv_hom_eq {a b : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) :
    (PseudoDoubleCategory.hLeftUnitorInv (D := StructuredCospanDouble L) M).hom =
      (StructuredCospan.Sq.hLeftUnitorInv M).hom := rfl

omit [HasFiniteColimits A] [PreservesFiniteColimits L] in
private lemma hRightUnitorInv_hom_eq {a b : StructuredCospanDouble L}
    (M : StructuredCospan L a.as b.as) :
    (PseudoDoubleCategory.hRightUnitorInv (D := StructuredCospanDouble L) M).hom =
      (StructuredCospan.Sq.hRightUnitorInv M).hom := rfl

private lemma tensorHCompIso_hom_eq {a₁ b₁ c₁ a₂ b₂ c₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (N₁ : StructuredCospan L b₁ c₁)
    (M₂ : StructuredCospan L a₂ b₂) (N₂ : StructuredCospan L b₂ c₂) :
    (tensorHCompIso L M₁ N₁ M₂ N₂).hom = tensorHCompHom L M₁ N₁ M₂ N₂ := rfl

private lemma tensorHCompIso_inv_eq {a₁ b₁ c₁ a₂ b₂ c₂ : A}
    (M₁ : StructuredCospan L a₁ b₁) (N₁ : StructuredCospan L b₁ c₁)
    (M₂ : StructuredCospan L a₂ b₂) (N₂ : StructuredCospan L b₂ c₂) :
    (tensorHCompIso L M₁ N₁ M₂ N₂).inv = tensorHCompInv L M₁ N₁ M₂ N₂ := rfl

private lemma tensorHIdIso_hom_eq (a₁ a₂ : A) :
    (tensorHIdIso L a₁ a₂).hom = tensorHIdHom L a₁ a₂ := rfl

attribute [local simp]
  coprod_map_id_double hId_apex_eq hId_inl_eq hId_inr_eq hComp_apex_eq
  hAssocHom_hom_eq hLeftUnitorHom_hom_eq hRightUnitorHom_hom_eq
  vIdSq_hom_eq vCompSq_hom_eq hIdSq_hom_eq hCompSq_hom_eq
  hLeftUnitorInv_hom_eq hRightUnitorInv_hom_eq
  tensorHCompIso_hom_eq tensorHCompIso_inv_eq tensorHIdIso_hom_eq

private lemma coprod_associator_naturality {C : Type*} [Category C] [HasBinaryCoproducts C]
    {a₁ a₂ a₃ b₁ b₂ b₃ : C} (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) (f₃ : a₃ ⟶ b₃) :
    coprod.map (coprod.map f₁ f₂) f₃ ≫ (coprod.associator b₁ b₂ b₃).hom =
      (coprod.associator a₁ a₂ a₃).hom ≫ coprod.map f₁ (coprod.map f₂ f₃) := by
  apply coprod.hom_ext; · apply coprod.hom_ext <;> simp
  · simp

private lemma coprod_leftUnitor_naturality {C : Type*} [Category C]
    [HasBinaryCoproducts C] [HasInitial C] {a b : C} (f : a ⟶ b) :
    coprod.map (𝟙 (⊥_ C)) f ≫ (coprod.leftUnitor b).hom = (coprod.leftUnitor a).hom ≫ f := by
  apply coprod.hom_ext; · apply initial.hom_ext
  · simp

private lemma coprod_rightUnitor_naturality {C : Type*} [Category C]
    [HasBinaryCoproducts C] [HasInitial C] {a b : C} (f : a ⟶ b) :
    coprod.map f (𝟙 (⊥_ C)) ≫ (coprod.rightUnitor b).hom = (coprod.rightUnitor a).hom ≫ f := by
  apply coprod.hom_ext; · simp
  · apply initial.hom_ext

private lemma coprod_braiding_naturality {C : Type*} [Category C] [HasBinaryCoproducts C]
    {a₁ a₂ b₁ b₂ : C} (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) :
    coprod.map f₁ f₂ ≫ (coprod.braiding b₁ b₂).hom =
      (coprod.braiding a₁ a₂).hom ≫ coprod.map f₂ f₁ := by
  apply coprod.hom_ext <;> simp

private lemma coprod_pentagon {C : Type*} [Category C] [HasBinaryCoproducts C]
    (a₁ a₂ a₃ a₄ : C) :
    coprod.map (coprod.associator a₁ a₂ a₃).hom (𝟙 a₄) ≫
        (coprod.associator a₁ (a₂ ⨿ a₃) a₄).hom ≫
        coprod.map (𝟙 a₁) (coprod.associator a₂ a₃ a₄).hom =
      (coprod.associator (a₁ ⨿ a₂) a₃ a₄).hom ≫
        (coprod.associator a₁ a₂ (a₃ ⨿ a₄)).hom := by
  simp [Category.assoc]

private lemma coprod_triangle {C : Type*} [Category C]
    [HasBinaryCoproducts C] [HasInitial C] (a₁ a₂ : C) :
    (coprod.associator a₁ (⊥_ C) a₂).hom ≫ coprod.map (𝟙 a₁) (coprod.leftUnitor a₂).hom =
      coprod.map (coprod.rightUnitor a₁).hom (𝟙 a₂) :=
  coprod.triangle a₁ a₂

private lemma coprod_hexagon_forward {C : Type*} [Category C] [HasBinaryCoproducts C]
    (a₁ a₂ a₃ : C) :
    (coprod.associator a₁ a₂ a₃).hom ≫ (coprod.braiding a₁ (a₂ ⨿ a₃)).hom ≫
        (coprod.associator a₂ a₃ a₁).hom =
      coprod.map (coprod.braiding a₁ a₂).hom (𝟙 a₃) ≫
        (coprod.associator a₂ a₁ a₃).hom ≫ coprod.map (𝟙 a₂) (coprod.braiding a₁ a₃).hom := by
  apply coprod.hom_ext; · apply coprod.hom_ext <;> simp
  · simp

private lemma coprod_hexagon_reverse {C : Type*} [Category C] [HasBinaryCoproducts C]
    (a₁ a₂ a₃ : C) :
    (coprod.associator a₁ a₂ a₃).inv ≫ (coprod.braiding (a₁ ⨿ a₂) a₃).hom ≫
        (coprod.associator a₃ a₁ a₂).inv =
      coprod.map (𝟙 a₁) (coprod.braiding a₂ a₃).hom ≫
        (coprod.associator a₁ a₃ a₂).inv ≫ coprod.map (coprod.braiding a₁ a₃).hom (𝟙 a₂) := by
  apply coprod.hom_ext; · simp
  · apply coprod.hom_ext <;> simp

/-- Baez–Courser symmetric monoidal double category structure on `StructuredCospanDouble L` when
`A` and `X` have finite colimits and `L : A ⥤ X` preserves finite colimits. -/
noncomputable instance instSymmetricMonoidalDoubleCategory :
    SymmetricMonoidalDoubleCategory.{v₂, v₁, max u₂ v₂} (StructuredCospanDouble L) where
  tensorObj a₁ a₂ := mk (a₁.as ⨿ a₂.as)
  tensorHom {a₁ a₁' a₂ a₂'} u₁ u₂ :=
    coprod.map (u₁ : a₁.as ⟶ a₁'.as) (u₂ : a₂.as ⟶ a₂'.as)
  tensorUnit := mk (⊥_ A)
  tensorPro M₁ M₂ := tensorPro L M₁ M₂
  tensorSq α₁ α₂ := tensorSq L α₁ α₂
  tensorHom_id _ _ := coprod.map_id_id
  tensorHom_comp {a₁ a₁' a₁'' a₂ a₂' a₂''} u₁ u₁' u₂ u₂' :=
    (coprod.map_map
      (A₃ := a₁.as) (A₂ := a₁'.as) (A₁ := a₁''.as)
      (B₃ := a₂.as) (B₂ := a₂'.as) (B₁ := a₂''.as) u₁ u₂ u₁' u₂').symm
  tensorSq_vIdSq _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq coprod.map_id_id coprod.map_id_id _ _ coprod.map_id_id
  tensorSq_vCompSq {a₁ b₁ a₁' b₁' a₁'' b₁'' a₂ b₂ a₂' b₂' a₂'' b₂''}
      {_ _ _ _ _ _} {u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂'} α₁ β₁ α₂ β₂ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.map_map
        (A₃ := a₁.as) (A₂ := a₁'.as) (A₁ := a₁''.as)
        (B₃ := a₂.as) (B₂ := a₂'.as) (B₁ := a₂''.as) u₁ u₂ u₁' u₂').symm
      (coprod.map_map
        (A₃ := b₁.as) (A₂ := b₁'.as) (A₁ := b₁''.as)
        (B₃ := b₂.as) (B₂ := b₂'.as) (B₁ := b₂''.as) v₁ v₂ v₁' v₂').symm _ _
      (coprod.map_map α₁.hom α₂.hom β₁.hom β₂.hom).symm
  associator a₁ a₂ a₃ :=
    { hom := (coprod.associator a₁.as a₂.as a₃.as).hom
      inv := (coprod.associator a₁.as a₂.as a₃.as).inv
      hom_inv_id := (coprod.associator a₁.as a₂.as a₃.as).hom_inv_id
      inv_hom_id := (coprod.associator a₁.as a₂.as a₃.as).inv_hom_id }
  leftUnitor a :=
    { hom := (coprod.leftUnitor a.as).hom
      inv := (coprod.leftUnitor a.as).inv
      hom_inv_id := (coprod.leftUnitor a.as).hom_inv_id
      inv_hom_id := (coprod.leftUnitor a.as).inv_hom_id }
  rightUnitor a :=
    { hom := (coprod.rightUnitor a.as).hom
      inv := (coprod.rightUnitor a.as).inv
      hom_inv_id := (coprod.rightUnitor a.as).hom_inv_id
      inv_hom_id := (coprod.rightUnitor a.as).inv_hom_id }
  braiding a₁ a₂ :=
    { hom := (coprod.braiding a₁.as a₂.as).hom
      inv := (coprod.braiding a₁.as a₂.as).inv
      hom_inv_id := (coprod.braiding a₁.as a₂.as).hom_inv_id
      inv_hom_id := (coprod.braiding a₁.as a₂.as).inv_hom_id }
  associator_naturality {a₁ a₂ a₃ b₁ b₂ b₃} u₁ u₂ u₃ := by
    dsimp only; exact coprod_associator_naturality (C := A) (a₁ := a₁.as) (a₂ := a₂.as)
      (a₃ := a₃.as) (b₁ := b₁.as) (b₂ := b₂.as) (b₃ := b₃.as) u₁ u₂ u₃
  leftUnitor_naturality {a b} u := by
    dsimp only; exact coprod_leftUnitor_naturality (C := A) (a := a.as) (b := b.as) u
  rightUnitor_naturality {a b} u := by
    dsimp only; exact coprod_rightUnitor_naturality (C := A) (a := a.as) (b := b.as) u
  braiding_naturality {a₁ a₂ b₁ b₂} u₁ u₂ := by
    dsimp only; exact coprod_braiding_naturality (C := A) (a₁ := a₁.as) (a₂ := a₂.as)
      (b₁ := b₁.as) (b₂ := b₂.as) u₁ u₂
  monoidal_pentagon a₁ a₂ a₃ a₄ := by
    dsimp only; exact coprod_pentagon a₁.as a₂.as a₃.as a₄.as
  monoidal_triangle a₁ a₂ := by dsimp only; exact coprod_triangle a₁.as a₂.as
  braiding_hexagon_forward a₁ a₂ a₃ := by
    dsimp only; exact coprod_hexagon_forward a₁.as a₂.as a₃.as
  braiding_hexagon_reverse a₁ a₂ a₃ := by
    dsimp only; exact coprod_hexagon_reverse a₁.as a₂.as a₃.as
  braiding_symm a₁ a₂ := coprod.symmetry a₁.as a₂.as
  associatorSq M₁ M₂ M₃ := associatorSq L M₁ M₂ M₃
  associatorInvSq M₁ M₂ M₃ := associatorInvSq L M₁ M₂ M₃
  associatorSq_hom_inv_id M₁ M₂ M₃ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.associator _ _ _).hom_inv_id (coprod.associator _ _ _).hom_inv_id _ _
      (coprod.associator M₁.apex M₂.apex M₃.apex).hom_inv_id
  associatorSq_inv_hom_id M₁ M₂ M₃ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.associator _ _ _).inv_hom_id (coprod.associator _ _ _).inv_hom_id _ _
      (coprod.associator M₁.apex M₂.apex M₃.apex).inv_hom_id
  leftUnitorSq M := leftUnitorSq L M
  leftUnitorInvSq M := leftUnitorInvSq L M
  leftUnitorSq_hom_inv_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.leftUnitor _).hom_inv_id (coprod.leftUnitor _).hom_inv_id _ _
      (by simp only [vCompSq_hom_eq, vIdSq_hom_eq]
          apply coprod.hom_ext; · apply hom_ext_map_initial L
          · simp)
  leftUnitorSq_inv_hom_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.leftUnitor _).inv_hom_id (coprod.leftUnitor _).inv_hom_id _ _ (by simp)
  rightUnitorSq M := rightUnitorSq L M
  rightUnitorInvSq M := rightUnitorInvSq L M
  rightUnitorSq_hom_inv_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.rightUnitor _).hom_inv_id (coprod.rightUnitor _).hom_inv_id _ _
      (by simp only [vCompSq_hom_eq, vIdSq_hom_eq]
          apply coprod.hom_ext; · simp
          · apply hom_ext_map_initial L)
  rightUnitorSq_inv_hom_id _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.rightUnitor _).inv_hom_id (coprod.rightUnitor _).inv_hom_id _ _ (by simp)
  braidingSq M₁ M₂ := braidingSq L M₁ M₂
  braidingSq_symm M₁ M₂ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (coprod.symmetry _ _) (coprod.symmetry _ _) _ _ (coprod.symmetry M₁.apex M₂.apex)
  associatorSq_naturality _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; exact coprod_associator_naturality _ _ _)
      (by dsimp only; exact coprod_associator_naturality _ _ _) _ _
      (by simp only [vCompSq_hom_eq]
          apply coprod.hom_ext; · apply coprod.hom_ext <;> simp
          · simp)
  leftUnitorSq_naturality _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; exact coprod_leftUnitor_naturality _)
      (by dsimp only; exact coprod_leftUnitor_naturality _) _ _
      (by simp only [vCompSq_hom_eq]
          apply coprod.hom_ext; · apply hom_ext_map_initial L
          · simp)
  rightUnitorSq_naturality _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; exact coprod_rightUnitor_naturality _)
      (by dsimp only; exact coprod_rightUnitor_naturality _) _ _
      (by simp only [vCompSq_hom_eq]
          apply coprod.hom_ext; · simp
          · apply hom_ext_map_initial L)
  braidingSq_naturality _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; exact coprod_braiding_naturality _ _)
      (by dsimp only; exact coprod_braiding_naturality _ _) _ _
      (by simp only [vCompSq_hom_eq]; apply coprod.hom_ext <;> simp)
  associatorSq_pentagon M₁ M₂ M₃ M₄ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; simp only [Category.assoc]; exact coprod_pentagon _ _ _ _)
      (by dsimp only; simp only [Category.assoc]; exact coprod_pentagon _ _ _ _) _ _
      (by
        simp only [vCompSq_hom_eq, vIdSq_hom_eq, tensorSq_hom, associatorSq_hom, Category.assoc]
        exact coprod_pentagon M₁.apex M₂.apex M₃.apex M₄.apex)
  associatorSq_triangle _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; exact coprod_triangle _ _)
      (by dsimp only; exact coprod_triangle _ _) _ _
      (by
        simp only [vCompSq_hom_eq]
        apply coprod.hom_ext
        · apply coprod.hom_ext; · simp
          · apply hom_ext_map_initial L
        · simp)
  braidingSq_hexagon_forward M₁ M₂ M₃ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; simp only [Category.assoc]; exact coprod_hexagon_forward _ _ _)
      (by dsimp only; simp only [Category.assoc]; exact coprod_hexagon_forward _ _ _) _ _
      (by
        simp only [vCompSq_hom_eq, vIdSq_hom_eq, tensorSq_hom, associatorSq_hom,
          braidingSq_hom, Category.assoc]
        exact coprod_hexagon_forward M₁.apex M₂.apex M₃.apex)
  braidingSq_hexagon_reverse M₁ M₂ M₃ :=
    StructuredCospan.Sq.heq_of_hom_eq
      (by dsimp only; simp only [Category.assoc]; exact coprod_hexagon_reverse _ _ _)
      (by dsimp only; simp only [Category.assoc]; exact coprod_hexagon_reverse _ _ _) _ _
      (by
        simp only [vCompSq_hom_eq, vIdSq_hom_eq, tensorSq_hom, associatorInvSq_hom,
          braidingSq_hom, Category.assoc]
        exact coprod_hexagon_reverse M₁.apex M₂.apex M₃.apex)
  tensorHCompIso M₁ N₁ M₂ N₂ := tensorHCompIso L M₁ N₁ M₂ N₂
  tensorHIdIso a₁ a₂ := tensorHIdIso L a₁.as a₂.as
  tensorHComp_naturality _ _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _
      (by
        apply coprod.hom_ext <;> apply pushout.hom_ext <;>
          simp [-tensorPro_inl, -tensorPro_inr])
  tensorHId_naturality _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _
      (by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc])
  tensorHComp_assoc _ _ _ _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply coprod.hom_ext <;>
          · apply pushout.hom_ext
            · apply pushout.hom_ext <;> simp [hComp_inl_eq, -tensorPro_inl, -tensorPro_inr]
            · simp [hComp_inl_eq, -tensorPro_inl, -tensorPro_inr])
  tensorHComp_leftUnitor _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply pushout.hom_ext
        · apply hom_ext_map_coprod L <;> simp [-tensorPro_inl, -tensorPro_inr]
        · apply coprod.hom_ext <;> simp [-tensorPro_inl, -tensorPro_inr])
  tensorHComp_rightUnitor _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply pushout.hom_ext
        · apply coprod.hom_ext <;> simp [-tensorPro_inl, -tensorPro_inr]
        · apply hom_ext_map_coprod L <;> simp [-tensorPro_inl, -tensorPro_inr])
  associatorSq_hId _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply hom_ext_map_coprod L
        · apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc]
        · simp [← L.map_comp_assoc])
  associatorSq_hComp _ _ _ _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply coprod.hom_ext
        · apply coprod.hom_ext <;> apply pushout.hom_ext <;>
            simp [-tensorPro_inl, -tensorPro_inr]
        · apply pushout.hom_ext <;> simp [-tensorPro_inl, -tensorPro_inr])
  leftUnitorSq_hId _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply hom_ext_map_coprod L; · apply hom_ext_map_initial L
        · simp [← L.map_comp])
  leftUnitorSq_hComp _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply coprod.hom_ext; · apply hom_ext_map_initial L
        · apply pushout.hom_ext <;> simp [-tensorPro_inl, -tensorPro_inr])
  rightUnitorSq_hId _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply hom_ext_map_coprod L; · simp [← L.map_comp]
        · apply hom_ext_map_initial L)
  rightUnitorSq_hComp _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply coprod.hom_ext
        · apply pushout.hom_ext <;> simp [-tensorPro_inl, -tensorPro_inr]
        · apply hom_ext_map_initial L)
  braidingSq_hId _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by apply hom_ext_map_coprod L <;> simp [← L.map_comp_assoc])
  braidingSq_hComp _ _ _ _ :=
    StructuredCospan.Sq.heq_of_hom_eq (by simp) (by simp) _ _
      (by
        apply coprod.hom_ext <;> apply pushout.hom_ext <;>
          simp only [vCompSq_hom_eq, hCompSq_hom_eq, StructuredCospan.Sq.hComp_hom,
            tensorHCompIso_hom_eq, tensorHCompHom_hom, braidingSq_hom, coprod.braiding_hom,
            Category.assoc, coprod.inl_desc, coprod.inl_desc_assoc, coprod.inr_desc,
            coprod.inr_desc_assoc, pushout.inl_desc, pushout.inl_desc_assoc, pushout.inr_desc,
            pushout.inr_desc_assoc])

end SymmetricMonoidal

/-- When `A` and `X` have finite colimits and `L : A ⥤ X` is a left adjoint functor, `L`
automatically preserves finite colimits and therefore endows `StructuredCospanDouble L` with a
`SymmetricMonoidalDoubleCategory` structure. -/
@[expose, instance_reducible]
noncomputable def symmetricMonoidalOfIsLeftAdjoint (L : A ⥤ X)
    [HasFiniteColimits A] [HasFiniteColimits X] [L.IsLeftAdjoint] :
    SymmetricMonoidalDoubleCategory.{v₂, v₁, max u₂ v₂} (StructuredCospanDouble L) :=
  inferInstance

end StructuredCospanDouble

/-! ### Strict double category of apex-isomorphism classes of structured cospans -/

namespace StructuredCospan

/-- Equivalence relation on `StructuredCospan L a b` identifying two structured cospans when they
are connected by an `ApexIso`. -/
instance isoSetoid (L : A ⥤ X) (a b : A) : Setoid (StructuredCospan L a b) where
  r M M' := Nonempty (ApexIso M M')
  iseqv :=
    { refl := fun M ↦ ⟨ApexIso.refl M⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Horizontal composition of `ApexIso`s of structured cospans. -/
noncomputable def ApexIso.hComp [HasPushouts X] {L : A ⥤ X} {a b c : A}
    {M₁ M₂ : StructuredCospan L a b} {N₁ N₂ : StructuredCospan L b c}
    (e₁ : ApexIso M₁ M₂) (e₂ : ApexIso N₁ N₂) :
    ApexIso (M₁.hComp N₁) (M₂.hComp N₂) where
  iso :=
    { hom := (e₁.toSq.hComp e₂.toSq).hom
      inv := (e₁.symm.toSq.hComp e₂.symm.toSq).hom
      hom_inv_id := by
        apply pushout.hom_ext <;>
          simp only [Sq.hComp_hom, ApexIso.toSq_hom, ApexIso.symm_iso, Iso.symm_hom,
            Category.assoc, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc,
            pushout.inr_desc_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply pushout.hom_ext <;>
          simp only [Sq.hComp_hom, ApexIso.toSq_hom, ApexIso.symm_iso, Iso.symm_hom,
            Category.assoc, pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc,
            pushout.inr_desc_assoc, Iso.inv_hom_id_assoc, Category.comp_id] }
  w_inl := by simp
  w_inr := by simp

end StructuredCospan

/-- Apex-isomorphism classes of `L`-structured cospans from `a : A` to `b : A`. -/
abbrev IsoStructuredCospan (L : A ⥤ X) (a b : A) : Type (max u₂ v₂) :=
  Quotient (StructuredCospan.isoSetoid L a b)

namespace IsoStructuredCospan

variable {L : A ⥤ X}

/-- Quotient class `[M]` of a structured cospan `M : StructuredCospan L a b`. -/
@[expose]
def mk {a b : A} (M : StructuredCospan L a b) : IsoStructuredCospan L a b :=
  Quotient.mk (StructuredCospan.isoSetoid L a b) M

/-- Horizontal unit isomorphism class `[hId L a]`. -/
@[expose]
def hId (L : A ⥤ X) (a : A) : IsoStructuredCospan L a a :=
  mk (StructuredCospan.hId L a)

/-- Horizontal composition of apex-isomorphism classes of structured cospans. -/
@[expose]
noncomputable def hComp [HasPushouts X] {a b c : A}
    (M : IsoStructuredCospan L a b) (N : IsoStructuredCospan L b c) :
    IsoStructuredCospan L a c :=
  Quotient.map₂
    (sa := StructuredCospan.isoSetoid L a b)
    (sb := StructuredCospan.isoSetoid L b c)
    (sc := StructuredCospan.isoSetoid L a c)
    StructuredCospan.hComp
    (fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.hComp e₂⟩) M N

@[simp]
lemma hComp_mk [HasPushouts X] {a b c : A}
    (M : StructuredCospan L a b) (N : StructuredCospan L b c) :
    hComp (mk M) (mk N) = mk (M.hComp N) := rfl

@[simp]
lemma hId_hComp [HasPushouts X] {a b : A} (M : IsoStructuredCospan L a b) :
    hComp (hId L a) M = M := by
  induction M using Quotient.ind with
  | _ M =>
    apply Quotient.sound
    exact ⟨(StructuredCospanDouble.apexIsoEquivGlobularHorIso _ _).symm
      (PseudoDoubleCategory.hLeftUnitor (D := StructuredCospanDouble L)
        (a := .mk a) (b := .mk b) M)⟩

@[simp]
lemma hComp_hId [HasPushouts X] {a b : A} (M : IsoStructuredCospan L a b) :
    hComp M (hId L b) = M := by
  induction M using Quotient.ind with
  | _ M =>
    apply Quotient.sound
    exact ⟨(StructuredCospanDouble.apexIsoEquivGlobularHorIso _ _).symm
      (PseudoDoubleCategory.hRightUnitor (D := StructuredCospanDouble L)
        (a := .mk a) (b := .mk b) M)⟩

lemma hComp_assoc [HasPushouts X] {a b c d : A}
    (M : IsoStructuredCospan L a b) (N : IsoStructuredCospan L b c)
    (P : IsoStructuredCospan L c d) :
    hComp (hComp M N) P = hComp M (hComp N P) := by
  induction M using Quotient.ind with
  | _ M =>
    induction N using Quotient.ind with
    | _ N =>
      induction P using Quotient.ind with
      | _ P =>
        apply Quotient.sound
        exact ⟨(StructuredCospanDouble.apexIsoEquivGlobularHorIso _ _).symm
          (PseudoDoubleCategory.hAssoc (D := StructuredCospanDouble L)
            (a := .mk a) (b := .mk b) (c := .mk c) (d := .mk d) M N P)⟩

/-- Prop-valued existence of a representative structured-cospan square between apex-isomorphism
classes `M` and `M'` over vertical morphisms `u` and `v`. -/
@[expose]
def SqProp {a b a' b' : A} (M : IsoStructuredCospan L a b) (u : a ⟶ a') (v : b ⟶ b')
    (M' : IsoStructuredCospan L a' b') : Prop :=
  ∃ (M₀ : StructuredCospan L a b) (M₀' : StructuredCospan L a' b'),
    mk M₀ = M ∧ mk M₀' = M' ∧ Nonempty (StructuredCospan.Sq M₀ u v M₀')

lemma sqProp_mk_iff {a b a' b' : A} (M : StructuredCospan L a b) (u : a ⟶ a') (v : b ⟶ b')
    (M' : StructuredCospan L a' b') :
    SqProp (mk M) u v (mk M') ↔ Nonempty (StructuredCospan.Sq M u v M') := by
  constructor
  · rintro ⟨M₀, M₀', hM, hM', ⟨α⟩⟩
    obtain ⟨e⟩ := Quotient.exact hM
    obtain ⟨e'⟩ := Quotient.exact hM'
    exact ⟨{ hom := e.symm.iso.hom ≫ α.hom ≫ e'.iso.hom }⟩
  · intro h
    exact ⟨M, M', rfl, rfl, h⟩

end IsoStructuredCospan

/-- Object wrapper for the strict double category `StructuredCospanIsoDouble L` (`ℂsp_iso(L)`)
whose proarrows are apex-isomorphism classes of `L`-structured cospans. -/
@[ext]
structure StructuredCospanIsoDouble (L : A ⥤ X) where
  /-- Wrap an object `a : A` as an object of `StructuredCospanIsoDouble L`. -/
  mk ::
  /-- Underlying object in `A`. -/
  as : A

namespace StructuredCospanIsoDouble

@[simp] lemma mk_as {L : A ⥤ X} (a : StructuredCospanIsoDouble L) : mk a.as = a := rfl

/-- Vertical category structure on `StructuredCospanIsoDouble L` inherited from `A`. -/
instance instCategory (L : A ⥤ X) : Category.{v₁} (StructuredCospanIsoDouble L) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v w := Category.assoc u v w

/-- Strict double category structure on `StructuredCospanIsoDouble L` when `X` has pushouts. -/
noncomputable instance instStrictDoubleCategory (L : A ⥤ X) [HasPushouts X] :
    _root_.CategoryTheory.StrictDoubleCategory.{0, v₁, max u₂ v₂}
      (StructuredCospanIsoDouble L) where
  Pro a b := IsoStructuredCospan L a.as b.as
  hId a := IsoStructuredCospan.hId L a.as
  hComp M N := IsoStructuredCospan.hComp M N
  hId_hComp M := IsoStructuredCospan.hId_hComp M
  hComp_hId M := IsoStructuredCospan.hComp_hId M
  hComp_assoc M N P := IsoStructuredCospan.hComp_assoc M N P
  Sq M u v M' := PLift (IsoStructuredCospan.SqProp M u v M')
  vIdSq M := by
    refine ⟨?_⟩
    induction M using Quotient.ind with
    | _ M => exact ⟨M, M, rfl, rfl, ⟨StructuredCospan.Sq.vId M⟩⟩
  vCompSq {a b a' b' a'' b''} {M M' M''} {u v u' v'} α β := by
    refine ⟨?_⟩
    rcases α with ⟨M₀, M₀', rfl, hM', ⟨α⟩⟩
    rcases β with ⟨M₁', M₁'', hM₁', rfl, ⟨β⟩⟩
    obtain ⟨e⟩ := Quotient.exact (hM'.trans hM₁'.symm)
    have α' : StructuredCospan.Sq M₀ u v M₁' :=
      { hom := α.hom ≫ e.iso.hom
        w_inl := by simp
        w_inr := by simp }
    exact ⟨M₀, M₁'', rfl, rfl, ⟨α'.vComp β⟩⟩
  vIdSq_vCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_vIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hIdSq u := ⟨_, _, rfl, rfl, ⟨StructuredCospan.Sq.hId L u⟩⟩
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := by
    refine ⟨?_⟩
    rcases α with ⟨M₀, M₀', rfl, rfl, ⟨α⟩⟩
    rcases γ with ⟨N₀, N₀', rfl, rfl, ⟨γ⟩⟩
    exact ⟨M₀.hComp N₀, M₀'.hComp N₀', rfl, rfl, ⟨α.hComp γ⟩⟩
  hIdSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_assoc _ _ _ :=
    heq_of_cast_eq (by simp only [IsoStructuredCospan.hComp_assoc]) (Subsingleton.elim _ _)
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _

end StructuredCospanIsoDouble

/-! ### Concrete benchmark example: structured cospans of types along `𝟭 (Type u)` -/

/-- Canonical symmetric monoidal double category of structured cospans of types along the identity
functor `𝟭 (Type u)`. -/
noncomputable abbrev TypeStructuredCospanDouble : Type (u + 1) :=
  StructuredCospanDouble (𝟭 (Type u))

/-- `TypeStructuredCospanDouble` is a symmetric monoidal double category. -/
noncomputable instance instSymmetricMonoidalTypeStructuredCospanDouble :
    SymmetricMonoidalDoubleCategory.{u, u, u + 1} TypeStructuredCospanDouble :=
  StructuredCospanDouble.symmetricMonoidalOfIsLeftAdjoint (𝟭 (Type u))

end StructuredCospan

end PaperLib.CategoryTheory
