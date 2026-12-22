/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Presentable.Equifier
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

import PaperLib.CategoryTheory.Presentable.Inserter
import PaperLib.CategoryTheory.Presentable.Product
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Accessibility and Local Presentability of Categorical Pseudopullbacks

Given functors `F₁ : K₁ ⥤ L` and `F₂ : K₂ ⥤ L`, Mathlib's `CategoricalPullback F₁ F₂` (notation
`F₁ ⊡ F₂`) is the categorical pseudopullback whose objects are triples
`(X₁, X₂, θ : F₁ X₁ ≅ F₂ X₂)` and whose morphisms are compatible pairs `(f₁, f₂)`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We develop the colimit and accessibility theory of `CategoricalPullback F₁ F₂`:

1. **Product projection and iterated inserter–equifier realization**: the forgetful functor
   `projProd F₁ F₂ : CategoricalPullback F₁ F₂ ⥤ K₁ × K₂` is faithful and reflects isomorphisms.
   Over `K₁ × K₂`, `CategoricalPullback F₁ F₂` is equivalent to the equifier of two parallel
   natural transformations `σ, τ : Φ ⟶ Φ` on a two-step iterated inserter `D₂` into `L × L`.
2. **Colimit creation and preservation**: for any diagram `D : J ⥤ CategoricalPullback F₁ F₂`,
   whenever `F₁` preserves the colimit of `D ⋙ π₁ F₁ F₂` and `F₂` preserves the colimit of
   `D ⋙ π₂ F₁ F₂`, `projProd F₁ F₂` creates the colimit of `D` via explicit cocone lifting
   `coconeOfPreserves` / `isColimitCoconeOfPreserves`. Consequently, when `K₁, K₂` admit
   `κ`-filtered colimits and `F₁, F₂` are `κ`-accessible, `CategoricalPullback F₁ F₂` admits
   `κ`-filtered colimits, `projProd F₁ F₂`, `π₁ F₁ F₂`, and `π₂ F₁ F₂` are `κ`-accessible, and
   any object `(X₁, X₂, θ)` with `X₁, X₂, F₁ X₁, F₂ X₂` `κ`-presentable is `κ`-presentable.
3. **Accessible Pseudopullback Theorem**: for a regular cardinal `κ` and an infinite cardinal
   `μ < κ`, if `K₁, K₂` are `κ`-accessible and admit `μ.ord.ToType`-chain colimits, `L` is
   locally `w`-small, and `F₁, F₂` are `κ`-accessible functors preserving `μ.ord.ToType`-chain
   colimits and `κ`-presentable objects, then `CategoricalPullback F₁ F₂` is `κ`-accessible, an
   object `X` is `κ`-presentable iff both `X.fst` and `X.snd` are `κ`-presentable, and
   `CategoricalPullback F₁ F₂` is locally `κ`-presentable whenever `K₁, K₂` are locally
   `κ`-presentable and `F₁, F₂` preserve all small colimits.
4. **Concrete `[Nontrivial]` witnesses**: positive `ℵ₁`-accessibility, local `ℵ₁`-presentability,
   and `ℵ₁`-presentability of `(ℕ, ℕ, Iso.refl ℕ)` in
   `CategoricalPullback (𝟭 (Type 0)) (𝟭 (Type 0))`, plus a sharpness witness showing failure of
   binary coproduct creation when `F₁(X) = X × X` fails to preserve binary coproducts.

## Main definitions

- `CategoryTheory.Limits.CategoricalPullback.projProd`,
  `CategoryTheory.Limits.CategoricalPullback.projProdCompFst`,
  `CategoryTheory.Limits.CategoricalPullback.projProdCompSnd`: forgetful projection to `K₁ × K₂`
  and coordinate projection identifications.
- `CategoryTheory.Limits.CategoricalPullback.iteratedInserterOne`,
  `CategoryTheory.Limits.CategoricalPullback.iteratedInserterTwo`,
  `CategoryTheory.Limits.CategoricalPullback.iteratedEquifierTarget`,
  `CategoryTheory.Limits.CategoricalPullback.iteratedEquifierLeft`,
  `CategoryTheory.Limits.CategoricalPullback.iteratedEquifierRight`,
  `CategoryTheory.Limits.CategoricalPullback.iteratedEquifierProj`,
  `CategoryTheory.Limits.CategoricalPullback.toIteratedEquifier`,
  `CategoryTheory.Limits.CategoricalPullback.fromIteratedEquifier`,
  `CategoryTheory.Limits.CategoricalPullback.equivIteratedInserterEquifier`,
  `CategoryTheory.Limits.CategoricalPullback.equivIteratedInserterEquifierCompProj`,
  `CategoryTheory.Limits.CategoricalPullback.equivIteratedInserterEquifierInvCompProj`:
  realization of `CategoricalPullback F₁ F₂` as an equifier on two iterated inserters over
  `K₁ × K₂`.
- `CategoryTheory.Limits.CategoricalPullback.prodFstLiftCocone`,
  `CategoryTheory.Limits.CategoricalPullback.prodSndLiftCocone`,
  `CategoryTheory.Limits.CategoricalPullback.isColimitMapCoconeProdFst`,
  `CategoryTheory.Limits.CategoricalPullback.isColimitMapCoconeProdSnd`,
  `CategoryTheory.Limits.CategoricalPullback.colimitAuxCoconeFst`,
  `CategoryTheory.Limits.CategoricalPullback.colimitAuxCoconeSnd`,
  `CategoryTheory.Limits.CategoricalPullback.isoOfPreserves`,
  `CategoryTheory.Limits.CategoricalPullback.coconeOfPreserves`,
  `CategoryTheory.Limits.CategoricalPullback.isColimitCoconeOfPreserves`: cocone lifting and
  colimit witnessing for `CategoricalPullback F₁ F₂`.

## Main results

- `CategoryTheory.Limits.CategoricalPullback.projProd_def`,
  `CategoryTheory.Limits.CategoricalPullback.instFaithfulProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.instReflectsIsomorphismsProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.locallySmall`: faithfulness, isomorphism reflection,
  and local smallness of `CategoricalPullback F₁ F₂`.
- `CategoryTheory.Limits.CategoricalPullback.map_ι_comp_coconeOfPreserves_pt_iso_hom`,
  `CategoryTheory.Limits.CategoricalPullback.map_ι_comp_coconeOfPreserves_pt_iso_inv`,
  `CategoryTheory.Limits.CategoricalPullback.instCreatesColimitProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.instCreatesColimitsOfShapeProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.hasColimitsOfShape`,
  `CategoryTheory.Limits.CategoricalPullback.instPreservesColimitsOfShapeProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.preservesColimitsOfShape_pi₁`,
  `CategoryTheory.Limits.CategoricalPullback.preservesColimitsOfShape_pi₂`,
  `CategoryTheory.Limits.CategoricalPullback.hasCardinalFilteredColimits`,
  `CategoryTheory.Limits.CategoricalPullback.instIsCardinalAccessibleProjProd`,
  `CategoryTheory.Limits.CategoricalPullback.isCardinalAccessible_pi₁`,
  `CategoryTheory.Limits.CategoricalPullback.isCardinalAccessible_pi₂`,
  `CategoryTheory.Limits.CategoricalPullback.isCardinalPresentable_of_components`: colimit
  creation, filtered colimits, and sufficient presentability criterion.
- `CategoryTheory.Limits.CategoricalPullback.isCardinalAccessibleCategory`,
  `CategoryTheory.Limits.CategoricalPullback.isCardinalPresentable_iff`,
  `CategoryTheory.Limits.CategoricalPullback.isCardinalLocallyPresentable`: the Accessible
  Pseudopullback Theorem and local presentability specialization.
- `CategoryTheory.Limits.CategoricalPullback.natRefl_isCardinalLocallyPresentable_witness`,
  `CategoryTheory.Limits.CategoricalPullback.not_createsColimit_binaryCoproduct_when_F₁_fails`:
  concrete `[Nontrivial]` positive and sharpness witnesses on `Type 0`.

## References

- J. Adámek and J. Rosický, *Locally presentable and accessible categories*, London Mathematical
  Society Lecture Note Series **189**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511600579`, `ISBN 0-521-42261-2`, `MR1294136`.
- M. Makkai and R. Paré, *Accessible Categories: The Foundations of Categorical Model Theory*,
  Contemporary Mathematics **104**, American Mathematical Society, Providence, RI, 1989,
  `doi:10.1090/conm/104`.
- L. Positselski, *Notes on limits of accessible categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques (2023), `doi:10.48550/arxiv.2310.16773`.
* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

open CategoryTheory CategoryTheory.Limits

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

section Realization

variable {K₁ : Type u₁} [Category.{v₁} K₁] {K₂ : Type u₂} [Category.{v₂} K₂]
variable {L : Type u₃} [Category.{v₃} L]

/-- The forgetful projection functor `CategoricalPullback F₁ F₂ ⥤ K₁ × K₂` sending `(X₁, X₂, θ)`
to `(X₁, X₂)`. -/
@[expose, implicit_reducible, simps!]
def projProd (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) : CategoricalPullback F₁ F₂ ⥤ K₁ × K₂ :=
  (π₁ F₁ F₂).prod' (π₂ F₁ F₂)

/-- Unfolding lemma for `projProd`. -/
lemma projProd_def (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    projProd F₁ F₂ = (π₁ F₁ F₂).prod' (π₂ F₁ F₂) :=
  rfl

/-- Natural isomorphism identifying `projProd F₁ F₂ ⋙ Prod.fst K₁ K₂` with `π₁ F₁ F₂`. -/
@[expose, simps!]
def projProdCompFst (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    projProd F₁ F₂ ⋙ CategoryTheory.Prod.fst K₁ K₂ ≅ π₁ F₁ F₂ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp [projProd, π₁]

/-- Natural isomorphism identifying `projProd F₁ F₂ ⋙ Prod.snd K₁ K₂` with `π₂ F₁ F₂`. -/
@[expose, simps!]
def projProdCompSnd (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    projProd F₁ F₂ ⋙ CategoryTheory.Prod.snd K₁ K₂ ≅ π₂ F₁ F₂ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp [projProd, π₂]

/-- `projProd F₁ F₂` is faithful. -/
instance instFaithfulProjProd (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) : (projProd F₁ F₂).Faithful where
  map_injective h := hom_ext (congrArg _root_.Prod.fst h) (congrArg _root_.Prod.snd h)

/-- `projProd F₁ F₂` reflects isomorphisms. -/
instance instReflectsIsomorphismsProjProd (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    (projProd F₁ F₂).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    have h₁ : IsIso f.fst :=
      inferInstanceAs (IsIso ((CategoryTheory.Prod.fst K₁ K₂).map ((projProd F₁ F₂).map f)))
    have h₂ : IsIso f.snd :=
      inferInstanceAs (IsIso ((CategoryTheory.Prod.snd K₁ K₂).map ((projProd F₁ F₂).map f)))
    exact (isIso_iff F₁ F₂ f).2 ⟨h₁, h₂⟩

/-- `CategoricalPullback F₁ F₂` is locally `w`-small whenever `K₁` and `K₂` are locally `w`-small.
-/
theorem locallySmall (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L)
    [LocallySmall.{w} K₁] [LocallySmall.{w} K₂] :
    LocallySmall.{w} (CategoricalPullback F₁ F₂) where
  hom_small X Y :=
    small_of_injective (f := fun f : X ⟶ Y ↦ (f.fst, f.snd))
      (fun _ _ h ↦ hom_ext (congrArg _root_.Prod.fst h) (congrArg _root_.Prod.snd h))

/-- First iterated inserter `Inserter (Prod.fst K₁ K₂ ⋙ F₁) (Prod.snd K₁ K₂ ⋙ F₂)` over
`K₁ × K₂`, classifying triples `(X₁, X₂, α : F₁ X₁ ⟶ F₂ X₂)`. -/
abbrev iteratedInserterOne (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :=
  Inserter (CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁) (CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂)

/-- Second iterated inserter over `iteratedInserterOne F₁ F₂`, classifying quadruples
`(X₁, X₂, α : F₁ X₁ ⟶ F₂ X₂, β : F₂ X₂ ⟶ F₁ X₁)`. -/
abbrev iteratedInserterTwo (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :=
  Inserter
    (Inserter.proj (CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁)
      (CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂) ⋙ CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂)
    (Inserter.proj (CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁)
      (CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂) ⋙ CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁)

/-- Target functor `Φ : iteratedInserterTwo F₁ F₂ ⥤ L × L` sending `(X₁, X₂, α, β)` to
`(F₁ X₁, F₂ X₂)`. -/
@[expose, simps!]
def iteratedEquifierTarget (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    iteratedInserterTwo F₁ F₂ ⥤ L × L :=
  (Inserter.proj _ _ ⋙ Inserter.proj _ _ ⋙ CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁).prod'
    (Inserter.proj _ _ ⋙ Inserter.proj _ _ ⋙ CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂)

/-- Endomorphism `σ : Φ ⟶ Φ` sending `(X₁, X₂, α, β)` to `(α ≫ β, β ≫ α)`. -/
@[expose, simps]
def iteratedEquifierLeft (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    iteratedEquifierTarget F₁ F₂ ⟶ iteratedEquifierTarget F₁ F₂ where
  app d := (d.obj.hom ≫ d.hom, d.hom ≫ d.obj.hom)
  naturality {d d'} f := by
    have h₁ : F₁.map f.hom.hom.1 ≫ d'.obj.hom = d.obj.hom ≫ F₂.map f.hom.hom.2 := f.hom.comm
    have h₂ : F₂.map f.hom.hom.2 ≫ d'.hom = d.hom ≫ F₁.map f.hom.hom.1 := f.comm
    ext
    · change F₁.map f.hom.hom.1 ≫ (d'.obj.hom ≫ d'.hom) = (d.obj.hom ≫ d.hom) ≫ F₁.map f.hom.hom.1
      rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
    · change F₂.map f.hom.hom.2 ≫ (d'.hom ≫ d'.obj.hom) = (d.hom ≫ d.obj.hom) ≫ F₂.map f.hom.hom.2
      rw [← Category.assoc, h₂, Category.assoc, h₁, ← Category.assoc]

/-- Identity natural transformation `τ := 𝟙 Φ` paired with `iteratedEquifierLeft F₁ F₂`. -/
@[expose, simps]
def iteratedEquifierRight (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    iteratedEquifierTarget F₁ F₂ ⟶ iteratedEquifierTarget F₁ F₂ where
  app _ := 𝟙 _
  naturality _ := by simp [iteratedEquifierTarget]

/-- Forgetful projection from `Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂)`
to `K₁ × K₂`. -/
@[expose, simps!]
def iteratedEquifierProj (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂) ⥤ K₁ × K₂ :=
  Equifier.forget _ _ ⋙ Inserter.proj _ _ ⋙ Inserter.proj _ _

/-- Forward functor of the equivalence `CategoricalPullback F₁ F₂ ≌ Equifier σ τ`. -/
@[expose, simps!]
def toIteratedEquifier (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    CategoricalPullback F₁ F₂ ⥤
      Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂) where
  obj X :=
    ⟨{ obj := { obj := (X.fst, X.snd), hom := X.iso.hom }
       hom := X.iso.inv },
      by
        ext
        · exact X.iso.hom_inv_id
        · exact X.iso.inv_hom_id⟩
  map f :=
    ObjectProperty.homMk
      { hom := { hom := (f.fst, f.snd), comm := f.w }
        comm := f.w' }

/-- Inverse functor of the equivalence `CategoricalPullback F₁ F₂ ≌ Equifier σ τ`. -/
@[expose, simps!]
def fromIteratedEquifier (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂) ⥤
      CategoricalPullback F₁ F₂ where
  obj E :=
    { fst := E.obj.obj.obj.1
      snd := E.obj.obj.obj.2
      iso :=
        { hom := E.obj.obj.hom
          inv := E.obj.hom
          hom_inv_id := congrArg _root_.Prod.fst E.property
          inv_hom_id := congrArg _root_.Prod.snd E.property } }
  map f :=
    { fst := f.hom.hom.hom.1
      snd := f.hom.hom.hom.2
      w := f.hom.hom.comm }

/-- Explicit equivalence of categories realizing `CategoricalPullback F₁ F₂` as the equifier
of `(iteratedEquifierLeft F₁ F₂, iteratedEquifierRight F₁ F₂)` over two iterated inserters on
`K₁ × K₂`. -/
@[expose, simps!]
def equivIteratedInserterEquifier (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    CategoricalPullback F₁ F₂ ≌
      Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂) where
  functor := toIteratedEquifier F₁ F₂
  inverse := fromIteratedEquifier F₁ F₂
  unitIso :=
    NatIso.ofComponents
      (fun _ ↦
        { hom :=
            { fst := 𝟙 _
              snd := 𝟙 _
              w := by simp [toIteratedEquifier, fromIteratedEquifier] }
          inv :=
            { fst := 𝟙 _
              snd := 𝟙 _
              w := by simp [toIteratedEquifier, fromIteratedEquifier] }
          hom_inv_id := by ext <;> simp [toIteratedEquifier, fromIteratedEquifier]
          inv_hom_id := by ext <;> simp [toIteratedEquifier, fromIteratedEquifier] })
      (fun _ ↦ by ext <;> simp [toIteratedEquifier, fromIteratedEquifier])
  counitIso :=
    NatIso.ofComponents
      (fun _ ↦
        { hom :=
            { hom :=
                { hom :=
                    { hom := (𝟙 _, 𝟙 _)
                      comm := by simp [toIteratedEquifier, fromIteratedEquifier] }
                  comm := by simp [toIteratedEquifier, fromIteratedEquifier] } }
          inv :=
            { hom :=
                { hom :=
                    { hom := (𝟙 _, 𝟙 _)
                      comm := by simp [toIteratedEquifier, fromIteratedEquifier] }
                  comm := by simp [toIteratedEquifier, fromIteratedEquifier] } }
          hom_inv_id := by ext <;> simp [toIteratedEquifier, fromIteratedEquifier]
          inv_hom_id := by ext <;> simp [toIteratedEquifier, fromIteratedEquifier] })
      (fun _ ↦ by ext <;> simp [toIteratedEquifier, fromIteratedEquifier])
  functor_unitIso_comp X := by
    ext <;> simp [toIteratedEquifier, fromIteratedEquifier]

/-- Compatibility of `equivIteratedInserterEquifier.functor` with the projections to `K₁ × K₂`. -/
@[expose, simps!]
def equivIteratedInserterEquifierCompProj (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    (equivIteratedInserterEquifier F₁ F₂).functor ⋙ iteratedEquifierProj F₁ F₂ ≅
      projProd F₁ F₂ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun {X Y} f ↦ by
      ext
      · change f.fst ≫ 𝟙 Y.fst = 𝟙 X.fst ≫ f.fst; simp
      · change f.snd ≫ 𝟙 Y.snd = 𝟙 X.snd ≫ f.snd; simp)

/-- Compatibility of `equivIteratedInserterEquifier.inverse` with the projections to `K₁ × K₂`. -/
@[expose, simps!]
def equivIteratedInserterEquifierInvCompProj (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) :
    (equivIteratedInserterEquifier F₁ F₂).inverse ⋙ projProd F₁ F₂ ≅
      iteratedEquifierProj F₁ F₂ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun {X Y} f ↦ by
      ext
      · change f.hom.hom.hom.1 ≫ 𝟙 Y.obj.obj.obj.1 = 𝟙 X.obj.obj.obj.1 ≫ f.hom.hom.hom.1; simp
      · change f.hom.hom.hom.2 ≫ 𝟙 Y.obj.obj.obj.2 = 𝟙 X.obj.obj.obj.2 ≫ f.hom.hom.hom.2; simp)

end Realization

section Colimits

/-- Auxiliary cocone in `C₁ × C₂` lifting a cocone over `D ⋙ Prod.fst C₁ C₂`. -/
@[expose]
def prodFstLiftCocone {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} (c : Cocone D) (s : Cocone (D ⋙ CategoryTheory.Prod.fst C₁ C₂)) :
    Cocone D where
  pt := (s.pt, c.pt.2)
  ι :=
    { app := fun j ↦ (s.ι.app j, (c.ι.app j).2)
      naturality := fun _ _ u ↦ by
        ext
        · dsimp; rw [Category.comp_id]; exact s.w u
        · dsimp; rw [Category.comp_id]; exact congrArg _root_.Prod.snd (c.w u) }

/-- Auxiliary cocone in `C₁ × C₂` lifting a cocone over `D ⋙ Prod.snd C₁ C₂`. -/
@[expose]
def prodSndLiftCocone {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} (c : Cocone D) (s : Cocone (D ⋙ CategoryTheory.Prod.snd C₁ C₂)) :
    Cocone D where
  pt := (c.pt.1, s.pt)
  ι :=
    { app := fun j ↦ ((c.ι.app j).1, s.ι.app j)
      naturality := fun _ _ u ↦ by
        ext
        · dsimp; rw [Category.comp_id]; exact congrArg _root_.Prod.fst (c.w u)
        · dsimp; rw [Category.comp_id]; exact s.w u }

/-- `CategoryTheory.Prod.fst C₁ C₂` preserves every existing colimit cocone in `C₁ × C₂`
with no colimit-existence assumptions on `C₁` or `C₂`. -/
@[expose]
def isColimitMapCoconeProdFst {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.fst C₁ C₂).mapCocone c) where
  desc s := (hc.desc (prodFstLiftCocone c s)).1
  fac s j := congrArg _root_.Prod.fst (hc.fac (prodFstLiftCocone c s) j)
  uniq s m hm := congrArg _root_.Prod.fst <|
    hc.uniq (prodFstLiftCocone c s) (m, 𝟙 c.pt.2) fun j ↦ by
      ext
      · exact hm j
      · exact Category.comp_id _

/-- `CategoryTheory.Prod.snd C₁ C₂` preserves every existing colimit cocone in `C₁ × C₂`
with no colimit-existence assumptions on `C₁` or `C₂`. -/
@[expose]
def isColimitMapCoconeProdSnd {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.snd C₁ C₂).mapCocone c) where
  desc s := (hc.desc (prodSndLiftCocone c s)).2
  fac s j := congrArg _root_.Prod.snd (hc.fac (prodSndLiftCocone c s) j)
  uniq s m hm := congrArg _root_.Prod.snd <|
    hc.uniq (prodSndLiftCocone c s) (𝟙 c.pt.1, m) fun j ↦ by
      ext
      · exact Category.comp_id _
      · exact hm j

variable {K₁ : Type u₁} [Category.{v₁} K₁] {K₂ : Type u₂} [Category.{v₂} K₂]
variable {L : Type u₃} [Category.{v₃} L]
variable {F₁ : K₁ ⥤ L} {F₂ : K₂ ⥤ L}
variable {J : Type w} [Category.{w'} J]

/-- Auxiliary cocone in `L` over `(D ⋙ π₁ F₁ F₂) ⋙ F₁` used to construct the forward structural
morphism of a lifted colimit cocone. -/
@[expose, simps]
def colimitAuxCoconeFst {D : J ⥤ CategoricalPullback F₁ F₂}
    (c₂ : Cocone (D ⋙ π₂ F₁ F₂)) :
    Cocone ((D ⋙ π₁ F₁ F₂) ⋙ F₁) where
  pt := F₂.obj c₂.pt
  ι :=
    { app := fun j ↦ (D.obj j).iso.hom ≫ F₂.map (c₂.ι.app j)
      naturality := fun _ _ u ↦ by
        dsimp [π₁, π₂]
        rw [Category.comp_id, ← Category.assoc, (D.map u).w, Category.assoc, ← F₂.map_comp,
          show (D.map u).snd ≫ c₂.ι.app _ = c₂.ι.app _ from c₂.w u] }

/-- Auxiliary cocone in `L` over `(D ⋙ π₂ F₁ F₂) ⋙ F₂` used to construct the inverse structural
morphism of a lifted colimit cocone. -/
@[expose, simps]
def colimitAuxCoconeSnd {D : J ⥤ CategoricalPullback F₁ F₂}
    (c₁ : Cocone (D ⋙ π₁ F₁ F₂)) :
    Cocone ((D ⋙ π₂ F₁ F₂) ⋙ F₂) where
  pt := F₁.obj c₁.pt
  ι :=
    { app := fun j ↦ (D.obj j).iso.inv ≫ F₁.map (c₁.ι.app j)
      naturality := fun _ _ u ↦ by
        dsimp [π₁, π₂]
        rw [Category.comp_id, ← Category.assoc, (D.map u).w', Category.assoc, ← F₁.map_comp,
          show (D.map u).fst ≫ c₁.ι.app _ = c₁.ι.app _ from c₁.w u] }

/-- Structural isomorphism `F₁.obj c₁.pt ≅ F₂.obj c₂.pt` induced by colimit cocones `c₁` and `c₂`
preserved by `F₁` and `F₂`. -/
@[expose, simps]
noncomputable def isoOfPreserves {D : J ⥤ CategoricalPullback F₁ F₂}
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂]
    {c₁ : Cocone (D ⋙ π₁ F₁ F₂)} {c₂ : Cocone (D ⋙ π₂ F₁ F₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) :
    F₁.obj c₁.pt ≅ F₂.obj c₂.pt where
  hom := (isColimitOfPreserves F₁ hc₁).desc (colimitAuxCoconeFst c₂)
  inv := (isColimitOfPreserves F₂ hc₂).desc (colimitAuxCoconeSnd c₁)
  hom_inv_id := by
    refine (isColimitOfPreserves F₁ hc₁).hom_ext fun j ↦ ?_
    let θ : F₁.obj c₁.pt ⟶ F₂.obj c₂.pt :=
      (isColimitOfPreserves F₁ hc₁).desc (colimitAuxCoconeFst c₂)
    let η : F₂.obj c₂.pt ⟶ F₁.obj c₁.pt :=
      (isColimitOfPreserves F₂ hc₂).desc (colimitAuxCoconeSnd c₁)
    let ι₁ : (D.obj j).fst ⟶ c₁.pt := c₁.ι.app j
    let ι₂ : (D.obj j).snd ⟶ c₂.pt := c₂.ι.app j
    have h₁ : F₁.map ι₁ ≫ θ = (D.obj j).iso.hom ≫ F₂.map ι₂ :=
      (isColimitOfPreserves F₁ hc₁).fac (colimitAuxCoconeFst c₂) j
    have h₂ : F₂.map ι₂ ≫ η = (D.obj j).iso.inv ≫ F₁.map ι₁ :=
      (isColimitOfPreserves F₂ hc₂).fac (colimitAuxCoconeSnd c₁) j
    change F₁.map ι₁ ≫ (θ ≫ η) = F₁.map ι₁ ≫ 𝟙 (F₁.obj c₁.pt)
    rw [← Category.assoc, h₁, Category.assoc, h₂, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    refine (isColimitOfPreserves F₂ hc₂).hom_ext fun j ↦ ?_
    let θ : F₁.obj c₁.pt ⟶ F₂.obj c₂.pt :=
      (isColimitOfPreserves F₁ hc₁).desc (colimitAuxCoconeFst c₂)
    let η : F₂.obj c₂.pt ⟶ F₁.obj c₁.pt :=
      (isColimitOfPreserves F₂ hc₂).desc (colimitAuxCoconeSnd c₁)
    let ι₁ : (D.obj j).fst ⟶ c₁.pt := c₁.ι.app j
    let ι₂ : (D.obj j).snd ⟶ c₂.pt := c₂.ι.app j
    have h₁ : F₁.map ι₁ ≫ θ = (D.obj j).iso.hom ≫ F₂.map ι₂ :=
      (isColimitOfPreserves F₁ hc₁).fac (colimitAuxCoconeFst c₂) j
    have h₂ : F₂.map ι₂ ≫ η = (D.obj j).iso.inv ≫ F₁.map ι₁ :=
      (isColimitOfPreserves F₂ hc₂).fac (colimitAuxCoconeSnd c₁) j
    change F₂.map ι₂ ≫ (η ≫ θ) = F₂.map ι₂ ≫ 𝟙 (F₂.obj c₂.pt)
    rw [← Category.assoc, h₂, Category.assoc, h₁, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Lift a pair of colimit cocones `c₁` of `D ⋙ π₁ F₁ F₂` and `c₂` of `D ⋙ π₂ F₁ F₂` (preserved
by `F₁` and `F₂`) to a cocone under `D` in `CategoricalPullback F₁ F₂`. -/
@[expose, implicit_reducible, simps! pt_fst pt_snd ι_app_fst ι_app_snd]
noncomputable def coconeOfPreserves {D : J ⥤ CategoricalPullback F₁ F₂}
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂]
    {c₁ : Cocone (D ⋙ π₁ F₁ F₂)} {c₂ : Cocone (D ⋙ π₂ F₁ F₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) : Cocone D where
  pt :=
    { fst := c₁.pt
      snd := c₂.pt
      iso := isoOfPreserves hc₁ hc₂ }
  ι :=
    { app := fun j ↦
        { fst := c₁.ι.app j
          snd := c₂.ι.app j
          w := (isColimitOfPreserves F₁ hc₁).fac (colimitAuxCoconeFst c₂) j }
      naturality := fun _ _ u ↦ hom_ext
        (by simpa [π₁] using c₁.w u)
        (by simpa [π₂] using c₂.w u) }

/-- Compatibility of the forward structural isomorphism of `coconeOfPreserves hc₁ hc₂` with the
cocone legs. -/
@[reassoc (attr := simp)]
lemma map_ι_comp_coconeOfPreserves_pt_iso_hom {D : J ⥤ CategoricalPullback F₁ F₂}
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂]
    {c₁ : Cocone (D ⋙ π₁ F₁ F₂)} {c₂ : Cocone (D ⋙ π₂ F₁ F₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) (j : J) :
    F₁.map (c₁.ι.app j) ≫ (coconeOfPreserves hc₁ hc₂).pt.iso.hom =
      (D.obj j).iso.hom ≫ F₂.map (c₂.ι.app j) :=
  ((coconeOfPreserves hc₁ hc₂).ι.app j).w

/-- Compatibility of the inverse structural isomorphism of `coconeOfPreserves hc₁ hc₂` with the
cocone legs. -/
@[reassoc (attr := simp)]
lemma map_ι_comp_coconeOfPreserves_pt_iso_inv {D : J ⥤ CategoricalPullback F₁ F₂}
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂]
    {c₁ : Cocone (D ⋙ π₁ F₁ F₂)} {c₂ : Cocone (D ⋙ π₂ F₁ F₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) (j : J) :
    F₂.map (c₂.ι.app j) ≫ (coconeOfPreserves hc₁ hc₂).pt.iso.inv =
      (D.obj j).iso.inv ≫ F₁.map (c₁.ι.app j) :=
  ((coconeOfPreserves hc₁ hc₂).ι.app j).w'

/-- The lifted cocone `coconeOfPreserves hc₁ hc₂` is a colimit cocone in
`CategoricalPullback F₁ F₂`. -/
@[expose]
noncomputable def isColimitCoconeOfPreserves {D : J ⥤ CategoricalPullback F₁ F₂}
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂]
    {c₁ : Cocone (D ⋙ π₁ F₁ F₂)} {c₂ : Cocone (D ⋙ π₂ F₁ F₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) :
    IsColimit (coconeOfPreserves hc₁ hc₂) where
  desc s :=
    { fst := hc₁.desc ((π₁ F₁ F₂).mapCocone s)
      snd := hc₂.desc ((π₂ F₁ F₂).mapCocone s)
      w := by
        refine (isColimitOfPreserves F₁ hc₁).hom_ext fun j ↦ ?_
        let d₁ : c₁.pt ⟶ s.pt.fst := hc₁.desc ((π₁ F₁ F₂).mapCocone s)
        let d₂ : c₂.pt ⟶ s.pt.snd := hc₂.desc ((π₂ F₁ F₂).mapCocone s)
        let ι₁ : (D.obj j).fst ⟶ c₁.pt := c₁.ι.app j
        let ι₂ : (D.obj j).snd ⟶ c₂.pt := c₂.ι.app j
        have hf₁ : ι₁ ≫ d₁ = (s.ι.app j).fst := hc₁.fac ((π₁ F₁ F₂).mapCocone s) j
        have hf₂ : ι₂ ≫ d₂ = (s.ι.app j).snd := hc₂.fac ((π₂ F₁ F₂).mapCocone s) j
        have hpt : F₁.map ι₁ ≫ (coconeOfPreserves hc₁ hc₂).pt.iso.hom =
            (D.obj j).iso.hom ≫ F₂.map ι₂ :=
          map_ι_comp_coconeOfPreserves_pt_iso_hom hc₁ hc₂ j
        change F₁.map ι₁ ≫ (F₁.map d₁ ≫ s.pt.iso.hom) =
          F₁.map ι₁ ≫ ((coconeOfPreserves hc₁ hc₂).pt.iso.hom ≫ F₂.map d₂)
        rw [← F₁.map_comp_assoc, hf₁, ← Category.assoc, hpt, Category.assoc, ← F₂.map_comp, hf₂]
        exact (s.ι.app j).w }
  fac s j := hom_ext
    (dsimp% hc₁.fac ((π₁ F₁ F₂).mapCocone s) j)
    (dsimp% hc₂.fac ((π₂ F₁ F₂).mapCocone s) j)
  uniq s m hm := hom_ext
    (hc₁.hom_ext fun j ↦
      (congrArg Hom.fst (hm j)).trans (hc₁.fac ((π₁ F₁ F₂).mapCocone s) j).symm)
    (hc₂.hom_ext fun j ↦
      (congrArg Hom.snd (hm j)).trans (hc₂.fac ((π₂ F₁ F₂).mapCocone s) j).symm)

/-- Whenever `F₁` preserves the colimit of `D ⋙ π₁ F₁ F₂` and `F₂` preserves the colimit of
`D ⋙ π₂ F₁ F₂`, `projProd F₁ F₂` creates the colimit of `D`. -/
noncomputable instance instCreatesColimitProjProd (D : J ⥤ CategoricalPullback F₁ F₂)
    [PreservesColimit (D ⋙ π₁ F₁ F₂) F₁] [PreservesColimit (D ⋙ π₂ F₁ F₂) F₂] :
    CreatesColimit D (projProd F₁ F₂) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone :=
        coconeOfPreserves (isColimitMapCoconeProdFst hc) (isColimitMapCoconeProdSnd hc)
      validLift := Cocone.ext (Iso.refl c.pt) fun j ↦ Category.comp_id (c.ι.app j)
      makesColimit :=
        isColimitCoconeOfPreserves (isColimitMapCoconeProdFst hc) (isColimitMapCoconeProdSnd hc) }

/-- Whenever `F₁` and `F₂` preserve colimits of shape `J`, `projProd F₁ F₂` creates colimits of
shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeProjProd
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    CreatesColimitsOfShape J (projProd F₁ F₂) where

/-- When `K₁` and `K₂` have colimits of shape `J` preserved by `F₁` and `F₂`,
`CategoricalPullback F₁ F₂` has colimits of shape `J`. -/
theorem hasColimitsOfShape [HasColimitsOfShape J K₁] [HasColimitsOfShape J K₂]
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    HasColimitsOfShape J (CategoricalPullback F₁ F₂) :=
  have _ := Prod.hasColimitsOfShape (C₁ := K₁) (C₂ := K₂) (J := J)
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (projProd F₁ F₂)

/-- When `K₁` and `K₂` have colimits of shape `J` preserved by `F₁` and `F₂`, `projProd F₁ F₂`
preserves colimits of shape `J`. -/
instance instPreservesColimitsOfShapeProjProd [HasColimitsOfShape J K₁] [HasColimitsOfShape J K₂]
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    PreservesColimitsOfShape J (projProd F₁ F₂) :=
  have _ := Prod.hasColimitsOfShape (C₁ := K₁) (C₂ := K₂) (J := J)
  have _ := hasColimitsOfShape (F₁ := F₁) (F₂ := F₂) (J := J)
  inferInstance

/-- When `K₁` and `K₂` have colimits of shape `J` preserved by `F₁` and `F₂`, `π₁ F₁ F₂`
preserves colimits of shape `J`. -/
theorem preservesColimitsOfShape_pi₁ [HasColimitsOfShape J K₁] [HasColimitsOfShape J K₂]
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    PreservesColimitsOfShape J (π₁ F₁ F₂) :=
  have _ := Prod.preservesColimitsOfShape_fst (C₁ := K₁) (C₂ := K₂) (J := J)
  preservesColimitsOfShape_of_natIso (projProdCompFst F₁ F₂)

/-- When `K₁` and `K₂` have colimits of shape `J` preserved by `F₁` and `F₂`, `π₂ F₁ F₂`
preserves colimits of shape `J`. -/
theorem preservesColimitsOfShape_pi₂ [HasColimitsOfShape J K₁] [HasColimitsOfShape J K₂]
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    PreservesColimitsOfShape J (π₂ F₁ F₂) :=
  have _ := Prod.preservesColimitsOfShape_snd (C₁ := K₁) (C₂ := K₂) (J := J)
  preservesColimitsOfShape_of_natIso (projProdCompSnd F₁ F₂)

/-- When `K₁` and `K₂` have `κ`-filtered colimits and `F₁, F₂` are `κ`-accessible,
`CategoricalPullback F₁ F₂` has `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K₁ κ] [HasCardinalFilteredColimits.{w} K₂ κ]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ] :
    HasCardinalFilteredColimits.{w} (CategoricalPullback F₁ F₂) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J K₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := K₁) (κ := κ) J
    have : HasColimitsOfShape J K₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := K₂) (κ := κ) J
    have : PreservesColimitsOfShape J F₁ := F₁.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J F₂ := F₂.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact hasColimitsOfShape

/-- When `K₁` and `K₂` have `κ`-filtered colimits and `F₁, F₂` are `κ`-accessible,
`projProd F₁ F₂` is `κ`-accessible. -/
instance instIsCardinalAccessibleProjProd (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K₁ κ] [HasCardinalFilteredColimits.{w} K₂ κ]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ] :
    Functor.IsCardinalAccessible (projProd F₁ F₂) κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J K₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := K₁) (κ := κ) J
    have : HasColimitsOfShape J K₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := K₂) (κ := κ) J
    have : PreservesColimitsOfShape J F₁ := F₁.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J F₂ := F₂.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- When `K₁` and `K₂` have `κ`-filtered colimits and `F₁, F₂` are `κ`-accessible, `π₁ F₁ F₂` is
`κ`-accessible. -/
theorem isCardinalAccessible_pi₁ (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K₁ κ] [HasCardinalFilteredColimits.{w} K₂ κ]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ] :
    Functor.IsCardinalAccessible (π₁ F₁ F₂) κ :=
  have _ := Prod.isCardinalAccessible_fst (C₁ := K₁) (C₂ := K₂) κ
  Functor.isCardinalAccessible_of_natIso (projProdCompFst F₁ F₂) κ

/-- When `K₁` and `K₂` have `κ`-filtered colimits and `F₁, F₂` are `κ`-accessible, `π₂ F₁ F₂` is
`κ`-accessible. -/
theorem isCardinalAccessible_pi₂ (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K₁ κ] [HasCardinalFilteredColimits.{w} K₂ κ]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ] :
    Functor.IsCardinalAccessible (π₂ F₁ F₂) κ :=
  have _ := Prod.isCardinalAccessible_snd (C₁ := K₁) (C₂ := K₂) κ
  Functor.isCardinalAccessible_of_natIso (projProdCompSnd F₁ F₂) κ

/-- A functor `C ⥤ L₁ × L₂` preserves colimits of shape `J` whenever its two component functors
preserve colimits of shape `J` (without assuming colimits exist in `L₁` or `L₂`). -/
private lemma preservesColimitsOfShape_prod'
    {C : Type*} [Category* C] {L₁ : Type*} [Category* L₁] {L₂ : Type*} [Category* L₂]
    (H₁ : C ⥤ L₁) (H₂ : C ⥤ L₂) (J : Type w) [Category.{w'} J]
    [PreservesColimitsOfShape J H₁] [PreservesColimitsOfShape J H₂] :
    PreservesColimitsOfShape J (H₁.prod' H₂) where
  preservesColimit {_D} :=
    { preserves {c} hc := ⟨Prod.isColimitOfPair ((H₁.prod' H₂).mapCocone c)
        (isColimitOfPreserves H₁ hc) (isColimitOfPreserves H₂ hc)⟩ }

/-- A functor `C ⥤ L₁ × L₂` is `κ`-accessible whenever both component functors are `κ`-accessible
(without assuming `κ`-filtered colimits in `L₁` or `L₂`). -/
private lemma isCardinalAccessible_prod'
    {C : Type*} [Category* C] {L₁ : Type*} [Category* L₁] {L₂ : Type*} [Category* L₂]
    (H₁ : C ⥤ L₁) (H₂ : C ⥤ L₂) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [Functor.IsCardinalAccessible H₁ κ] [Functor.IsCardinalAccessible H₂ κ] :
    Functor.IsCardinalAccessible (H₁.prod' H₂) κ where
  preservesColimitOfShape J _ _ := by
    have : PreservesColimitsOfShape J H₁ := H₁.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J H₂ := H₂.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact preservesColimitsOfShape_prod' H₁ H₂ J

/-- If `K₁` and `K₂` have `κ`-filtered colimits, `F₁` and `F₂` are `κ`-accessible, and
`X.fst`, `X.snd`, `F₁.obj X.fst`, `F₂.obj X.snd` are all `κ`-presentable, then `X` is
`κ`-presentable in `CategoricalPullback F₁ F₂`. -/
lemma isCardinalPresentable_of_components (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K₁ κ] [HasCardinalFilteredColimits.{w} K₂ κ]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    (X : CategoricalPullback F₁ F₂)
    [IsCardinalPresentable X.fst κ] [IsCardinalPresentable X.snd κ]
    [IsCardinalPresentable (F₁.obj X.fst) κ] [IsCardinalPresentable (F₂.obj X.snd) κ] :
    IsCardinalPresentable X κ := by
  -- Step 1: Establish `κ`-presentability in the product `K₁ × K₂` and first inserter `D₁`.
  let F₁' := CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁
  let F₂' := CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂
  have _ : HasCardinalFilteredColimits.{w} (K₁ × K₂) κ := Prod.hasCardinalFilteredColimits κ
  have _ := Prod.isCardinalAccessible_fst (C₁ := K₁) (C₂ := K₂) κ
  have _ := Prod.isCardinalAccessible_snd (C₁ := K₁) (C₂ := K₂) κ
  have _ : Functor.IsCardinalAccessible F₁' κ := inferInstance
  have _ : Functor.IsCardinalAccessible F₂' κ := inferInstance
  have _ : IsCardinalPresentable (X.fst, X.snd) κ :=
    (Prod.isCardinalPresentable_iff (X.fst, X.snd)).2 ⟨inferInstance, inferInstance⟩
  let E₁ : iteratedInserterOne F₁ F₂ := { obj := (X.fst, X.snd), hom := X.iso.hom }
  have _ : IsCardinalPresentable (F₁'.obj E₁.obj) κ := by
    dsimp [F₁', E₁]; infer_instance
  have hE₁ : IsCardinalPresentable E₁ κ :=
    Inserter.isCardinalPresentable_of_obj (F := F₁') (G := F₂') κ E₁
  -- Step 2: Lift `κ`-presentability across the second inserter `D₂`.
  have _ : HasCardinalFilteredColimits.{w} (iteratedInserterOne F₁ F₂) κ :=
    Inserter.hasCardinalFilteredColimits κ
  have _ : Functor.IsCardinalAccessible (Inserter.proj F₁' F₂') κ :=
    Inserter.isCardinalAccessible_proj κ
  let G₁ := Inserter.proj F₁' F₂' ⋙ F₂'
  let G₂ := Inserter.proj F₁' F₂' ⋙ F₁'
  have _ : Functor.IsCardinalAccessible G₁ κ := inferInstance
  have _ : Functor.IsCardinalAccessible G₂ κ := inferInstance
  let E₂ : iteratedInserterTwo F₁ F₂ := { obj := E₁, hom := X.iso.inv }
  have _ : IsCardinalPresentable (G₁.obj E₂.obj) κ := by
    dsimp [G₁, E₂, E₁, F₂']; infer_instance
  have hE₂ : IsCardinalPresentable E₂ κ :=
    Inserter.isCardinalPresentable_of_obj (F := G₁) (G := G₂) κ E₂
  -- Step 3: Pass to the realizing equifier and transport along `equivIteratedInserterEquifier`.
  have _ : HasCardinalFilteredColimits.{w} (iteratedInserterTwo F₁ F₂) κ :=
    Inserter.hasCardinalFilteredColimits κ
  have _ : Functor.IsCardinalAccessible (Inserter.proj G₁ G₂) κ :=
    Inserter.isCardinalAccessible_proj κ
  have _ : Functor.IsCardinalAccessible (iteratedEquifierTarget F₁ F₂) κ :=
    isCardinalAccessible_prod'
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₁')
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₂') κ
  let E : Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂) :=
    (equivIteratedInserterEquifier F₁ F₂).functor.obj X
  have _ : IsCardinalPresentable E.obj κ := by
    dsimp [E, equivIteratedInserterEquifier, toIteratedEquifier]
    exact hE₂
  have hE : IsCardinalPresentable E κ :=
    Equifier.isCardinalPresentable_of_obj (iteratedEquifierLeft F₁ F₂)
      (iteratedEquifierRight F₁ F₂) κ E
  have _ := hasCardinalFilteredColimits (F₁ := F₁) (F₂ := F₂) κ
  exact (isCardinalPresentable_iff_of_isEquivalence X κ
    (equivIteratedInserterEquifier F₁ F₂).functor).1 hE

end Colimits

section Accessibility

variable {K₁ : Type u₁} [Category.{v₁} K₁] {K₂ : Type u₂} [Category.{v₂} K₂]
variable {L : Type u₃} [Category.{v₃} L]

/-- In a binary product `L₁ × L₂`, an object `(Y₁, Y₂)` is `κ`-presentable whenever `Y₁` and `Y₂`
are `κ`-presentable, with **no** colimit-existence assumptions on `L₁` or `L₂`. -/
private lemma isCardinalPresentable_prod_of_components
    {L₁ : Type*} [Category* L₁] {L₂ : Type*} [Category* L₂]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (Y : L₁ × L₂)
    [IsCardinalPresentable Y.1 κ] [IsCardinalPresentable Y.2 κ] :
    IsCardinalPresentable Y κ := by
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have hc₁ : IsColimit ((CategoryTheory.Prod.fst L₁ L₂).mapCocone c) :=
    isColimitMapCoconeProdFst hc
  have hc₂ : IsColimit ((CategoryTheory.Prod.snd L₁ L₂).mapCocone c) :=
    isColimitMapCoconeProdSnd hc
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · -- Step 1: Factor both coordinates through filtered stages and join via `IsFiltered.max`.
    obtain ⟨j₁, p₁, hp₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc₁ g.1
    obtain ⟨j₂, p₂, hp₂⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc₂ g.2
    refine ⟨IsFiltered.max j₁ j₂, (p₁ ≫ (D.map (IsFiltered.leftToMax j₁ j₂)).1,
      p₂ ≫ (D.map (IsFiltered.rightToMax j₁ j₂)).2), ?_⟩
    ext
    · have hw := congrArg _root_.Prod.fst (c.w (IsFiltered.leftToMax j₁ j₂))
      dsimp at hp₁ hw ⊢
      rw [Category.assoc, hw, hp₁]
    · have hw := congrArg _root_.Prod.snd (c.w (IsFiltered.rightToMax j₁ j₂))
      dsimp at hp₂ hw ⊢
      rw [Category.assoc, hw, hp₂]
  · -- Step 2: Equalize both coordinates separately and coequalize the transitioning arrows.
    obtain ⟨k₁, a₁, ha₁⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' κ hc₁ f₁.1 f₂.1
        (congrArg _root_.Prod.fst hf)
    obtain ⟨k₂, a₂, ha₂⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' κ hc₂ f₁.2 f₂.2
        (congrArg _root_.Prod.snd hf)
    let m := IsFiltered.max k₁ k₂
    let b₁ : k₁ ⟶ m := IsFiltered.leftToMax k₁ k₂
    let b₂ : k₂ ⟶ m := IsFiltered.rightToMax k₁ k₂
    let n := IsFiltered.coeq (a₁ ≫ b₁) (a₂ ≫ b₂)
    let h : m ⟶ n := IsFiltered.coeqHom (a₁ ≫ b₁) (a₂ ≫ b₂)
    refine ⟨n, (a₁ ≫ b₁) ≫ h, ?_⟩
    ext
    · change f₁.1 ≫ (D.map ((a₁ ≫ b₁) ≫ h)).1 = f₂.1 ≫ (D.map ((a₁ ≫ b₁) ≫ h)).1
      simp only [D.map_comp, prod_comp, ← Category.assoc]
      rw [show f₁.1 ≫ (D.map a₁).1 = f₂.1 ≫ (D.map a₁).1 from ha₁]
    · rw [IsFiltered.coeq_condition (a₁ ≫ b₁) (a₂ ≫ b₂)]
      change f₁.2 ≫ (D.map ((a₂ ≫ b₂) ≫ h)).2 = f₂.2 ≫ (D.map ((a₂ ≫ b₂) ≫ h)).2
      simp only [D.map_comp, prod_comp, ← Category.assoc]
      rw [show f₁.2 ≫ (D.map a₂).2 = f₂.2 ≫ (D.map a₂).2 from ha₂]

/-- Internal setup proving accessibility and the presentable-object characterization on the
realizing equifier category `Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂)`.
-/
private lemma accessible_realization
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L)
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {μ : Cardinal.{w}}
    [IsCardinalAccessibleCategory.{w} K₁ κ] [IsCardinalAccessibleCategory.{w} K₂ κ]
    [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K₁] [HasColimitsOfShape μ.ord.ToType K₂]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    [PreservesColimitsOfShape μ.ord.ToType F₁] [PreservesColimitsOfShape μ.ord.ToType F₂]
    (hF₁ : ∀ S : K₁, IsCardinalPresentable S κ → IsCardinalPresentable (F₁.obj S) κ)
    (hF₂ : ∀ S : K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w}
        (Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂)) κ ∧
      (∀ E : Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂),
        IsCardinalPresentable E κ ↔
          IsCardinalPresentable E.obj.obj.obj.1 κ ∧
            IsCardinalPresentable E.obj.obj.obj.2 κ) := by
  -- Step 1: Accessibility and chain colimits for `K₁ × K₂` and the first inserter `D₁`.
  let F₁' := CategoryTheory.Prod.fst K₁ K₂ ⋙ F₁
  let F₂' := CategoryTheory.Prod.snd K₁ K₂ ⋙ F₂
  have _ : IsCardinalAccessibleCategory.{w} (K₁ × K₂) κ :=
    Prod.isCardinalAccessibleCategory κ
  have _ : HasColimitsOfShape μ.ord.ToType (K₁ × K₂) := Prod.hasColimitsOfShape
  have _ := Prod.preservesColimitsOfShape_fst (C₁ := K₁) (C₂ := K₂) (J := μ.ord.ToType)
  have _ := Prod.preservesColimitsOfShape_snd (C₁ := K₁) (C₂ := K₂) (J := μ.ord.ToType)
  have _ := Prod.isCardinalAccessible_fst (C₁ := K₁) (C₂ := K₂) κ
  have _ := Prod.isCardinalAccessible_snd (C₁ := K₁) (C₂ := K₂) κ
  have hF₁'_pres : ∀ S : K₁ × K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₁'.obj S) κ :=
    fun S hS ↦ hF₁ S.1 ((Prod.isCardinalPresentable_iff S).1 hS).1
  have hF₂'_pres : ∀ S : K₁ × K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₂'.obj S) κ :=
    fun S hS ↦ hF₂ S.2 ((Prod.isCardinalPresentable_iff S).1 hS).2
  have _ : IsCardinalAccessibleCategory.{w} (iteratedInserterOne F₁ F₂) κ :=
    Inserter.isCardinalAccessibleCategory F₁' F₂' hF₁'_pres hμ_inf hμκ
  have hD₁_pres : ∀ E₁ : iteratedInserterOne F₁ F₂,
      IsCardinalPresentable E₁ κ ↔ IsCardinalPresentable E₁.obj κ :=
    Inserter.isCardinalPresentable_iff F₁' F₂' hF₁'_pres hμ_inf hμκ
  have _ : HasColimitsOfShape μ.ord.ToType (iteratedInserterOne F₁ F₂) :=
    Inserter.hasColimitsOfShape
  have _ : PreservesColimitsOfShape μ.ord.ToType (Inserter.proj F₁' F₂') :=
    Inserter.preservesColimitsOfShape_proj
  have _ := Inserter.isCardinalAccessible_proj (F := F₁') (G := F₂') κ
  -- Step 2: Apply asymmetric inserter accessibility to the second inserter `D₂`.
  let G₁ := Inserter.proj F₁' F₂' ⋙ F₂'
  let G₂ := Inserter.proj F₁' F₂' ⋙ F₁'
  have hG₁_pres : ∀ S : iteratedInserterOne F₁ F₂,
      IsCardinalPresentable S κ → IsCardinalPresentable (G₁.obj S) κ :=
    fun S hS ↦ hF₂'_pres S.obj ((hD₁_pres S).1 hS)
  have _ : IsCardinalAccessibleCategory.{w} (iteratedInserterTwo F₁ F₂) κ :=
    Inserter.isCardinalAccessibleCategory G₁ G₂ hG₁_pres hμ_inf hμκ
  have hD₂_pres : ∀ E₂ : iteratedInserterTwo F₁ F₂,
      IsCardinalPresentable E₂ κ ↔ IsCardinalPresentable E₂.obj κ :=
    Inserter.isCardinalPresentable_iff G₁ G₂ hG₁_pres hμ_inf hμκ
  have _ : HasColimitsOfShape μ.ord.ToType (iteratedInserterTwo F₁ F₂) :=
    Inserter.hasColimitsOfShape
  have _ : PreservesColimitsOfShape μ.ord.ToType (Inserter.proj G₁ G₂) :=
    Inserter.preservesColimitsOfShape_proj
  have _ := Inserter.isCardinalAccessible_proj (F := G₁) (G := G₂) κ
  -- Step 3: Verify `κ`-accessibility, chain preservation, and presentable preservation for `Φ`.
  have _ : Functor.IsCardinalAccessible (iteratedEquifierTarget F₁ F₂) κ :=
    isCardinalAccessible_prod'
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₁')
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₂') κ
  have _ : PreservesColimitsOfShape μ.ord.ToType (iteratedEquifierTarget F₁ F₂) :=
    preservesColimitsOfShape_prod'
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₁')
      (Inserter.proj G₁ G₂ ⋙ Inserter.proj F₁' F₂' ⋙ F₂') μ.ord.ToType
  have hΦ_pres : ∀ S : iteratedInserterTwo F₁ F₂,
      IsCardinalPresentable S κ →
        IsCardinalPresentable ((iteratedEquifierTarget F₁ F₂).obj S) κ := by
    intro S hS
    have hSobj : IsCardinalPresentable S.obj.obj κ := (hD₁_pres S.obj).1 ((hD₂_pres S).1 hS)
    have hScomp := (Prod.isCardinalPresentable_iff S.obj.obj).1 hSobj
    have _ : IsCardinalPresentable ((iteratedEquifierTarget F₁ F₂).obj S).1 κ :=
      hF₁ S.obj.obj.1 hScomp.1
    have _ : IsCardinalPresentable ((iteratedEquifierTarget F₁ F₂).obj S).2 κ :=
      hF₂ S.obj.obj.2 hScomp.2
    exact isCardinalPresentable_prod_of_components ((iteratedEquifierTarget F₁ F₂).obj S)
  -- Step 4: Conclude via Positselski's asymmetric equifier accessibility theorem.
  have hEq_acc : IsCardinalAccessibleCategory.{w}
      (Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂)) κ :=
    Equifier.isCardinalAccessibleCategory (iteratedEquifierLeft F₁ F₂)
      (iteratedEquifierRight F₁ F₂) hΦ_pres hμ_inf hμκ
  refine ⟨hEq_acc, fun E ↦ ?_⟩
  have h1 := Equifier.isCardinalPresentable_iff (iteratedEquifierLeft F₁ F₂)
    (iteratedEquifierRight F₁ F₂) hΦ_pres hμ_inf hμκ E
  exact h1.trans ((hD₂_pres E.obj).trans ((hD₁_pres E.obj.obj).trans
    (Prod.isCardinalPresentable_iff E.obj.obj.obj)))

/-- Accessible Pseudopullback Theorem (accessibility): for a regular cardinal `κ` and an infinite
cardinal `μ < κ`, if `K₁, K₂` are `κ`-accessible categories admitting `μ.ord.ToType`-chain
colimits, `L` is locally `w`-small, and `F₁ : K₁ ⥤ L`, `F₂ : K₂ ⥤ L` are `κ`-accessible functors
preserving `μ.ord.ToType`-chain colimits and sending `κ`-presentable objects to `κ`-presentable
objects, then `CategoricalPullback F₁ F₂` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L)
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {μ : Cardinal.{w}}
    [IsCardinalAccessibleCategory.{w} K₁ κ] [IsCardinalAccessibleCategory.{w} K₂ κ]
    [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K₁] [HasColimitsOfShape μ.ord.ToType K₂]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    [PreservesColimitsOfShape μ.ord.ToType F₁] [PreservesColimitsOfShape μ.ord.ToType F₂]
    (hF₁ : ∀ S : K₁, IsCardinalPresentable S κ → IsCardinalPresentable (F₁.obj S) κ)
    (hF₂ : ∀ S : K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (CategoricalPullback F₁ F₂) κ := by
  have _ := locallySmall F₁ F₂
  have _ := hasCardinalFilteredColimits (F₁ := F₁) (F₂ := F₂) κ
  have : IsCardinalAccessibleCategory.{w}
      (Equifier (iteratedEquifierLeft F₁ F₂) (iteratedEquifierRight F₁ F₂)) κ :=
    (accessible_realization F₁ F₂ hF₁ hF₂ hμ_inf hμκ).1
  exact (equivIteratedInserterEquifier F₁ F₂).symm.isCardinalAccessibleCategory κ

/-- Accessible Pseudopullback Theorem (presentable objects): under the hypotheses of the Accessible
Pseudopullback Theorem, an object `X : CategoricalPullback F₁ F₂` is `κ`-presentable if and only
if `X.fst` is `κ`-presentable in `K₁` and `X.snd` is `κ`-presentable in `K₂`. -/
theorem isCardinalPresentable_iff
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L)
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {μ : Cardinal.{w}}
    [IsCardinalAccessibleCategory.{w} K₁ κ] [IsCardinalAccessibleCategory.{w} K₂ κ]
    [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K₁] [HasColimitsOfShape μ.ord.ToType K₂]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    [PreservesColimitsOfShape μ.ord.ToType F₁] [PreservesColimitsOfShape μ.ord.ToType F₂]
    (hF₁ : ∀ S : K₁, IsCardinalPresentable S κ → IsCardinalPresentable (F₁.obj S) κ)
    (hF₂ : ∀ S : K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (X : CategoricalPullback F₁ F₂) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ := by
  have _ := hasCardinalFilteredColimits (F₁ := F₁) (F₂ := F₂) κ
  obtain ⟨_, hEq_iff⟩ := accessible_realization F₁ F₂ hF₁ hF₂ hμ_inf hμκ
  have hiff := hEq_iff ((equivIteratedInserterEquifier F₁ F₂).functor.obj X)
  dsimp [equivIteratedInserterEquifier, toIteratedEquifier] at hiff
  exact (isCardinalPresentable_iff_of_isEquivalence X κ
    (equivIteratedInserterEquifier F₁ F₂).functor).symm.trans hiff

/-- Accessible Pseudopullback Theorem (local presentability): if in addition `K₁, K₂` are locally
`κ`-presentable and `F₁, F₂` preserve all small colimits, then `CategoricalPullback F₁ F₂` is
locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L)
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {μ : Cardinal.{w}}
    [IsCardinalLocallyPresentable.{w} K₁ κ] [IsCardinalLocallyPresentable.{w} K₂ κ]
    [LocallySmall.{w} L]
    [PreservesColimitsOfSize.{w, w} F₁] [PreservesColimitsOfSize.{w, w} F₂]
    (hF₁ : ∀ S : K₁, IsCardinalPresentable S κ → IsCardinalPresentable (F₁.obj S) κ)
    (hF₂ : ∀ S : K₂, IsCardinalPresentable S κ → IsCardinalPresentable (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalLocallyPresentable.{w} (CategoricalPullback F₁ F₂) κ :=
  have _ : IsCardinalAccessibleCategory.{w} (CategoricalPullback F₁ F₂) κ :=
    isCardinalAccessibleCategory F₁ F₂ hF₁ hF₂ hμ_inf hμκ
  have _ : HasColimitsOfSize.{w, w} (CategoricalPullback F₁ F₂) :=
    ⟨fun _ _ ↦ hasColimitsOfShape⟩
  {}

end Accessibility

section Witnesses

/-- Concrete positive `[Nontrivial]` witness on `Type 0`: for `F₁ = F₂ = 𝟭 (Type 0)`, `κ = ℵ₁`,
and `μ = ℵ₀`, `CategoricalPullback F₁ F₂` is `ℵ₁`-accessible and locally `ℵ₁`-presentable,
`(ℕ, ℕ, Iso.refl ℕ)` is `ℵ₁`-presentable, and morphisms from `(PUnit, PUnit, Iso.refl _)` to
`(Bool, Bool, Iso.refl _)` are nontrivial. -/
theorem natRefl_isCardinalLocallyPresentable_witness :
    let F : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    let X : CategoricalPullback F F := { fst := ℕ, snd := ℕ, iso := Iso.refl ℕ }
    let P : CategoricalPullback F F := { fst := PUnit.{1}, snd := PUnit.{1}, iso := Iso.refl _ }
    let B : CategoricalPullback F F := { fst := Bool, snd := Bool, iso := Iso.refl _ }
    IsCardinalLocallyPresentable.{0} (CategoricalPullback F F) (Order.succ Cardinal.aleph0.{0}) ∧
      IsCardinalAccessibleCategory.{0} (CategoricalPullback F F) (Order.succ Cardinal.aleph0.{0}) ∧
      IsCardinalPresentable X (Order.succ Cardinal.aleph0.{0}) ∧
      Nontrivial (P ⟶ B) := by
  let F : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hμκ : Cardinal.aleph0.{0} < κ := Order.lt_succ _
  let X : CategoricalPullback F F := { fst := ℕ, snd := ℕ, iso := Iso.refl ℕ }
  let P : CategoricalPullback F F := { fst := PUnit.{1}, snd := PUnit.{1}, iso := Iso.refl _ }
  let B : CategoricalPullback F F := { fst := Bool, snd := Bool, iso := Iso.refl _ }
  have hloc : IsCardinalLocallyPresentable.{0} (CategoricalPullback F F) κ :=
    isCardinalLocallyPresentable F F (μ := Cardinal.aleph0.{0}) (fun _ h ↦ h) (fun _ h ↦ h)
      le_rfl hμκ
  have hacc : IsCardinalAccessibleCategory.{0} (CategoricalPullback F F) κ := inferInstance
  have hnat : IsCardinalPresentable (ℕ : Type 0) κ := by
    rw [Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt]
    simpa using hμκ
  have hX : IsCardinalPresentable X κ :=
    (isCardinalPresentable_iff F F (μ := Cardinal.aleph0.{0}) (fun _ h ↦ h) (fun _ h ↦ h)
      le_rfl hμκ X).2 ⟨hnat, hnat⟩
  have hnontriv : Nontrivial (P ⟶ B) :=
    ⟨⟨{ fst := TypeCat.ofHom fun _ ↦ true
        snd := TypeCat.ofHom fun _ ↦ true },
      { fst := TypeCat.ofHom fun _ ↦ false
        snd := TypeCat.ofHom fun _ ↦ false },
      fun h ↦ Bool.noConfusion (congrArg (fun f ↦ f.fst PUnit.unit) h)⟩⟩
  exact ⟨hloc, hacc, hX, hnontriv⟩

/-- Sharpness `[Nontrivial]` witness: when `F₁ : Type 0 ⥤ Type 0` is `X ↦ X × X` (failing to
preserve binary coproducts) and `F₂ = 𝟭 (Type 0)`, on `A := (PUnit, PUnit, ...)` the binary
coproduct `(PUnit ⊕ PUnit, PUnit ⊕ PUnit)` in `Type 0 × Type 0` cannot be lifted to any object
`Z : CategoricalPullback F₁ F₂`, so `projProd F₁ F₂` fails to create the binary coproduct of `A`
with itself (while `A ⟶ B` is nontrivial for `B := (Bool, Bool × Bool, ...)`). -/
theorem not_createsColimit_binaryCoproduct_when_F₁_fails :
    ∃ (F₁ F₂ : Type 0 ⥤ Type 0) (A B : CategoricalPullback F₁ F₂),
      Nontrivial (A ⟶ B) ∧
      (¬ ∃ Z : CategoricalPullback F₁ F₂,
        Nonempty ((projProd F₁ F₂).obj Z ≅ (A.fst ⊕ A.fst, A.snd ⊕ A.snd))) ∧
      ¬ Nonempty (CreatesColimit (pair A A) (projProd F₁ F₂)) := by
  -- Step 1: Construct `F₁(X) = X × X`, `F₂ = Id`, and nontrivial objects `A, B`.
  let F₁ : Type 0 ⥤ Type 0 :=
    { obj := fun X ↦ X × X
      map := fun f ↦ TypeCat.ofHom fun p ↦ (f p.1, f p.2) }
  let F₂ : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
  let A : CategoricalPullback F₁ F₂ :=
    { fst := PUnit.{1}
      snd := PUnit.{1}
      iso :=
        { hom := TypeCat.ofHom fun _ ↦ PUnit.unit
          inv := TypeCat.ofHom fun _ ↦ (PUnit.unit, PUnit.unit) } }
  let B : CategoricalPullback F₁ F₂ :=
    { fst := Bool
      snd := Bool × Bool
      iso := Iso.refl (Bool × Bool) }
  -- Step 2: Show `(PUnit ⊕ PUnit, PUnit ⊕ PUnit)` cannot lift across `projProd` (`4 ≠ 2`).
  have hnolift : ¬ ∃ Z : CategoricalPullback F₁ F₂,
      Nonempty ((projProd F₁ F₂).obj Z ≅ (A.fst ⊕ A.fst, A.snd ⊕ A.snd)) := by
    rintro ⟨Z, ⟨e⟩⟩
    let e₁ : Z.fst ≅ PUnit.{1} ⊕ PUnit.{1} := (CategoryTheory.Prod.fst _ _).mapIso e
    let e₂ : Z.snd ≅ PUnit.{1} ⊕ PUnit.{1} := (CategoryTheory.Prod.snd _ _).mapIso e
    let eiso : (PUnit.{1} ⊕ PUnit.{1}) × (PUnit.{1} ⊕ PUnit.{1}) ≃ PUnit.{1} ⊕ PUnit.{1} :=
      (F₁.mapIso e₁.symm ≪≫ Z.iso ≪≫ F₂.mapIso e₂).toEquiv
    have hcard : ∀ x₁ x₂ x₃ x₄ : PUnit.{1} ⊕ PUnit.{1},
        x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄ ∨ x₂ = x₃ ∨ x₂ = x₄ ∨ x₃ = x₄ := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;> simp
    have hc := hcard
      (eiso (Sum.inl PUnit.unit, Sum.inl PUnit.unit))
      (eiso (Sum.inl PUnit.unit, Sum.inr PUnit.unit))
      (eiso (Sum.inr PUnit.unit, Sum.inl PUnit.unit))
      (eiso (Sum.inr PUnit.unit, Sum.inr PUnit.unit))
    rcases hc with h | h | h | h | h | h <;> exact absurd (eiso.injective h) (by decide)
  have hnontriv : Nontrivial (A ⟶ B) :=
    ⟨⟨{ fst := TypeCat.ofHom fun _ ↦ true
        snd := TypeCat.ofHom fun _ ↦ (true, true) },
      { fst := TypeCat.ofHom fun _ ↦ false
        snd := TypeCat.ofHom fun _ ↦ (false, false) },
      fun h ↦ Bool.noConfusion (congrArg (fun f ↦ f.fst PUnit.unit) h)⟩⟩
  -- Step 3: Rule out colimit creation by exhibiting the coproduct cocone in `Type 0 × Type 0`.
  refine ⟨F₁, F₂, A, B, hnontriv, hnolift, ?_⟩
  rintro ⟨hcreate⟩
  let cP : Cocone (pair PUnit.{1} PUnit.{1}) :=
    { pt := PUnit.{1} ⊕ PUnit.{1}
      ι :=
        { app := fun ⟨j⟩ ↦ WalkingPair.casesOn j (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)
          naturality := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨⟨rfl⟩⟩ <;> rfl } }
  have hcP : IsColimit cP :=
    { desc s := TypeCat.ofHom <| Sum.elim (s.ι.app ⟨WalkingPair.left⟩)
        (s.ι.app ⟨WalkingPair.right⟩)
      fac := by rintro s ⟨_ | _⟩ <;> ext ⟨⟩ <;> rfl
      uniq s m hm := by
        ext (⟨⟩ | ⟨⟩)
        · exact congrArg (fun f ↦ f PUnit.unit) (hm ⟨WalkingPair.left⟩)
        · exact congrArg (fun f ↦ f PUnit.unit) (hm ⟨WalkingPair.right⟩) }
  let e₁ : pair A A ⋙ projProd F₁ F₂ ⋙ CategoryTheory.Prod.fst (Type 0) (Type 0) ≅
      pair PUnit.{1} PUnit.{1} :=
    Discrete.natIso fun ⟨j⟩ ↦ WalkingPair.casesOn j (Iso.refl _) (Iso.refl _)
  let e₂ : pair A A ⋙ projProd F₁ F₂ ⋙ CategoryTheory.Prod.snd (Type 0) (Type 0) ≅
      pair PUnit.{1} PUnit.{1} :=
    Discrete.natIso fun ⟨j⟩ ↦ WalkingPair.casesOn j (Iso.refl _) (Iso.refl _)
  let cFst := (Cocone.precompose e₁.hom).obj cP
  let cSnd := (Cocone.precompose e₂.hom).obj cP
  have hcFst : IsColimit cFst := (IsColimit.precomposeHomEquiv e₁ cP).symm hcP
  have hcSnd : IsColimit cSnd := (IsColimit.precomposeHomEquiv e₂ cP).symm hcP
  let cProd : Cocone (pair A A ⋙ projProd F₁ F₂) :=
    { pt := (PUnit.{1} ⊕ PUnit.{1}, PUnit.{1} ⊕ PUnit.{1})
      ι :=
        { app := fun j ↦ (cFst.ι.app j, cSnd.ι.app j)
          naturality := fun _ _ f ↦ _root_.Prod.ext (cFst.w f) (cSnd.w f) } }
  have hcProd : IsColimit cProd :=
    Prod.isColimitOfPair cProd
      (IsColimit.ofIsoColimit hcFst (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))
      (IsColimit.ofIsoColimit hcSnd (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))
  let lift := CreatesColimit.lifts cProd hcProd
  let ptIso : (projProd F₁ F₂).obj lift.liftedCocone.pt ≅
      (A.fst ⊕ A.fst, A.snd ⊕ A.snd) :=
    { hom := lift.validLift.hom.hom
      inv := lift.validLift.inv.hom
      hom_inv_id := congrArg CoconeMorphism.hom lift.validLift.hom_inv_id
      inv_hom_id := congrArg CoconeMorphism.hom lift.validLift.inv_hom_id }
  exact hnolift ⟨lift.liftedCocone.pt, ⟨ptIso⟩⟩

end Witnesses

end CategoryTheory.Limits.CategoricalPullback
