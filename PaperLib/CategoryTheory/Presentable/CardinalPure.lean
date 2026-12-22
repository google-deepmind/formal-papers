module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Presentable.CardinalPure
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Stability of `κ`-Pure Morphisms and Accessibility of the Pure Wide Subcategory

This module extends `Mathlib.CategoryTheory.Presentable.CardinalPure` with the stability properties
of `κ`-pure morphisms, the wide subcategory `CardinalPureSubcategory C κ` of `κ`-pure morphisms (and
its finitary specialization `PureSubcategory.{w} C` at `κ = ℵ₀`), creation and preservation of
`κ`-filtered colimits by the forgetful inclusion `cardinalPureInclusion C κ`, and the theorem of
Adámek and Rosický that `CardinalPureSubcategory C κ` is an accessible category whenever `C` is
`κ`-accessible.

## Main declarations

- `CategoryTheory.instFactIsRegularAleph0`: global `Fact` instance recording regularity of `ℵ₀`.
- `CategoryTheory.CardinalPureSubcategory`, `CategoryTheory.cardinalPureInclusion`: the wide
  subcategory of `κ`-pure morphisms in `C` and its faithful inclusion functor into `C`.
- `CategoryTheory.PureSubcategory`, `CategoryTheory.pureInclusion`: the `ℵ₀`-pure wide subcategory
  and its inclusion functor.
- `CategoryTheory.CardinalPureSubcategory.isIso_iff`: a morphism in `CardinalPureSubcategory C κ` is
  an isomorphism if and only if its underlying morphism in `C` is an isomorphism.
- `CategoryTheory.instIsStableUnderRetractsIsCardinalPure`: `κ`-pure morphisms are stable under
  retracts in `Arrow C`.
- `CategoryTheory.instIsStableUnderCobaseChangeIsCardinalPure`: in a `κ`-accessible category with
  pushouts, `κ`-pure morphisms are stable under cobase change.
- `CategoryTheory.instIsStableUnderFiniteCoproductsIsCardinalPure`,
  `CategoryTheory.instIsStableUnderCoproductsIsCardinalPureAleph0`: stability of `κ`-pure morphisms
  under finite coproducts and of `ℵ₀`-pure morphisms under `w`-small coproducts.
- `CategoryTheory.instIsStableUnderFilteredColimitsIsCardinalPureAleph0`,
  `CategoryTheory.instIsStableUnderTransfiniteCompositionIsCardinalPureAleph0`: stability of
  `ℵ₀`-pure morphisms under `w`-small filtered colimits and transfinite compositions.
- `CategoryTheory.isCardinalPure_ι_app_of_isColimit`,
  `CategoryTheory.isCardinalPure_desc_of_isColimit`: `κ`-filtered colimit coprojections and induced
  mediating morphisms out of diagrams of `κ`-pure morphisms are `κ`-pure.
- `CategoryTheory.instHasColimitsOfShapeCardinalPureSubcategory`,
  `CategoryTheory.instPreservesColimitsOfShapeCardinalPureInclusion`,
  `CategoryTheory.instReflectsColimitsOfShapeCardinalPureInclusion`,
  `CategoryTheory.instHasCardinalFilteredColimitsCardinalPureSubcategory`,
  `CategoryTheory.instIsCardinalAccessibleCardinalPureInclusion`: `κ`-filtered colimits in
  `CardinalPureSubcategory C κ` and `κ`-accessibility of `cardinalPureInclusion C κ`.
- `CategoryTheory.isCardinalPresentable_of_cardinalPureSubcategory`: any `μ`-presentable object of
  `C` (`κ ≤ μ`) remains `μ`-presentable in `CardinalPureSubcategory C κ`.
- `CategoryTheory.instIsAccessibleCategoryCardinalPureSubcategory`,
  `CategoryTheory.isAccessibleCategory_cardinalPureSubcategory`,
  `CategoryTheory.instIsAccessibleCardinalPureInclusion`: when `C` is `κ`-accessible,
  `CardinalPureSubcategory C κ` is an accessible category and `cardinalPureInclusion C κ` is an
  accessible functor.

## References

* Sean Cox, Jonathan Feigert, Mark Kamsma, Marcos Mazari-Armida, Jiří Rosický, *Cofibrant
  generation of pure monomorphisms in presheaf categories*, arXiv:2506.20278 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe w v u v' u'

namespace CategoryTheory

open Limits Opposite

/-- `ℵ₀` is a regular cardinal, exported as a global `Fact` instance so that `isCardinalPure C ℵ₀`
and `PureSubcategory C` synthesize regularity automatically. -/
instance instFactIsRegularAleph0 : Fact (Cardinal.aleph0.{w}).IsRegular :=
  Cardinal.fact_isRegular_aleph0

section WideSubcategory

/-- The wide subcategory of `C` consisting of all objects of `C` and all `κ`-pure morphisms. -/
abbrev CardinalPureSubcategory (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :=
  WideSubcategory (isCardinalPure C κ)

/-- The faithful forgetful inclusion functor from `CardinalPureSubcategory C κ` to `C`. -/
abbrev cardinalPureInclusion (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : CardinalPureSubcategory C κ ⥤ C :=
  wideSubcategoryInclusion (isCardinalPure C κ)

/-- The wide subcategory of `C` consisting of all objects of `C` and all `ℵ₀`-pure morphisms
(relative to universe `w`). -/
@[pp_with_univ]
abbrev PureSubcategory (C : Type u) [Category.{v} C] :=
  WideSubcategory (isCardinalPure.{w} C Cardinal.aleph0)

/-- The faithful forgetful inclusion functor from `PureSubcategory.{w} C` to `C`. -/
@[pp_with_univ]
abbrev pureInclusion (C : Type u) [Category.{v} C] : PureSubcategory.{w} C ⥤ C :=
  wideSubcategoryInclusion (isCardinalPure.{w} C Cardinal.aleph0)

/-- A morphism in `CardinalPureSubcategory C κ` is an isomorphism if and only if its underlying
morphism in `C` is an isomorphism. -/
@[simp]
theorem CardinalPureSubcategory.isIso_iff {C : Type u} [Category.{v} C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {X Y : CardinalPureSubcategory C κ} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.hom := by
  constructor
  · intro _
    exact inferInstanceAs (IsIso ((cardinalPureInclusion C κ).map f))
  · intro _
    let e : X ≅ Y := WideSubcategory.isoMk (asIso f.hom) f.property inferInstance
    exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The inclusion functor `cardinalPureInclusion C κ` reflects isomorphisms. -/
instance instReflectsIsomorphismsCardinalPureInclusion (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (cardinalPureInclusion C κ).ReflectsIsomorphisms where
  reflects f hf := (CardinalPureSubcategory.isIso_iff f).2 hf

/-- `CardinalPureSubcategory C κ` is locally `w`-small whenever `C` is locally `w`-small. -/
instance instLocallySmallCardinalPureSubcategory (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [LocallySmall.{w} C] :
    LocallySmall.{w} (CardinalPureSubcategory C κ) :=
  locallySmall_of_faithful (cardinalPureInclusion C κ)

/-- `CardinalPureSubcategory C κ` inherits object nontriviality from `C`. -/
instance instNontrivialCardinalPureSubcategory {C : Type u} [Category.{v} C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [Nontrivial C] :
    Nontrivial (CardinalPureSubcategory C κ) := by
  obtain ⟨X, Y, hXY⟩ := exists_pair_ne C
  exact ⟨{ obj := X }, { obj := Y }, fun h ↦ hXY (congrArg WideSubcategory.obj h)⟩

end WideSubcategory

section Stability

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- `κ`-pure morphisms in any category `C` are stable under retracts in `Arrow C`. -/
instance instIsStableUnderRetractsIsCardinalPure :
    (isCardinalPure C κ).IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    have _ : IsCardinalPure κ g := hg
    refine ⟨fun {X' Y' t l r _ _} sq ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀⟩ := IsCardinalPure.exists_of_commSq κ
      (show CommSq t (l ≫ h.i.left) (r ≫ h.i.right) g from
        ⟨by rw [← Category.assoc, sq.w, Category.assoc, ← h.i_w, Category.assoc]⟩)
    exact ⟨ρ₀ ≫ h.r.left, by rw [← Category.assoc, hρ₀, Category.assoc, h.retract_left,
      Category.comp_id]⟩

/-- In a `κ`-accessible category with pushouts, `κ`-pure morphisms are stable under cobase
change. -/
instance instIsStableUnderCobaseChangeIsCardinalPure
    [IsCardinalAccessibleCategory C κ] [HasPushouts C] :
    (isCardinalPure C κ).IsStableUnderCobaseChange :=
  MorphismProperty.IsStableUnderCobaseChange.mk' fun A B A' f g _ hf ↦ by
    have _ : IsCardinalPure κ f := hf
    obtain ⟨J, _, _, hsplit⟩ := exists_colimitsOfShape_splitMonomorphisms_of_isCardinalPure κ f
    have _ := isFiltered_of_isCardinalFiltered J κ
    let _ := IsFiltered.isConnected J
    obtain ⟨X₁, X₂, c₁, c₂, hc₁, hc₂, φ, hφ⟩ := hsplit
    let f₀ : c₁.pt ⟶ c₂.pt := hc₁.desc (Cocone.mk _ (φ ≫ c₂.ι))
    have hf₀ (j : J) : c₁.ι.app j ≫ f₀ = φ.app j ≫ c₂.ι.app j :=
      hc₁.fac (Cocone.mk c₂.pt (φ ≫ c₂.ι)) j
    let u : X₁ ⟶ (Functor.const J).obj B := c₁.ι ≫ (Functor.const J).map g
    let c₄ : Cocone (pushout φ u) :=
      { pt := pushout f₀ g
        ι := pushout.desc (c₂.ι ≫ (Functor.const J).map (pushout.inl f₀ g))
          ((Functor.const J).map (pushout.inr f₀ g))
          (by ext j; dsimp [u]; rw [← reassoc_of% (hf₀ j), pushout.condition, Category.assoc]) }
    have hc₄ : IsColimit c₄ :=
      (IsPushout.of_hasPushout φ u).isColimitOfIsColimitOfIsPushout
        c₁ c₂ (Cocone.mk B (𝟙 _)) c₄ hc₁ hc₂ (isColimitConstCocone J B)
        (IsPushout.of_hasPushout f₀ g) hf₀ (fun _ ↦ by dsimp [u]; rw [Category.comp_id])
        (fun _ ↦ by dsimp [c₄]; simp) (fun _ ↦ by dsimp [c₄]; simp)
    have hsplit_inr (j : J) : isCardinalPure C κ ((pushout.inr φ u).app j) := by
      have _ : IsSplitMono (φ.app j) := hφ j
      have _ : IsSplitMono ((pushout.inr φ u).app j) :=
        ⟨⟨{ retraction := ((IsPushout.of_hasPushout φ u).app j).desc
              (retraction (φ.app j) ≫ u.app j) (𝟙 B) (by simp)
            id := ((IsPushout.of_hasPushout φ u).app j).inr_desc _ _ _ }⟩⟩
      infer_instance
    exact MorphismProperty.colimitsOfShape_le _
      (.mk' _ _ (Cocone.mk B (𝟙 _)) c₄ (isColimitConstCocone J B) hc₄
        (pushout.inr φ u) hsplit_inr (pushout.inr f₀ g) (fun j ↦ by dsimp [c₄]; simp))

private lemma isCardinalPure_coprod_map [IsCardinalAccessibleCategory C κ] [HasPushouts C]
    {X₁ Y₁ X₂ Y₂ : C} [HasBinaryCoproduct X₁ X₂] [HasBinaryCoproduct Y₁ X₂]
    [HasBinaryCoproduct Y₁ Y₂] [HasBinaryCoproduct X₂ Y₁] [HasBinaryCoproduct Y₂ Y₁]
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (hf₁ : isCardinalPure C κ f₁) (hf₂ : isCardinalPure C κ f₂) :
    isCardinalPure C κ (coprod.map f₁ f₂) := by
  have h₁ : isCardinalPure C κ (coprod.map f₁ (𝟙 X₂)) :=
    MorphismProperty.of_isPushout (IsPushout.of_coprod_inl_with_id f₁ X₂) hf₁
  have h₂' : isCardinalPure C κ (coprod.map f₂ (𝟙 Y₁)) :=
    MorphismProperty.of_isPushout (IsPushout.of_coprod_inl_with_id f₂ Y₁) hf₂
  have h₂ : isCardinalPure C κ (coprod.map (𝟙 Y₁) f₂) := by
    have heq : coprod.map (𝟙 Y₁) f₂ =
        (coprod.braiding Y₁ X₂).hom ≫ coprod.map f₂ (𝟙 Y₁) ≫ (coprod.braiding Y₂ Y₁).hom := by
      ext <;> simp
    rw [heq]
    exact (isCardinalPure C κ).comp_mem _ _ ((isCardinalPure C κ).of_isIso _)
      ((isCardinalPure C κ).comp_mem _ _ h₂' ((isCardinalPure C κ).of_isIso _))
  have hcomp : coprod.map f₁ f₂ = coprod.map f₁ (𝟙 X₂) ≫ coprod.map (𝟙 Y₁) f₂ := by ext <;> simp
  rw [hcomp]
  exact (isCardinalPure C κ).comp_mem _ _ h₁ h₂

private lemma isStableUnderCoproductsOfShape_fin [IsCardinalAccessibleCategory C κ]
    [HasPushouts C] [HasFiniteCoproducts C] :
    ∀ (n : ℕ), (isCardinalPure C κ).IsStableUnderCoproductsOfShape (Fin n)
  | 0 => by
    refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ (Fin 0) ?_
    intro X₁ X₂ _ _ f _
    have h₁ : IsInitial (∐ X₁) :=
      IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc finZeroElim)
        (fun _ _ ↦ Sigma.hom_ext _ _ finZeroElim)
    have h₂ : IsInitial (∐ X₂) :=
      IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc finZeroElim)
        (fun _ _ ↦ Sigma.hom_ext _ _ finZeroElim)
    have _ : IsIso (Limits.Sigma.map f) := ⟨h₂.to (∐ X₁), h₁.hom_ext _ _, h₂.hom_ext _ _⟩
    exact (isCardinalPure C κ).of_isIso (Limits.Sigma.map f)
  | n + 1 => by
    have ih := isStableUnderCoproductsOfShape_fin n
    refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ (Fin (n + 1)) ?_
    intro X₁ X₂ _ _ f hf
    let tail₁ : Fin n → C := fun i ↦ X₁ i.succ
    let tail₂ : Fin n → C := fun i ↦ X₂ i.succ
    let isoCoprod (X : Fin (n + 1) → C) : (∐ X) ≅ X 0 ⨿ (∐ fun i : Fin n ↦ X i.succ) :=
      { hom := Sigma.desc (Fin.cases coprod.inl
          (fun i ↦ Sigma.ι (fun j : Fin n ↦ X j.succ) i ≫ coprod.inr))
        inv := coprod.desc (Sigma.ι X 0) (Sigma.desc fun i ↦ Sigma.ι X i.succ)
        hom_inv_id := Sigma.hom_ext _ _ fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j
        inv_hom_id := by ext <;> simp }
    have htail : isCardinalPure C κ (Limits.Sigma.map (fun i : Fin n ↦ f i.succ)) :=
      MorphismProperty.colimitsOfShape_le _
        (.mk' (Discrete.functor tail₁) (Discrete.functor tail₂)
          (Cocone.mk (∐ tail₁) (Discrete.natTrans fun ⟨i⟩ ↦ Sigma.ι tail₁ i))
          (Cocone.mk (∐ tail₂) (Discrete.natTrans fun ⟨i⟩ ↦ Sigma.ι tail₂ i))
          (coproductIsCoproduct tail₁) (coproductIsCoproduct tail₂)
          (Discrete.natTrans fun ⟨i⟩ ↦ f i.succ) (fun ⟨i⟩ ↦ hf i.succ)
          (Limits.Sigma.map (fun i : Fin n ↦ f i.succ)) (fun ⟨i⟩ ↦ by simp [tail₁, tail₂]))
    have hmap :
        isCardinalPure C κ (coprod.map (f 0) (Limits.Sigma.map (fun i : Fin n ↦ f i.succ))) :=
      isCardinalPure_coprod_map (f 0) (Limits.Sigma.map (fun i : Fin n ↦ f i.succ)) (hf 0) htail
    refine ((isCardinalPure C κ).arrow_mk_iso_iff
      (Arrow.isoMk (isoCoprod X₁) (isoCoprod X₂) ?_)).2 hmap
    exact Sigma.hom_ext _ _ fun j ↦ Fin.cases (by simp [isoCoprod]) (fun i ↦ by simp [isoCoprod]) j

private lemma isStableUnderCoproductsOfShape_of_finite [IsCardinalAccessibleCategory C κ]
    [HasPushouts C] [HasFiniteCoproducts C] (I : Type*) [Finite I] :
    (isCardinalPure C κ).IsStableUnderCoproductsOfShape I := by
  cases nonempty_fintype I
  have _ := isStableUnderCoproductsOfShape_fin (C := C) (κ := κ) (Fintype.card I)
  refine (MorphismProperty.isStableUnderColimitsOfShape_iff_colimitsOfShape_le _ _).2 ?_
  rw [(isCardinalPure C κ).colimitsOfShape_eq_of_equivalence
    (Discrete.equivalence (Fintype.equivFin I))]
  exact MorphismProperty.colimitsOfShape_le

/-- In a `κ`-accessible category with pushouts and finite coproducts, `κ`-pure morphisms are
stable under finite coproducts. -/
instance instIsStableUnderFiniteCoproductsIsCardinalPure
    [IsCardinalAccessibleCategory C κ] [HasPushouts C] [HasFiniteCoproducts C] :
    (isCardinalPure C κ).IsStableUnderFiniteCoproducts where
  isStableUnderCoproductsOfShape J _ := isStableUnderCoproductsOfShape_of_finite J

/-- In a finitely accessible category with pushouts and `w`-small coproducts, `ℵ₀`-pure morphisms
are stable under `w`-small coproducts. -/
instance instIsStableUnderCoproductsIsCardinalPureAleph0
    [IsFinitelyAccessibleCategory.{w} C] [HasPushouts C] [HasCoproducts.{w} C] :
    (isCardinalPure.{w} C Cardinal.aleph0).IsStableUnderCoproducts.{w} where
  isStableUnderCoproductsOfShape J := by
    let _ : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts.{w} C
    have _ : IsCardinalFiltered (Finset (Discrete J)) Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff (Finset (Discrete J))).2 inferInstance
    have _ : HasColimitsOfShape (Finset (Discrete J)) C :=
      HasCardinalFilteredColimits.hasColimitsOfShape C Cardinal.aleph0.{w} (Finset (Discrete J))
    refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ J ?_
    intro X₁ X₂ _ _ f hf
    open CoproductsFromFiniteFiltered in
    let natF : Discrete.functor X₁ ⟶ Discrete.functor X₂ := Discrete.natTrans fun ⟨j⟩ ↦ f j
    have hS (S : Finset (Discrete J)) :
        isCardinalPure.{w} C Cardinal.aleph0 ((liftToFinset C J).map natF |>.app S) := by
      have _ := isStableUnderCoproductsOfShape_of_finite (C := C) (κ := Cardinal.aleph0.{w}) S
      dsimp [liftToFinset, natF]
      exact MorphismProperty.colimitsOfShape_le _
        (.mk' (Discrete.functor fun x : S ↦ X₁ x.val.as) (Discrete.functor fun x : S ↦ X₂ x.val.as)
          (Cocone.mk (∐ fun x : S ↦ X₁ x.val.as)
            (Discrete.natTrans fun ⟨x⟩ ↦ Sigma.ι (fun y : S ↦ X₁ y.val.as) x))
          (Cocone.mk (∐ fun x : S ↦ X₂ x.val.as)
            (Discrete.natTrans fun ⟨x⟩ ↦ Sigma.ι (fun y : S ↦ X₂ y.val.as) x))
          (coproductIsCoproduct _) (coproductIsCoproduct _)
          (Discrete.natTrans fun ⟨x⟩ ↦ f x.val.as) (fun ⟨x⟩ ↦ hf x.val.as)
          (Limits.Sigma.map fun x : S ↦ f x.val.as) (fun ⟨x⟩ ↦ by simp))
    exact MorphismProperty.colimitsOfShape_le _
      (.mk' (liftToFinsetObj (Discrete.functor X₁)) (liftToFinsetObj (Discrete.functor X₂))
        (finiteSubcoproductsCocone X₁) (finiteSubcoproductsCocone X₂)
        (isColimitFiniteSubproductsCocone X₁) (isColimitFiniteSubproductsCocone X₂)
        ((liftToFinset C J).map natF) hS (Limits.Sigma.map f)
        (fun S ↦ by
          dsimp [finiteSubcoproductsCocone, liftToFinsetObj, liftToFinset, natF]
          exact Sigma.hom_ext _ _ fun x ↦ by simp))

/-- `ℵ₀`-pure morphisms are stable under `w`-small filtered colimits. -/
instance instIsStableUnderFilteredColimitsIsCardinalPureAleph0 :
    (isCardinalPure.{w} C Cardinal.aleph0).IsStableUnderFilteredColimits.{w, w} where
  isStableUnderColimitsOfShape J _ _ := by
    have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    infer_instance

/-- `ℵ₀`-pure morphisms are stable under `w`-small transfinite compositions. -/
instance instIsStableUnderTransfiniteCompositionIsCardinalPureAleph0 :
    (isCardinalPure.{w} C Cardinal.aleph0).IsStableUnderTransfiniteComposition.{w} :=
  inferInstance

end Stability

section FilteredColimits

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]

section CoconeLemmas

variable {J : Type u'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
  {D : J ⥤ CardinalPureSubcategory C κ}

/-- Given an essentially `w`-small `κ`-filtered diagram `D : J ⥤ CardinalPureSubcategory C κ` and a
colimit cocone `c` of `D ⋙ cardinalPureInclusion C κ` in `C`, every colimit coprojection
`c.ι.app j` is `κ`-pure. -/
theorem isCardinalPure_ι_app_of_isColimit
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) (j : J) :
    IsCardinalPure κ (c.ι.app j) := by
  have _ := isFiltered_of_isCardinalFiltered J κ
  let _ := IsFiltered.isConnected (Under j)
  have _ : LocallySmall.{w} J := locallySmall_of_essentiallySmall J
  have _ : EssentiallySmall.{w} (Under j) :=
    (essentiallySmall_congr (StructuredArrow.toUnder j (𝟭 J)).asEquivalence).1 inferInstance
  let α : (Functor.const (Under j)).obj (D.obj j).obj ⟶
      Under.forget j ⋙ D ⋙ cardinalPureInclusion C κ :=
    { app u := (D.map u.hom).hom
      naturality _ _ g := by
        dsimp
        rw [Category.id_comp, ← WideSubcategory.comp_def, ← D.map_comp, Under.w] }
  have hc' : IsColimit (c.whisker (Under.forget j)) :=
    (Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc
  exact MorphismProperty.colimitsOfShape_le _
    (.mk' ((Functor.const (Under j)).obj (D.obj j).obj)
      (Under.forget j ⋙ D ⋙ cardinalPureInclusion C κ)
      (Cocone.mk (D.obj j).obj (𝟙 _)) (c.whisker (Under.forget j))
      (isColimitConstCocone (Under j) (D.obj j).obj) hc' α (fun u ↦ (D.map u.hom).property)
        (c.ι.app j)
      (fun u ↦ (Category.id_comp (c.ι.app j)).trans (c.w u.hom).symm))

/-- Given an essentially `w`-small `κ`-filtered diagram `D : J ⥤ CardinalPureSubcategory C κ`, a
colimit cocone `c` of `D ⋙ cardinalPureInclusion C κ` in `C`, and any cocone `s` of
`D ⋙ cardinalPureInclusion C κ` whose legs `s.ι.app j` are `κ`-pure, the induced morphism
`hc.desc s : c.pt ⟶ s.pt` is `κ`-pure. -/
theorem isCardinalPure_desc_of_isColimit
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c)
    (s : Cocone (D ⋙ cardinalPureInclusion C κ)) (hs : ∀ j, IsCardinalPure κ (s.ι.app j)) :
    IsCardinalPure κ (hc.desc s) := by
  have _ := isFiltered_of_isCardinalFiltered J κ
  let _ := IsFiltered.isConnected J
  exact MorphismProperty.colimitsOfShape_le _
    (.mk' (D ⋙ cardinalPureInclusion C κ) ((Functor.const J).obj s.pt) c (Cocone.mk s.pt (𝟙 _))
      hc (isColimitConstCocone J s.pt) s.ι hs (hc.desc s)
      (fun j ↦ (hc.fac s j).trans (Category.comp_id (s.ι.app j)).symm))

/-- Lift of a colimit cocone of `D ⋙ cardinalPureInclusion C κ` in `C` to a cocone of `D` in
`CardinalPureSubcategory C κ`. -/
noncomputable def CardinalPureSubcategory.liftCocone
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) : Cocone D where
  pt := { obj := c.pt }
  ι :=
    { app j := ⟨c.ι.app j, isCardinalPure_ι_app_of_isColimit hc j⟩
      naturality _ _ u := WideSubcategory.hom_ext _ ((c.w u).trans (Category.comp_id _).symm) }

/-- Underlying cocone point of `CardinalPureSubcategory.liftCocone hc`. -/
@[simp]
theorem CardinalPureSubcategory.liftCocone_pt
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) :
    (CardinalPureSubcategory.liftCocone hc).pt = { obj := c.pt } := rfl

/-- Underlying morphism of the `j`-th leg of `CardinalPureSubcategory.liftCocone hc`. -/
@[simp]
theorem CardinalPureSubcategory.liftCocone_ι_app_hom
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) (j : J) :
    ((CardinalPureSubcategory.liftCocone hc).ι.app j).hom = c.ι.app j := rfl

/-- The lifted cocone `CardinalPureSubcategory.liftCocone hc` is a colimit cocone in
`CardinalPureSubcategory C κ`. -/
noncomputable def CardinalPureSubcategory.isColimitLiftCocone
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) :
    IsColimit (CardinalPureSubcategory.liftCocone hc) where
  desc s :=
    ⟨hc.desc ((cardinalPureInclusion C κ).mapCocone s),
      isCardinalPure_desc_of_isColimit hc _ (fun j ↦ (s.ι.app j).property)⟩
  fac s j := WideSubcategory.hom_ext _ (hc.fac ((cardinalPureInclusion C κ).mapCocone s) j)
  uniq s m hm :=
    WideSubcategory.hom_ext _ (hc.uniq ((cardinalPureInclusion C κ).mapCocone s) m.hom
      (fun j ↦ congrArg InducedWideCategory.Hom.hom (hm j)))

/-- Underlying mediating morphism of `CardinalPureSubcategory.isColimitLiftCocone hc`. -/
@[simp]
theorem CardinalPureSubcategory.isColimitLiftCocone_desc_hom
    {c : Cocone (D ⋙ cardinalPureInclusion C κ)} (hc : IsColimit c) (s : Cocone D) :
    ((CardinalPureSubcategory.isColimitLiftCocone hc).desc s).hom =
      hc.desc ((cardinalPureInclusion C κ).mapCocone s) := rfl

end CoconeLemmas

/-- `CardinalPureSubcategory C κ` has colimits of shape `J` whenever `J` is essentially `w`-small
and `κ`-filtered and `C` has colimits of shape `J`. -/
instance instHasColimitsOfShapeCardinalPureSubcategory
    (J : Type u') [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    [HasColimitsOfShape J C] :
    HasColimitsOfShape J (CardinalPureSubcategory C κ) where
  has_colimit D :=
    HasColimit.mk
      { cocone :=
          CardinalPureSubcategory.liftCocone (colimit.isColimit (D ⋙ cardinalPureInclusion C κ))
        isColimit :=
          CardinalPureSubcategory.isColimitLiftCocone
            (colimit.isColimit (D ⋙ cardinalPureInclusion C κ)) }

/-- `cardinalPureInclusion C κ` reflects colimits of any essentially `w`-small `κ`-filtered shape
`J`. -/
instance instReflectsColimitsOfShapeCardinalPureInclusion
    (J : Type u') [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ] :
    ReflectsColimitsOfShape J (cardinalPureInclusion C κ) where
  reflectsColimit :=
    { reflects ht :=
        ⟨{ desc s :=
             ⟨ht.desc ((cardinalPureInclusion C κ).mapCocone s),
               isCardinalPure_desc_of_isColimit ht _ (fun j ↦ (s.ι.app j).property)⟩
           fac s j :=
             WideSubcategory.hom_ext _ (ht.fac ((cardinalPureInclusion C κ).mapCocone s) j)
           uniq s m hm :=
             WideSubcategory.hom_ext _ (ht.uniq ((cardinalPureInclusion C κ).mapCocone s) m.hom
               (fun j ↦ congrArg InducedWideCategory.Hom.hom (hm j))) }⟩ }

/-- `cardinalPureInclusion C κ` preserves colimits of shape `J` whenever `J` is essentially
`w`-small and `κ`-filtered and `C` has colimits of shape `J`. -/
instance instPreservesColimitsOfShapeCardinalPureInclusion
    (J : Type u') [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (cardinalPureInclusion C κ) where
  preservesColimit {D} :=
    { preserves {t} ht := by
        let hc₀ := colimit.isColimit (D ⋙ cardinalPureInclusion C κ)
        let e : CardinalPureSubcategory.liftCocone hc₀ ≅ t :=
          IsColimit.uniqueUpToIso (CardinalPureSubcategory.isColimitLiftCocone hc₀) ht
        exact ⟨IsColimit.ofIsoColimit hc₀
          (Cocone.ext ((cardinalPureInclusion C κ).mapIso ((Cocone.forget D).mapIso e))
            (fun j ↦ congrArg InducedWideCategory.Hom.hom (e.hom.w j)))⟩ }

/-- `CardinalPureSubcategory C κ` has `κ`-filtered colimits whenever `C` does. -/
instance instHasCardinalFilteredColimitsCardinalPureSubcategory
    [HasCardinalFilteredColimits.{w} C κ] :
    HasCardinalFilteredColimits.{w} (CardinalPureSubcategory C κ) κ where
  hasColimitsOfShape' J _ _ := by
    have _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    infer_instance

/-- `cardinalPureInclusion C κ` is a `κ`-accessible functor whenever `C` has `κ`-filtered
colimits. -/
instance instIsCardinalAccessibleCardinalPureInclusion
    [HasCardinalFilteredColimits.{w} C κ] :
    (cardinalPureInclusion C κ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    infer_instance

/-- `PureSubcategory.{w} C` has `w`-small filtered colimits whenever `C` does. -/
instance instHasFilteredColimitsOfSizePureSubcategory
    [HasFilteredColimitsOfSize.{w, w} C] :
    HasFilteredColimitsOfSize.{w, w} (PureSubcategory.{w} C) where
  HasColimitsOfShape J _ _ := by
    have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    infer_instance

/-- `pureInclusion.{w} C` preserves `w`-small filtered colimits whenever `C` has `ℵ₀`-filtered
colimits (for example when `C` is finitely accessible). -/
instance instPreservesFilteredColimitsOfSizePureInclusion
    [HasCardinalFilteredColimits.{w} C Cardinal.aleph0] :
    PreservesFilteredColimitsOfSize.{w, w} (pureInclusion.{w} C) :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.1 inferInstance

/-- `pureInclusion.{w} C` preserves `w`-small filtered colimits whenever `C` has `w`-small filtered
colimits. -/
theorem preservesFilteredColimitsOfSize_pureInclusion
    [HasFilteredColimitsOfSize.{w, w} C] :
    PreservesFilteredColimitsOfSize.{w, w} (pureInclusion.{w} C) := by
  have _ : HasCardinalFilteredColimits.{w} C Cardinal.aleph0 :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.2 inferInstance
  infer_instance

/-- `pureInclusion.{w} C` reflects `w`-small filtered colimits unconditionally. -/
instance instReflectsFilteredColimitsOfSizePureInclusion :
    ReflectsFilteredColimitsOfSize.{w, w} (pureInclusion.{w} C) where
  reflects_filtered_colimits J _ _ := by
    have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    infer_instance

/-- If `C` has `κ`-filtered colimits and `κ ≤ μ` for regular cardinals `κ, μ : Cardinal.{w}`, any
object `X : C` that is `μ`-presentable in `C` remains `μ`-presentable as an object of
`CardinalPureSubcategory C κ`. -/
theorem isCardinalPresentable_of_cardinalPureSubcategory
    [HasCardinalFilteredColimits.{w} C κ]
    (μ : Cardinal.{w}) [Fact μ.IsRegular] (hκμ : κ ≤ μ)
    (X : C) [IsCardinalPresentable X μ] :
    IsCardinalPresentable ({ obj := X } : CardinalPureSubcategory C κ) μ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have _ : IsCardinalFiltered J κ := IsCardinalFiltered.of_le J hκμ
  have _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
  have hc' : IsColimit ((cardinalPureInclusion C κ).mapCocone c) :=
    isColimitOfPreserves (cardinalPureInclusion C κ) hc
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ hc' g.hom
    have hf₀_pure : IsCardinalPure κ f₀ := by
      have hcomp : IsCardinalPure κ (f₀ ≫ ((cardinalPureInclusion C κ).mapCocone c).ι.app j) :=
        hf₀.symm ▸ g.property
      exact IsCardinalPure.of_postcomp κ f₀ (((cardinalPureInclusion C κ).mapCocone c).ι.app j)
    exact ⟨j, ⟨f₀, hf₀_pure⟩, WideSubcategory.hom_ext _ hf₀⟩
  · obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' μ hc' f₁.hom f₂.hom
      (congrArg InducedWideCategory.Hom.hom hf)
    exact ⟨j', a, WideSubcategory.hom_ext _ ha⟩

end FilteredColimits

section AccessiblePureSubcategory

namespace CardinalPureSubcategory

section Aux

private lemma isCardinalPure_of_isoClosure {C : Type u} [Category.{v} C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {gObj : ι → C}
    (hgObj : isCardinalPresentable C κ = (ObjectProperty.ofObj gObj).isoClosure)
    {Z X : C} {f : Z ⟶ X}
    (hlift : ∀ (i₁ i₂ : ι) (t : gObj i₁ ⟶ gObj i₂) (l : gObj i₁ ⟶ Z) (r : gObj i₂ ⟶ X),
      CommSq t l r f → ∃ (ρ : gObj i₂ ⟶ Z), t ≫ ρ = l) :
    IsCardinalPure κ f where
  exists_of_commSq {X' Y' t l r hX' hY'} sq := by
    obtain ⟨_, ⟨i₁⟩, ⟨e₁⟩⟩ : (ObjectProperty.ofObj gObj).isoClosure X' := hgObj ▸ hX'
    obtain ⟨_, ⟨i₂⟩, ⟨e₂⟩⟩ : (ObjectProperty.ofObj gObj).isoClosure Y' := hgObj ▸ hY'
    obtain ⟨ρ₀, hρ₀⟩ := hlift i₁ i₂ (e₁.inv ≫ t ≫ e₂.hom) (e₁.inv ≫ l) (e₂.inv ≫ r)
      ⟨by simp [sq.w]⟩
    exact ⟨e₂.hom ≫ ρ₀, (cancel_epi e₁.inv).1 (by simpa [Category.assoc] using hρ₀)⟩

variable {C : Type u} [Category.{v} C] {κ μ : Cardinal.{w}}
  [Fact κ.IsRegular] [Fact μ.IsRegular] [IsCardinalAccessibleCategory C κ]

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma isCardinalPresentable_colimit_subset
    (hκμ : κ ≤ μ) {X : C} {J : Type w} [PartialOrder J]
    (p : (isCardinalPresentable C κ).ColimitOfShape J X)
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J)) :
    IsCardinalPresentable (colimit κ μ p A) μ := by
  have _ (k : A.val)
    : IsCardinalPresentable ((A.val.subtypeVal_monotone.functor ⋙ p.diag).obj k) μ :=
    have _ : IsCardinalPresentable (p.diag.obj k.val) κ := p.prop_diag_obj k.val
    isCardinalPresentable_of_le (p.diag.obj k.val) hκμ
  have hA_arrow : HasCardinalLT (Arrow A.val) μ :=
    (hasCardinalLT_arrow_iff_of_isThin A.val μ (Cardinal.IsRegular.aleph0_le Fact.out)).2 A.prop.2
  exact isCardinalPresentable_of_isColimit _
    (Limits.colimit.isColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)) μ hA_arrow

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma hasCardinalLT_hom_colimit
    {ι : Type w} {gObj : ι → C}
    (hgObj : isCardinalPresentable C κ = (ObjectProperty.ofObj gObj).isoClosure)
    (hT₀ : HasCardinalLT (Σ (i₁ i₂ : ι), (gObj i₁ ⟶ gObj i₂)) μ)
    {X : C} {J : Type w} [PartialOrder J]
    (p : (isCardinalPresentable C κ).ColimitOfShape J X)
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J))
    (i₁ : ι) :
    HasCardinalLT (gObj i₁ ⟶ colimit κ μ p A) μ := by
  have _ : IsCardinalPresentable (gObj i₁) κ := by
    rw [← isCardinalPresentable_iff, hgObj]
    exact (ObjectProperty.ofObj gObj).le_isoClosure _ ⟨i₁⟩
  have _ : IsCardinalFiltered A.val κ := A.prop.1
  have hdom (a : A.val) : HasCardinalLT (gObj i₁ ⟶ p.diag.obj a.val) μ := by
    obtain ⟨_, ⟨i₂⟩, ⟨e⟩⟩ : (ObjectProperty.ofObj gObj).isoClosure (p.diag.obj a.val) :=
      hgObj ▸ p.prop_diag_obj a.val
    have hinj : HasCardinalLT (gObj i₁ ⟶ gObj i₂) μ :=
      hT₀.of_injective (fun f ↦ ⟨i₁, i₂, f⟩) fun _ _ h ↦ by cases h; rfl
    let eqv : (gObj i₁ ⟶ p.diag.obj a.val) ≃ (gObj i₁ ⟶ gObj i₂) :=
      { toFun f := f ≫ e.hom, invFun f := f ≫ e.inv,
        left_inv f := by simp, right_inv f := by simp }
    exact (hasCardinalLT_iff_of_equiv eqv μ).2 hinj
  refine (hasCardinalLT_sigma _ μ A.prop.2 hdom).of_surjective
    (fun x ↦ x.2 ≫ colimit.ι κ μ p A x.1.val x.1.property) fun l ↦ ?_
  obtain ⟨a, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (Limits.colimit.isColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)) l
  exact ⟨⟨a, f₀⟩, hf₀⟩

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
omit [Fact μ.IsRegular] in
private lemma exists_witness_of_commSq_π
    {ι : Type w} {gObj : ι → C}
    (hgObj : isCardinalPresentable C κ = (ObjectProperty.ofObj gObj).isoClosure)
    {X : C} {J : Type w} [PartialOrder J] [IsCardinalFiltered J κ]
    (p : (isCardinalPresentable C κ).ColimitOfShape J X)
    (B : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J))
    {i₁ i₂ : ι} {t : gObj i₁ ⟶ gObj i₂} {l : gObj i₁ ⟶ colimit κ μ p B}
    (hex : ∃ (r : gObj i₂ ⟶ X), CommSq t l r (colimit.π κ μ p B)) :
    ∃ (j : J), ∀ (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J))
      (hBA : B ≤ A), j ∈ A.val →
        ∃ (ρ : gObj i₂ ⟶ colimit κ μ p A), t ≫ ρ = l ≫ colimit.map κ μ p hBA := by
  obtain ⟨r, sq⟩ := hex
  have _ : IsCardinalPresentable (gObj i₁) κ := by
    rw [← isCardinalPresentable_iff, hgObj]
    exact (ObjectProperty.ofObj gObj).le_isoClosure _ ⟨i₁⟩
  have _ : IsCardinalPresentable (gObj i₂) κ := by
    rw [← isCardinalPresentable_iff, hgObj]
    exact (ObjectProperty.ofObj gObj).le_isoClosure _ ⟨i₂⟩
  have _ : IsCardinalFiltered B.val κ := B.prop.1
  have _ := isFiltered_of_isCardinalFiltered J κ
  obtain ⟨j₁, r₁, hr₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit r
  obtain ⟨a, l₁₀, hl₁₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (Limits.colimit.isColimit (B.val.subtypeVal_monotone.functor ⋙ p.diag)) l
  let l₁ : gObj i₁ ⟶ p.diag.obj a.val := l₁₀
  have hl₁ : l₁ ≫ colimit.ι κ μ p B a.val a.property = l := hl₁₀
  have hr₁' : r₁ ≫ p.ι.app j₁ = r := hr₁
  let j₂ : J := IsFiltered.max j₁ a.val
  have hj₁₂ : j₁ ≤ j₂ := leOfHom (IsFiltered.leftToMax j₁ a.val)
  have ha₂ : a.val ≤ j₂ := leOfHom (IsFiltered.rightToMax j₁ a.val)
  let r₂ : gObj i₂ ⟶ p.diag.obj j₂ := r₁ ≫ p.diag.map (homOfLE hj₁₂)
  let l₂ : gObj i₁ ⟶ p.diag.obj j₂ := l₁ ≫ p.diag.map (homOfLE ha₂)
  have heq : (t ≫ r₂) ≫ p.ι.app j₂ = l₂ ≫ p.ι.app j₂ := by
    calc
      (t ≫ r₂) ≫ p.ι.app j₂ = t ≫ r₁ ≫ p.diag.map (homOfLE hj₁₂) ≫ p.ι.app j₂ := by
        simp [r₂, Category.assoc]
      _ = t ≫ r := by rw [p.w, hr₁']
      _ = l ≫ colimit.π κ μ p B := sq.w
      _ = l₁ ≫ p.ι.app a.val := by rw [← hl₁, Category.assoc, colimit.ι_π]
      _ = l₂ ≫ p.ι.app j₂ := by simp [l₂, Category.assoc, p.w]
  obtain ⟨j₃, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ p.isColimit
    (t ≫ r₂) l₂ heq
  have ha₃ : a.val ≤ j₃ := ha₂.trans (leOfHom u)
  refine ⟨j₃, fun A hBA hj₃ ↦ ⟨(r₂ ≫ p.diag.map u) ≫ colimit.ι κ μ p A j₃ hj₃, ?_⟩⟩
  have hcomp : p.diag.map (homOfLE ha₂) ≫ p.diag.map u = p.diag.map (homOfLE ha₃) := by
    rw [← p.diag.map_comp]
    rfl
  have hι_w : p.diag.map (homOfLE ha₃) ≫ colimit.ι κ μ p A j₃ hj₃ =
      colimit.ι κ μ p A a.val (hBA a.property) :=
    Limits.colimit.w (A.val.subtypeVal_monotone.functor ⋙ p.diag)
      (j' := ⟨a.val, hBA a.property⟩) (j := ⟨j₃, hj₃⟩) (homOfLE ha₃)
  calc
    t ≫ (r₂ ≫ p.diag.map u) ≫ colimit.ι κ μ p A j₃ hj₃
      = ((t ≫ r₂) ≫ p.diag.map u) ≫ colimit.ι κ μ p A j₃ hj₃ := by simp [Category.assoc]
    _ = l₁ ≫ (p.diag.map (homOfLE ha₂) ≫ p.diag.map u) ≫ colimit.ι κ μ p A j₃ hj₃ := by
      rw [hu]; simp [l₂, Category.assoc]
    _ = l₁ ≫ colimit.ι κ μ p A a.val (hBA a.property) := by rw [hcomp, hι_w]
    _ = l ≫ colimit.map κ μ p hBA := by
      rw [← colimit.ι_map κ μ p hBA a.val a.property, ← Category.assoc, hl₁]

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma exists_cofinal_isCardinalPure
    (hκμ : Cardinal.SharplyLT κ μ)
    {ι : Type w} {gObj : ι → C}
    (hgObj : isCardinalPresentable C κ = (ObjectProperty.ofObj gObj).isoClosure)
    (hT₀ : HasCardinalLT (Σ (i₁ i₂ : ι), (gObj i₁ ⟶ gObj i₂)) μ)
    {X : C} {J : Type w} [PartialOrder J] [IsCardinalFiltered J κ]
    (p : (isCardinalPresentable C κ).ColimitOfShape J X)
    (A₀ : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J)) :
    ∃ (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J)),
      A₀ ≤ A ∧ IsCardinalPure κ (colimit.π κ μ p A) := by
  let I := Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J)
  have hμ_inf : Cardinal.aleph0 ≤ μ := Cardinal.IsRegular.aleph0_le Fact.out
  let enlarge (S : Set J) (hS : HasCardinalLT S μ) : I :=
    ⟨(hκμ.exists_isCardinalFiltered_set S hS).choose,
      (hκμ.exists_isCardinalFiltered_set S hS).choose_spec.2.1,
      (hκμ.exists_isCardinalFiltered_set S hS).choose_spec.2.2⟩
  have subset_enlarge (S : Set J) (hS : HasCardinalLT S μ) : S ⊆ (enlarge S hS).val :=
    (hκμ.exists_isCardinalFiltered_set S hS).choose_spec.1
  let Sq (B : I) :=
    { s : Σ (x : Σ (i₁ i₂ : ι), (gObj i₁ ⟶ gObj i₂)), (gObj x.1 ⟶ colimit κ μ p B) //
      ∃ (r : gObj s.1.2.1 ⟶ X), CommSq s.1.2.2 s.2 r (colimit.π κ μ p B) }
  have hSq_lt (B : I) : HasCardinalLT (Sq B) μ :=
    (hasCardinalLT_sigma _ μ hT₀ fun x ↦
      hasCardinalLT_hom_colimit hgObj hT₀ p B x.1).of_injective Subtype.val Subtype.val_injective
  have hstep_ex (B : I) :
      ∃ (C' : I) (hBC' : B ≤ C'),
        ∀ (i₁ i₂ : ι) (t : gObj i₁ ⟶ gObj i₂) (l : gObj i₁ ⟶ colimit κ μ p B),
          (∃ (r : gObj i₂ ⟶ X), CommSq t l r (colimit.π κ μ p B)) →
            ∃ (ρ : gObj i₂ ⟶ colimit κ μ p C'), t ≫ ρ = l ≫ colimit.map κ μ p hBC' := by
    choose jw hjw using fun (s : Sq B) ↦ exists_witness_of_commSq_π hgObj p B s.property
    have hS : HasCardinalLT (B.val ∪ Set.range jw : Set J) μ :=
      hasCardinalLT_union hμ_inf B.prop.2
        ((hSq_lt B).of_surjective _ Set.rangeFactorization_surjective)
    let C' : I := enlarge (B.val ∪ Set.range jw) hS
    have hBC' : B ≤ C' := Set.subset_union_left.trans (subset_enlarge _ hS)
    refine ⟨C', hBC', fun i₁ i₂ t l hex ↦ ?_⟩
    let s : Sq B := ⟨⟨⟨i₁, i₂, t⟩, l⟩, hex⟩
    exact hjw s C' hBC' ((subset_enlarge _ hS) (Or.inr ⟨s, rfl⟩))
  choose step hle_step hlift_step using hstep_ex
  have hord_lt : HasCardinalLT κ.ord.ToType μ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκμ.lt
  have hU_lt (α : κ.ord.ToType) (rec : ∀ β < α, I) :
      HasCardinalLT (A₀.val ∪ ⋃ (β : { γ : κ.ord.ToType // γ < α }),
        (rec β.val β.property).val : Set J)
        μ :=
    hasCardinalLT_union hμ_inf A₀.prop.2
      (hasCardinalLT_iUnion _ (hord_lt.of_injective Subtype.val Subtype.val_injective)
        fun β ↦ (rec β.val β.property).prop.2)
  let preStage (α : κ.ord.ToType) (rec : ∀ β < α, I) : I :=
    enlarge (A₀.val ∪ ⋃ (β : { γ : κ.ord.ToType // γ < α }),
      (rec β.val β.property).val) (hU_lt α rec)
  let chain : κ.ord.ToType → I := WellFoundedLT.fix fun α rec ↦ step (preStage α rec)
  let B (α : κ.ord.ToType) : I := preStage α fun β _ ↦ chain β
  have hchain_eq (α : κ.ord.ToType) : chain α = step (B α) := WellFoundedLT.fix_eq _ α
  have hA₀_le_B (α : κ.ord.ToType) : A₀ ≤ B α :=
    fun _ hx ↦ subset_enlarge _ (hU_lt α fun β _ ↦ chain β) (Or.inl hx)
  have hB_le_chain (α : κ.ord.ToType) : B α ≤ chain α := by
    rw [hchain_eq α]; exact hle_step (B α)
  have hlt_le {β α : κ.ord.ToType} (hβα : β < α) : chain β ≤ B α :=
    fun _ hx ↦ subset_enlarge _ (hU_lt α fun γ _ ↦ chain γ)
      (Or.inr (Set.mem_iUnion.2 ⟨⟨β, hβα⟩, hx⟩))
  have hchain_mono : Monotone chain := fun β α hβα ↦ by
    obtain hlt | rfl := hβα.lt_or_eq
    · exact (hlt_le hlt).trans (hB_le_chain α)
    · exact le_rfl
  let AstarSet : Set J := ⋃ (α : κ.ord.ToType), (chain α).val
  have hAstar_filt : IsCardinalFiltered AstarSet κ := by
    refine isCardinalFiltered_preorder AstarSet κ fun K f hK ↦ ?_
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    choose αk hαk using fun (k : K) ↦ Set.mem_iUnion.1 (f k).property
    let αtop : κ.ord.ToType := IsCardinalFiltered.max αk hK
    have hmem_top (k : K) : (f k).val ∈ (chain αtop).val :=
      hchain_mono (leOfHom (IsCardinalFiltered.toMax αk hK k)) (hαk k)
    have _ : IsCardinalFiltered (chain αtop).val κ := (chain αtop).prop.1
    let g : K → (chain αtop).val := fun k ↦ ⟨(f k).val, hmem_top k⟩
    exact ⟨⟨(IsCardinalFiltered.max g hK).val,
        Set.subset_iUnion (fun α ↦ (chain α).val) αtop (IsCardinalFiltered.max g hK).property⟩,
      fun k ↦ leOfHom (IsCardinalFiltered.toMax g hK k)⟩
  let Astar : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J) :=
    ⟨AstarSet, hAstar_filt, hasCardinalLT_iUnion _ hord_lt fun α ↦ (chain α).prop.2⟩
  have hchain_le_Astar (α : κ.ord.ToType) : chain α ≤ Astar :=
    Set.subset_iUnion (fun γ ↦ (chain γ).val) α
  have hB_le_Astar (α : κ.ord.ToType) : B α ≤ Astar :=
    (hB_le_chain α).trans (hchain_le_Astar α)
  have hne : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
  refine ⟨Astar, (hA₀_le_B hne.some).trans (hB_le_Astar hne.some), ?_⟩
  refine isCardinalPure_of_isoClosure hgObj fun i₁ i₂ t l r sq ↦ ?_
  have _ : IsCardinalPresentable (gObj i₁) κ := by
    rw [← isCardinalPresentable_iff, hgObj]
    exact (ObjectProperty.ofObj gObj).le_isoClosure _ ⟨i₁⟩
  have _ : IsCardinalFiltered Astar.val κ := Astar.prop.1
  have _ : HasColimitsOfShape Astar.val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C κ Astar.val
  obtain ⟨a, l₀, hl₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (Limits.colimit.isColimit (Astar.val.subtypeVal_monotone.functor ⋙ p.diag)) l
  obtain ⟨α, hα⟩ := Set.mem_iUnion.1 a.property
  have _ : NoMaxOrder κ.ord.ToType :=
    Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let β : κ.ord.ToType := Order.succ α
  have ha_B : a.val ∈ (B β).val := hlt_le (Order.lt_succ_of_not_isMax (not_isMax α)) hα
  let lβ : gObj i₁ ⟶ colimit κ μ p (B β) :=
    (l₀ : gObj i₁ ⟶ p.diag.obj a.val) ≫ colimit.ι κ μ p (B β) a.val ha_B
  have hlβ_map : lβ ≫ colimit.map κ μ p (hB_le_Astar β) = l := by
    dsimp [lβ]
    rw [Category.assoc, colimit.ι_map κ μ p (hB_le_Astar β) a.val ha_B]
    exact hl₀
  have hsq_β : CommSq t lβ r (colimit.π κ μ p (B β)) :=
    ⟨by rw [sq.w, ← hlβ_map, Category.assoc, colimit.map_π κ μ p (hB_le_Astar β)]⟩
  obtain ⟨ρ', hρ'⟩ := hlift_step (B β) i₁ i₂ t lβ ⟨r, hsq_β⟩
  let e_eq : colimit κ μ p (step (B β)) ⟶ colimit κ μ p (chain β) :=
    colimit.map κ μ p (by rw [hchain_eq β])
  refine ⟨ρ' ≫ e_eq ≫ colimit.map κ μ p (hchain_le_Astar β), ?_⟩
  rw [← Category.assoc, ← Category.assoc, hρ']
  have hmap_comp :
      colimit.map κ μ p (hle_step (B β)) ≫ e_eq ≫ colimit.map κ μ p (hchain_le_Astar β) =
        colimit.map κ μ p (hB_le_Astar β) :=
    Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.hom_ext κ μ p
      fun j hj ↦ by simp [e_eq]
  rw [Category.assoc, Category.assoc, hmap_comp, hlβ_map]

end Aux

end CardinalPureSubcategory

/-- **Adámek–Rosický Purity Accessibility Theorem**: if `C` is a `κ`-accessible category (relative
to universe `w`), then the wide subcategory `CardinalPureSubcategory C κ` of `κ`-pure morphisms in
`C` is an accessible category relative to `w`. -/
theorem isAccessibleCategory_cardinalPureSubcategory
    {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] :
    IsAccessibleCategory.{w} (CardinalPureSubcategory C κ) := by
  obtain ⟨ι, gObj, hgObj⟩ :=
    ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} (isCardinalPresentable C κ)
  obtain ⟨μ₀, hμ₀_reg, hT₀_μ₀⟩ :=
    HasCardinalLT.exists_regular_cardinal.{w} (Σ (i₁ i₂ : ι), (gObj i₁ ⟶ gObj i₂))
  let _ : Fact μ₀.IsRegular := ⟨hμ₀_reg⟩
  obtain ⟨μ, _, hκμ, hμ₀μ⟩ := Cardinal.SharplyLT.exists_of_pair κ μ₀
  have hT₀ : HasCardinalLT (Σ (i₁ i₂ : ι), (gObj i₁ ⟶ gObj i₂)) μ :=
    hT₀_μ₀.of_le hμ₀μ.le
  have _ : IsCardinalAccessibleCategory C μ := hκμ.isCardinalAccessibleCategory C
  have _ : HasCardinalFilteredColimits.{w} (CardinalPureSubcategory C κ) μ :=
    HasCardinalFilteredColimits.of_le hκμ.le
  obtain ⟨ιμ, gμ, hgμ⟩ :=
    ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} (isCardinalPresentable C μ)
  let G₀ : ObjectProperty (CardinalPureSubcategory C κ) :=
    ObjectProperty.ofObj fun i : ιμ ↦ ({ obj := gμ i } : CardinalPureSubcategory C κ)
  let G : ObjectProperty (CardinalPureSubcategory C κ) := G₀.isoClosure
  have hG_le : G ≤ isCardinalPresentable (CardinalPureSubcategory C κ) μ := by
    rw [ObjectProperty.isoClosure_le_iff]
    rintro _ ⟨i⟩
    have _ : IsCardinalPresentable (gμ i) μ := by
      rw [← isCardinalPresentable_iff, hgμ]
      exact (ObjectProperty.ofObj gμ).le_isoClosure _ ⟨i⟩
    exact isCardinalPresentable_of_cardinalPureSubcategory μ hκμ.le (gμ i)
  have hG_of_presentable (Z : C) [IsCardinalPresentable Z μ] :
      G ({ obj := Z } : CardinalPureSubcategory C κ) := by
    obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ : (ObjectProperty.ofObj gμ).isoClosure Z := hgμ ▸ ‹_›
    exact ⟨{ obj := gμ i }, ⟨i⟩, ⟨WideSubcategory.isoMk e inferInstance inferInstance⟩⟩
  refine ⟨μ, inferInstance,
    { toHasCardinalFilteredColimits := inferInstance
      exists_generator := ⟨G, inferInstance,
        { le_isCardinalPresentable := hG_le
          exists_colimitsOfShape W := ?_ }⟩ }⟩
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape W.obj
  obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  let p : (isCardinalPresentable C κ).ColimitOfShape J W.obj := p₀.reindex F
  open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
  let I := Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ μ J)
  have _ : IsCardinalFiltered I μ :=
    isCardinalFiltered_subtype hκμ.exists_isCardinalFiltered_set
  let I_pure : Set I := { A : I | IsCardinalPure κ (colimit.π κ μ p A) }
  have hcof (A₀ : I) : ∃ (A : I_pure), A₀ ≤ A.val := by
    obtain ⟨A, hA₀, hApure⟩ :=
      CardinalPureSubcategory.exists_cofinal_isCardinalPure hκμ hgObj hT₀ p A₀
    exact ⟨⟨A, hApure⟩, hA₀⟩
  have hI_pure_filt : IsCardinalFiltered I_pure μ := by
    refine isCardinalFiltered_preorder I_pure μ fun K s hK ↦ ?_
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    obtain ⟨A, hA⟩ := hcof (IsCardinalFiltered.max (fun k ↦ (s k).val) hK)
    exact ⟨A, fun k ↦ (leOfHom (IsCardinalFiltered.toMax (fun k' ↦ (s k').val) hK k)).trans hA⟩
  have _ : IsFiltered I_pure := isFiltered_of_isCardinalFiltered I_pure μ
  have _ : IsDirectedOrder I_pure := IsFiltered.isDirectedOrder I_pure
  have _ : I_pure.subtypeVal_monotone.functor.Final := (Monotone.final_functor_iff _).2 hcof
  have hmap_pure {A₁ A₂ : I_pure} (h : A₁ ≤ A₂) :
      IsCardinalPure κ (colimit.map κ μ p h) := by
    have _ : IsCardinalPure κ (colimit.map κ μ p h ≫ colimit.π κ μ p A₂.val) := by
      rw [colimit.map_π κ μ p h]
      exact A₁.property
    exact IsCardinalPure.of_postcomp κ (colimit.map κ μ p h) (colimit.π κ μ p A₂.val)
  let D_pure : I_pure ⥤ CardinalPureSubcategory C κ :=
    { obj A := { obj := colimit κ μ p A.val }
      map f := ⟨colimit.map κ μ p (leOfHom f), hmap_pure (leOfHom f)⟩
      map_id _ := by ext; simp
      map_comp _ _ := by ext; simp }
  let t_pure : Cocone D_pure :=
    { pt := W
      ι :=
        { app A := ⟨colimit.π κ μ p A.val, A.property⟩
          naturality _ _ _ := by ext; simp [D_pure] } }
  have hc_pure_C : IsColimit ((cocone κ μ p).whisker I_pure.subtypeVal_monotone.functor) :=
    (Functor.Final.isColimitWhiskerEquiv I_pure.subtypeVal_monotone.functor (cocone κ μ p)).symm
      (isColimit κ μ p)
  have hc_map : IsColimit ((cardinalPureInclusion C κ).mapCocone t_pure) :=
    IsColimit.ofIsoColimit hc_pure_C
      (Cocone.ext (Iso.refl W.obj) fun A ↦ Category.comp_id (colimit.π κ μ p A.val))
  have _ : IsCardinalFiltered I_pure κ := IsCardinalFiltered.of_le I_pure hκμ.le
  refine ⟨I_pure, inferInstance, hI_pure_filt,
    ⟨{ diag := D_pure
       ι := t_pure.ι
       isColimit := isColimitOfReflects (cardinalPureInclusion C κ) hc_map
       prop_diag_obj A := by
         have _ : IsCardinalPresentable (colimit κ μ p A.val) μ :=
           CardinalPureSubcategory.isCardinalPresentable_colimit_subset hκμ.le p A.val
         exact hG_of_presentable (colimit κ μ p A.val) }⟩⟩

/-- When `C` is `κ`-accessible, `CardinalPureSubcategory C κ` is an accessible category. -/
instance instIsAccessibleCategoryCardinalPureSubcategory
    {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] :
    IsAccessibleCategory.{w} (CardinalPureSubcategory C κ) :=
  isAccessibleCategory_cardinalPureSubcategory

/-- When `C` has `κ`-filtered colimits (in particular when `C` is `κ`-accessible), the forgetful
inclusion `cardinalPureInclusion C κ` is an accessible functor relative to `w`. -/
instance instIsAccessibleCardinalPureInclusion
    {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ] :
    (cardinalPureInclusion C κ).IsAccessible.{w} :=
  Functor.isAccessible_of_isCardinalAccessible (cardinalPureInclusion C κ) κ

/-- Specialization of `isAccessibleCategory_cardinalPureSubcategory` to `κ = ℵ₀`: when `C` is
finitely accessible relative to `w`, `PureSubcategory.{w} C` is accessible relative to `w`. -/
theorem isAccessibleCategory_pureSubcategory
    {C : Type u} [Category.{v} C] [IsFinitelyAccessibleCategory.{w} C] :
    IsAccessibleCategory.{w} (PureSubcategory.{w} C) :=
  inferInstance

/-- When `C` has `w`-small filtered colimits, `pureInclusion.{w} C` is accessible relative to
`w`. -/
theorem isAccessible_pureInclusion
    {C : Type u} [Category.{v} C] [HasFilteredColimitsOfSize.{w, w} C] :
    (pureInclusion.{w} C).IsAccessible.{w} := by
  have _ : HasCardinalFilteredColimits.{w} C Cardinal.aleph0 :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.2 inferInstance
  infer_instance

end AccessiblePureSubcategory

section Witnesses

/-- `Sum.inl : PUnit.{w + 1} ⟶ PUnit.{w + 1} ⊕ PUnit.{w + 1}` in `Type w` is `ℵ₀`-pure. -/
theorem isCardinalPure_punit_inl :
    IsCardinalPure Cardinal.aleph0.{w}
      (TypeCat.ofHom (Sum.inl : PUnit.{w + 1} → PUnit.{w + 1} ⊕ PUnit.{w + 1})) := by
  have _ : IsSplitMono
      (TypeCat.ofHom (Sum.inl : PUnit.{w + 1} → PUnit.{w + 1} ⊕ PUnit.{w + 1})) :=
    ⟨⟨{ retraction := TypeCat.ofHom fun _ ↦ PUnit.unit }⟩⟩
  infer_instance

/-- `Sum.inl : PUnit.{w + 1} ⟶ PUnit.{w + 1} ⊕ PUnit.{w + 1}` in `Type w` is not an isomorphism. -/
theorem not_isIso_punit_inl :
    ¬ IsIso (TypeCat.ofHom (Sum.inl : PUnit.{w + 1} → PUnit.{w + 1} ⊕ PUnit.{w + 1})) := by
  rw [isIso_iff_bijective]
  rintro ⟨_, hsurj⟩
  obtain ⟨⟨⟩, h⟩ := hsurj (Sum.inr PUnit.unit)
  dsimp at h
  cases h

/-- `PEmpty.elim : PEmpty.{w + 1} ⟶ PUnit.{w + 1}` in `Type w` is a monomorphism. -/
theorem mono_pempty_elim :
    Mono (TypeCat.ofHom (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1})) := by
  rw [mono_iff_injective]
  intro x
  exact x.elim

/-- `PEmpty.elim : PEmpty.{w + 1} ⟶ PUnit.{w + 1}` in `Type w` is a monomorphism that is not
`ℵ₀`-pure. -/
theorem not_isCardinalPure_pempty_elim :
    ¬ IsCardinalPure Cardinal.aleph0.{w}
        (TypeCat.ofHom (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1})) := by
  intro _
  let g := TypeCat.ofHom (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1})
  have _ : IsCardinalPresentable (PEmpty.{w + 1} : Type w) Cardinal.aleph0.{w} :=
    (hasCardinalLT_of_finite PEmpty.{w + 1} Cardinal.aleph0.{w} le_rfl).isCardinalPresentable
  have _ : IsCardinalPresentable (PUnit.{w + 1} : Type w) Cardinal.aleph0.{w} :=
    (hasCardinalLT_of_finite PUnit.{w + 1} Cardinal.aleph0.{w} le_rfl).isCardinalPresentable
  obtain ⟨ρ, _⟩ := IsCardinalPure.exists_of_commSq Cardinal.aleph0.{w}
    (show CommSq g (𝟙 (PEmpty.{w + 1} : Type w)) (𝟙 (PUnit.{w + 1} : Type w)) g from ⟨by simp⟩)
  exact (ρ PUnit.unit).elim

/-- Nontrivial endomorphism witness on the nontrivial type `ULift.{w} Bool : Type w`: the constant
map is not `ℵ₀`-pure, whereas the identity is `ℵ₀`-pure. -/
theorem exists_isCardinalPure_and_exists_not_isCardinalPure_uliftBool :
    (∃ f : (ULift.{w} Bool : Type w) ⟶ (ULift.{w} Bool : Type w),
      IsCardinalPure Cardinal.aleph0.{w} f) ∧
    (∃ g : (ULift.{w} Bool : Type w) ⟶ (ULift.{w} Bool : Type w),
      ¬ IsCardinalPure Cardinal.aleph0.{w} g) := by
  refine ⟨⟨𝟙 _, inferInstance⟩, ⟨TypeCat.ofHom fun _ ↦ ULift.up true, fun _ ↦ ?_⟩⟩
  have hmono : Mono (TypeCat.ofHom fun _ : ULift.{w} Bool ↦ ULift.up true) :=
    IsCardinalPure.mono Cardinal.aleph0.{w} _
  rw [mono_iff_injective] at hmono
  have htf : (ULift.up true : ULift.{w} Bool) = ULift.up false := hmono rfl
  exact Bool.noConfusion (congrArg ULift.down htf)

/-- `PureSubcategory.{w} (Type w)` is a nontrivial accessible category. -/
theorem nontrivial_and_isAccessibleCategory_pureSubcategory_type :
    Nontrivial (PureSubcategory.{w} (Type w)) ∧
      IsAccessibleCategory.{w} (PureSubcategory.{w} (Type w)) := by
  have _ : Nontrivial (Type w) :=
    ⟨PEmpty.{w + 1}, PUnit.{w + 1}, fun h ↦ PEmpty.elim (h.symm ▸ PUnit.unit)⟩
  exact ⟨inferInstance, inferInstance⟩

end Witnesses

end CategoryTheory
