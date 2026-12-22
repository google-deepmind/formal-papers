module

public import Mathlib.CategoryTheory.Localization.BousfieldTransfiniteComposition
public import Mathlib.CategoryTheory.Monad.Coequalizer
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Presentable Objects in Set-Valued Presheaf Categories and Smallness of Subobjects

We establish local `κ`-presentability and local finite presentability for covariant and
contravariant `Type u`-valued functor categories on small categories, prove finite presentability
of corepresentable and representable functors, characterize `κ`-presentable functors
`F : C ⥤ Type u` and presheaves `F : Cᵒᵖ ⥤ Type u` via the cardinality of their categories of
elements (`#(Σ X, F.obj X) < κ` when `#C < κ` and `#(Arrow C) < κ`), and prove that every locally
presentable category has small subobject posets (`WellPowered`).

## Main declarations

- `CategoryTheory.instIsCardinalLocallyPresentableFunctorType`,
  `CategoryTheory.instIsLocallyPresentableFunctorType`,
  `CategoryTheory.instIsLocallyFinitelyPresentableFunctorType`,
  `CategoryTheory.instIsLocallyFinitelyPresentablePresheafType`,
  `CategoryTheory.isLocallyFinitelyPresentable_functor_type`,
  `CategoryTheory.isLocallyFinitelyPresentable_presheaf_type`: local `κ`-presentability and local
  finite presentability of `C ⥤ Type u` and `Cᵒᵖ ⥤ Type u`.
- `CategoryTheory.instIsCardinalPresentableCoyonedaObj`,
  `CategoryTheory.instIsFinitelyPresentableCoyonedaObj`,
  `CategoryTheory.instIsCardinalPresentableYonedaObj`,
  `CategoryTheory.instIsFinitelyPresentableYonedaObj`: `κ`-presentability and finite presentability
  of `coyoneda.obj (op X)` and `yoneda.obj X`.
- `CategoryTheory.Functor.Elements.coyonedaCocone`,
  `CategoryTheory.Functor.Elements.coyonedaCocone_def`,
  `CategoryTheory.Functor.Elements.isColimitCoyonedaCocone`: canonical colimit presentation of a
  covariant functor `F : C ⥤ Type v` by corepresentables indexed by `F.Elementsᵒᵖ`.
- `CategoryTheory.hasCardinalLT_arrow_elements`,
  `CategoryTheory.isCardinalPresentable_functor_type_iff`,
  `CategoryTheory.isCardinalPresentable_functor_type_iff_of_hasCardinalLT_arrow`,
  `CategoryTheory.isFinitelyPresentable_functor_type_iff`,
  `CategoryTheory.isCardinalPresentable_presheaf_type_iff`,
  `CategoryTheory.isCardinalPresentable_presheaf_type_iff_of_hasCardinalLT_arrow`,
  `CategoryTheory.isFinitelyPresentable_presheaf_type_iff`: Adámek–Rosický cardinal
  presentability criterion for covariant and contravariant `Type u`-valued functors.
- `CategoryTheory.small_subobject_of_hasCardinalFilteredGenerator`,
  `CategoryTheory.small_subobject_of_isCardinalLocallyPresentable`,
  `CategoryTheory.small_subobject_of_isLocallyPresentable`,
  `CategoryTheory.wellPowered_of_isCardinalLocallyPresentable`,
  `CategoryTheory.wellPowered_of_isLocallyPresentable`: smallness of `Subobject B` and
  well-poweredness of locally presentable categories without pullback assumptions.
- `CategoryTheory.instNontrivialDiscretePUnitFunctorType`,
  `CategoryTheory.isFinitelyPresentable_const_ulift_bool`,
  `CategoryTheory.not_isFinitelyPresentable_const_ulift_nat`,
  `CategoryTheory.exists_isFinitelyPresentable_and_not_isFinitelyPresentable`: concrete
  `[Nontrivial]` positive and negative finite-presentability witnesses on
  `Discrete (ULift.{u} PUnit) ⥤ Type u`.

## References

* Axel Osmond, *On Diers theory of Spectrum I : Stable functors and right multi-adjoints*,
  arXiv:2012.00853 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Limits Opposite ConcreteCategory

universe w v u w'

section LocallyPresentableFunctorCategories

/-- For any small category `C : Type u` and regular cardinal `κ : Cardinal.{u}`, the covariant
functor category `C ⥤ Type u` is locally `κ`-presentable. -/
instance instIsCardinalLocallyPresentableFunctorType (C : Type u) [SmallCategory C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable (C ⥤ Type u) κ :=
  Presheaf.instIsCardinalLocallyPresentableFunctorOfHasPullbacksOfEssentiallySmall κ C

/-- For any small category `C : Type u`, the covariant functor category `C ⥤ Type u` is locally
presentable relative to universe `u`. -/
instance instIsLocallyPresentableFunctorType (C : Type u) [SmallCategory C] :
    IsLocallyPresentable.{u} (C ⥤ Type u) :=
  Presheaf.instIsLocallyPresentableFunctorOfHasPullbacksOfEssentiallySmall C

/-- For any small category `C : Type u`, the covariant functor category `C ⥤ Type u` is locally
finitely presentable. -/
instance instIsLocallyFinitelyPresentableFunctorType (C : Type u) [SmallCategory C] :
    IsLocallyFinitelyPresentable.{u} (C ⥤ Type u) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  inferInstance

/-- For any small category `C : Type u`, the contravariant presheaf category `Cᵒᵖ ⥤ Type u` is
locally finitely presentable. -/
instance instIsLocallyFinitelyPresentablePresheafType (C : Type u) [SmallCategory C] :
    IsLocallyFinitelyPresentable.{u} (Cᵒᵖ ⥤ Type u) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  inferInstance

/-- Every covariant `Type u`-valued functor category `C ⥤ Type u` on a small category `C` is
locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_functor_type (C : Type u) [SmallCategory C] :
    IsLocallyFinitelyPresentable.{u} (C ⥤ Type u) :=
  inferInstance

/-- Every contravariant `Type u`-valued presheaf category `Cᵒᵖ ⥤ Type u` on a small category `C`
is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_presheaf_type (C : Type u) [SmallCategory C] :
    IsLocallyFinitelyPresentable.{u} (Cᵒᵖ ⥤ Type u) :=
  inferInstance

/-- Every corepresentable functor `coyoneda.obj (op X) : C ⥤ Type u` on a small category `C` is
`κ`-presentable for every regular cardinal `κ : Cardinal.{u}`. -/
instance instIsCardinalPresentableCoyonedaObj {C : Type u} [SmallCategory C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : C) :
    IsCardinalPresentable (coyoneda.obj (op X)) κ :=
  Functor.isCardinalAccessible_of_natIso (curriedCoyonedaLemma.app X).symm κ

/-- Every corepresentable functor `coyoneda.obj (op X) : C ⥤ Type u` on a small category `C` is
finitely presentable. -/
instance instIsFinitelyPresentableCoyonedaObj {C : Type u} [SmallCategory C] (X : C) :
    IsFinitelyPresentable.{u} (coyoneda.obj (op X)) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun {J _ _} ↦ preservesColimitsOfShape_of_natIso (curriedCoyonedaLemma.app X).symm⟩

/-- Every representable presheaf `yoneda.obj X : Cᵒᵖ ⥤ Type u` on a small category `C` is
`κ`-presentable for every regular cardinal `κ : Cardinal.{u}`. -/
instance instIsCardinalPresentableYonedaObj {C : Type u} [SmallCategory C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : C) :
    IsCardinalPresentable (yoneda.obj X) κ := by
  let e : coyoneda.obj (op (yoneda.obj X)) ≅ (evaluation Cᵒᵖ (Type u)).obj (op X) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso yonedaEquiv) fun _ ↦ by
      ext
      rfl
  exact Functor.isCardinalAccessible_of_natIso e.symm κ

/-- Every representable presheaf `yoneda.obj X : Cᵒᵖ ⥤ Type u` on a small category `C` is
finitely presentable. -/
instance instIsFinitelyPresentableYonedaObj {C : Type u} [SmallCategory C] (X : C) :
    IsFinitelyPresentable.{u} (yoneda.obj X) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  inferInstance

end LocallyPresentableFunctorCategories

namespace Functor.Elements

/-- Canonical cocone expressing a covariant functor `F : C ⥤ Type v` as a colimit over
`F.Elementsᵒᵖ` of corepresentable functors `coyoneda.obj (op X)`. -/
@[expose, simps, implicit_reducible]
def coyonedaCocone {C : Type u} [Category.{v} C] (F : C ⥤ Type v) :
    Cocone ((π F).op ⋙ coyoneda) where
  pt := F
  ι.app x := coyonedaEquiv.symm x.unop.val
  ι.naturality x y f := by
    dsimp
    rw [Category.comp_id, ← coyonedaEquiv_symm_map f.unop.hom y.unop.val, f.unop.map_val]

lemma coyonedaCocone_def {C : Type u} [Category.{v} C] (F : C ⥤ Type v) :
    coyonedaCocone F =
      { pt := F
        ι :=
          { app := fun x ↦ coyonedaEquiv.symm x.unop.val
            naturality := fun _ y f ↦ by
              dsimp
              rw [Category.comp_id, ← coyonedaEquiv_symm_map f.unop.hom y.unop.val,
                f.unop.map_val] } } :=
  rfl

/-- Every covariant functor `F : C ⥤ Type v` is the colimit of corepresentable functors
`coyoneda.obj (op X)` indexed by the opposite category `F.Elementsᵒᵖ` of its category of
elements. -/
@[expose, simps]
def isColimitCoyonedaCocone {C : Type u} [Category.{v} C] (F : C ⥤ Type v) :
    IsColimit (coyonedaCocone F) where
  desc s :=
    { app X := ↾fun a ↦ coyonedaEquiv (s.ι.app (op (F.elementsMk X a)))
      naturality X Y g := by
        ext a
        have hw := s.w (homMk (F := F) (x := F.elementsMk X a)
          (y := F.elementsMk Y (F.map g a)) g rfl).op
        dsimp at hw ⊢
        rw [← hw, ← coyonedaEquiv_naturality] }
  fac s x := by
    apply coyonedaEquiv.injective
    rw [coyonedaEquiv_comp, coyonedaCocone_ι_app, Equiv.apply_symm_apply]
    change coyonedaEquiv (s.ι.app (op (F.elementsMk x.unop.obj x.unop.val))) =
      coyonedaEquiv (s.ι.app x)
    rfl
  uniq s m hm := by
    dsimp
    ext X a
    have hma := congrArg coyonedaEquiv (hm (op (F.elementsMk X a)))
    simpa [coyonedaEquiv_comp] using hma

end Functor.Elements

section CardinalPresentabilityPresheaf

/-- If `#(Σ X : C, F.obj X) < κ` and `#(Arrow C) < κ` for a regular cardinal `κ`, then the arrow
type `Arrow F.Elements` of the category of elements of `F` also has cardinality strictly less than
`κ`. -/
theorem hasCardinalLT_arrow_elements {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular]
    (hF : HasCardinalLT (Σ X : C, F.obj X) κ) (hArr : HasCardinalLT (Arrow C) κ) :
    HasCardinalLT (Arrow F.Elements) κ := by
  refine (hasCardinalLT_prod (Cardinal.IsRegular.aleph0_le Fact.out) hF hArr).of_injective
    (fun a ↦ (⟨a.left.obj, a.left.val⟩, Arrow.mk a.hom.hom)) ?_
  rintro ⟨e₁, d₁, ⟨f₁, hf₁⟩⟩ ⟨e₂, d₂, ⟨f₂, hf₂⟩⟩ h
  cases e₁ with | @mk X₁ v₁ =>
  cases e₂ with | @mk X₂ v₂ =>
  cases d₁ with | @mk Y₁ w₁ =>
  cases d₂ with | @mk Y₂ w₂ =>
  dsimp only at f₁ hf₁ f₂ hf₂ h
  have h1 : (⟨X₁, v₁⟩ : Σ X : C, F.obj X) = ⟨X₂, v₂⟩ := congrArg _root_.Prod.fst h
  have h2 : Arrow.mk f₁ = Arrow.mk f₂ := congrArg _root_.Prod.snd h
  cases h1
  have hY : Y₁ = Y₂ := congrArg Comma.right h2
  subst hY
  have hf : f₁ = f₂ := by
    change (Arrow.mk f₁).hom = (Arrow.mk f₂).hom
    congr
  subst hf
  cases hf₁.symm.trans hf₂
  rfl

@[simps]
private def spanSubfunctor {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    (S : Set (Σ X : C, F.obj X)) : Subfunctor F where
  obj Y := { y : F.obj Y | ∃ p ∈ S, ∃ f : p.1 ⟶ Y, F.map f p.2 = y }
  map {_ _} i _ hy := by
    rcases hy with ⟨p, hp, f, rfl⟩
    exact ⟨p, hp, f ≫ i, by simp⟩

private lemma spanSubfunctor_mono {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    {S₁ S₂ : Set (Σ X : C, F.obj X)} (h : S₁ ≤ S₂) :
    spanSubfunctor F S₁ ≤ spanSubfunctor F S₂ :=
  fun _ _ ⟨p, hp, f, hf⟩ ↦ ⟨p, h hp, f, hf⟩

private abbrev spanDiagram {C : Type u} [SmallCategory C] (F : C ⥤ Type u) (κ : Cardinal.{u}) :
    HasCardinalLT.Set (Σ X : C, F.obj X) κ ⥤ (C ⥤ Type u) where
  obj S := (spanSubfunctor F S.val).toFunctor
  map h := Subfunctor.homOfLe (spanSubfunctor_mono F (leOfHom h))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private abbrev spanCocone {C : Type u} [SmallCategory C] (F : C ⥤ Type u) (κ : Cardinal.{u}) :
    Cocone (spanDiagram F κ) where
  pt := F
  ι.app S := (spanSubfunctor F S.val).ι
  ι.naturality _ _ _ := by
    dsimp [spanDiagram]
    rw [Category.comp_id, Subfunctor.homOfLe_ι]

private noncomputable def isColimitSpanCocone {C : Type u} [SmallCategory C] (F : C ⥤ Type u)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsColimit (spanCocone F κ) := by
  refine evaluationJointlyReflectsColimits _ fun Y ↦ ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun y ↦ ?_) (fun S x₁ x₂ hx ↦ ?_)
  · refine ⟨⟨{⟨Y, y⟩}, hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩,
      ⟨y, ⟨⟨Y, y⟩, Set.mem_singleton _, 𝟙 Y, by simp⟩⟩, rfl⟩
  · exact ⟨S, 𝟙 S, Subtype.ext hx⟩

/-- **Adámek–Rosický Cardinal Presentability Criterion for Covariant Functors**: for any small
category `C : Type u` and regular cardinal `κ : Cardinal.{u}` with `HasCardinalLT C κ` and
`HasCardinalLT (Arrow C) κ`, a functor `F : C ⥤ Type u` is `κ`-presentable in `C ⥤ Type u` if and
only if `HasCardinalLT (Σ X : C, F.obj X) κ`. -/
theorem isCardinalPresentable_functor_type_iff {C : Type u} [SmallCategory C]
    (F : C ⥤ Type u) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hC : HasCardinalLT C κ) (hArr : HasCardinalLT (Arrow C) κ) :
    IsCardinalPresentable F κ ↔ HasCardinalLT (Σ X : C, F.obj X) κ := by
  refine ⟨fun _ ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨S, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
      (isColimitSpanCocone F κ) (𝟙 F)
    refine hasCardinalLT_sigma F.obj κ hC fun Y ↦ ?_
    have hHom (p : S.val) : HasCardinalLT (p.val.1 ⟶ Y) κ :=
      hArr.of_injective (fun f ↦ Arrow.mk f) fun f₁ f₂ hf ↦ by
        dsimp only at hf
        change (Arrow.mk f₁).hom = (Arrow.mk f₂).hom
        congr
    refine (hasCardinalLT_sigma (fun p : S.val ↦ (p.val.1 ⟶ Y)) κ S.property hHom).of_surjective
      (fun q ↦ F.map q.2 q.1.val.2) fun y ↦ ?_
    have hy_eq : ((g.app Y y).val : F.obj Y) = y := by
      simpa using congr_hom (congr_app hg Y) y
    obtain ⟨p, hp, f, hf⟩ := (g.app Y y).property
    exact ⟨⟨⟨p, hp⟩, f⟩, hf.trans hy_eq⟩
  · have hEl : HasCardinalLT (Arrow F.Elementsᵒᵖ) κ :=
      (hasCardinalLT_arrow_op_iff F.Elements κ).2 (hasCardinalLT_arrow_elements hF hArr)
    have _ (k : F.Elementsᵒᵖ) :
        IsCardinalPresentable (((Functor.Elements.π F).op ⋙ coyoneda).obj k) κ := by
      dsimp
      infer_instance
    exact isCardinalPresentable_of_isColimit' (Functor.Elements.coyonedaCocone F)
      (Functor.Elements.isColimitCoyonedaCocone F) κ hEl

/-- Strengthened variant of `isCardinalPresentable_functor_type_iff` requiring only
`HasCardinalLT (Arrow C) κ` (which implies `HasCardinalLT C κ` via identity arrows). -/
theorem isCardinalPresentable_functor_type_iff_of_hasCardinalLT_arrow {C : Type u} [SmallCategory C]
    (F : C ⥤ Type u) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hArr : HasCardinalLT (Arrow C) κ) :
    IsCardinalPresentable F κ ↔ HasCardinalLT (Σ X : C, F.obj X) κ :=
  isCardinalPresentable_functor_type_iff F κ (hasCardinalLT_of_hasCardinalLT_arrow hArr) hArr

/-- On a finite category `C : Type u`, a functor `F : C ⥤ Type u` is finitely presentable if and
only if its total space of elements `Σ X : C, F.obj X` is finite. -/
theorem isFinitelyPresentable_functor_type_iff {C : Type u} [SmallCategory C] [FinCategory C]
    (F : C ⥤ Type u) :
    IsFinitelyPresentable.{u} F ↔ Finite (Σ X : C, F.obj X) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hArr : HasCardinalLT (Arrow C) Cardinal.aleph0.{u} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  simpa only [hasCardinalLT_aleph0_iff] using
    isCardinalPresentable_functor_type_iff_of_hasCardinalLT_arrow F Cardinal.aleph0.{u} hArr

/-- **Adámek–Rosický Cardinal Presentability Criterion for Contravariant Presheaves**: for any small
category `C : Type u` and regular cardinal `κ : Cardinal.{u}` with `HasCardinalLT C κ` and
`HasCardinalLT (Arrow C) κ`, a presheaf `F : Cᵒᵖ ⥤ Type u` is `κ`-presentable in `Cᵒᵖ ⥤ Type u` if
and only if `HasCardinalLT (Σ X : Cᵒᵖ, F.obj X) κ`. -/
theorem isCardinalPresentable_presheaf_type_iff {C : Type u} [SmallCategory C]
    (F : Cᵒᵖ ⥤ Type u) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hC : HasCardinalLT C κ) (hArr : HasCardinalLT (Arrow C) κ) :
    IsCardinalPresentable F κ ↔ HasCardinalLT (Σ X : Cᵒᵖ, F.obj X) κ :=
  isCardinalPresentable_functor_type_iff F κ
    ((hasCardinalLT_iff_of_equiv Opposite.equivToOpposite κ).1 hC)
    ((hasCardinalLT_arrow_op_iff C κ).2 hArr)

/-- Strengthened variant of `isCardinalPresentable_presheaf_type_iff` requiring only
`HasCardinalLT (Arrow C) κ`. -/
theorem isCardinalPresentable_presheaf_type_iff_of_hasCardinalLT_arrow
    {C : Type u} [SmallCategory C] (F : Cᵒᵖ ⥤ Type u) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hArr : HasCardinalLT (Arrow C) κ) :
    IsCardinalPresentable F κ ↔ HasCardinalLT (Σ X : Cᵒᵖ, F.obj X) κ :=
  isCardinalPresentable_presheaf_type_iff F κ (hasCardinalLT_of_hasCardinalLT_arrow hArr) hArr

/-- On a finite category `C : Type u`, a contravariant presheaf `F : Cᵒᵖ ⥤ Type u` is finitely
presentable if and only if `Σ X : Cᵒᵖ, F.obj X` is finite. -/
theorem isFinitelyPresentable_presheaf_type_iff {C : Type u} [SmallCategory C] [FinCategory C]
    (F : Cᵒᵖ ⥤ Type u) :
    IsFinitelyPresentable.{u} F ↔ Finite (Σ X : Cᵒᵖ, F.obj X) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hArr : HasCardinalLT (Arrow C) Cardinal.aleph0.{u} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  simpa only [hasCardinalLT_aleph0_iff] using
    isCardinalPresentable_presheaf_type_iff_of_hasCardinalLT_arrow F Cardinal.aleph0.{u} hArr

end CardinalPresentabilityPresheaf

section SmallSubobjects

private lemma subobject_le_of_factors_colimit {K : Type u} [Category.{v} K]
    {P : ObjectProperty K} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hP : P.IsCardinalFilteredGenerator κ) {B : K} {S₁ S₂ : Subobject B}
    (h : ∀ (G : Subtype P) (f : G.val ⟶ B), S₁.Factors f → S₂.Factors f) :
    S₁ ≤ S₂ := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape (S₁ : K)
  have hf (j : J) : S₂.Factors (p.ι.app j ≫ S₁.arrow) :=
    h ⟨p.diag.obj j, p.prop_diag_obj j⟩ (p.ι.app j ≫ S₁.arrow)
      (Subobject.factors_comp_arrow (p.ι.app j))
  let c : Cocone p.diag :=
    { pt := (S₂ : K)
      ι :=
        { app j := S₂.factorThru (p.ι.app j ≫ S₁.arrow) (hf j)
          naturality j₁ j₂ α := by
            dsimp
            rw [Category.comp_id, ← cancel_mono S₂.arrow, Category.assoc,
              Subobject.factorThru_arrow, Subobject.factorThru_arrow, p.w_assoc α S₁.arrow] } }
  refine Subobject.le_of_comm (p.isColimit.desc c) ?_
  refine p.isColimit.hom_ext fun j ↦ ?_
  rw [p.isColimit.fac_assoc]
  exact Subobject.factorThru_arrow S₂ (p.ι.app j ≫ S₁.arrow) (hf j)

/-- In any category `K` admitting an essentially `w`-small `κ`-filtered generator (including every
`κ`-accessible and every locally `κ`-presentable category), the subobject poset `Subobject B` of
every object `B : K` is `w`-small. -/
theorem small_subobject_of_hasCardinalFilteredGenerator {K : Type u} [Category.{v} K]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredGenerator K κ] (B : K) :
    Small.{w} (Subobject B) := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator K κ
  refine small_of_injective
    (f := fun S : Subobject B ↦ { q : Σ G : Subtype P, (G.val ⟶ B) | S.Factors q.2 }) ?_
  intro S₁ S₂ hEq
  have hIff : ∀ (G : Subtype P) (f : G.val ⟶ B), S₁.Factors f ↔ S₂.Factors f :=
    fun G f ↦ by simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hEq) ⟨G, f⟩
  exact le_antisymm
    (subobject_le_of_factors_colimit hP fun G f hf ↦ (hIff G f).1 hf)
    (subobject_le_of_factors_colimit hP fun G f hf ↦ (hIff G f).2 hf)

/-- In any locally `κ`-presentable category `K` (`κ : Cardinal.{w}` regular), the subobject poset
`Subobject B` of every object `B : K` is `w`-small. -/
theorem small_subobject_of_isCardinalLocallyPresentable {K : Type u} [Category.{v} K]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable K κ] (B : K) :
    Small.{w} (Subobject B) :=
  small_subobject_of_hasCardinalFilteredGenerator κ B

/-- In any locally presentable category `K` (relative to universe `w`), the subobject poset
`Subobject B` of every object `B : K` is `w`-small. -/
theorem small_subobject_of_isLocallyPresentable {K : Type u} [Category.{v} K]
    [IsLocallyPresentable.{w} K] (B : K) :
    Small.{w} (Subobject B) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} K
  exact small_subobject_of_isCardinalLocallyPresentable κ B

/-- Every locally `κ`-presentable category `K` (`κ : Cardinal.{w}` regular) is `w`-well-powered. -/
theorem wellPowered_of_isCardinalLocallyPresentable (K : Type u) [Category.{v} K]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable K κ] :
    WellPowered.{w} K :=
  { subobject_small := small_subobject_of_isCardinalLocallyPresentable κ }

/-- Every locally presentable category `K` (relative to universe `w`) is `w`-well-powered. -/
theorem wellPowered_of_isLocallyPresentable (K : Type u) [Category.{v} K]
    [IsLocallyPresentable.{w} K] :
    WellPowered.{w} K :=
  { subobject_small := small_subobject_of_isLocallyPresentable }

end SmallSubobjects

section Witnesses

/-- Nontriviality witness for the covariant functor category
`Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`. -/
instance instNontrivialDiscretePUnitFunctorType :
    Nontrivial (Discrete (ULift.{u} PUnit.{1}) ⥤ Type u) :=
  ⟨(Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj PEmpty,
    (Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj PUnit,
    fun h ↦ by
      have hobj : PEmpty.{u + 1} = PUnit.{u + 1} :=
        congrArg
          (fun F : Discrete (ULift.{u} PUnit.{1}) ⥤ Type u ↦ F.obj ⟨ULift.up PUnit.unit⟩) h
      exact PEmpty.elim (hobj.symm ▸ PUnit.unit)⟩

/-- Positive witness: the constant two-element functor on `Discrete (ULift.{u} PUnit.{1})` is
finitely presentable in `Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`. -/
theorem isFinitelyPresentable_const_ulift_bool :
    IsFinitelyPresentable.{u}
      ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj (ULift.{u} Bool)) := by
  rw [isFinitelyPresentable_functor_type_iff]
  dsimp
  infer_instance

/-- Negative witness: the constant countable functor `ULift.{u} ℕ` on
`Discrete (ULift.{u} PUnit.{1})` is not finitely presentable in
`Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`. -/
theorem not_isFinitelyPresentable_const_ulift_nat :
    ¬ IsFinitelyPresentable.{u}
      ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj (ULift.{u} ℕ)) := by
  rw [isFinitelyPresentable_functor_type_iff]
  intro hFin
  dsimp at hFin
  have hNat : Finite ℕ :=
    Finite.of_injective
      (fun n : ℕ ↦
        (⟨⟨ULift.up PUnit.unit⟩, ULift.up n⟩ :
          Σ _ : Discrete (ULift.{u} PUnit.{1}), ULift.{u} ℕ))
      fun _ _ h ↦ ULift.up_injective (eq_of_heq (Sigma.mk.inj h).2)
  exact Infinite.not_finite hNat

/-- Non-vacuity and non-tautology witness on the `[Nontrivial]` functor category
`Discrete (ULift.{u} PUnit.{1}) ⥤ Type u`: both finitely presentable and non-finitely-presentable
functors exist. -/
theorem exists_isFinitelyPresentable_and_not_isFinitelyPresentable :
    (∃ F : Discrete (ULift.{u} PUnit.{1}) ⥤ Type u, IsFinitelyPresentable.{u} F) ∧
      (∃ F : Discrete (ULift.{u} PUnit.{1}) ⥤ Type u, ¬ IsFinitelyPresentable.{u} F) :=
  ⟨⟨_, isFinitelyPresentable_const_ulift_bool⟩,
    ⟨_, not_isFinitelyPresentable_const_ulift_nat⟩⟩

end Witnesses

end CategoryTheory
