module

public import PaperLib.CategoryTheory.Monoidal.Promonoidal
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Correspondence Between Monoidal and Representable Promonoidal Categories

Day's theorem (Day 1970) establishing the correspondence between monoidal (respectively, symmetric
monoidal) categories and promonoidal (respectively, symmetric promonoidal) categories whose binary
tensor profunctor and unit presheaf are representable:

1. **Coend evaluation on representable presheaves (`CategoryTheory.Promonoidal`)**:
   - `presheafCompProf.isoOfRepresentableBy`: for a presheaf `F` represented by `X`, coend
     composition `∫^ A, F(A) × Q(A; -)` evaluates naturally to `Q(X; -)`.
   - `isRepresentable_iff_exists_uliftYonedaIso` and `isRepresentable_iff_exists_yonedaIso`:
     equivalences between `Functor.IsRepresentable` and existence of (universe-lifted) Yoneda
     isomorphisms.
2. **Monoidal to promonoidal (`CategoryTheory.PromonoidalCategory`,
   `CategoryTheory.SymmetricPromonoidalCategory`)**:
   - `PromonoidalCategory.ofMonoidalCategory`: every monoidal category `C` carries a canonical
     promonoidal structure with `tensor.obj (X, Y) = uliftYoneda.obj (X ⊗ Y)` and
     `unit = uliftYoneda.obj (𝟙_ C)`.
   - `SymmetricPromonoidalCategory.ofSymmetricCategory`: every symmetric monoidal category `C`
     carries a canonical symmetric promonoidal structure induced by the braiding `β_ X Y`.
3. **Representable promonoidal to monoidal**:
   - `PromonoidalCategory.toMonoidalCategoryOfRepresentableBy` and
     `PromonoidalCategory.toMonoidalCategory` (plus `toMonoidalCategoryOfUliftYoneda` and
     `toMonoidalCategoryOfYoneda`): every promonoidal category with representable tensor and unit
     carries a monoidal category structure whose associator and unitors are recovered via the
     Yoneda lemma.
   - `SymmetricPromonoidalCategory.toSymmetricCategoryOfRepresentableBy`,
     `SymmetricPromonoidalCategory.toSymmetricCategory`, and
     `SymmetricPromonoidalCategory.toSymmetricCategoryOfUliftYoneda`: symmetric counterpart.
4. **Round-trip coherence and concrete witnesses**:
   - `PromonoidalCategory.roundTripTensorIso`, `PromonoidalCategory.roundTripUnitIso`,
     `PromonoidalCategory.roundTripPromonoidalTensorIso`,
     `PromonoidalCategory.roundTripPromonoidalUnitIso`.
   - Concrete instantiation on `Type u` (`typesPromonoidal`, `typesSymmetricPromonoidal`) with
     non-triviality and round-trip witnesses on `ULift (Fin 2)` and `ULift (Fin 3)`.

All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.Promonoidal.presheafCompProf.isoOfRepresentableBy`
* `CategoryTheory.Promonoidal.isRepresentable_iff_exists_uliftYonedaIso`
* `CategoryTheory.Promonoidal.isRepresentable_iff_exists_yonedaIso`
* `CategoryTheory.PromonoidalCategory.ofMonoidalCategory`
* `CategoryTheory.SymmetricPromonoidalCategory.ofSymmetricCategory`
* `CategoryTheory.PromonoidalCategory.toMonoidalCategoryOfRepresentableBy`
* `CategoryTheory.PromonoidalCategory.toMonoidalCategory`
* `CategoryTheory.PromonoidalCategory.toMonoidalCategoryOfUliftYoneda`
* `CategoryTheory.PromonoidalCategory.toMonoidalCategoryOfYoneda`
* `CategoryTheory.SymmetricPromonoidalCategory.toSymmetricCategoryOfRepresentableBy`
* `CategoryTheory.SymmetricPromonoidalCategory.toSymmetricCategory`
* `CategoryTheory.SymmetricPromonoidalCategory.toSymmetricCategoryOfUliftYoneda`
* `CategoryTheory.PromonoidalCategory.roundTripTensorIso`
* `CategoryTheory.PromonoidalCategory.roundTripUnitIso`
* `CategoryTheory.PromonoidalCategory.roundTripPromonoidalTensorIso`
* `CategoryTheory.PromonoidalCategory.roundTripPromonoidalUnitIso`
* `CategoryTheory.PromonoidalCategory.typesPromonoidal`
* `CategoryTheory.SymmetricPromonoidalCategory.typesSymmetricPromonoidal`

## References

* James Hefford, Aleks Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*,
  arXiv:2206.09678 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory
open Opposite Limits TypeCat MonoidalCategory BraidedCategory

namespace Promonoidal

section RepresentableCoend
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- When a presheaf `F` is represented by `X : C`, the coend composite `presheafCompProf F Q`
is naturally isomorphic to `Q.obj X`. -/
def presheafCompProf.isoOfRepresentableBy {F : Cᵒᵖ ⥤ Type max u₁ w}
    {Q : Profunctor.{max u₁ w} C D} {X : C} (R : F.RepresentableBy X) :
    presheafCompProf F Q ≅ Q.obj X :=
  NatIso.ofComponents
    (fun ⟨W⟩ ↦ {
      hom := ↾presheafCompProf.desc (F := F) (Q := Q)
        (fun _ x q ↦ (Q.map (R.homEquiv.symm x)).app (op W) q)
        (fun {_ _} f x q ↦ by rw [← R.comp_homEquiv_symm x f, Q.map_comp]; rfl)
      inv := ↾fun q ↦ presheafCompProf.mk (F := F) (Q := Q) W X (R.homEquiv (𝟙 X)) q
      hom_inv_id := by
        ext z; refine presheafCompProf.inductionOn z fun A x q ↦ ?_
        have h := presheafCompProf.mk_eq_of_map (F := F) (Q := Q) (Y := W)
          (R.homEquiv.symm x) (R.homEquiv (𝟙 X)) q
        rw [← R.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply] at h; exact h.symm
      inv_hom_id := by
        ext q
        change (Q.map (R.homEquiv.symm (R.homEquiv (𝟙 X)))).app (op W) q = q
        rw [Equiv.symm_apply_apply]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id X) (op W)) q })
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
      refine presheafCompProf.inductionOn z fun A x q ↦ ?_
      exact ConcreteCategory.congr_hom ((Q.map (R.homEquiv.symm x)).naturality k) q

@[simp]
lemma presheafCompProf.isoOfRepresentableBy_hom_app_mk {F : Cᵒᵖ ⥤ Type max u₁ w}
    {Q : Profunctor.{max u₁ w} C D} {X : C} (R : F.RepresentableBy X)
    (W : D) (A : C) (x : F.obj (op A)) (q : (Q.obj A).obj (op W)) :
    (presheafCompProf.isoOfRepresentableBy R).hom.app (op W) (presheafCompProf.mk W A x q) =
      (Q.map (R.homEquiv.symm x)).app (op W) q := rfl

@[simp]
lemma presheafCompProf.isoOfRepresentableBy_inv_app {F : Cᵒᵖ ⥤ Type max u₁ w}
    {Q : Profunctor.{max u₁ w} C D} {X : C} (R : F.RepresentableBy X)
    (W : D) (q : (Q.obj X).obj (op W)) :
    (presheafCompProf.isoOfRepresentableBy R).inv.app (op W) q =
      presheafCompProf.mk W X (R.homEquiv (𝟙 X)) q := rfl

/-- A universe-lifted presheaf `F : Cᵒᵖ ⥤ Type max u v w` is representable in Mathlib's sense
if and only if it is naturally isomorphic to `uliftYoneda.{max u w}.obj X` for some `X : C`. -/
theorem isRepresentable_iff_exists_uliftYonedaIso {C : Type u} [Category.{v} C]
    (F : Cᵒᵖ ⥤ Type max u v w) :
    F.IsRepresentable ↔ ∃ X : C, Nonempty (F ≅ uliftYoneda.{max u w}.obj X) :=
  ⟨fun _ ↦ ⟨F.reprX, ⟨(Functor.uliftYonedaReprXIso.{max u w} F).symm⟩⟩,
   fun ⟨X, ⟨e⟩⟩ ↦ isRepresentable_of_natIso (uliftYoneda.{max u w}.obj X) e.symm⟩

/-- A presheaf `F : Cᵒᵖ ⥤ Type v` on a `Category.{v} C` is representable if and only if it is
naturally isomorphic to `yoneda.obj X` for some `X : C`. -/
theorem isRepresentable_iff_exists_yonedaIso {C : Type u} [Category.{v} C]
    (F : Cᵒᵖ ⥤ Type v) :
    F.IsRepresentable ↔ ∃ X : C, Nonempty (F ≅ yoneda.obj X) :=
  ⟨fun _ ↦ ⟨F.reprX, ⟨F.reprW.symm⟩⟩,
   fun ⟨X, ⟨e⟩⟩ ↦ isRepresentable_of_natIso (yoneda.obj X) e.symm⟩
end RepresentableCoend

section InternalHelpers
variable {C : Type u} [Category.{v} C]

private lemma reprHom_homEquiv {F G : Cᵒᵖ ⥤ Type w} {X Y W : C}
    (rF : F.RepresentableBy X) (rG : G.RepresentableBy Y) (α : F ⟶ G) (k : W ⟶ X) :
    rG.homEquiv (k ≫ rG.homEquiv.symm (α.app (op X) (rF.homEquiv (𝟙 X)))) =
      α.app (op W) (rF.homEquiv k) := by
  have hnat := ConcreteCategory.congr_hom (α.naturality k.op) (rF.homEquiv (𝟙 X))
  dsimp at hnat
  rw [rG.homEquiv_comp, Equiv.apply_symm_apply, ← hnat, ← rF.homEquiv_comp, Category.comp_id]

private lemma reprHom_symm {F G : Cᵒᵖ ⥤ Type w} {X Y W : C}
    (rF : F.RepresentableBy X) (rG : G.RepresentableBy Y) (α : F ⟶ G) (x : F.obj (op W)) :
    rG.homEquiv.symm (α.app (op W) x) =
      rF.homEquiv.symm x ≫ rG.homEquiv.symm (α.app (op X) (rF.homEquiv (𝟙 X))) := by
  apply rG.homEquiv.injective; rw [Equiv.apply_symm_apply, reprHom_homEquiv, Equiv.apply_symm_apply]

private lemma reprHom_comp {F G H : Cᵒᵖ ⥤ Type w} {X Y Z : C}
    (rF : F.RepresentableBy X) (rG : G.RepresentableBy Y) (rH : H.RepresentableBy Z)
    (α : F ⟶ G) (β : G ⟶ H) :
    rH.homEquiv.symm ((α ≫ β).app (op X) (rF.homEquiv (𝟙 X))) =
      rG.homEquiv.symm (α.app (op X) (rF.homEquiv (𝟙 X))) ≫
        rH.homEquiv.symm (β.app (op Y) (rG.homEquiv (𝟙 Y))) := by
  apply rH.homEquiv.injective
  rw [reprHom_homEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
end InternalHelpers

end Promonoidal

open Promonoidal

section MonoidalToPromonoidal
variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Every monoidal category `C` carries a canonical promonoidal structure with binary tensor
profunctor `(X, Y) ↦ uliftYoneda.obj (X ⊗ Y)` and unit presheaf `uliftYoneda.obj (𝟙_ C)`. -/
@[instance_reducible]
def PromonoidalCategory.ofMonoidalCategory : PromonoidalCategory.{v} C :=
  let P : Profunctor.{max u v} (C × C) C := {
    obj XY := uliftYoneda.{u}.obj (XY.1 ⊗ XY.2)
    map f := uliftYoneda.{u}.map (f.1 ⊗ₘ f.2)
    map_id XY := by
      change uliftYoneda.{u}.map (𝟙 XY.1 ⊗ₘ 𝟙 XY.2) = _
      rw [MonoidalCategory.id_tensorHom_id, Functor.map_id]
    map_comp f g := by
      change uliftYoneda.{u}.map ((f.1 ≫ g.1) ⊗ₘ (f.2 ≫ g.2)) = _
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Functor.map_comp] }
  let J : Cᵒᵖ ⥤ Type max u v := uliftYoneda.{u}.obj (𝟙_ C)
  let uRepr (X : C) : (uliftYoneda.{u}.obj X).RepresentableBy X :=
    { homEquiv := Equiv.ulift.symm, homEquiv_comp _ _ := rfl }
  let assocIso : assocLeftProf P ≅ prod.associator C C C ⋙ assocRightProf P :=
    NatIso.ofComponents
      (fun ⟨⟨X, Y⟩, Z⟩ ↦
        presheafCompProf.isoOfRepresentableBy (Q := tensorRight P Z) (uRepr (X ⊗ Y)) ≪≫
          uliftYoneda.{u}.mapIso (α_ X Y Z) ≪≫
          (presheafCompProf.isoOfRepresentableBy (Q := tensorLeft P X) (uRepr (Y ⊗ Z))).symm)
      fun {T₁ T₂} fg ↦ by
        rcases T₁ with ⟨⟨X₁, Y₁⟩, Z₁⟩; rcases T₂ with ⟨⟨X₂, Y₂⟩, Z₂⟩; rcases fg with ⟨⟨f, g⟩, h⟩
        ext ⟨W⟩ z; refine assocLeftProf.inductionOn z fun A ⟨p₁⟩ ⟨p₂⟩ ↦ ?_
        change assocRightProf.mk P X₂ Y₂ Z₂ W (Y₂ ⊗ Z₂) (ULift.up (𝟙 (Y₂ ⊗ Z₂)))
            (ULift.up (((p₂ ≫ (𝟙 A ⊗ₘ h)) ≫ ((p₁ ≫ (f ⊗ₘ g)) ⊗ₘ 𝟙 Z₂)) ≫ (α_ X₂ Y₂ Z₂).hom)) =
          assocRightProf.mk P X₂ Y₂ Z₂ W (Y₁ ⊗ Z₁) (ULift.up (𝟙 (Y₁ ⊗ Z₁) ≫ (g ⊗ₘ h)))
            (ULift.up (((p₂ ≫ (p₁ ⊗ₘ 𝟙 Z₁)) ≫ (α_ X₁ Y₁ Z₁).hom) ≫ (f ⊗ₘ 𝟙 (Y₁ ⊗ Z₁))))
        have hmk := assocRightProf.mk_eq_of_map (P := P) (X := X₂) (Y := Y₂) (Z := Z₂) (W := W)
          (g ⊗ₘ h) (ULift.up (𝟙 (Y₂ ⊗ Z₂)))
          (ULift.up (((p₂ ≫ (p₁ ⊗ₘ 𝟙 Z₁)) ≫ (α_ X₁ Y₁ Z₁).hom) ≫ (f ⊗ₘ 𝟙 (Y₁ ⊗ Z₁))))
        have hmap : (P.obj (Y₂, Z₂)).map (g ⊗ₘ h).op (ULift.up (𝟙 (Y₂ ⊗ Z₂))) =
            ULift.up (𝟙 (Y₁ ⊗ Z₁) ≫ (g ⊗ₘ h)) :=
          ULift.ext ((Category.comp_id (g ⊗ₘ h)).trans (Category.id_comp (g ⊗ₘ h)).symm)
        rw [hmap] at hmk; rw [hmk]; congr 1; apply ULift.ext
        change ((p₂ ≫ (𝟙 A ⊗ₘ h)) ≫ ((p₁ ≫ (f ⊗ₘ g)) ⊗ₘ 𝟙 Z₂)) ≫ (α_ X₂ Y₂ Z₂).hom =
          (((p₂ ≫ (p₁ ⊗ₘ 𝟙 Z₁)) ≫ (α_ X₁ Y₁ Z₁).hom) ≫ (f ⊗ₘ 𝟙 (Y₁ ⊗ Z₁))) ≫ (𝟙 X₂ ⊗ₘ (g ⊗ₘ h))
        have hL : (𝟙 A ⊗ₘ h) ≫ ((p₁ ≫ (f ⊗ₘ g)) ⊗ₘ 𝟙 Z₂) = (p₁ ⊗ₘ 𝟙 Z₁) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id, Category.id_comp]
        have hR : (f ⊗ₘ 𝟙 (Y₁ ⊗ Z₁)) ≫ (𝟙 X₂ ⊗ₘ (g ⊗ₘ h)) = f ⊗ₘ (g ⊗ₘ h) := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        simp only [Category.assoc]; congr 1
        rw [← Category.assoc (𝟙 A ⊗ₘ h), hL, Category.assoc,
          MonoidalCategory.associator_naturality, hR]
  let lEquiv (Y W : C) : ((leftUnitorProf P J).obj Y).obj (op W) ≃ (W ⟶ Y) := {
    toFun := leftUnitorProf.desc (fun _ j p ↦ (p.down ≫ (j.down ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom)
      (fun {_ _} f j p ↦ by
        rcases j with ⟨j⟩; rcases p with ⟨p⟩
        change (p ≫ ((f ≫ j) ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom = ((p ≫ (f ⊗ₘ 𝟙 Y)) ≫ (j ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          Category.comp_id])
    invFun f := leftUnitorProf.mk P J Y W (𝟙_ C) (ULift.up (𝟙 (𝟙_ C))) (ULift.up (f ≫ (λ_ Y).inv))
    left_inv z := by
      refine leftUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ ?_
      have h := leftUnitorProf.mk_eq_of_map (P := P) (J := J) (Y := Y) (W := W) j
        (ULift.up (𝟙 (𝟙_ C))) (ULift.up p)
      rw [show J.map j.op (ULift.up (𝟙 (𝟙_ C))) = ULift.up j from ULift.ext (Category.comp_id j)]
        at h
      change leftUnitorProf.mk P J Y W (𝟙_ C) (ULift.up (𝟙 (𝟙_ C)))
        (ULift.up (((p ≫ (j ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom) ≫ (λ_ Y).inv)) = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]; exact h.symm
    right_inv f := by
      change ((f ≫ (λ_ Y).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom = f
      rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.assoc,
        Iso.inv_hom_id, Category.comp_id] }
  let rEquiv (X W : C) : ((rightUnitorProf P J).obj X).obj (op W) ≃ (W ⟶ X) := {
    toFun := rightUnitorProf.desc (fun _ j p ↦ (p.down ≫ (𝟙 X ⊗ₘ j.down)) ≫ (ρ_ X).hom)
      (fun {_ _} f j p ↦ by
        rcases j with ⟨j⟩; rcases p with ⟨p⟩
        change (p ≫ (𝟙 X ⊗ₘ (f ≫ j))) ≫ (ρ_ X).hom = ((p ≫ (𝟙 X ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ j)) ≫ (ρ_ X).hom
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          Category.comp_id])
    invFun f := rightUnitorProf.mk P J X W (𝟙_ C) (ULift.up (𝟙 (𝟙_ C))) (ULift.up (f ≫ (ρ_ X).inv))
    left_inv z := by
      refine rightUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ ?_
      have h := rightUnitorProf.mk_eq_of_map (P := P) (J := J) (X := X) (W := W) j
        (ULift.up (𝟙 (𝟙_ C))) (ULift.up p)
      rw [show J.map j.op (ULift.up (𝟙 (𝟙_ C))) = ULift.up j from ULift.ext (Category.comp_id j)]
        at h
      change rightUnitorProf.mk P J X W (𝟙_ C) (ULift.up (𝟙 (𝟙_ C)))
        (ULift.up (((p ≫ (𝟙 X ⊗ₘ j)) ≫ (ρ_ X).hom) ≫ (ρ_ X).inv)) = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]; exact h.symm
    right_inv f := by
      change ((f ≫ (ρ_ X).inv) ≫ (𝟙 X ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X).hom = f
      rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.assoc,
        Iso.inv_hom_id, Category.comp_id] }
  { tensor := P
    unit := J
    associator := assocIso
    leftUnitor := unitorNatIsoOfEquiv lEquiv
      (fun k z ↦ leftUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ by
        change ((k ≫ p) ≫ (j ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom = k ≫ ((p ≫ (j ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom)
        simp only [Category.assoc])
      (fun g z ↦ leftUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ by
        change ((p ≫ (𝟙 A ⊗ₘ g)) ≫ (j ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom = ((p ≫ (j ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom) ≫ g
        simp only [Category.assoc]; congr 1
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, ← MonoidalCategory.leftUnitor_naturality,
          ← MonoidalCategory.id_tensorHom, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp])
    rightUnitor := unitorNatIsoOfEquiv rEquiv
      (fun k z ↦ rightUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ by
        change ((k ≫ p) ≫ (𝟙 _ ⊗ₘ j)) ≫ (ρ_ _).hom = k ≫ ((p ≫ (𝟙 _ ⊗ₘ j)) ≫ (ρ_ _).hom)
        simp only [Category.assoc])
      (fun f z ↦ rightUnitorProf.inductionOn z fun A ⟨j⟩ ⟨p⟩ ↦ by
        change ((p ≫ (f ⊗ₘ 𝟙 A)) ≫ (𝟙 _ ⊗ₘ j)) ≫ (ρ_ _).hom = ((p ≫ (𝟙 _ ⊗ₘ j)) ≫ (ρ_ _).hom) ≫ f
        simp only [Category.assoc]; congr 1
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, ← MonoidalCategory.rightUnitor_naturality,
          ← MonoidalCategory.tensorHom_id, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp])
    pentagon := fun X₁ X₂ X₃ X₄ W A B p₁ p₂ p₃ ↦ by
      rcases p₁ with ⟨f₁⟩; rcases p₂ with ⟨f₂⟩; rcases p₃ with ⟨f₃⟩
      let lhsR : ULift.{u} (W ⟶ X₁ ⊗ ((X₂ ⊗ X₃) ⊗ X₄)) :=
        ULift.up ((f₃ ≫ ((((f₂ ≫ (f₁ ⊗ₘ 𝟙 X₃)) ≫ (α_ X₁ X₂ X₃).hom) ⊗ₘ 𝟙 X₄))) ≫
          (α_ X₁ (X₂ ⊗ X₃) X₄).hom)
      have hL : pentagonLeftStep P assocIso X₁ X₂ X₃ X₄ W B
          ((assocIso.hom.app ((X₁, X₂), X₃)).app (op B)
            (assocLeftProf.mk P X₁ X₂ X₃ B A (ULift.up f₁) (ULift.up f₂))) (ULift.up f₃) =
        TripleAssocRight.mk P X₁ X₂ X₃ X₄ W (X₃ ⊗ X₄) ((X₂ ⊗ X₃) ⊗ X₄) (ULift.up (𝟙 (X₃ ⊗ X₄)))
          (ULift.up (((𝟙 ((X₂ ⊗ X₃) ⊗ X₄) ≫ (𝟙 (X₂ ⊗ X₃) ⊗ₘ 𝟙 X₄)) ≫ (α_ X₂ X₃ X₄).hom)))
          lhsR := rfl
      have hR : pentagonRightStep P assocIso X₁ X₂ X₃ X₄ W A (ULift.up f₁)
          ((assocIso.hom.app ((A, X₃), X₄)).app (op W)
            (assocLeftProf.mk P A X₃ X₄ W B (ULift.up f₂) (ULift.up f₃))) =
        TripleAssocRight.mk P X₁ X₂ X₃ X₄ W (X₃ ⊗ X₄) (X₂ ⊗ (X₃ ⊗ X₄))
          (ULift.up (𝟙 (X₃ ⊗ X₄))) (ULift.up (𝟙 (X₂ ⊗ (X₃ ⊗ X₄))))
          (ULift.up ((((f₃ ≫ (f₂ ⊗ₘ 𝟙 X₄)) ≫ (α_ A X₃ X₄).hom) ≫ (f₁ ⊗ₘ 𝟙 (X₃ ⊗ X₄))) ≫
            (α_ X₁ X₂ (X₃ ⊗ X₄)).hom)) := rfl
      rw [hL, hR]
      have hstep := TripleAssocRight.mk_eq_of_map (P := P)
        (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (W := W) (𝟙 (X₃ ⊗ X₄)) (α_ X₂ X₃ X₄).hom
        (ULift.up (𝟙 (X₃ ⊗ X₄))) (ULift.up (𝟙 (X₂ ⊗ (X₃ ⊗ X₄)))) lhsR
      have h1 : (P.obj (X₃, X₄)).map (𝟙 (X₃ ⊗ X₄)).op (ULift.up (𝟙 (X₃ ⊗ X₄))) =
          ULift.up (𝟙 (X₃ ⊗ X₄)) := ULift.ext (Category.comp_id _)
      have h2 : (P.obj (X₂, X₃ ⊗ X₄)).map (α_ X₂ X₃ X₄).hom.op (ULift.up (𝟙 (X₂ ⊗ (X₃ ⊗ X₄)))) =
          ULift.up ((𝟙 ((X₂ ⊗ X₃) ⊗ X₄) ≫ (𝟙 (X₂ ⊗ X₃) ⊗ₘ 𝟙 X₄)) ≫ (α_ X₂ X₃ X₄).hom) := by
        apply ULift.ext; change (α_ X₂ X₃ X₄).hom ≫ 𝟙 _ = _
        rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.comp_id, Category.id_comp]
      have h3 : (P.map ((𝟙 X₂, 𝟙 (X₃ ⊗ X₄)) : (X₂, X₃ ⊗ X₄) ⟶ (X₂, X₃ ⊗ X₄))).app
          (op (X₂ ⊗ (X₃ ⊗ X₄))) (ULift.up (𝟙 (X₂ ⊗ (X₃ ⊗ X₄)))) =
          ULift.up (𝟙 (X₂ ⊗ (X₃ ⊗ X₄))) := by
        apply ULift.ext; change 𝟙 (X₂ ⊗ (X₃ ⊗ X₄)) ≫ (𝟙 X₂ ⊗ₘ 𝟙 (X₃ ⊗ X₄)) = 𝟙 _
        rw [MonoidalCategory.id_tensorHom_id, Category.comp_id]
      rw [h1, h2, h3] at hstep; rw [hstep]; congr 1; apply ULift.ext
      change lhsR.down ≫ (𝟙 X₁ ⊗ₘ (α_ X₂ X₃ X₄).hom) =
        (((f₃ ≫ (f₂ ⊗ₘ 𝟙 X₄)) ≫ (α_ A X₃ X₄).hom) ≫ (f₁ ⊗ₘ 𝟙 (X₃ ⊗ X₄))) ≫
          (α_ X₁ X₂ (X₃ ⊗ X₄)).hom
      dsimp only [lhsR]
      simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
        MonoidalCategory.comp_whiskerRight, Category.assoc]
      congr 1; congr 1; rw [← MonoidalCategory.associator_naturality_left_assoc]; congr 1
      simpa only [Category.assoc] using MonoidalCategory.pentagon X₁ X₂ X₃ X₄
    triangle := fun X Y W A B j p₁ p₂ ↦ by
      rcases j with ⟨j⟩; rcases p₁ with ⟨f₁⟩; rcases p₂ with ⟨f₂⟩; apply ULift.ext
      change ((f₂ ≫ (f₁ ⊗ₘ 𝟙 Y)) ≫ (α_ X A Y).hom) ≫
          (𝟙 X ⊗ₘ ((𝟙 (A ⊗ Y) ≫ (j ⊗ₘ 𝟙 Y)) ≫ (λ_ Y).hom)) =
        f₂ ≫ (((f₁ ≫ (𝟙 X ⊗ₘ j)) ≫ (ρ_ X).hom) ⊗ₘ 𝟙 Y)
      simp only [Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
      congr 1; rw [← MonoidalCategory.associator_naturality_middle_assoc, MonoidalCategory.triangle]
  }

@[simp]
lemma PromonoidalCategory.ofMonoidalCategory_tensor_obj (X Y : C) :
    (PromonoidalCategory.ofMonoidalCategory C).tensor.obj (X, Y) =
      uliftYoneda.{u}.obj (X ⊗ Y) := rfl

@[simp]
lemma PromonoidalCategory.ofMonoidalCategory_tensor_map {X₁ X₂ Y₁ Y₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (PromonoidalCategory.ofMonoidalCategory C).tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂)) =
      uliftYoneda.{u}.map (f ⊗ₘ g) := rfl

@[simp]
lemma PromonoidalCategory.ofMonoidalCategory_unit :
    (PromonoidalCategory.ofMonoidalCategory C).unit = uliftYoneda.{u}.obj (𝟙_ C) := rfl

/-- Canonical representation of `(ofMonoidalCategory C).tensor.obj (X, Y)` by `X ⊗ Y`. -/
def PromonoidalCategory.ofMonoidalCategoryTensorRepresentableBy (X Y : C) :
    ((PromonoidalCategory.ofMonoidalCategory C).tensor.obj (X, Y)).RepresentableBy (X ⊗ Y) where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

/-- Canonical representation of `(ofMonoidalCategory C).unit` by `𝟙_ C`. -/
def PromonoidalCategory.ofMonoidalCategoryUnitRepresentableBy :
    (PromonoidalCategory.ofMonoidalCategory C).unit.RepresentableBy (𝟙_ C) where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

/-- Every binary tensor presheaf of `ofMonoidalCategory C` is representable. -/
theorem PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable (X Y : C) :
    ((PromonoidalCategory.ofMonoidalCategory C).tensor.obj (X, Y)).IsRepresentable :=
  (ofMonoidalCategoryTensorRepresentableBy C X Y).isRepresentable

/-- The unit presheaf of `ofMonoidalCategory C` is representable. -/
theorem PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable :
    (PromonoidalCategory.ofMonoidalCategory C).unit.IsRepresentable :=
  (ofMonoidalCategoryUnitRepresentableBy C).isRepresentable

/-- Every symmetric monoidal category `C` carries a canonical symmetric promonoidal structure
whose symmetry is induced by the braiding `β_ X Y`. -/
@[instance_reducible]
def SymmetricPromonoidalCategory.ofSymmetricCategory [SymmetricCategory C] :
    SymmetricPromonoidalCategory.{v, u, v} C where
  __ := PromonoidalCategory.ofMonoidalCategory C
  braiding :=
    NatIso.ofComponents (fun XY ↦ uliftYoneda.{u}.mapIso (β_ XY.1 XY.2)) fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ ⟨k⟩; apply ULift.ext
      change (k ≫ (f ⊗ₘ g)) ≫ (β_ X' Y').hom = (k ≫ (β_ X Y).hom) ≫ (g ⊗ₘ f)
      simp only [Category.assoc, BraidedCategory.braiding_naturality]
  braiding_braiding X Y W p := by
    rcases p with ⟨k⟩; apply ULift.ext
    change (k ≫ (β_ X Y).hom) ≫ (β_ Y X).hom = k
    rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  hexagon X Y Z W A p₁ p₂ := by
    rcases p₁ with ⟨f₁⟩; rcases p₂ with ⟨f₂⟩
    let P := (PromonoidalCategory.ofMonoidalCategory C).tensor
    change assocRightProf.mk P Y Z X W (Z ⊗ X) (ULift.up (𝟙 (Z ⊗ X)))
        (ULift.up (((((f₂ ≫ (f₁ ⊗ₘ 𝟙 Z)) ≫ (α_ X Y Z).hom) ≫ (β_ X (Y ⊗ Z)).hom) ≫
          (𝟙 (Y ⊗ Z) ⊗ₘ 𝟙 X)) ≫ (α_ Y Z X).hom)) =
      assocRightProf.mk P Y Z X W (X ⊗ Z) (ULift.up (𝟙 (X ⊗ Z) ≫ (β_ X Z).hom))
        (ULift.up ((f₂ ≫ ((f₁ ≫ (β_ X Y).hom) ⊗ₘ 𝟙 Z)) ≫ (α_ Y X Z).hom))
    have hmk := assocRightProf.mk_eq_of_map (P := P) (X := Y) (Y := Z) (Z := X) (W := W)
      (β_ X Z).hom (ULift.up (𝟙 (Z ⊗ X)))
      (ULift.up ((f₂ ≫ ((f₁ ≫ (β_ X Y).hom) ⊗ₘ 𝟙 Z)) ≫ (α_ Y X Z).hom))
    have hmap : (P.obj (Z, X)).map (β_ X Z).hom.op (ULift.up (𝟙 (Z ⊗ X))) =
        ULift.up (𝟙 (X ⊗ Z) ≫ (β_ X Z).hom) :=
      ULift.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    rw [hmap] at hmk; rw [hmk]; congr 1; apply ULift.ext
    change ((((f₂ ≫ (f₁ ⊗ₘ 𝟙 Z)) ≫ (α_ X Y Z).hom) ≫ (β_ X (Y ⊗ Z)).hom) ≫
        (𝟙 (Y ⊗ Z) ⊗ₘ 𝟙 X)) ≫ (α_ Y Z X).hom =
      ((f₂ ≫ ((f₁ ≫ (β_ X Y).hom) ⊗ₘ 𝟙 Z)) ≫ (α_ Y X Z).hom) ≫ (𝟙 Y ⊗ₘ (β_ X Z).hom)
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    congr 1; congr 1; exact BraidedCategory.hexagon_forward X Y Z

@[simp]
lemma SymmetricPromonoidalCategory.ofSymmetricCategory_braiding_app [SymmetricCategory C]
    (X Y : C) :
    (SymmetricPromonoidalCategory.ofSymmetricCategory C).braiding.app (X, Y) =
      uliftYoneda.{u}.mapIso (β_ X Y) := rfl
end MonoidalToPromonoidal

section PromonoidalToMonoidal

section OfRepresentableBy
open PromonoidalCategory (tensor unit)
variable {C : Type u} [Category.{v} C] [PromonoidalCategory.{w} C]

private def assocLeftRepr (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z : C) :
    ((assocLeftProf (tensor (C := C))).obj ((X, Y), Z)).RepresentableBy (tObj (tObj X Y) Z) :=
  (tR (tObj X Y) Z).ofIso
    (presheafCompProf.isoOfRepresentableBy (Q := tensorRight tensor Z) (tR X Y)).symm

private def assocRightRepr (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z : C) :
    ((assocRightProf (tensor (C := C))).obj (X, (Y, Z))).RepresentableBy (tObj X (tObj Y Z)) :=
  (tR X (tObj Y Z)).ofIso
    (presheafCompProf.isoOfRepresentableBy (Q := tensorLeft tensor X) (tR Y Z)).symm

private def leftUnitorRepr (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) (Y : C) :
    (((leftUnitorProf (tensor (C := C)) unit).ulift.{v}).obj Y).RepresentableBy (tObj tUnit Y) :=
  Functor.representableByUliftFunctorEquiv.{v}.symm
    ((tR tUnit Y).ofIso (presheafCompProf.isoOfRepresentableBy (Q := tensorRight tensor Y) uR).symm)

private def rightUnitorRepr (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) (X : C) :
    (((rightUnitorProf (tensor (C := C)) unit).ulift.{v}).obj X).RepresentableBy (tObj X tUnit) :=
  Functor.representableByUliftFunctorEquiv.{v}.symm
    ((tR X tUnit).ofIso (presheafCompProf.isoOfRepresentableBy (Q := tensorLeft tensor X) uR).symm)

private def uliftYonedaRepr (X : C) : (uliftYoneda.{max u w}.obj X).RepresentableBy X where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

private def reprTensorHom (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) : tObj X₁ Y₁ ⟶ tObj X₂ Y₂ :=
  (tR X₂ Y₂).homEquiv.symm
    ((tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂))).app (op (tObj X₁ Y₁))
      ((tR X₁ Y₁).homEquiv (𝟙 (tObj X₁ Y₁))))

private lemma reprTensorHom_homEquiv (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X₁ X₂ Y₁ Y₂ W : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (k : W ⟶ tObj X₁ Y₁) :
    (tR X₂ Y₂).homEquiv (k ≫ reprTensorHom tObj tR f g) =
      (tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂))).app (op W) ((tR X₁ Y₁).homEquiv k) :=
  reprHom_homEquiv (tR X₁ Y₁) (tR X₂ Y₂) _ k

private lemma reprTensorHom_symm (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X₁ X₂ Y₁ Y₂ W : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (p : (tensor.obj (X₁, Y₁)).obj (op W)) :
    (tR X₂ Y₂).homEquiv.symm ((tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂))).app (op W) p) =
      (tR X₁ Y₁).homEquiv.symm p ≫ reprTensorHom tObj tR f g :=
  reprHom_symm (tR X₁ Y₁) (tR X₂ Y₂) _ p

private lemma reprTensorHom_id (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y : C) :
    reprTensorHom tObj tR (𝟙 X) (𝟙 Y) = 𝟙 (tObj X Y) := by
  change (tR X Y).homEquiv.symm
    ((tensor.map (𝟙 (X, Y))).app (op (tObj X Y)) ((tR X Y).homEquiv (𝟙 (tObj X Y)))) = _
  rw [Functor.map_id]; simp

private lemma reprTensorHom_comp (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (f₂ : X₂ ⟶ X₃) (g₂ : Y₂ ⟶ Y₃) :
    reprTensorHom tObj tR f₁ g₁ ≫ reprTensorHom tObj tR f₂ g₂ =
      reprTensorHom tObj tR (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  symm
  change (tR X₃ Y₃).homEquiv.symm
    ((tensor.map (((f₁, g₁) : (X₁, Y₁) ⟶ (X₂, Y₂)) ≫ ((f₂, g₂) : (X₂, Y₂) ⟶ (X₃, Y₃)))).app
      (op (tObj X₁ Y₁)) ((tR X₁ Y₁).homEquiv (𝟙 (tObj X₁ Y₁)))) = _
  rw [Functor.map_comp]; exact reprHom_comp (tR X₁ Y₁) (tR X₂ Y₂) (tR X₃ Y₃) _ _

private def reprAssoc (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z : C) :
    tObj (tObj X Y) Z ≅ tObj X (tObj Y Z) :=
  ((assocLeftRepr tObj tR X Y Z).ofIso
    (PromonoidalCategory.associator.app ((X, Y), Z))).uniqueUpToIso (assocRightRepr tObj tR X Y Z)

private def reprLeftUnitor (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) (Y : C) : tObj tUnit Y ≅ Y :=
  ((leftUnitorRepr tObj tUnit tR uR Y).ofIso
    (PromonoidalCategory.leftUnitor.app Y)).uniqueUpToIso (uliftYonedaRepr Y)

private def reprRightUnitor (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) (X : C) : tObj X tUnit ≅ X :=
  ((rightUnitorRepr tObj tUnit tR uR X).ofIso
    (PromonoidalCategory.rightUnitor.app X)).uniqueUpToIso (uliftYonedaRepr X)

private lemma assocRightRepr_homEquiv_symm_mk (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z W A : C)
    (p₁ : (tensor.obj (Y, Z)).obj (op A)) (p₂ : (tensor.obj (X, A)).obj (op W)) :
    (assocRightRepr tObj tR X Y Z).homEquiv.symm (assocRightProf.mk tensor X Y Z W A p₁ p₂) =
      (tR X (tObj Y Z)).homEquiv.symm ((tensor.map (𝟙 X, (tR Y Z).homEquiv.symm p₁)).app (op W) p₂)
    := rfl

private lemma reprAssoc_apply_mk (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) {X Y Z W A : C}
    (p₁ : (tensor.obj (X, Y)).obj (op A)) (p₂ : (tensor.obj (A, Z)).obj (op W)) :
    ((PromonoidalCategory.associator.hom.app ((X, Y), Z)).app (op W))
        (assocLeftProf.mk tensor X Y Z W A p₁ p₂) =
      assocRightProf.mk tensor X Y Z W (tObj Y Z) ((tR Y Z).homEquiv (𝟙 (tObj Y Z)))
        ((tR X (tObj Y Z)).homEquiv
          ((tR (tObj X Y) Z).homEquiv.symm
              ((tensor.map ((tR X Y).homEquiv.symm p₁, 𝟙 Z)).app (op W) p₂) ≫
            (reprAssoc tObj tR X Y Z).hom)) := by
  have h := reprHom_homEquiv (assocLeftRepr tObj tR X Y Z) (assocRightRepr tObj tR X Y Z)
    (PromonoidalCategory.associator.hom.app ((X, Y), Z))
    ((assocLeftRepr tObj tR X Y Z).homEquiv.symm (assocLeftProf.mk tensor X Y Z W A p₁ p₂))
  rw [Equiv.apply_symm_apply] at h; exact h.symm

private lemma reprAssoc_apply_univ (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z : C) :
    ((PromonoidalCategory.associator.hom.app ((X, Y), Z)).app (op (tObj (tObj X Y) Z)))
      (assocLeftProf.mk tensor X Y Z (tObj (tObj X Y) Z) (tObj X Y)
        ((tR X Y).homEquiv (𝟙 (tObj X Y)))
        ((tR (tObj X Y) Z).homEquiv (𝟙 (tObj (tObj X Y) Z)))) =
      assocRightProf.mk tensor X Y Z (tObj (tObj X Y) Z) (tObj Y Z)
        ((tR Y Z).homEquiv (𝟙 (tObj Y Z)))
        ((tR X (tObj Y Z)).homEquiv (reprAssoc tObj tR X Y Z).hom) := by
  have h := reprHom_homEquiv (assocLeftRepr tObj tR X Y Z) (assocRightRepr tObj tR X Y Z)
    (PromonoidalCategory.associator.hom.app ((X, Y), Z)) (𝟙 (tObj (tObj X Y) Z))
  rw [Category.id_comp] at h; exact h.symm

private def evalTriple (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X₁ X₂ X₃ X₄ W : C) :
    TripleAssocRight (tensor (C := C)) X₁ X₂ X₃ X₄ W → (W ⟶ tObj X₁ (tObj X₂ (tObj X₃ X₄))) :=
  Quot.lift
    (fun ⟨⟨D, E⟩, ⟨t₁, t₂, r₂⟩⟩ ↦
      let d : D ⟶ tObj X₃ X₄ := (tR X₃ X₄).homEquiv.symm t₁
      let e : E ⟶ tObj X₂ (tObj X₃ X₄) :=
        (tR X₂ (tObj X₃ X₄)).homEquiv.symm ((tensor.map (𝟙 X₂, d)).app (op E) t₂)
      (tR X₁ (tObj X₂ (tObj X₃ X₄))).homEquiv.symm ((tensor.map (𝟙 X₁, e)).app (op W) r₂))
    fun _ _ h ↦ by
      cases h with
      | mk fg y =>
        rename_i j j'; rcases j with ⟨D, E⟩; rcases j' with ⟨D', E'⟩
        rcases fg with ⟨f, g⟩; rcases y with ⟨t₁, t₂, r₂⟩
        dsimp only [tripleAssocRightDiagram_obj_obj, tripleAssocRightDiagram_obj_map,
          tripleAssocRightDiagram_map_app, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk,
          tensorLeft_map]
        let d' : D' ⟶ tObj X₃ X₄ := (tR X₃ X₄).homEquiv.symm t₁
        have hd : (tR X₃ X₄).homEquiv.symm ((tensor.obj (X₃, X₄)).map f.op t₁) = f ≫ d' :=
          ((tR X₃ X₄).comp_homEquiv_symm t₁ f).symm
        have he1 : (tensor.map ((𝟙 X₂, f ≫ d') : (X₂, D) ⟶ (X₂, tObj X₃ X₄))).app (op E)
              ((tensor.obj (X₂, D)).map g.op t₂) =
            (tensor.obj (X₂, tObj X₃ X₄)).map g.op
              ((tensor.map ((𝟙 X₂, d') : (X₂, D') ⟶ (X₂, tObj X₃ X₄))).app (op E')
                ((tensor.map ((𝟙 X₂, f) : (X₂, D) ⟶ (X₂, D'))).app (op E') t₂)) := by
          have hcomp : ((𝟙 X₂, f ≫ d') : (X₂, D) ⟶ (X₂, tObj X₃ X₄)) =
              CategoryStruct.comp (X := (X₂, D)) (Y := (X₂, D')) (Z := (X₂, tObj X₃ X₄))
                (𝟙 X₂, f) (𝟙 X₂, d') := Prod.ext (Category.id_comp (𝟙 X₂)).symm rfl
          rw [hcomp, Functor.map_comp]
          change (tensor.map ((𝟙 X₂, d') : (X₂, D') ⟶ (X₂, tObj X₃ X₄))).app (op E)
              ((tensor.map ((𝟙 X₂, f) : (X₂, D) ⟶ (X₂, D'))).app (op E)
                ((tensor.obj (X₂, D)).map g.op t₂)) = _
          have hn1 := ConcreteCategory.congr_hom
            ((tensor.map ((𝟙 X₂, f) : (X₂, D) ⟶ (X₂, D'))).naturality g.op) t₂
          have hn2 := ConcreteCategory.congr_hom
            ((tensor.map ((𝟙 X₂, d') : (X₂, D') ⟶ (X₂, tObj X₃ X₄))).naturality g.op)
            ((tensor.map ((𝟙 X₂, f) : (X₂, D) ⟶ (X₂, D'))).app (op E') t₂)
          dsimp at hn1 hn2; rw [hn1, hn2]
        change (tR X₁ (tObj X₂ (tObj X₃ X₄))).homEquiv.symm
            ((tensor.map (𝟙 X₁, (tR X₂ (tObj X₃ X₄)).homEquiv.symm
              ((tensor.map (𝟙 X₂, (tR X₃ X₄).homEquiv.symm
                ((tensor.obj (X₃, X₄)).map f.op t₁))).app (op E)
                ((tensor.obj (X₂, D)).map g.op t₂)))).app (op W) r₂) = _
        rw [hd, he1, ← (tR X₂ (tObj X₃ X₄)).comp_homEquiv_symm]
        let e' : E' ⟶ tObj X₂ (tObj X₃ X₄) :=
          (tR X₂ (tObj X₃ X₄)).homEquiv.symm
            ((tensor.map ((𝟙 X₂, d') : (X₂, D') ⟶ (X₂, tObj X₃ X₄))).app (op E')
              ((tensor.map ((𝟙 X₂, f) : (X₂, D) ⟶ (X₂, D'))).app (op E') t₂))
        have hcomp2 : ((𝟙 X₁, g ≫ e') : (X₁, E) ⟶ (X₁, tObj X₂ (tObj X₃ X₄))) =
            CategoryStruct.comp (X := (X₁, E)) (Y := (X₁, E')) (Z := (X₁, tObj X₂ (tObj X₃ X₄)))
              (𝟙 X₁, g) (𝟙 X₁, e') := Prod.ext (Category.id_comp (𝟙 X₁)).symm rfl
        rw [hcomp2, Functor.map_comp]; rfl

private lemma reprAssoc_naturality (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    reprTensorHom tObj tR (reprTensorHom tObj tR f₁ f₂) f₃ ≫ (reprAssoc tObj tR Y₁ Y₂ Y₃).hom =
      (reprAssoc tObj tR X₁ X₂ X₃).hom ≫ reprTensorHom tObj tR f₁ (reprTensorHom tObj tR f₂ f₃)
    := by
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (PromonoidalCategory.associator.hom.naturality
        (((f₁, f₂), f₃) : ((X₁, X₂), X₃) ⟶ ((Y₁, Y₂), Y₃)))
      (op (tObj (tObj X₁ X₂) X₃)))
    (assocLeftProf.mk tensor X₁ X₂ X₃ (tObj (tObj X₁ X₂) X₃) (tObj X₁ X₂)
      ((tR X₁ X₂).homEquiv (𝟙 (tObj X₁ X₂)))
      ((tR (tObj X₁ X₂) X₃).homEquiv (𝟙 (tObj (tObj X₁ X₂) X₃))))
  have h' := congrArg (assocRightRepr tObj tR Y₁ Y₂ Y₃).homEquiv.symm hnat
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
    Functor.comp_map, prod.associator_obj, prod.associator_map] at h'
  rw [reprAssoc_apply_univ tObj tR] at h'
  change (assocRightRepr tObj tR Y₁ Y₂ Y₃).homEquiv.symm
      (((PromonoidalCategory.associator.hom.app ((Y₁, Y₂), Y₃)).app (op (tObj (tObj X₁ X₂) X₃)))
        (assocLeftProf.mk tensor Y₁ Y₂ Y₃ (tObj (tObj X₁ X₂) X₃) (tObj X₁ X₂)
          ((tensor.map (f₁, f₂)).app (op (tObj X₁ X₂)) ((tR X₁ X₂).homEquiv (𝟙 (tObj X₁ X₂))))
          ((tensor.map (𝟙 (tObj X₁ X₂), f₃)).app (op (tObj (tObj X₁ X₂) X₃))
            ((tR (tObj X₁ X₂) X₃).homEquiv (𝟙 (tObj (tObj X₁ X₂) X₃)))))) =
    (assocRightRepr tObj tR Y₁ Y₂ Y₃).homEquiv.symm
      (assocRightProf.mk tensor Y₁ Y₂ Y₃ (tObj (tObj X₁ X₂) X₃) (tObj X₂ X₃)
        ((tensor.map (f₂, f₃)).app (op (tObj X₂ X₃)) ((tR X₂ X₃).homEquiv (𝟙 (tObj X₂ X₃))))
        ((tensor.map (f₁, 𝟙 (tObj X₂ X₃))).app (op (tObj (tObj X₁ X₂) X₃))
          ((tR X₁ (tObj X₂ X₃)).homEquiv (reprAssoc tObj tR X₁ X₂ X₃).hom))) at h'
  rw [reprAssoc_apply_mk tObj tR, assocRightRepr_homEquiv_symm_mk,
    assocRightRepr_homEquiv_symm_mk, Equiv.symm_apply_apply, reprTensorHom_symm tObj tR,
    Equiv.symm_apply_apply] at h'
  have h1 : (tR Y₁ Y₂).homEquiv.symm ((tensor.map (f₁, f₂)).app (op (tObj X₁ X₂))
      ((tR X₁ X₂).homEquiv (𝟙 (tObj X₁ X₂)))) = reprTensorHom tObj tR f₁ f₂ := by
    rw [reprTensorHom_symm tObj tR, Equiv.symm_apply_apply, Category.id_comp]
  have h2 : (tR Y₂ Y₃).homEquiv.symm ((tensor.map (f₂, f₃)).app (op (tObj X₂ X₃))
      ((tR X₂ X₃).homEquiv (𝟙 (tObj X₂ X₃)))) = reprTensorHom tObj tR f₂ f₃ := by
    rw [reprTensorHom_symm tObj tR, Equiv.symm_apply_apply, Category.id_comp]
  rw [h1, h2] at h'
  have h3 : (tR (tObj Y₁ Y₂) Y₃).homEquiv.symm
      ((tensor.map ((reprTensorHom tObj tR f₁ f₂, 𝟙 Y₃) : (tObj X₁ X₂, Y₃) ⟶ (tObj Y₁ Y₂, Y₃))).app
        (op (tObj (tObj X₁ X₂) X₃))
        ((tensor.map ((𝟙 (tObj X₁ X₂), f₃) : (tObj X₁ X₂, X₃) ⟶ (tObj X₁ X₂, Y₃))).app
          (op (tObj (tObj X₁ X₂) X₃)) ((tR (tObj X₁ X₂) X₃).homEquiv (𝟙 (tObj (tObj X₁ X₂) X₃)))))
      = reprTensorHom tObj tR (reprTensorHom tObj tR f₁ f₂) f₃ := by
    rw [reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR, Equiv.symm_apply_apply,
      Category.id_comp, reprTensorHom_comp, Category.id_comp, Category.comp_id]
  have h4 : (tR Y₁ (tObj Y₂ Y₃)).homEquiv.symm
      ((tensor.map ((𝟙 Y₁, reprTensorHom tObj tR f₂ f₃) : (Y₁, tObj X₂ X₃) ⟶ (Y₁, tObj Y₂ Y₃))).app
        (op (tObj (tObj X₁ X₂) X₃))
        ((tensor.map ((f₁, 𝟙 (tObj X₂ X₃)) : (X₁, tObj X₂ X₃) ⟶ (Y₁, tObj X₂ X₃))).app
          (op (tObj (tObj X₁ X₂) X₃))
          ((tR X₁ (tObj X₂ X₃)).homEquiv (reprAssoc tObj tR X₁ X₂ X₃).hom))) =
      (reprAssoc tObj tR X₁ X₂ X₃).hom ≫ reprTensorHom tObj tR f₁ (reprTensorHom tObj tR f₂ f₃)
      := by
    rw [reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR, Equiv.symm_apply_apply,
      Category.assoc, reprTensorHom_comp, Category.comp_id, Category.id_comp]
  rw [h3, h4] at h'; simpa only [reprTensorHom_id, Category.comp_id] using h'

private lemma reprLeftUnitor_naturality (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) {X Y : C} (f : X ⟶ Y) :
    reprTensorHom tObj tR (𝟙 tUnit) f ≫ (reprLeftUnitor tObj tUnit tR uR Y).hom =
      (reprLeftUnitor tObj tUnit tR uR X).hom ≫ f := by
  let z₀ : ((Profunctor.ulift.{v} (leftUnitorProf tensor unit)).obj X).obj (op (tObj tUnit X)) :=
    ULift.up (leftUnitorProf.mk tensor unit X (tObj tUnit X) tUnit (uR.homEquiv (𝟙 tUnit))
      ((tR tUnit X).homEquiv (𝟙 (tObj tUnit X))))
  have hnat := congrArg (fun τ ↦ ((τ.app (op (tObj tUnit X))) z₀).down)
    (PromonoidalCategory.leftUnitor.hom.naturality f)
  change ((PromonoidalCategory.leftUnitor.hom.app Y).app (op (tObj tUnit X))
      (ULift.up (leftUnitorProf.mk tensor unit Y (tObj tUnit X) tUnit (uR.homEquiv (𝟙 tUnit))
        ((tensor.map (𝟙 tUnit, f)).app (op (tObj tUnit X))
          ((tR tUnit X).homEquiv (𝟙 (tObj tUnit X))))))).down =
    ((PromonoidalCategory.leftUnitor.hom.app X).app (op (tObj tUnit X)) z₀).down ≫ f at hnat
  have hlhs : ((PromonoidalCategory.leftUnitor.hom.app Y).app (op (tObj tUnit X))
      (ULift.up (leftUnitorProf.mk tensor unit Y (tObj tUnit X) tUnit (uR.homEquiv (𝟙 tUnit))
        ((tensor.map (𝟙 tUnit, f)).app (op (tObj tUnit X))
          ((tR tUnit X).homEquiv (𝟙 (tObj tUnit X))))))).down =
      reprTensorHom tObj tR (𝟙 tUnit) f ≫ (reprLeftUnitor tObj tUnit tR uR Y).hom := by
    have h := congrArg ULift.down <| reprHom_homEquiv (leftUnitorRepr tObj tUnit tR uR Y)
      (uliftYonedaRepr Y) (PromonoidalCategory.leftUnitor.hom.app Y)
      (reprTensorHom tObj tR (𝟙 tUnit) f)
    refine Eq.trans ?_ h.symm; congr 2; apply ULift.ext
    change leftUnitorProf.mk tensor unit Y (tObj tUnit X) tUnit (uR.homEquiv (𝟙 tUnit)) _ =
      leftUnitorProf.mk tensor unit Y (tObj tUnit X) tUnit (uR.homEquiv (𝟙 tUnit)) _
    congr 1
    rw [Equiv.toFun_as_coe, ← Category.id_comp (reprTensorHom tObj tR (𝟙 tUnit) f),
      reprTensorHom_homEquiv]
  rw [hlhs] at hnat; exact hnat

private lemma reprRightUnitor_naturality (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) {X Y : C} (f : X ⟶ Y) :
    reprTensorHom tObj tR f (𝟙 tUnit) ≫ (reprRightUnitor tObj tUnit tR uR Y).hom =
      (reprRightUnitor tObj tUnit tR uR X).hom ≫ f := by
  let z₀ : ((Profunctor.ulift.{v} (rightUnitorProf tensor unit)).obj X).obj (op (tObj X tUnit)) :=
    ULift.up (rightUnitorProf.mk tensor unit X (tObj X tUnit) tUnit (uR.homEquiv (𝟙 tUnit))
      ((tR X tUnit).homEquiv (𝟙 (tObj X tUnit))))
  have hnat := congrArg (fun τ ↦ ((τ.app (op (tObj X tUnit))) z₀).down)
    (PromonoidalCategory.rightUnitor.hom.naturality f)
  change ((PromonoidalCategory.rightUnitor.hom.app Y).app (op (tObj X tUnit))
      (ULift.up (rightUnitorProf.mk tensor unit Y (tObj X tUnit) tUnit (uR.homEquiv (𝟙 tUnit))
        ((tensor.map (f, 𝟙 tUnit)).app (op (tObj X tUnit))
          ((tR X tUnit).homEquiv (𝟙 (tObj X tUnit))))))).down =
    ((PromonoidalCategory.rightUnitor.hom.app X).app (op (tObj X tUnit)) z₀).down ≫ f at hnat
  have hlhs : ((PromonoidalCategory.rightUnitor.hom.app Y).app (op (tObj X tUnit))
      (ULift.up (rightUnitorProf.mk tensor unit Y (tObj X tUnit) tUnit (uR.homEquiv (𝟙 tUnit))
        ((tensor.map (f, 𝟙 tUnit)).app (op (tObj X tUnit))
          ((tR X tUnit).homEquiv (𝟙 (tObj X tUnit))))))).down =
      reprTensorHom tObj tR f (𝟙 tUnit) ≫ (reprRightUnitor tObj tUnit tR uR Y).hom := by
    have h := congrArg ULift.down <| reprHom_homEquiv (rightUnitorRepr tObj tUnit tR uR Y)
      (uliftYonedaRepr Y) (PromonoidalCategory.rightUnitor.hom.app Y)
      (reprTensorHom tObj tR f (𝟙 tUnit))
    refine Eq.trans ?_ h.symm; congr 2; apply ULift.ext
    change rightUnitorProf.mk tensor unit Y (tObj X tUnit) tUnit (uR.homEquiv (𝟙 tUnit)) _ =
      rightUnitorProf.mk tensor unit Y (tObj X tUnit) tUnit (uR.homEquiv (𝟙 tUnit)) _
    congr 1
    rw [Equiv.toFun_as_coe, ← Category.id_comp (reprTensorHom tObj tR f (𝟙 tUnit)),
      reprTensorHom_homEquiv]
  rw [hlhs] at hnat; exact hnat

private lemma reprPentagon (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X₁ X₂ X₃ X₄ : C) :
    reprTensorHom tObj tR (reprAssoc tObj tR X₁ X₂ X₃).hom (𝟙 X₄) ≫
        (reprAssoc tObj tR X₁ (tObj X₂ X₃) X₄).hom ≫
        reprTensorHom tObj tR (𝟙 X₁) (reprAssoc tObj tR X₂ X₃ X₄).hom =
      (reprAssoc tObj tR (tObj X₁ X₂) X₃ X₄).hom ≫ (reprAssoc tObj tR X₁ X₂ (tObj X₃ X₄)).hom := by
  let A := tObj X₁ X₂; let B := tObj A X₃; let W := tObj B X₄
  have hp := congrArg (evalTriple tObj tR X₁ X₂ X₃ X₄ W)
    (PromonoidalCategory.pentagon X₁ X₂ X₃ X₄ W A B
      ((tR X₁ X₂).homEquiv (𝟙 A)) ((tR A X₃).homEquiv (𝟙 B)) ((tR B X₄).homEquiv (𝟙 W)))
  rw [reprAssoc_apply_univ tObj tR, reprAssoc_apply_univ tObj tR] at hp
  dsimp only [pentagonLeftStep, pentagonRightStep] at hp
  rw [assocRightProf.desc_mk, assocRightProf.desc_mk, reprAssoc_apply_mk tObj tR,
    reprAssoc_apply_mk tObj tR, assocRightProf.desc_mk, assocRightProf.desc_mk] at hp
  dsimp only [TripleAssocRight.ofInner] at hp
  rw [reprAssoc_apply_univ tObj tR, assocRightProf.desc_mk] at hp
  have hevalL : evalTriple tObj tR X₁ X₂ X₃ X₄ W
      (TripleAssocRight.mk tensor X₁ X₂ X₃ X₄ W (tObj X₃ X₄) (tObj (tObj X₂ X₃) X₄)
        ((tR X₃ X₄).homEquiv (𝟙 (tObj X₃ X₄)))
        ((tR X₂ (tObj X₃ X₄)).homEquiv (reprAssoc tObj tR X₂ X₃ X₄).hom)
        ((tR X₁ (tObj (tObj X₂ X₃) X₄)).homEquiv
          ((tR (tObj X₁ (tObj X₂ X₃)) X₄).homEquiv.symm
              ((tensor.map ((tR X₁ (tObj X₂ X₃)).homEquiv.symm ((tR X₁ (tObj X₂ X₃)).homEquiv
                (reprAssoc tObj tR X₁ X₂ X₃).hom), 𝟙 X₄)).app (op W) ((tR B X₄).homEquiv (𝟙 W))) ≫
            (reprAssoc tObj tR X₁ (tObj X₂ X₃) X₄).hom))) =
      reprTensorHom tObj tR (reprAssoc tObj tR X₁ X₂ X₃).hom (𝟙 X₄) ≫
        (reprAssoc tObj tR X₁ (tObj X₂ X₃) X₄).hom ≫
        reprTensorHom tObj tR (𝟙 X₁) (reprAssoc tObj tR X₂ X₃ X₄).hom := by
    change (tR X₁ (tObj X₂ (tObj X₃ X₄))).homEquiv.symm _ = _
    dsimp only [B, A]
    simp only [Equiv.symm_apply_apply, reprTensorHom_symm tObj tR, reprTensorHom_id tObj tR,
      Category.id_comp, Category.comp_id, Category.assoc]
  have hevalR : evalTriple tObj tR X₁ X₂ X₃ X₄ W
      (TripleAssocRight.mk tensor X₁ X₂ X₃ X₄ W (tObj X₃ X₄) (tObj X₂ (tObj X₃ X₄))
        ((tR X₃ X₄).homEquiv (𝟙 (tObj X₃ X₄)))
        ((tR X₂ (tObj X₃ X₄)).homEquiv (𝟙 (tObj X₂ (tObj X₃ X₄))))
        ((tR X₁ (tObj X₂ (tObj X₃ X₄))).homEquiv
          ((tR A (tObj X₃ X₄)).homEquiv.symm
              ((tensor.map ((tR X₁ X₂).homEquiv.symm ((tR X₁ X₂).homEquiv (𝟙 A)),
                𝟙 (tObj X₃ X₄))).app (op W)
                ((tR A (tObj X₃ X₄)).homEquiv (reprAssoc tObj tR A X₃ X₄).hom)) ≫
            (reprAssoc tObj tR X₁ X₂ (tObj X₃ X₄)).hom))) =
      (reprAssoc tObj tR A X₃ X₄).hom ≫ (reprAssoc tObj tR X₁ X₂ (tObj X₃ X₄)).hom := by
    change (tR X₁ (tObj X₂ (tObj X₃ X₄))).homEquiv.symm _ = _
    simp only [Equiv.symm_apply_apply, reprTensorHom_symm tObj tR, reprTensorHom_id tObj tR,
      Category.comp_id]
  rw [hevalL, hevalR] at hp; exact hp

private lemma reprTriangle (tObj : C → C → C) (tUnit : C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (uR : (unit (C := C)).RepresentableBy tUnit) (X Y : C) :
    (reprAssoc tObj tR X tUnit Y).hom ≫
        reprTensorHom tObj tR (𝟙 X) (reprLeftUnitor tObj tUnit tR uR Y).hom =
      reprTensorHom tObj tR (reprRightUnitor tObj tUnit tR uR X).hom (𝟙 Y) := by
  let B := tObj X tUnit; let W := tObj B Y
  have ht := congrArg (tR X Y).homEquiv.symm
    (PromonoidalCategory.triangle X Y W tUnit B
      (uR.homEquiv (𝟙 tUnit)) ((tR X tUnit).homEquiv (𝟙 B)) ((tR B Y).homEquiv (𝟙 W)))
  rw [reprAssoc_apply_univ tObj tR, assocRightProf.desc_mk] at ht
  change (tR X Y).homEquiv.symm
      ((tensor.map ((𝟙 X, (reprLeftUnitor tObj tUnit tR uR Y).hom) :
        (X, tObj tUnit Y) ⟶ (X, Y))).app (op W)
        ((tR X (tObj tUnit Y)).homEquiv (reprAssoc tObj tR X tUnit Y).hom)) =
    (tR X Y).homEquiv.symm
      ((tensor.map (((reprRightUnitor tObj tUnit tR uR X).hom, 𝟙 Y) :
        (B, Y) ⟶ (X, Y))).app (op W) ((tR B Y).homEquiv (𝟙 W))) at ht
  rw [reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.id_comp] at ht
  exact ht

/-- Construct a `MonoidalCategory` structure on a promonoidal category `C` from explicit
representations of `tensor.obj (X, Y)` by `tObj X Y` and `unit` by `tUnit`. -/
@[instance_reducible]
def PromonoidalCategory.toMonoidalCategoryOfRepresentableBy (tObj : C → C → C) (tUnit : C)
    (tensorRepr : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (unitRepr : (unit (C := C)).RepresentableBy tUnit) : MonoidalCategory C :=
  let mHom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) : tObj X₁ Y₁ ⟶ tObj X₂ Y₂ :=
    (tensorRepr X₂ Y₂).homEquiv.symm
      ((tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂))).app (op (tObj X₁ Y₁))
        ((tensorRepr X₁ Y₁).homEquiv (𝟙 (tObj X₁ Y₁))))
  let uRepr (X : C) : (uliftYoneda.{max u w}.obj X).RepresentableBy X :=
    { homEquiv := Equiv.ulift.symm, homEquiv_comp _ _ := rfl }
  let _ : MonoidalCategoryStruct C := {
    tensorObj := tObj
    whiskerLeft X _ _ g := mHom (𝟙 X) g
    whiskerRight f Y := mHom f (𝟙 Y)
    tensorHom f g := mHom f g
    tensorUnit := tUnit
    associator X Y Z :=
      (((tensorRepr (tObj X Y) Z).ofIso
          (presheafCompProf.isoOfRepresentableBy (Q := tensorRight tensor Z)
            (tensorRepr X Y)).symm).ofIso
        (PromonoidalCategory.associator.app ((X, Y), Z))).uniqueUpToIso
        ((tensorRepr X (tObj Y Z)).ofIso
          (presheafCompProf.isoOfRepresentableBy (Q := tensorLeft tensor X)
            (tensorRepr Y Z)).symm)
    leftUnitor Y :=
      ((Functor.representableByUliftFunctorEquiv.{v}.symm
          ((tensorRepr tUnit Y).ofIso
            (presheafCompProf.isoOfRepresentableBy (Q := tensorRight tensor Y)
              unitRepr).symm)).ofIso
        (PromonoidalCategory.leftUnitor.app Y)).uniqueUpToIso (uRepr Y)
    rightUnitor X :=
      ((Functor.representableByUliftFunctorEquiv.{v}.symm
          ((tensorRepr X tUnit).ofIso
            (presheafCompProf.isoOfRepresentableBy (Q := tensorLeft tensor X)
              unitRepr).symm)).ofIso
        (PromonoidalCategory.rightUnitor.app X)).uniqueUpToIso (uRepr X) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by intro X Y; exact reprTensorHom_id tObj tensorRepr X Y)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro _ _ _ _ _ _ f₁ f₂ g₁ g₂; exact reprTensorHom_comp tObj tensorRepr f₁ f₂ g₁ g₂)
    (associator_naturality := by
      intro _ _ _ _ _ _ f₁ f₂ f₃; exact reprAssoc_naturality tObj tensorRepr f₁ f₂ f₃)
    (leftUnitor_naturality := by
      intro _ _ f; exact reprLeftUnitor_naturality tObj tUnit tensorRepr unitRepr f)
    (rightUnitor_naturality := by
      intro _ _ f; exact reprRightUnitor_naturality tObj tUnit tensorRepr unitRepr f)
    (pentagon := by intro W X Y Z; exact reprPentagon tObj tensorRepr W X Y Z)
    (triangle := by intro X Y; exact reprTriangle tObj tUnit tensorRepr unitRepr X Y)

@[simp]
lemma PromonoidalCategory.toMonoidalCategoryOfRepresentableBy_tensorObj (tObj : C → C → C)
    (tUnit : C) (tensorRepr : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (unitRepr : (unit (C := C)).RepresentableBy tUnit) (X Y : C) :
    @MonoidalCategoryStruct.tensorObj C _
      (PromonoidalCategory.toMonoidalCategoryOfRepresentableBy tObj tUnit
        tensorRepr unitRepr).toMonoidalCategoryStruct X Y = tObj X Y := rfl

@[simp]
lemma PromonoidalCategory.toMonoidalCategoryOfRepresentableBy_tensorUnit (tObj : C → C → C)
    (tUnit : C) (tensorRepr : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (unitRepr : (unit (C := C)).RepresentableBy tUnit) :
    @MonoidalCategoryStruct.tensorUnit C _
      (PromonoidalCategory.toMonoidalCategoryOfRepresentableBy tObj tUnit
        tensorRepr unitRepr).toMonoidalCategoryStruct = tUnit := rfl
end OfRepresentableBy

section SymmetricOfRepresentableBy
open PromonoidalCategory (tensor unit)
variable {C : Type u} [Category.{v} C] [SymmetricPromonoidalCategory.{v, u, w} C]

private def reprBraiding (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y : C) :
    tObj X Y ≅ tObj Y X :=
  ((tR X Y).ofIso (SymmetricPromonoidalCategory.braiding.app (X, Y))).uniqueUpToIso (tR Y X)

private lemma reprBraiding_symmetry (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y : C) :
    (reprBraiding tObj tR X Y).hom ≫ (reprBraiding tObj tR Y X).hom = 𝟙 (tObj X Y) := by
  apply (tR X Y).homEquiv.injective
  change (tR X Y).homEquiv ((reprBraiding tObj tR X Y).hom ≫ (tR X Y).homEquiv.symm
    ((SymmetricPromonoidalCategory.braiding.hom.app (Y, X)).app (op (tObj Y X))
      ((tR Y X).homEquiv (𝟙 (tObj Y X))))) = _
  rw [reprHom_homEquiv (tR Y X) (tR X Y)]
  change (SymmetricPromonoidalCategory.braiding.hom.app (Y, X)).app (op (tObj X Y))
    ((tR Y X).homEquiv ((tR Y X).homEquiv.symm
      ((SymmetricPromonoidalCategory.braiding.hom.app (X, Y)).app (op (tObj X Y))
        ((tR X Y).homEquiv (𝟙 (tObj X Y)))))) = _
  rw [Equiv.apply_symm_apply]
  exact SymmetricPromonoidalCategory.braiding_braiding X Y (op (tObj X Y))
    ((tR X Y).homEquiv (𝟙 (tObj X Y)))

private lemma reprBraiding_naturality_right (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (X : C) {Y Z : C} (f : Y ⟶ Z) :
    reprTensorHom tObj tR (𝟙 X) f ≫ (reprBraiding tObj tR X Z).hom =
      (reprBraiding tObj tR X Y).hom ≫ reprTensorHom tObj tR f (𝟙 X) := by
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (SymmetricPromonoidalCategory.braiding.hom.naturality ((𝟙 X, f) : (X, Y) ⟶ (X, Z)))
      (op (tObj X Y))) ((tR X Y).homEquiv (𝟙 (tObj X Y)))
  have h' := congrArg (tR Z X).homEquiv.symm hnat
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
    Functor.comp_map, Prod.braiding_functor, Prod.swap_obj, Prod.swap_map] at h'
  rw [reprHom_symm (tR X Z) (tR Z X), reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR,
    reprHom_symm (tR X Y) (tR Y X), Equiv.symm_apply_apply, Category.id_comp, Category.id_comp]
    at h'
  exact h'

private lemma reprBraiding_naturality_left (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    {X Y : C} (f : X ⟶ Y) (Z : C) :
    reprTensorHom tObj tR f (𝟙 Z) ≫ (reprBraiding tObj tR Y Z).hom =
      (reprBraiding tObj tR X Z).hom ≫ reprTensorHom tObj tR (𝟙 Z) f := by
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (SymmetricPromonoidalCategory.braiding.hom.naturality ((f, 𝟙 Z) : (X, Z) ⟶ (Y, Z)))
      (op (tObj X Z))) ((tR X Z).homEquiv (𝟙 (tObj X Z)))
  have h' := congrArg (tR Z Y).homEquiv.symm hnat
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
    Functor.comp_map, Prod.braiding_functor, Prod.swap_obj, Prod.swap_map] at h'
  rw [reprHom_symm (tR Y Z) (tR Z Y), reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR,
    reprHom_symm (tR X Z) (tR Z X), Equiv.symm_apply_apply, Category.id_comp, Category.id_comp]
    at h'
  exact h'

private lemma reprHexagon_forward (tObj : C → C → C)
    (tR : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y)) (X Y Z : C) :
    (reprAssoc tObj tR X Y Z).hom ≫ (reprBraiding tObj tR X (tObj Y Z)).hom ≫
        (reprAssoc tObj tR Y Z X).hom =
      reprTensorHom tObj tR (reprBraiding tObj tR X Y).hom (𝟙 Z) ≫
        (reprAssoc tObj tR Y X Z).hom ≫ reprTensorHom tObj tR (𝟙 Y) (reprBraiding tObj tR X Z).hom
    := by
  let A := tObj X Y; let W := tObj A Z
  have hhex := congrArg (assocRightRepr tObj tR Y Z X).homEquiv.symm
    (SymmetricPromonoidalCategory.hexagon X Y Z W A
      ((tR X Y).homEquiv (𝟙 A)) ((tR A Z).homEquiv (𝟙 W)))
  rw [reprAssoc_apply_univ tObj tR, assocRightProf.desc_mk, reprAssoc_apply_mk tObj tR,
    reprAssoc_apply_mk tObj tR, assocRightProf.desc_mk, assocRightRepr_homEquiv_symm_mk,
    assocRightRepr_homEquiv_symm_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hhex
  have hL : (tR (tObj Y Z) X).homEquiv.symm
      ((tensor.map (𝟙 (tObj Y Z), 𝟙 X)).app (op W)
        ((SymmetricPromonoidalCategory.braiding.hom.app (X, tObj Y Z)).app (op W)
          ((tR X (tObj Y Z)).homEquiv (reprAssoc tObj tR X Y Z).hom))) =
      (reprAssoc tObj tR X Y Z).hom ≫ (reprBraiding tObj tR X (tObj Y Z)).hom := by
    rw [reprTensorHom_symm tObj tR, reprTensorHom_id tObj tR, Category.comp_id,
      reprHom_symm (tR X (tObj Y Z)) (tR (tObj Y Z) X), Equiv.symm_apply_apply]; rfl
  have hR1 : (tR Y X).homEquiv.symm
      ((SymmetricPromonoidalCategory.braiding.hom.app (X, Y)).app (op A)
        ((tR X Y).homEquiv (𝟙 A))) = (reprBraiding tObj tR X Y).hom := by
    rw [reprHom_symm (tR X Y) (tR Y X), Equiv.symm_apply_apply, Category.id_comp]; rfl
  have hR2 : (tR Z X).homEquiv.symm
      ((SymmetricPromonoidalCategory.braiding.hom.app (X, Z)).app (op (tObj X Z))
        ((tR X Z).homEquiv (𝟙 (tObj X Z)))) = (reprBraiding tObj tR X Z).hom := by
    rw [reprHom_symm (tR X Z) (tR Z X), Equiv.symm_apply_apply, Category.id_comp]; rfl
  dsimp only [A] at hhex
  rw [hL, hR1, hR2, reprTensorHom_symm tObj tR, reprTensorHom_symm tObj tR,
    reprTensorHom_symm tObj tR, reprTensorHom_id tObj tR, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.id_comp, Category.comp_id] at hhex
  simpa only [Category.assoc] using hhex

/-- Construct a `SymmetricCategory` structure on a symmetric promonoidal category `C` from
explicit representations of `tensor.obj (X, Y)` by `tObj X Y` and `unit` by `tUnit`. -/
@[instance_reducible]
def SymmetricPromonoidalCategory.toSymmetricCategoryOfRepresentableBy (tObj : C → C → C)
    (tUnit : C) (tensorRepr : ∀ X Y : C, (tensor.obj (X, Y)).RepresentableBy (tObj X Y))
    (unitRepr : (unit (C := C)).RepresentableBy tUnit) :
    @SymmetricCategory C _
      (PromonoidalCategory.toMonoidalCategoryOfRepresentableBy tObj tUnit tensorRepr unitRepr) :=
  let _ : MonoidalCategory C :=
    PromonoidalCategory.toMonoidalCategoryOfRepresentableBy tObj tUnit tensorRepr unitRepr
  let braid (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
    ((tensorRepr X Y).ofIso (SymmetricPromonoidalCategory.braiding.app (X, Y))).uniqueUpToIso
      (tensorRepr Y X)
  { braiding := braid
    braiding_naturality_right := by
      intro X _ _ f; exact reprBraiding_naturality_right tObj tensorRepr X f
    braiding_naturality_left := by
      intro _ _ f Z; exact reprBraiding_naturality_left tObj tensorRepr f Z
    hexagon_forward := by intro X Y Z; exact reprHexagon_forward tObj tensorRepr X Y Z
    hexagon_reverse := by
      intro X Y Z
      have hsym : ∀ A B : C, (braid A B).hom ≫ (braid B A).hom = 𝟙 (A ⊗ B) :=
        fun A B ↦ reprBraiding_symmetry tObj tensorRepr A B
      have hinv : ∀ A B : C, (braid A B).inv = (braid B A).hom :=
        fun A B ↦ (Iso.inv_ext' (hsym A B)).symm
      have hfwd : (α_ Z X Y).hom ≫ (braid Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
          (braid Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (braid Z Y).hom :=
        reprHexagon_forward tObj tensorRepr Z X Y
      have hfwd_iso : (α_ Z X Y) ≪≫ braid Z (X ⊗ Y) ≪≫ (α_ X Y Z) =
          whiskerRightIso (braid Z X) Y ≪≫ (α_ X Z Y) ≪≫ whiskerLeftIso X (braid Z Y) :=
        Iso.ext hfwd
      have hrev := congrArg (fun e ↦ e.symm.hom) hfwd_iso
      simpa only [Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
        hinv, Category.assoc] using hrev
    symmetry := by intro X Y; exact reprBraiding_symmetry tObj tensorRepr X Y }
end SymmetricOfRepresentableBy

/-- Every promonoidal category `C` whose tensor presheaves `tensor.obj (X, Y)` and unit presheaf
`unit` are representable inherits a canonical `MonoidalCategory` structure. -/
@[instance_reducible]
noncomputable def PromonoidalCategory.toMonoidalCategory (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{w} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] : MonoidalCategory C :=
  toMonoidalCategoryOfRepresentableBy
    (fun X Y ↦ (PromonoidalCategory.tensor.obj (X, Y)).reprX)
    (PromonoidalCategory.unit (C := C)).reprX
    (fun X Y ↦ (PromonoidalCategory.tensor.obj (X, Y)).representableBy)
    (PromonoidalCategory.unit (C := C)).representableBy

/-- Every symmetric promonoidal category `C` with representable tensor and unit inherits a
canonical `SymmetricCategory` structure on `PromonoidalCategory.toMonoidalCategory C`. -/
@[instance_reducible]
noncomputable def SymmetricPromonoidalCategory.toSymmetricCategory (C : Type u) [Category.{v} C]
    [SymmetricPromonoidalCategory.{v, u, w} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] :
    @SymmetricCategory C _ (PromonoidalCategory.toMonoidalCategory C) :=
  toSymmetricCategoryOfRepresentableBy
    (fun X Y ↦ (PromonoidalCategory.tensor.obj (X, Y)).reprX)
    (PromonoidalCategory.unit (C := C)).reprX
    (fun X Y ↦ (PromonoidalCategory.tensor.obj (X, Y)).representableBy)
    (PromonoidalCategory.unit (C := C)).representableBy

/-- Construct a `MonoidalCategory` structure on `[PromonoidalCategory.{max v w} C]` from
existential `uliftYoneda` representability hypotheses for `tensor` and `unit`. -/
@[instance_reducible]
noncomputable def PromonoidalCategory.toMonoidalCategoryOfUliftYoneda (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{max v w} C]
    (htensor : ∀ A B : C, ∃ X : C,
      Nonempty ((PromonoidalCategory.tensor.obj (A, B)) ≅ uliftYoneda.{max u w}.obj X))
    (hunit : ∃ I : C,
      Nonempty ((PromonoidalCategory.unit (C := C)) ≅ uliftYoneda.{max u w}.obj I)) :
    MonoidalCategory C :=
  let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
    fun A B ↦ (isRepresentable_iff_exists_uliftYonedaIso.{w} _).mpr (htensor A B)
  let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
    (isRepresentable_iff_exists_uliftYonedaIso.{w} _).mpr hunit
  PromonoidalCategory.toMonoidalCategory C

/-- Symmetric counterpart of `PromonoidalCategory.toMonoidalCategoryOfUliftYoneda`. -/
@[instance_reducible]
noncomputable def SymmetricPromonoidalCategory.toSymmetricCategoryOfUliftYoneda (C : Type u)
    [Category.{v} C] [SymmetricPromonoidalCategory.{v, u, max v w} C]
    (htensor : ∀ A B : C, ∃ X : C,
      Nonempty ((PromonoidalCategory.tensor.obj (A, B)) ≅ uliftYoneda.{max u w}.obj X))
    (hunit : ∃ I : C,
      Nonempty ((PromonoidalCategory.unit (C := C)) ≅ uliftYoneda.{max u w}.obj I)) :
    @SymmetricCategory C _
      (PromonoidalCategory.toMonoidalCategoryOfUliftYoneda.{w} C htensor hunit) :=
  let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
    fun A B ↦ (isRepresentable_iff_exists_uliftYonedaIso.{w} _).mpr (htensor A B)
  let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
    (isRepresentable_iff_exists_uliftYonedaIso.{w} _).mpr hunit
  SymmetricPromonoidalCategory.toSymmetricCategory C

/-- Specialization of `PromonoidalCategory.toMonoidalCategory` for categories with
`[Category.{max u v} C]` and `[PromonoidalCategory.{v} C]`, using Mathlib's unlifted `yoneda`. -/
@[instance_reducible]
noncomputable def PromonoidalCategory.toMonoidalCategoryOfYoneda (C : Type u)
    [Category.{max u v} C] [PromonoidalCategory.{v} C]
    (htensor : ∀ A B : C, ∃ X : C,
      Nonempty ((PromonoidalCategory.tensor.obj (A, B)) ≅ yoneda.obj X))
    (hunit : ∃ I : C, Nonempty ((PromonoidalCategory.unit (C := C)) ≅ yoneda.obj I)) :
    MonoidalCategory C :=
  let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
    fun A B ↦ (isRepresentable_iff_exists_yonedaIso _).mpr (htensor A B)
  let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
    (isRepresentable_iff_exists_yonedaIso _).mpr hunit
  PromonoidalCategory.toMonoidalCategory C
end PromonoidalToMonoidal

section RoundTripAndWitnesses

/-- Round-trip isomorphism on tensor products: passing from a monoidal category `C` to its
promonoidal structure `ofMonoidalCategory C` and back via `toMonoidalCategory` recovers `X ⊗ Y`
up to canonical isomorphism. -/
noncomputable def PromonoidalCategory.roundTripTensorIso (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (X Y : C) :
    let _ : PromonoidalCategory.{v} C := PromonoidalCategory.ofMonoidalCategory C
    let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable C
    let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable C
    @MonoidalCategoryStruct.tensorObj C _
      (PromonoidalCategory.toMonoidalCategory C).toMonoidalCategoryStruct X Y ≅ X ⊗ Y :=
  let _ : PromonoidalCategory.{v} C := PromonoidalCategory.ofMonoidalCategory C
  let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
    PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable C
  Functor.RepresentableBy.uniqueUpToIso
    (PromonoidalCategory.tensor.obj (X, Y)).representableBy
    (PromonoidalCategory.ofMonoidalCategoryTensorRepresentableBy C X Y)

/-- Round-trip isomorphism on tensor units: passing from a monoidal category `C` to
`ofMonoidalCategory C` and back via `toMonoidalCategory` recovers `𝟙_ C` up to canonical
isomorphism. -/
noncomputable def PromonoidalCategory.roundTripUnitIso (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    let _ : PromonoidalCategory.{v} C := PromonoidalCategory.ofMonoidalCategory C
    let _ : ∀ A B : C, (PromonoidalCategory.tensor.obj (A, B)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable C
    let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable C
    @MonoidalCategoryStruct.tensorUnit C _
      (PromonoidalCategory.toMonoidalCategory C).toMonoidalCategoryStruct ≅ 𝟙_ C :=
  let _ : PromonoidalCategory.{v} C := PromonoidalCategory.ofMonoidalCategory C
  let _ : (PromonoidalCategory.unit (C := C)).IsRepresentable :=
    PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable C
  Functor.RepresentableBy.uniqueUpToIso
    (PromonoidalCategory.unit (C := C)).representableBy
    (PromonoidalCategory.ofMonoidalCategoryUnitRepresentableBy C)

/-- Round-trip isomorphism on binary tensor profunctors: for a representable promonoidal category
`C` at morphism universe `v`, passing to `toMonoidalCategory C` and back via `ofMonoidalCategory`
recovers `PromonoidalCategory.tensor` up to natural isomorphism. -/
noncomputable def PromonoidalCategory.roundTripPromonoidalTensorIso (C : Type u) [Category.{v} C]
    [P : PromonoidalCategory.{v} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] :
    let _ : MonoidalCategory C := PromonoidalCategory.toMonoidalCategory C
    (PromonoidalCategory.ofMonoidalCategory C).tensor ≅ P.tensor :=
  let _ : MonoidalCategory C := PromonoidalCategory.toMonoidalCategory C
  NatIso.ofComponents (fun XY ↦ Functor.uliftYonedaReprXIso.{u} (P.tensor.obj XY))
    fun {XY₁ XY₂} fg ↦ by
      rcases XY₁ with ⟨X₁, Y₁⟩; rcases XY₂ with ⟨X₂, Y₂⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ ⟨k⟩
      change (P.tensor.obj (X₂, Y₂)).representableBy.homEquiv
          (k ≫ reprTensorHom (fun X Y ↦ (P.tensor.obj (X, Y)).reprX)
            (fun X Y ↦ (P.tensor.obj (X, Y)).representableBy) f g) =
        (P.tensor.map ((f, g) : (X₁, Y₁) ⟶ (X₂, Y₂))).app (op W)
          ((P.tensor.obj (X₁, Y₁)).representableBy.homEquiv k)
      exact reprTensorHom_homEquiv (fun X Y ↦ (P.tensor.obj (X, Y)).reprX)
        (fun X Y ↦ (P.tensor.obj (X, Y)).representableBy) f g k

/-- Round-trip isomorphism on unit presheaves: for a representable promonoidal category `C` at
morphism universe `v`, passing to `toMonoidalCategory C` and back via `ofMonoidalCategory`
recovers `PromonoidalCategory.unit` up to natural isomorphism. -/
noncomputable def PromonoidalCategory.roundTripPromonoidalUnitIso (C : Type u) [Category.{v} C]
    [P : PromonoidalCategory.{v} C]
    [∀ X Y : C, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable]
    [(PromonoidalCategory.unit (C := C)).IsRepresentable] :
    let _ : MonoidalCategory C := PromonoidalCategory.toMonoidalCategory C
    (PromonoidalCategory.ofMonoidalCategory C).unit ≅ P.unit :=
  Functor.uliftYonedaReprXIso.{u} P.unit

/-- Concrete promonoidal category structure on `Type u` arising from its Cartesian monoidal
structure. -/
@[instance_reducible]
def PromonoidalCategory.typesPromonoidal : PromonoidalCategory.{u} (Type u) :=
  PromonoidalCategory.ofMonoidalCategory (Type u)

/-- Concrete symmetric promonoidal category structure on `Type u` arising from its Cartesian
symmetric monoidal structure. -/
@[instance_reducible]
def SymmetricPromonoidalCategory.typesSymmetricPromonoidal :
    SymmetricPromonoidalCategory.{u, u + 1, u} (Type u) :=
  SymmetricPromonoidalCategory.ofSymmetricCategory (Type u)

/-- Non-triviality witness: the braiding on `typesSymmetricPromonoidal` swaps the distinct factors
of `ULift (Fin 2) × ULift (Fin 3)`. -/
theorem SymmetricPromonoidalCategory.typesSymmetricPromonoidal_braiding_nontrivial :
    let P := SymmetricPromonoidalCategory.typesSymmetricPromonoidal.{u}
    let pt : (P.tensor.obj (ULift.{u} (Fin 2), ULift.{u} (Fin 3))).obj (op PUnit.{u + 1}) :=
      ULift.up.{u + 1}
        (↾fun (_ : PUnit.{u + 1}) ↦ (ULift.up.{u} (0 : Fin 2), ULift.up.{u} (1 : Fin 3)))
    (P.braiding.hom.app (ULift.{u} (Fin 2), ULift.{u} (Fin 3))).app (op PUnit.{u + 1}) pt =
      ULift.up.{u + 1}
        (↾fun (_ : PUnit.{u + 1}) ↦ (ULift.up.{u} (1 : Fin 3), ULift.up.{u} (0 : Fin 2))) := rfl

/-- Concrete round-trip witness on `Type u`: the tensor product of `ULift (Fin 2)` and
`ULift (Fin 3)` recovered from `typesPromonoidal` is isomorphic to `ULift (Fin 2) × ULift (Fin 3)`.
-/
noncomputable def PromonoidalCategory.typesPromonoidalRoundTripFin2Fin3 :
    let _ : PromonoidalCategory.{u} (Type u) := PromonoidalCategory.typesPromonoidal.{u}
    let _ : ∀ X Y : Type u, (PromonoidalCategory.tensor.obj (X, Y)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_tensor_isRepresentable (Type u)
    let _ : (PromonoidalCategory.unit (C := Type u)).IsRepresentable :=
      PromonoidalCategory.ofMonoidalCategory_unit_isRepresentable (Type u)
    @MonoidalCategoryStruct.tensorObj (Type u) _
      (PromonoidalCategory.toMonoidalCategory (Type u)).toMonoidalCategoryStruct
      (ULift.{u} (Fin 2)) (ULift.{u} (Fin 3)) ≅ (ULift.{u} (Fin 2) × ULift.{u} (Fin 3)) :=
  PromonoidalCategory.roundTripTensorIso (Type u) (ULift.{u} (Fin 2)) (ULift.{u} (Fin 3))
end RoundTripAndWitnesses

end CategoryTheory
