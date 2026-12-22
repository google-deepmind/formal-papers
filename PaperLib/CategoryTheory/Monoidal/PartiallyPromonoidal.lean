module

public import PaperLib.CategoryTheory.Monoidal.PartiallyMonoidal
public import PaperLib.CategoryTheory.Monoidal.Promonoidal
public import PaperLib.CategoryTheory.Monoidal.PromonoidalMonoidal

/-!
# Cosieve Partially Monoidal Categories to Promonoidal Categories

Construction of the promonoidal structure induced by a cosieve partially monoidal category,
showing that every cosieve partially monoidal category is a promonoidal category with
representable unit and representable-or-empty binary tensor fibers:

1. **Coend compatibility for cosieve partial functors (`CategoryTheory.PartialFunctor`)**:
   natural isomorphisms identifying the profunctors of `tensorAssocLeft`,
   `tensorAssocRightReindexed`, `tensorLeftUnit`, `tensorRightUnit`, and `PartialFunctor.id`
   with the promonoidal coend compositions `assocLeftProf`, `assocRightProf`, `leftUnitorProf`,
   `rightUnitorProf`, and `uliftYoneda`.
2. **Cosieve partially monoidal to promonoidal (`CategoryTheory.PartiallyMonoidalCategory`)**:
   `PartiallyMonoidalCategory.toPromonoidalCategory` equips every cosieve partially monoidal
   category `C` with a `PromonoidalCategory.{v} C` structure whose unit is representable and
   whose binary tensor fibers are representable or empty.

All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.PartialFunctor.tensorAssocLeftToProfunctorIso`
* `CategoryTheory.PartialFunctor.tensorAssocRightReindexedToProfunctorIso`
* `CategoryTheory.PartialFunctor.tensorLeftUnitToProfunctorIso`
* `CategoryTheory.PartialFunctor.tensorRightUnitToProfunctorIso`
* `CategoryTheory.PartialFunctor.idToProfunctorUliftIso`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategory`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategory_tensor`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategory_unit`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategoryUnitRepresentableBy`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategory_unit_isRepresentable`
* `CategoryTheory.PartiallyMonoidalCategory.toPromonoidalCategory_tensor_isRepresentable_or_isEmpty`
* `CategoryTheory.PartiallyMonoidalCategory.exists_strictly_partial_promonoidal`

## References

* James Hefford, Aleks Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*,
  arXiv:2206.09678 (2022) (source licensed under CC BY 4.0).
-/

public section

universe v u u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory

open Opposite Promonoidal

/-! ### Section 1: Coend Compatibility for Cosieve Partial Functors -/

namespace PartialFunctor

section Helpers

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private def profunctorUliftIso {P Q : Profunctor.{max u₁ v₂} C D} (e : P ≅ Q) :
    P.ulift.{v₂} ≅ Q.ulift.{v₂} :=
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents
      (fun d ↦
        { hom := TypeCat.ofHom fun x ↦ ULift.up.{v₂} (((e.hom.app c).app d) x.down)
          inv := TypeCat.ofHom fun y ↦ ULift.up.{v₂} (((e.inv.app c).app d) y.down)
          hom_inv_id := by
            ext ⟨x⟩; apply ULift.ext
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (NatTrans.congr_app e.hom_inv_id c) d) x
          inv_hom_id := by
            ext ⟨y⟩; apply ULift.ext
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (NatTrans.congr_app e.inv_hom_id c) d) y })
      (fun g ↦ by
        ext ⟨x⟩; apply ULift.ext
        exact ConcreteCategory.congr_hom ((e.hom.app c).naturality g) x))
    (fun f ↦ by
      ext d ⟨x⟩; apply ULift.ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality f) d) x)

private lemma cosieveElem_hom_eq_of_eq {F : PartialFunctor.{u₃, v₃} C D} {c : C} {d : D}
    {x y : CosieveElem F c d} (h : x = y) :
    x.hom ≫ eqToHom (congrArg F.toFun.obj (congrArg CosieveElem.apex h)) = y.hom := by
  subst h; simp

private noncomputable def profunctorIsoOfIso {F G : PartialFunctor.{u₃, v₃} C D} [F.IsCosieve]
    [G.IsCosieve] (e : Iso F G) : F.toProfunctor ≅ G.toProfunctor :=
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents
      (fun d ↦
        { hom := TypeCat.ofHom fun x ↦
            ⟨e.hom.obj x.apex, (Functor.congr_obj e.hdom_hom x.apex).trans x.dom_eq,
              x.hom ≫ e.natIso.hom.app x.apex⟩
          inv := TypeCat.ofHom fun y ↦
            have hobj : e.hom.obj (e.inv.obj y.apex) = y.apex :=
              Functor.IsDiscreteOpfibration.obj_injective_of_full G.dom
                ((Functor.congr_obj e.hdom_hom (e.inv.obj y.apex)).trans
                  (Functor.congr_obj e.hdom_inv y.apex))
            ⟨e.inv.obj y.apex, (Functor.congr_obj e.hdom_inv y.apex).trans y.dom_eq,
              y.hom ≫ eqToHom (congrArg G.toFun.obj hobj.symm) ≫
                e.natIso.inv.app (e.inv.obj y.apex)⟩
          hom_inv_id := by
            ext x; apply CosieveElem.ext
            have hs : e.inv.obj (e.hom.obj x.apex) = x.apex :=
              Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom
                ((Functor.congr_obj e.hdom_inv (e.hom.obj x.apex)).trans
                  (Functor.congr_obj e.hdom_hom x.apex))
            have hnat := e.natIso.inv.naturality (eqToHom hs)
            change ((x.hom ≫ e.natIso.hom.app x.apex) ≫ eqToHom _ ≫
              e.natIso.inv.app _) ≫ eqToHom (congrArg F.toFun.obj hs) = x.hom
            rw [Category.assoc, Category.assoc, Category.assoc, ← eqToHom_map F.toFun hs, ← hnat]
            simp only [Functor.comp_map, eqToHom_map]
            rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
              Iso.hom_inv_id_app, Category.comp_id]
          inv_hom_id := by
            ext y; apply CosieveElem.ext
            have hobj : e.hom.obj (e.inv.obj y.apex) = y.apex :=
              Functor.IsDiscreteOpfibration.obj_injective_of_full G.dom
                ((Functor.congr_obj e.hdom_hom (e.inv.obj y.apex)).trans
                  (Functor.congr_obj e.hdom_inv y.apex))
            change ((y.hom ≫ eqToHom (congrArg G.toFun.obj hobj.symm) ≫
              e.natIso.inv.app _) ≫ e.natIso.hom.app _) ≫
              eqToHom (congrArg G.toFun.obj hobj) = y.hom
            simp only [Category.assoc]
            rw [← Category.assoc (e.natIso.inv.app _), Iso.inv_hom_id_app]; simp })
      (fun g ↦ by
        ext x; apply CosieveElem.ext
        change ((g.unop ≫ x.hom) ≫ e.natIso.hom.app x.apex) ≫ eqToHom rfl =
          g.unop ≫ x.hom ≫ e.natIso.hom.app x.apex
        simp [Category.assoc]))
    (fun {c c'} f ↦ by
      ext d x; rcases x with ⟨s, hs, u⟩
      let y := CosieveElem.push F f ⟨s, hs, u⟩
      have hpushF := CosieveElem.push_eq_of_dom F hs y.dom_eq f u
      have hpushG := CosieveElem.push_eq_of_dom G ((Functor.congr_obj e.hdom_hom s).trans hs)
        ((Functor.congr_obj e.hdom_hom y.apex).trans y.dom_eq) f (u ≫ e.natIso.hom.app s)
      have hlift : G.liftDomHom ((Functor.congr_obj e.hdom_hom s).trans hs)
          ((Functor.congr_obj e.hdom_hom y.apex).trans y.dom_eq) f =
          e.hom.map (F.liftDomHom hs y.dom_eq f) := G.dom.map_injective (by
        have hnat := (eqToIso e.hdom_hom).hom.naturality (F.liftDomHom hs y.dom_eq f)
        simp only [Functor.comp_obj, Functor.comp_map, eqToIso.hom, map_liftDomHom] at hnat ⊢
        rw [← cancel_mono (eqToHom (Functor.congr_obj e.hdom_hom y.apex))]
        simpa [Category.assoc] using hnat.symm)
      have hyhom : y.hom = u ≫ F.toFun.map (F.liftDomHom hs y.dom_eq f) := by
        simpa [y] using cosieveElem_hom_eq_of_eq hpushF
      change (⟨e.hom.obj y.apex, _, y.hom ≫ e.natIso.hom.app y.apex⟩ : CosieveElem G c' d.unop) =
        CosieveElem.push G f ⟨e.hom.obj s, _, u ≫ e.natIso.hom.app s⟩
      rw [hpushG, hlift, hyhom]; apply CosieveElem.ext
      have hnat := e.natIso.hom.naturality (F.liftDomHom hs y.dom_eq f)
      simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.assoc] at hnat ⊢
      rw [hnat])

end Helpers

section CoendCompatibility

variable {C : Type u} [Category.{v} C]

private lemma comp_eqToHom_cancel {D : Type u} [Category.{v} D] {X Y Z W : D}
    (h₁ : X = Y) (f : Y ⟶ Z) (h₂ : W = Z) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ eqToHom h₂ = eqToHom h₁ ≫ f := by
  subst h₁; subst h₂; simp

private lemma eqToHom_prod2_comp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {a₁ a₁' a₂ a₂' : A} {b₁ b₂ : B}
    (h₁ : (a₁, b₁) = (a₁', b₁)) (h₁' : a₁ = a₁')
    (h₂ : (a₂, b₂) = (a₂', b₂)) (h₂' : a₂ = a₂')
    (f : a₁' ⟶ a₂') (g : b₁ ⟶ b₂) :
    eqToHom h₁ ≫ ((f, g) : (a₁', b₁) ⟶ (a₂', b₂)) ≫ eqToHom h₂.symm =
      ((eqToHom h₁' ≫ f ≫ eqToHom h₂'.symm, g) : (a₁, b₁) ⟶ (a₂, b₂)) := by
  cases h₁'; cases h₂'; simp

private lemma eqToHom_prod3_comp {D : Type u} [Category.{v} D]
    {x₁ y₁ z₁ y₁' z₁' x₂ y₂ z₂ y₂' z₂' : D}
    (h₁ : ((x₁, y₁), z₁) = ((x₁, y₁'), z₁')) (h₁' : (y₁, z₁) = (y₁', z₁'))
    (h₂ : ((x₂, y₂), z₂) = ((x₂, y₂'), z₂')) (h₂' : (y₂, z₂) = (y₂', z₂'))
    (f₁ : x₁ ⟶ x₂) (f₂ : y₁' ⟶ y₂') (f₃ : z₁' ⟶ z₂') :
    eqToHom h₁ ≫ (((f₁, f₂), f₃) : ((x₁, y₁'), z₁') ⟶ ((x₂, y₂'), z₂')) ≫ eqToHom h₂.symm =
      (((f₁, (eqToHom h₁' ≫ ((f₂, f₃) : (y₁', z₁') ⟶ (y₂', z₂')) ≫ eqToHom h₂'.symm).1),
        (eqToHom h₁' ≫ ((f₂, f₃) : (y₁', z₁') ⟶ (y₂', z₂')) ≫ eqToHom h₂'.symm).2) :
        ((x₁, y₁), z₁) ⟶ ((x₂, y₂), z₂)) := by
  cases h₁'; cases h₂'; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Natural isomorphism identifying `(tensorAssocLeft T).toProfunctor` with
`assocLeftProf T.toProfunctor` for any cosieve partial tensor `T : C × C ⇀ C`. -/
noncomputable def tensorAssocLeftToProfunctorIso (T : PartialFunctor.{u, v} (C × C) C)
    [T.IsCosieve] :
    (tensorAssocLeft T).toProfunctor ≅ assocLeftProf T.toProfunctor :=
  NatIso.ofComponents
    (fun ⟨⟨X, Y⟩, Z⟩ ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦
        { hom := TypeCat.ofHom fun x ↦
            let h₁ : T.dom.obj x.apex.snd.1 = (X, Y) := congrArg _root_.Prod.fst x.dom_eq
            let hZ : x.apex.snd.2 = Z := congrArg _root_.Prod.snd x.dom_eq
            let h₂ : T.dom.obj x.apex.fst = (T.toFun.obj x.apex.snd.1, Z) :=
              x.apex.eq.trans (Prod.ext rfl hZ)
            assocLeftProf.mk T.toProfunctor X Y Z W (T.toFun.obj x.apex.snd.1)
              ⟨x.apex.snd.1, h₁, 𝟙 _⟩ ⟨x.apex.fst, h₂, x.hom⟩
          inv := TypeCat.ofHom <| assocLeftProf.desc
            (fun A p₁ p₂ ↦
              let q₂ := CosieveElem.push T ((p₁.hom, 𝟙 Z) : (A, Z) ⟶ (T.toFun.obj p₁.apex, Z)) p₂
              ⟨⟨q₂.apex, (p₁.apex, Z), q₂.dom_eq⟩, Prod.ext p₁.dom_eq rfl, q₂.hom⟩)
            (fun {A A'} g p₁ p₂ ↦ by
              have hcomp : ((g ≫ p₁.hom, 𝟙 Z) : (A, Z) ⟶ (T.toFun.obj p₁.apex, Z)) =
                  CategoryStruct.comp (X := (A, Z)) (Y := (A', Z))
                    (Z := (T.toFun.obj p₁.apex, Z))
                    ((g, 𝟙 Z) : (A, Z) ⟶ (A', Z))
                    ((p₁.hom, 𝟙 Z) : (A', Z) ⟶ (T.toFun.obj p₁.apex, Z)) :=
                Prod.ext rfl (Category.id_comp (𝟙 Z)).symm
              have hq : CosieveElem.push T ((g ≫ p₁.hom, 𝟙 Z) :
                    (A, Z) ⟶ (T.toFun.obj p₁.apex, Z)) p₂ =
                  CosieveElem.push T ((p₁.hom, 𝟙 Z) : (A', Z) ⟶ (T.toFun.obj p₁.apex, Z))
                    (CosieveElem.push T ((g, 𝟙 Z) : (A, Z) ⟶ (A', Z)) p₂) :=
                (congrArg (fun k ↦ CosieveElem.push T k (p₂ : CosieveElem T (A, Z) W))
                  hcomp).trans (CosieveElem.push_comp T ((g, 𝟙 Z) : (A, Z) ⟶ (A', Z))
                    ((p₁.hom, 𝟙 Z) : (A', Z) ⟶ (T.toFun.obj p₁.apex, Z))
                    (p₂ : CosieveElem T (A, Z) W))
              exact congrArg (fun q : CosieveElem T (T.toFun.obj p₁.apex, Z) W ↦
                (⟨⟨q.apex, (p₁.apex, Z), q.dom_eq⟩, Prod.ext p₁.dom_eq rfl, q.hom⟩ :
                  CosieveElem (tensorAssocLeft T) ((X, Y), Z) W)) hq)
          hom_inv_id := by
            ext x; rcases x with ⟨⟨s₂, ⟨s₁, Z'⟩, heq⟩, hdom, u⟩
            have hZ : Z' = Z := congrArg _root_.Prod.snd hdom
            subst hZ
            apply CosieveElem.ext
            have hpush : CosieveElem.push T
                ((𝟙 (T.toFun.obj s₁), 𝟙 Z') : (T.toFun.obj s₁, Z') ⟶ (T.toFun.obj s₁, Z'))
                ⟨s₂, heq, u⟩ = ⟨s₂, heq, u⟩ := CosieveElem.push_id T _
            change (CosieveElem.push T
              ((𝟙 (T.toFun.obj s₁), 𝟙 Z') : (T.toFun.obj s₁, Z') ⟶ (T.toFun.obj s₁, Z'))
              ⟨s₂, heq, u⟩).hom ≫ eqToHom _ = u
            exact cosieveElem_hom_eq_of_eq hpush
          inv_hom_id := by
            ext z; refine assocLeftProf.inductionOn z fun A p₁ p₂ ↦ ?_
            have hmk := assocLeftProf.mk_eq_of_map (P := T.toProfunctor)
              (X := X) (Y := Y) (Z := Z) (W := W) p₁.hom
              (⟨p₁.apex, p₁.dom_eq, 𝟙 _⟩ : CosieveElem T (X, Y) (T.toFun.obj p₁.apex)) p₂
            have h1 : (T.toProfunctor.obj (X, Y)).map p₁.hom.op
                (⟨p₁.apex, p₁.dom_eq, 𝟙 _⟩ : CosieveElem T (X, Y) (T.toFun.obj p₁.apex)) = p₁ := by
              apply CosieveElem.ext; change (p₁.hom ≫ 𝟙 _) ≫ eqToHom rfl = p₁.hom; simp
            rw [h1] at hmk
            exact hmk.symm })
      (fun {W₁ W₂} k ↦ by ext x; rfl))
    (fun {T₁ T₂} f ↦ by
      rcases T₁ with ⟨⟨X₁, Y₁⟩, Z₁⟩; rcases T₂ with ⟨⟨X₂, Y₂⟩, Z₂⟩; rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
      ext ⟨W⟩ x; rcases x with ⟨⟨s₂, ⟨s₁, Z₁'⟩, heq⟩, hdom, u⟩
      have h₁ : T.dom.obj s₁ = (X₁, Y₁) := congrArg _root_.Prod.fst hdom
      have hZ : Z₁' = Z₁ := congrArg _root_.Prod.snd hdom
      subst hZ
      let y₁ := CosieveElem.push T ((f₁, f₂) : (X₁, Y₁) ⟶ (X₂, Y₂)) ⟨s₁, h₁, 𝟙 _⟩
      let φ₁ : s₁ ⟶ y₁.apex := T.liftDomHom h₁ y₁.dom_eq ((f₁, f₂) : (X₁, Y₁) ⟶ (X₂, Y₂))
      have hy₁ : y₁ = ⟨y₁.apex, y₁.dom_eq, 𝟙 _ ≫ T.toFun.map φ₁⟩ :=
        CosieveElem.push_eq_of_dom T h₁ y₁.dom_eq ((f₁, f₂) : (X₁, Y₁) ⟶ (X₂, Y₂)) (𝟙 _)
      let y₂ := CosieveElem.push T
        ((T.toFun.map φ₁, f₃) : (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj y₁.apex, Z₂)) ⟨s₂, heq, u⟩
      let φ₂ : s₂ ⟶ y₂.apex := T.liftDomHom heq y₂.dom_eq
        ((T.toFun.map φ₁, f₃) : (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj y₁.apex, Z₂))
      have hy₂ : y₂ = ⟨y₂.apex, y₂.dom_eq, u ≫ T.toFun.map φ₂⟩ :=
        CosieveElem.push_eq_of_dom T heq y₂.dom_eq
          ((T.toFun.map φ₁, f₃) : (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj y₁.apex, Z₂)) u
      let yL : (tensorAssocLeft T).Apex := ⟨y₂.apex, (y₁.apex, Z₂), y₂.dom_eq⟩
      have hyL_dom : (tensorAssocLeft T).dom.obj yL = ((X₂, Y₂), Z₂) := Prod.ext y₁.dom_eq rfl
      have hpushL := CosieveElem.push_eq_of_dom (tensorAssocLeft T) hdom hyL_dom
        (((f₁, f₂), f₃) : ((X₁, Y₁), Z₁') ⟶ ((X₂, Y₂), Z₂)) u
      have hliftL : (tensorAssocLeft T).liftDomHom hdom hyL_dom
          (((f₁, f₂), f₃) : ((X₁, Y₁), Z₁') ⟶ ((X₂, Y₂), Z₂)) =
          ⟨φ₂, ((φ₁, f₃) : (s₁, Z₁') ⟶ (y₁.apex, Z₂)),
            CategoryTheory.IsHomLift.of_commsq T.dom
              ((T.toFun.prod (𝟭 C)).map ((φ₁, f₃) : (s₁, Z₁') ⟶ (y₁.apex, Z₂)))
              φ₂ heq y₂.dom_eq (by
                exact (congrArg (· ≫ eqToHom y₂.dom_eq) (T.map_liftDomHom heq y₂.dom_eq
                  ((T.toFun.map φ₁, f₃) :
                    (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj y₁.apex, Z₂)))).trans
                  (comp_eqToHom_cancel heq _ y₂.dom_eq))⟩ :=
        (tensorAssocLeft T).dom.map_injective
          (((tensorAssocLeft T).map_liftDomHom hdom hyL_dom _).trans
            ((eqToHom_prod2_comp hdom h₁ hyL_dom y₁.dom_eq
              ((f₁, f₂) : (X₁, Y₁) ⟶ (X₂, Y₂)) f₃).trans
              (congrArg (fun k : T.dom.obj s₁ ⟶ T.dom.obj y₁.apex ↦
                ((k, f₃) : (T.dom.obj s₁, (Z₁' : C)) ⟶ (T.dom.obj y₁.apex, Z₂)))
                (T.map_liftDomHom h₁ y₁.dom_eq ((f₁, f₂) : (X₁, Y₁) ⟶ (X₂, Y₂))).symm)))
      have hmk := assocLeftProf.mk_eq_of_map (P := T.toProfunctor)
        (X := X₂) (Y := Y₂) (Z := Z₂) (W := W) (T.toFun.map φ₁)
        (⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩ : CosieveElem T (X₂, Y₂) (T.toFun.obj y₁.apex))
        (CosieveElem.push T ((𝟙 (T.toFun.obj s₁), f₃) :
          (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj s₁, Z₂)) ⟨s₂, heq, u⟩)
      have hmap1 : (T.toProfunctor.obj (X₂, Y₂)).map (T.toFun.map φ₁).op
          (⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩ : CosieveElem T (X₂, Y₂) (T.toFun.obj y₁.apex)) = y₁ := by
        refine Eq.trans ?_ hy₁.symm
        apply CosieveElem.ext
        change (T.toFun.map φ₁ ≫ 𝟙 _) ≫ eqToHom rfl = 𝟙 _ ≫ T.toFun.map φ₁; simp
      have hmap2 : (T.toProfunctor.map ((T.toFun.map φ₁, 𝟙 Z₂) :
            (T.toFun.obj s₁, Z₂) ⟶ (T.toFun.obj y₁.apex, Z₂))).app (op W)
          (CosieveElem.push T ((𝟙 (T.toFun.obj s₁), f₃) :
            (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj s₁, Z₂)) ⟨s₂, heq, u⟩) = y₂ := by
        have hcomp : CategoryStruct.comp (X := (T.toFun.obj s₁, (Z₁' : C)))
            (Y := (T.toFun.obj s₁, Z₂)) (Z := (T.toFun.obj y₁.apex, Z₂))
            ((𝟙 (T.toFun.obj s₁), f₃) : (T.toFun.obj s₁, (Z₁' : C)) ⟶ (T.toFun.obj s₁, Z₂))
            ((T.toFun.map φ₁, 𝟙 Z₂) : (T.toFun.obj s₁, Z₂) ⟶ (T.toFun.obj y₁.apex, Z₂)) =
            ((T.toFun.map φ₁, f₃) : (T.toFun.obj s₁, (Z₁' : C)) ⟶ (T.toFun.obj y₁.apex, Z₂)) :=
          Prod.ext (Category.id_comp _) (Category.comp_id _)
        exact (CosieveElem.push_comp T
          ((𝟙 (T.toFun.obj s₁), f₃) : (T.toFun.obj s₁, (Z₁' : C)) ⟶ (T.toFun.obj s₁, Z₂))
          ((T.toFun.map φ₁, 𝟙 Z₂) : (T.toFun.obj s₁, Z₂) ⟶ (T.toFun.obj y₁.apex, Z₂))
          (⟨s₂, heq, u⟩ : CosieveElem T (T.toFun.obj s₁, (Z₁' : C)) W)).symm.trans
          (congrArg (fun k ↦ CosieveElem.push T k
            (⟨s₂, heq, u⟩ : CosieveElem T (T.toFun.obj s₁, (Z₁' : C)) W)) hcomp)
      have hpushL' : CosieveElem.push (tensorAssocLeft T)
          (((f₁, f₂), f₃) : ((X₁, Y₁), Z₁') ⟶ ((X₂, Y₂), Z₂))
          ⟨⟨s₂, (s₁, Z₁'), heq⟩, hdom, u⟩ = ⟨yL, hyL_dom, u ≫ T.toFun.map φ₂⟩ :=
        hpushL.trans (congrArg (fun m ↦
          (⟨yL, hyL_dom, u ≫ (tensorAssocLeft T).toFun.map m⟩ :
            CosieveElem (tensorAssocLeft T) ((X₂, Y₂), Z₂) W)) hliftL)
      let fwd (z : CosieveElem (tensorAssocLeft T) ((X₂, Y₂), Z₂) W) :
          ((assocLeftProf T.toProfunctor).obj ((X₂, Y₂), Z₂)).obj (op W) :=
        assocLeftProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj z.apex.snd.1)
          ⟨z.apex.snd.1, congrArg _root_.Prod.fst z.dom_eq, 𝟙 _⟩
          ⟨z.apex.fst, z.apex.eq.trans
            (Prod.ext (rfl : T.toFun.obj z.apex.snd.1 = _)
              (congrArg (fun p : (C × C) × C ↦ p.2) z.dom_eq)), z.hom⟩
      exact (congrArg fwd hpushL').trans <|
        (congrArg (assocLeftProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj y₁.apex)
          ⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩) (hy₂.symm.trans hmap2.symm)).trans <|
        hmk.symm.trans
          (congrArg (fun a ↦ assocLeftProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj s₁) a
            (CosieveElem.push T ((𝟙 (T.toFun.obj s₁), f₃) :
              (T.toFun.obj s₁, Z₁') ⟶ (T.toFun.obj s₁, Z₂)) ⟨s₂, heq, u⟩)) hmap1))

/-- Natural isomorphism identifying `(tensorAssocRightReindexed T).toProfunctor` with
`prod.associator C C C ⋙ assocRightProf T.toProfunctor` for any cosieve partial tensor `T`. -/
noncomputable def tensorAssocRightReindexedToProfunctorIso (T : PartialFunctor.{u, v} (C × C) C)
    [T.IsCosieve] :
    (tensorAssocRightReindexed T).toProfunctor ≅
      prod.associator C C C ⋙ assocRightProf T.toProfunctor :=
  NatIso.ofComponents
    (fun ⟨⟨X, Y⟩, Z⟩ ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦
        { hom := TypeCat.ofHom fun x ↦
            let hX : x.apex.snd.1 = X := congrArg (fun p : (C × C) × C ↦ p.1.1) x.dom_eq
            let h₁ : T.dom.obj x.apex.snd.2 = (Y, Z) :=
              Prod.ext (congrArg (fun p : (C × C) × C ↦ p.1.2) x.dom_eq)
                (congrArg (fun p : (C × C) × C ↦ p.2) x.dom_eq)
            let h₂ : T.dom.obj x.apex.fst = (X, T.toFun.obj x.apex.snd.2) :=
              x.apex.eq.trans (Prod.ext hX rfl)
            assocRightProf.mk T.toProfunctor X Y Z W (T.toFun.obj x.apex.snd.2)
              ⟨x.apex.snd.2, h₁, 𝟙 _⟩ ⟨x.apex.fst, h₂, x.hom⟩
          inv := TypeCat.ofHom <| assocRightProf.desc
            (fun A p₁ p₂ ↦
              let q₂ := CosieveElem.push T ((𝟙 X, p₁.hom) : (X, A) ⟶ (X, T.toFun.obj p₁.apex)) p₂
              ⟨⟨q₂.apex, (X, p₁.apex), q₂.dom_eq⟩,
                Prod.ext (Prod.ext rfl (congrArg (fun p : C × C ↦ p.1) p₁.dom_eq))
                  (congrArg (fun p : C × C ↦ p.2) p₁.dom_eq), q₂.hom⟩)
            (fun {A A'} g p₁ p₂ ↦ by
              have hcomp : ((𝟙 X, g ≫ p₁.hom) : (X, A) ⟶ (X, T.toFun.obj p₁.apex)) =
                  CategoryStruct.comp (X := (X, A)) (Y := (X, A'))
                    (Z := (X, T.toFun.obj p₁.apex))
                    ((𝟙 X, g) : (X, A) ⟶ (X, A'))
                    ((𝟙 X, p₁.hom) : (X, A') ⟶ (X, T.toFun.obj p₁.apex)) :=
                Prod.ext (Category.id_comp (𝟙 X)).symm rfl
              have hq : CosieveElem.push T ((𝟙 X, g ≫ p₁.hom) :
                    (X, A) ⟶ (X, T.toFun.obj p₁.apex)) p₂ =
                  CosieveElem.push T ((𝟙 X, p₁.hom) : (X, A') ⟶ (X, T.toFun.obj p₁.apex))
                    (CosieveElem.push T ((𝟙 X, g) : (X, A) ⟶ (X, A')) p₂) :=
                (congrArg (fun k ↦ CosieveElem.push T k (p₂ : CosieveElem T (X, A) W))
                  hcomp).trans (CosieveElem.push_comp T ((𝟙 X, g) : (X, A) ⟶ (X, A'))
                    ((𝟙 X, p₁.hom) : (X, A') ⟶ (X, T.toFun.obj p₁.apex))
                    (p₂ : CosieveElem T (X, A) W))
              exact congrArg (fun q : CosieveElem T (X, T.toFun.obj p₁.apex) W ↦
                (⟨⟨q.apex, (X, p₁.apex), q.dom_eq⟩,
                  Prod.ext (Prod.ext rfl (congrArg (fun p : C × C ↦ p.1) p₁.dom_eq))
                    (congrArg (fun p : C × C ↦ p.2) p₁.dom_eq), q.hom⟩ :
                  CosieveElem (tensorAssocRightReindexed T) ((X, Y), Z) W)) hq)
          hom_inv_id := by
            ext x; rcases x with ⟨⟨s₂, ⟨X', s₁⟩, heq⟩, hdom, u⟩
            have hX : X' = X := congrArg (fun p : (C × C) × C ↦ p.1.1) hdom
            subst hX
            apply CosieveElem.ext
            have hpush : CosieveElem.push T
                ((𝟙 X', 𝟙 (T.toFun.obj s₁)) : (X', T.toFun.obj s₁) ⟶ (X', T.toFun.obj s₁))
                ⟨s₂, heq, u⟩ = ⟨s₂, heq, u⟩ := CosieveElem.push_id T _
            change (CosieveElem.push T
              ((𝟙 X', 𝟙 (T.toFun.obj s₁)) : (X', T.toFun.obj s₁) ⟶ (X', T.toFun.obj s₁))
              ⟨s₂, heq, u⟩).hom ≫ eqToHom _ = u
            exact cosieveElem_hom_eq_of_eq hpush
          inv_hom_id := by
            ext z; refine assocRightProf.inductionOn z fun A p₁ p₂ ↦ ?_
            have hmk := assocRightProf.mk_eq_of_map (P := T.toProfunctor)
              (X := X) (Y := Y) (Z := Z) (W := W) p₁.hom
              (⟨p₁.apex, p₁.dom_eq, 𝟙 _⟩ : CosieveElem T (Y, Z) (T.toFun.obj p₁.apex)) p₂
            have h1 : (T.toProfunctor.obj (Y, Z)).map p₁.hom.op
                (⟨p₁.apex, p₁.dom_eq, 𝟙 _⟩ : CosieveElem T (Y, Z) (T.toFun.obj p₁.apex)) = p₁ := by
              apply CosieveElem.ext; change (p₁.hom ≫ 𝟙 _) ≫ eqToHom rfl = p₁.hom; simp
            rw [h1] at hmk
            exact hmk.symm })
      (fun {W₁ W₂} k ↦ by ext x; rfl))
    (fun {T₁ T₂} f ↦ by
      rcases T₁ with ⟨⟨X₁, Y₁⟩, Z₁⟩; rcases T₂ with ⟨⟨X₂, Y₂⟩, Z₂⟩; rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
      ext ⟨W⟩ x; rcases x with ⟨⟨s₂, ⟨X₁', s₁⟩, heq⟩, hdom, u⟩
      have hX : X₁' = X₁ := congrArg (fun p : (C × C) × C ↦ p.1.1) hdom
      have h₁ : T.dom.obj s₁ = (Y₁, Z₁) :=
        Prod.ext (congrArg (fun p : (C × C) × C ↦ p.1.2) hdom)
          (congrArg (fun p : (C × C) × C ↦ p.2) hdom)
      subst hX
      let y₁ := CosieveElem.push T ((f₂, f₃) : (Y₁, Z₁) ⟶ (Y₂, Z₂)) ⟨s₁, h₁, 𝟙 _⟩
      let φ₁ : s₁ ⟶ y₁.apex := T.liftDomHom h₁ y₁.dom_eq ((f₂, f₃) : (Y₁, Z₁) ⟶ (Y₂, Z₂))
      have hy₁ : y₁ = ⟨y₁.apex, y₁.dom_eq, 𝟙 _ ≫ T.toFun.map φ₁⟩ :=
        CosieveElem.push_eq_of_dom T h₁ y₁.dom_eq ((f₂, f₃) : (Y₁, Z₁) ⟶ (Y₂, Z₂)) (𝟙 _)
      let y₂ := CosieveElem.push T
        ((f₁, T.toFun.map φ₁) : (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex)) ⟨s₂, heq, u⟩
      let φ₂ : s₂ ⟶ y₂.apex := T.liftDomHom heq y₂.dom_eq
        ((f₁, T.toFun.map φ₁) : (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex))
      have hy₂ : y₂ = ⟨y₂.apex, y₂.dom_eq, u ≫ T.toFun.map φ₂⟩ :=
        CosieveElem.push_eq_of_dom T heq y₂.dom_eq
          ((f₁, T.toFun.map φ₁) : (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex)) u
      let yR : (tensorAssocRightReindexed T).Apex := ⟨y₂.apex, (X₂, y₁.apex), y₂.dom_eq⟩
      have hyR_dom : (tensorAssocRightReindexed T).dom.obj yR = ((X₂, Y₂), Z₂) :=
        Prod.ext (Prod.ext rfl (congrArg (fun p : C × C ↦ p.1) y₁.dom_eq))
          (congrArg (fun p : C × C ↦ p.2) y₁.dom_eq)
      have hpushR := CosieveElem.push_eq_of_dom (tensorAssocRightReindexed T) hdom hyR_dom
        (((f₁, f₂), f₃) : ((X₁', Y₁), Z₁) ⟶ ((X₂, Y₂), Z₂)) u
      have hliftR : (tensorAssocRightReindexed T).liftDomHom hdom hyR_dom
          (((f₁, f₂), f₃) : ((X₁', Y₁), Z₁) ⟶ ((X₂, Y₂), Z₂)) =
          ⟨φ₂, ((f₁, φ₁) : (X₁', s₁) ⟶ (X₂, y₁.apex)),
            CategoryTheory.IsHomLift.of_commsq T.dom
              (((𝟭 C).prod T.toFun).map ((f₁, φ₁) : (X₁', s₁) ⟶ (X₂, y₁.apex)))
              φ₂ heq y₂.dom_eq (by
                exact (congrArg (· ≫ eqToHom y₂.dom_eq) (T.map_liftDomHom heq y₂.dom_eq
                  ((f₁, T.toFun.map φ₁) :
                    (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex)))).trans
                  (comp_eqToHom_cancel heq _ y₂.dom_eq))⟩ :=
        (tensorAssocRightReindexed T).dom.map_injective
          (((tensorAssocRightReindexed T).map_liftDomHom hdom hyR_dom _).trans
            ((eqToHom_prod3_comp hdom h₁ hyR_dom y₁.dom_eq f₁ f₂ f₃).trans
              (congrArg (fun k : T.dom.obj s₁ ⟶ T.dom.obj y₁.apex ↦
                ((((f₁, k.1), k.2)) :
                  (((X₁' : C), (T.dom.obj s₁).1), (T.dom.obj s₁).2) ⟶
                    ((X₂, (T.dom.obj y₁.apex).1), (T.dom.obj y₁.apex).2)))
                (T.map_liftDomHom h₁ y₁.dom_eq ((f₂, f₃) : (Y₁, Z₁) ⟶ (Y₂, Z₂))).symm)))
      have hmk := assocRightProf.mk_eq_of_map (P := T.toProfunctor)
        (X := X₂) (Y := Y₂) (Z := Z₂) (W := W) (T.toFun.map φ₁)
        (⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩ : CosieveElem T (Y₂, Z₂) (T.toFun.obj y₁.apex))
        (CosieveElem.push T ((f₁, 𝟙 (T.toFun.obj s₁)) :
          (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj s₁)) ⟨s₂, heq, u⟩)
      have hmap1 : (T.toProfunctor.obj (Y₂, Z₂)).map (T.toFun.map φ₁).op
          (⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩ : CosieveElem T (Y₂, Z₂) (T.toFun.obj y₁.apex)) = y₁ := by
        refine Eq.trans ?_ hy₁.symm
        apply CosieveElem.ext
        change (T.toFun.map φ₁ ≫ 𝟙 _) ≫ eqToHom rfl = 𝟙 _ ≫ T.toFun.map φ₁; simp
      have hmap2 : (T.toProfunctor.map ((𝟙 X₂, T.toFun.map φ₁) :
            (X₂, T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex))).app (op W)
          (CosieveElem.push T ((f₁, 𝟙 (T.toFun.obj s₁)) :
            (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj s₁)) ⟨s₂, heq, u⟩) = y₂ := by
        have hcomp : CategoryStruct.comp (X := ((X₁' : C), T.toFun.obj s₁))
            (Y := (X₂, T.toFun.obj s₁)) (Z := (X₂, T.toFun.obj y₁.apex))
            ((f₁, 𝟙 (T.toFun.obj s₁)) : ((X₁' : C), T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj s₁))
            ((𝟙 X₂, T.toFun.map φ₁) : (X₂, T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex)) =
            ((f₁, T.toFun.map φ₁) : ((X₁' : C), T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex)) :=
          Prod.ext (Category.comp_id _) (Category.id_comp _)
        exact (CosieveElem.push_comp T
          ((f₁, 𝟙 (T.toFun.obj s₁)) : ((X₁' : C), T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj s₁))
          ((𝟙 X₂, T.toFun.map φ₁) : (X₂, T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj y₁.apex))
          (⟨s₂, heq, u⟩ : CosieveElem T ((X₁' : C), T.toFun.obj s₁) W)).symm.trans
          (congrArg (fun k ↦ CosieveElem.push T k
            (⟨s₂, heq, u⟩ : CosieveElem T ((X₁' : C), T.toFun.obj s₁) W)) hcomp)
      have hpushR' : CosieveElem.push (tensorAssocRightReindexed T)
          (((f₁, f₂), f₃) : ((X₁', Y₁), Z₁) ⟶ ((X₂, Y₂), Z₂))
          ⟨⟨s₂, (X₁', s₁), heq⟩, hdom, u⟩ = ⟨yR, hyR_dom, u ≫ T.toFun.map φ₂⟩ :=
        hpushR.trans (congrArg
          (fun m ↦ (⟨yR, hyR_dom, u ≫ (tensorAssocRightReindexed T).toFun.map m⟩ :
            CosieveElem (tensorAssocRightReindexed T) ((X₂, Y₂), Z₂) W)) hliftR)
      let fwd (z : CosieveElem (tensorAssocRightReindexed T) ((X₂, Y₂), Z₂) W) :
          ((assocRightProf T.toProfunctor).obj (X₂, (Y₂, Z₂))).obj (op W) :=
        assocRightProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj z.apex.snd.2)
          ⟨z.apex.snd.2,
            Prod.ext (congrArg (fun p : (C × C) × C ↦ p.1.2) z.dom_eq)
              (congrArg (fun p : (C × C) × C ↦ p.2) z.dom_eq), 𝟙 _⟩
          ⟨z.apex.fst, z.apex.eq.trans
            (Prod.ext (congrArg (fun p : (C × C) × C ↦ p.1.1) z.dom_eq) rfl), z.hom⟩
      exact (congrArg fwd hpushR').trans <|
        (congrArg (assocRightProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj y₁.apex)
          ⟨y₁.apex, y₁.dom_eq, 𝟙 _⟩) (hy₂.symm.trans hmap2.symm)).trans <|
        hmk.symm.trans
          (congrArg (fun a ↦ assocRightProf.mk T.toProfunctor X₂ Y₂ Z₂ W (T.toFun.obj s₁) a
            (CosieveElem.push T ((f₁, 𝟙 (T.toFun.obj s₁)) :
              (X₁', T.toFun.obj s₁) ⟶ (X₂, T.toFun.obj s₁)) ⟨s₂, heq, u⟩)) hmap1))

/-- Natural isomorphism identifying `(tensorLeftUnit T I).toProfunctor` with
`leftUnitorProf T.toProfunctor (uliftYoneda.obj I)` for any cosieve partial tensor `T`. -/
noncomputable def tensorLeftUnitToProfunctorIso (T : PartialFunctor.{u, v} (C × C) C)
    [T.IsCosieve] (I : C) :
    (tensorLeftUnit T I).toProfunctor ≅ leftUnitorProf T.toProfunctor (uliftYoneda.{u}.obj I) :=
  NatIso.ofComponents
    (fun Y ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦
        { hom := TypeCat.ofHom fun x ↦
            leftUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) Y W I (ULift.up (𝟙 I))
              ⟨x.apex.fst, x.apex.eq.trans (Prod.ext rfl x.dom_eq), x.hom⟩
          inv := TypeCat.ofHom <| leftUnitorProf.desc
            (fun A j p ↦
              let q := CosieveElem.push T ((j.down, 𝟙 Y) : (A, Y) ⟶ (I, Y)) p
              ⟨⟨q.apex, Y, q.dom_eq⟩, rfl, q.hom⟩)
            (fun {A A'} g j p ↦ by
              have hcomp : ((g ≫ j.down, 𝟙 Y) : (A, Y) ⟶ (I, Y)) =
                  CategoryStruct.comp (X := (A, Y)) (Y := (A', Y)) (Z := (I, Y))
                    ((g, 𝟙 Y) : (A, Y) ⟶ (A', Y)) ((j.down, 𝟙 Y) : (A', Y) ⟶ (I, Y)) :=
                Prod.ext rfl (Category.id_comp (𝟙 Y)).symm
              have hq : CosieveElem.push T ((g ≫ j.down, 𝟙 Y) : (A, Y) ⟶ (I, Y)) p =
                  CosieveElem.push T ((j.down, 𝟙 Y) : (A', Y) ⟶ (I, Y))
                    (CosieveElem.push T ((g, 𝟙 Y) : (A, Y) ⟶ (A', Y)) p) :=
                (congrArg (fun k ↦ CosieveElem.push T k (p : CosieveElem T (A, Y) W))
                  hcomp).trans (CosieveElem.push_comp T ((g, 𝟙 Y) : (A, Y) ⟶ (A', Y))
                    ((j.down, 𝟙 Y) : (A', Y) ⟶ (I, Y)) (p : CosieveElem T (A, Y) W))
              exact congrArg (fun q : CosieveElem T (I, Y) W ↦
                (⟨⟨q.apex, Y, q.dom_eq⟩, rfl, q.hom⟩ :
                  CosieveElem (tensorLeftUnit T I) Y W)) hq)
          hom_inv_id := by
            ext x; rcases x with ⟨⟨s, Y', heq⟩, hdom, u⟩; subst hdom
            apply CosieveElem.ext
            have hpush : CosieveElem.push T ((𝟙 I, 𝟙 Y') : (I, Y') ⟶ (I, Y')) ⟨s, heq, u⟩ =
                ⟨s, heq, u⟩ := CosieveElem.push_id T _
            change (CosieveElem.push T ((𝟙 I, 𝟙 Y') : (I, Y') ⟶ (I, Y')) ⟨s, heq, u⟩).hom ≫
              eqToHom _ = u
            exact cosieveElem_hom_eq_of_eq hpush
          inv_hom_id := by
            ext z; refine leftUnitorProf.inductionOn z fun A ⟨j⟩ p ↦ ?_
            have hmk := leftUnitorProf.mk_eq_of_map (P := T.toProfunctor)
              (J := uliftYoneda.{u}.obj I) (Y := Y) (W := W) j (ULift.up (𝟙 I)) p
            have h1 : (uliftYoneda.{u}.obj I).map j.op (ULift.up (𝟙 I)) = ULift.up j :=
              ULift.ext (Category.comp_id j)
            rw [h1] at hmk
            exact hmk.symm })
      (fun {W₁ W₂} k ↦ by ext x; rfl))
    (fun {Y₁ Y₂} g ↦ by
      ext ⟨W⟩ x; rcases x with ⟨⟨s, Y₁', heq⟩, hdom, u⟩; subst hdom
      let y := CosieveElem.push T ((𝟙 I, g) : (I, Y₁') ⟶ (I, Y₂)) ⟨s, heq, u⟩
      let φ : s ⟶ y.apex := T.liftDomHom heq y.dom_eq ((𝟙 I, g) : (I, Y₁') ⟶ (I, Y₂))
      have hy : y = ⟨y.apex, y.dom_eq, u ≫ T.toFun.map φ⟩ :=
        CosieveElem.push_eq_of_dom T heq y.dom_eq ((𝟙 I, g) : (I, Y₁') ⟶ (I, Y₂)) u
      let yL : (tensorLeftUnit T I).Apex := ⟨y.apex, Y₂, y.dom_eq⟩
      have hpushL := CosieveElem.push_eq_of_dom (tensorLeftUnit T I) rfl rfl g u (y := yL)
      have hliftL : (tensorLeftUnit T I).liftDomHom (x := ⟨s, Y₁', heq⟩) (y := yL) rfl rfl g =
          ⟨φ, g, CategoryTheory.IsHomLift.of_commsq T.dom ((leftUnitFunctor I).map g)
            φ heq y.dom_eq (by
              exact (congrArg (· ≫ eqToHom y.dom_eq) (T.map_liftDomHom heq y.dom_eq
                ((𝟙 I, g) : (I, Y₁') ⟶ (I, Y₂)))).trans
                (comp_eqToHom_cancel heq _ y.dom_eq))⟩ :=
        (tensorLeftUnit T I).dom.map_injective
          (((tensorLeftUnit T I).map_liftDomHom (x := ⟨s, Y₁', heq⟩) (y := yL) rfl rfl g).trans
            (by
              rw [eqToHom_refl, eqToHom_refl]
              exact (Category.id_comp _).trans (Category.comp_id (g : (Y₁' : C) ⟶ Y₂))))
      have hpushL' : CosieveElem.push (tensorLeftUnit T I) g ⟨⟨s, Y₁', heq⟩, rfl, u⟩ =
          ⟨yL, rfl, u ≫ T.toFun.map φ⟩ :=
        hpushL.trans (congrArg (fun m ↦
          (⟨yL, rfl, u ≫ (tensorLeftUnit T I).toFun.map m⟩ :
            CosieveElem (tensorLeftUnit T I) Y₂ W)) hliftL)
      let fwd (z : CosieveElem (tensorLeftUnit T I) Y₂ W) :
          ((leftUnitorProf T.toProfunctor (uliftYoneda.{u}.obj I)).obj Y₂).obj (op W) :=
        leftUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) Y₂ W I (ULift.up (𝟙 I))
          ⟨z.apex.fst, z.apex.eq.trans (Prod.ext rfl z.dom_eq), z.hom⟩
      exact (congrArg fwd hpushL').trans
        (congrArg (leftUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) Y₂ W I
          (ULift.up (𝟙 I))) hy.symm))

/-- Natural isomorphism identifying `(tensorRightUnit T I).toProfunctor` with
`rightUnitorProf T.toProfunctor (uliftYoneda.obj I)` for any cosieve partial tensor `T`. -/
noncomputable def tensorRightUnitToProfunctorIso (T : PartialFunctor.{u, v} (C × C) C)
    [T.IsCosieve] (I : C) :
    (tensorRightUnit T I).toProfunctor ≅ rightUnitorProf T.toProfunctor (uliftYoneda.{u}.obj I) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦
        { hom := TypeCat.ofHom fun x ↦
            rightUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) X W I (ULift.up (𝟙 I))
              ⟨x.apex.fst, x.apex.eq.trans (Prod.ext x.dom_eq rfl), x.hom⟩
          inv := TypeCat.ofHom <| rightUnitorProf.desc
            (fun A j p ↦
              let q := CosieveElem.push T ((𝟙 X, j.down) : (X, A) ⟶ (X, I)) p
              ⟨⟨q.apex, X, q.dom_eq⟩, rfl, q.hom⟩)
            (fun {A A'} g j p ↦ by
              have hcomp : ((𝟙 X, g ≫ j.down) : (X, A) ⟶ (X, I)) =
                  CategoryStruct.comp (X := (X, A)) (Y := (X, A')) (Z := (X, I))
                    ((𝟙 X, g) : (X, A) ⟶ (X, A')) ((𝟙 X, j.down) : (X, A') ⟶ (X, I)) :=
                Prod.ext (Category.id_comp (𝟙 X)).symm rfl
              have hq : CosieveElem.push T ((𝟙 X, g ≫ j.down) : (X, A) ⟶ (X, I)) p =
                  CosieveElem.push T ((𝟙 X, j.down) : (X, A') ⟶ (X, I))
                    (CosieveElem.push T ((𝟙 X, g) : (X, A) ⟶ (X, A')) p) :=
                (congrArg (fun k ↦ CosieveElem.push T k (p : CosieveElem T (X, A) W))
                  hcomp).trans (CosieveElem.push_comp T ((𝟙 X, g) : (X, A) ⟶ (X, A'))
                    ((𝟙 X, j.down) : (X, A') ⟶ (X, I)) (p : CosieveElem T (X, A) W))
              exact congrArg (fun q : CosieveElem T (X, I) W ↦
                (⟨⟨q.apex, X, q.dom_eq⟩, rfl, q.hom⟩ :
                  CosieveElem (tensorRightUnit T I) X W)) hq)
          hom_inv_id := by
            ext x; rcases x with ⟨⟨s, X', heq⟩, hdom, u⟩; subst hdom
            apply CosieveElem.ext
            have hpush : CosieveElem.push T ((𝟙 X', 𝟙 I) : (X', I) ⟶ (X', I)) ⟨s, heq, u⟩ =
                ⟨s, heq, u⟩ := CosieveElem.push_id T _
            change (CosieveElem.push T ((𝟙 X', 𝟙 I) : (X', I) ⟶ (X', I)) ⟨s, heq, u⟩).hom ≫
              eqToHom _ = u
            exact cosieveElem_hom_eq_of_eq hpush
          inv_hom_id := by
            ext z; refine rightUnitorProf.inductionOn z fun A ⟨j⟩ p ↦ ?_
            have hmk := rightUnitorProf.mk_eq_of_map (P := T.toProfunctor)
              (J := uliftYoneda.{u}.obj I) (X := X) (W := W) j (ULift.up (𝟙 I)) p
            have h1 : (uliftYoneda.{u}.obj I).map j.op (ULift.up (𝟙 I)) = ULift.up j :=
              ULift.ext (Category.comp_id j)
            rw [h1] at hmk
            exact hmk.symm })
      (fun {W₁ W₂} k ↦ by ext x; rfl))
    (fun {X₁ X₂} f ↦ by
      ext ⟨W⟩ x; rcases x with ⟨⟨s, X₁', heq⟩, hdom, u⟩; subst hdom
      let y := CosieveElem.push T ((f, 𝟙 I) : (X₁', I) ⟶ (X₂, I)) ⟨s, heq, u⟩
      let φ : s ⟶ y.apex := T.liftDomHom heq y.dom_eq ((f, 𝟙 I) : (X₁', I) ⟶ (X₂, I))
      have hy : y = ⟨y.apex, y.dom_eq, u ≫ T.toFun.map φ⟩ :=
        CosieveElem.push_eq_of_dom T heq y.dom_eq ((f, 𝟙 I) : (X₁', I) ⟶ (X₂, I)) u
      let yR : (tensorRightUnit T I).Apex := ⟨y.apex, X₂, y.dom_eq⟩
      have hpushR := CosieveElem.push_eq_of_dom (tensorRightUnit T I) rfl rfl f u (y := yR)
      have hliftR : (tensorRightUnit T I).liftDomHom (x := ⟨s, X₁', heq⟩) (y := yR) rfl rfl f =
          ⟨φ, f, CategoryTheory.IsHomLift.of_commsq T.dom ((rightUnitFunctor I).map f)
            φ heq y.dom_eq (by
              exact (congrArg (· ≫ eqToHom y.dom_eq) (T.map_liftDomHom heq y.dom_eq
                ((f, 𝟙 I) : (X₁', I) ⟶ (X₂, I)))).trans
                (comp_eqToHom_cancel heq _ y.dom_eq))⟩ :=
        (tensorRightUnit T I).dom.map_injective
          (((tensorRightUnit T I).map_liftDomHom (x := ⟨s, X₁', heq⟩) (y := yR) rfl rfl f).trans
            (by
              rw [eqToHom_refl, eqToHom_refl]
              exact (Category.id_comp _).trans (Category.comp_id (f : (X₁' : C) ⟶ X₂))))
      have hpushR' : CosieveElem.push (tensorRightUnit T I) f ⟨⟨s, X₁', heq⟩, rfl, u⟩ =
          ⟨yR, rfl, u ≫ T.toFun.map φ⟩ :=
        hpushR.trans (congrArg (fun m ↦
          (⟨yR, rfl, u ≫ (tensorRightUnit T I).toFun.map m⟩ :
            CosieveElem (tensorRightUnit T I) X₂ W)) hliftR)
      let fwd (z : CosieveElem (tensorRightUnit T I) X₂ W) :
          ((rightUnitorProf T.toProfunctor (uliftYoneda.{u}.obj I)).obj X₂).obj (op W) :=
        rightUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) X₂ W I (ULift.up (𝟙 I))
          ⟨z.apex.fst, z.apex.eq.trans (Prod.ext z.dom_eq rfl), z.hom⟩
      exact (congrArg fwd hpushR').trans
        (congrArg (rightUnitorProf.mk T.toProfunctor (uliftYoneda.{u}.obj I) X₂ W I
          (ULift.up (𝟙 I))) hy.symm))

end CoendCompatibility

/-- Natural isomorphism identifying `(PartialFunctor.id C).toProfunctor.ulift.{v}` with
`uliftYoneda.{max u v}`. -/
noncomputable def idToProfunctorUliftIso (C : Type u) [Category.{v} C] :
    (PartialFunctor.id C).toProfunctor.ulift.{v} ≅ uliftYoneda.{max u v} :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦
        { hom := TypeCat.ofHom fun x ↦ ULift.up.{max u v} (x.down.hom ≫ eqToHom x.down.dom_eq)
          inv := TypeCat.ofHom fun g ↦ ULift.up.{v} ⟨X, rfl, g.down⟩
          hom_inv_id := by
            ext ⟨⟨X', h, u⟩⟩; subst h; apply ULift.ext; apply CosieveElem.ext
            exact (Category.comp_id _).trans (Category.comp_id u)
          inv_hom_id := by
            ext ⟨g⟩; apply ULift.ext
            change g ≫ 𝟙 _ = g; simp })
      (fun {W₁ W₂} k ↦ by
        ext ⟨⟨X', h, u⟩⟩; subst h; apply ULift.ext
        exact (Category.comp_id _).trans (congrArg (k.unop ≫ ·) (Category.comp_id u)).symm))
    (fun {X₁ X₂} f ↦ by
      ext ⟨W⟩ ⟨⟨X₁', h, u⟩⟩; subst h; apply ULift.ext
      let X₂' : (PartialFunctor.id C).Apex := X₂
      have hpush := CosieveElem.push_eq_of_dom (PartialFunctor.id C) (x := X₁') (y := X₂')
        rfl rfl f u
      have hlift : (PartialFunctor.id C).liftDomHom (x := X₁') (y := X₂') rfl rfl f = f :=
        (PartialFunctor.id C).dom.map_injective
          (((PartialFunctor.id C).map_liftDomHom (x := X₁') (y := X₂') rfl rfl f).trans
            (by
              rw [eqToHom_refl, eqToHom_refl]
              exact (Category.id_comp _).trans (Category.comp_id (f : (X₁' : C) ⟶ X₂))))
      have hpush' : CosieveElem.push (PartialFunctor.id C) f ⟨X₁', rfl, u⟩ =
          ⟨X₂', rfl, u ≫ (PartialFunctor.id C).toFun.map f⟩ :=
        hpush.trans (congrArg (fun m ↦
          (⟨X₂', rfl, u ≫ (PartialFunctor.id C).toFun.map m⟩ :
            CosieveElem (PartialFunctor.id C) X₂ W)) hlift)
      let fwd (z : CosieveElem (PartialFunctor.id C) X₂ W) : W ⟶ X₂ :=
        z.hom ≫ eqToHom z.dom_eq
      exact (congrArg fwd hpush').trans
        ((Category.comp_id _).trans (congrArg (· ≫ f) (Category.comp_id u)).symm))

end PartialFunctor

/-! ### Section 2: From Cosieve Partially Monoidal Categories to Promonoidal Categories -/

namespace PartiallyMonoidalCategory

section ToPromonoidal

variable {C : Type u} [Category.{v} C] [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve]

private noncomputable def pmAssociator :
    assocLeftProf pm.tensor.toProfunctor ≅
      prod.associator C C C ⋙ assocRightProf pm.tensor.toProfunctor :=
  (PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).symm ≪≫
    PartialFunctor.profunctorIsoOfIso pm.associator ≪≫
    PartialFunctor.tensorAssocRightReindexedToProfunctorIso pm.tensor

private noncomputable def pmLeftUnitor :
    (leftUnitorProf pm.tensor.toProfunctor (uliftYoneda.{u}.obj pm.tensorUnit)).ulift.{v} ≅
      uliftYoneda.{max u v} :=
  PartialFunctor.profunctorUliftIso
      (PartialFunctor.tensorLeftUnitToProfunctorIso pm.tensor pm.tensorUnit).symm ≪≫
    PartialFunctor.profunctorUliftIso (PartialFunctor.profunctorIsoOfIso pm.leftUnitor) ≪≫
    PartialFunctor.idToProfunctorUliftIso C

private noncomputable def pmRightUnitor :
    (rightUnitorProf pm.tensor.toProfunctor (uliftYoneda.{u}.obj pm.tensorUnit)).ulift.{v} ≅
      uliftYoneda.{max u v} :=
  PartialFunctor.profunctorUliftIso
      (PartialFunctor.tensorRightUnitToProfunctorIso pm.tensor pm.tensorUnit).symm ≪≫
    PartialFunctor.profunctorUliftIso (PartialFunctor.profunctorIsoOfIso pm.rightUnitor) ≪≫
    PartialFunctor.idToProfunctorUliftIso C

private lemma pmAssociator_hom_mk {X Y Z W A : C}
    (p₁ : PartialFunctor.CosieveElem pm.tensor (X, Y) A)
    (p₂ : PartialFunctor.CosieveElem pm.tensor (A, Z) W) :
    let q₂ := PartialFunctor.CosieveElem.push pm.tensor
      ((p₁.hom, 𝟙 Z) : (A, Z) ⟶ (pm.tensor.toFun.obj p₁.apex, Z)) p₂
    let L : (PartialFunctor.tensorAssocLeft pm.tensor).Apex := ⟨q₂.apex, (p₁.apex, Z), q₂.dom_eq⟩
    let R := pm.associator.hom.obj L
    (((pmAssociator (C := C)).hom.app ((X, Y), Z)).app (op W))
        (assocLeftProf.mk pm.tensor.toProfunctor X Y Z W A p₁ p₂) =
      assocRightProf.mk pm.tensor.toProfunctor X Y Z W (pm.tensor.toFun.obj R.snd.2)
        ⟨R.snd.2, PartialFunctor.assoc_snd_snd_dom_of pm.associator L p₁.dom_eq, 𝟙 _⟩
        ⟨R.fst, PartialFunctor.assoc_fst_dom_of pm.associator L p₁.dom_eq,
          q₂.hom ≫ pm.associator.natIso.hom.app L⟩ := rfl

private lemma pmAssociator_hom_mk_id {X Y Z W : C} (s₁ s₂ : pm.tensor.Apex)
    (h₁ : pm.tensor.dom.obj s₁ = (X, Y))
    (h₂ : pm.tensor.dom.obj s₂ = (pm.tensor.toFun.obj s₁, Z)) (u : W ⟶ pm.tensor.toFun.obj s₂) :
    let L : (PartialFunctor.tensorAssocLeft pm.tensor).Apex := ⟨s₂, (s₁, Z), h₂⟩
    let R := pm.associator.hom.obj L
    (((pmAssociator (C := C)).hom.app ((X, Y), Z)).app (op W))
        (assocLeftProf.mk pm.tensor.toProfunctor X Y Z W (pm.tensor.toFun.obj s₁)
          ⟨s₁, h₁, 𝟙 _⟩ ⟨s₂, h₂, u⟩) =
      assocRightProf.mk pm.tensor.toProfunctor X Y Z W (pm.tensor.toFun.obj R.snd.2)
        ⟨R.snd.2, PartialFunctor.assoc_snd_snd_dom_of pm.associator L h₁, 𝟙 _⟩
        ⟨R.fst, PartialFunctor.assoc_fst_dom_of pm.associator L h₁,
          u ≫ pm.associator.natIso.hom.app L⟩ := by
  let L : (PartialFunctor.tensorAssocLeft pm.tensor).Apex := ⟨s₂, (s₁, Z), h₂⟩
  let x : PartialFunctor.CosieveElem (PartialFunctor.tensorAssocLeft pm.tensor) ((X, Y), Z) W :=
    ⟨L, Prod.ext h₁ rfl, u⟩
  have hcancel : ((PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).inv.app
      ((X, Y), Z)).app (op W)
      (((PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).hom.app
        ((X, Y), Z)).app (op W) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).hom_inv_id ((X, Y), Z)) (op W)) x
  change ((PartialFunctor.tensorAssocRightReindexedToProfunctorIso pm.tensor).hom.app
      ((X, Y), Z)).app (op W)
      (((PartialFunctor.profunctorIsoOfIso pm.associator).hom.app ((X, Y), Z)).app (op W)
        (((PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).inv.app
          ((X, Y), Z)).app (op W)
          (((PartialFunctor.tensorAssocLeftToProfunctorIso pm.tensor).hom.app
            ((X, Y), Z)).app (op W) x))) = _
  rw [hcancel]; rfl

private lemma pmLeftUnitor_hom_mk {Y W A : C} (j : ULift.{u} (A ⟶ pm.tensorUnit))
    (p : PartialFunctor.CosieveElem pm.tensor (A, Y) W) :
    let q := PartialFunctor.CosieveElem.push pm.tensor
      ((j.down, 𝟙 Y) : (A, Y) ⟶ (pm.tensorUnit, Y)) p
    let L : (PartialFunctor.tensorLeftUnit pm.tensor pm.tensorUnit).Apex := ⟨q.apex, Y, q.dom_eq⟩
    ((((pmLeftUnitor (C := C)).hom.app Y).app (op W))
      (ULift.up.{v} (leftUnitorProf.mk pm.tensor.toProfunctor
        (uliftYoneda.{u}.obj pm.tensorUnit) Y W A j p))).down =
      q.hom ≫ pm.leftUnitor.natIso.hom.app L ≫
        eqToHom (Functor.congr_obj pm.leftUnitor.hdom_hom L) := by
  intro q L
  exact Category.assoc _ _ _

private lemma pmRightUnitor_hom_mk {X W A : C} (j : ULift.{u} (A ⟶ pm.tensorUnit))
    (p : PartialFunctor.CosieveElem pm.tensor (X, A) W) :
    let q := PartialFunctor.CosieveElem.push pm.tensor
      ((𝟙 X, j.down) : (X, A) ⟶ (X, pm.tensorUnit)) p
    let L : (PartialFunctor.tensorRightUnit pm.tensor pm.tensorUnit).Apex := ⟨q.apex, X, q.dom_eq⟩
    ((((pmRightUnitor (C := C)).hom.app X).app (op W))
      (ULift.up.{v} (rightUnitorProf.mk pm.tensor.toProfunctor
        (uliftYoneda.{u}.obj pm.tensorUnit) X W A j p))).down =
      q.hom ≫ pm.rightUnitor.natIso.hom.app L ≫
        eqToHom (Functor.congr_obj pm.rightUnitor.hdom_hom L) := by
  intro q L
  exact Category.assoc _ _ _

private lemma pmLeftUnitor_hom_mk_id {Y W : C} (s : pm.tensor.Apex)
    (h : pm.tensor.dom.obj s = (pm.tensorUnit, Y)) (u : W ⟶ pm.tensor.toFun.obj s) :
    let L : (PartialFunctor.tensorLeftUnit pm.tensor pm.tensorUnit).Apex := ⟨s, Y, h⟩
    ((((pmLeftUnitor (C := C)).hom.app Y).app (op W))
      (ULift.up.{v} (leftUnitorProf.mk pm.tensor.toProfunctor
        (uliftYoneda.{u}.obj pm.tensorUnit) Y W pm.tensorUnit (ULift.up (𝟙 _)) ⟨s, h, u⟩))).down =
      u ≫ pm.leftUnitor.natIso.hom.app L ≫
        eqToHom (Functor.congr_obj pm.leftUnitor.hdom_hom L) := by
  let L : (PartialFunctor.tensorLeftUnit pm.tensor pm.tensorUnit).Apex := ⟨s, Y, h⟩
  let x : PartialFunctor.CosieveElem (PartialFunctor.tensorLeftUnit pm.tensor pm.tensorUnit) Y W :=
    ⟨L, rfl, u⟩
  have hcancel : ((PartialFunctor.tensorLeftUnitToProfunctorIso pm.tensor pm.tensorUnit).inv.app
      Y).app (op W)
      (((PartialFunctor.tensorLeftUnitToProfunctorIso pm.tensor pm.tensorUnit).hom.app
        Y).app (op W) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (PartialFunctor.tensorLeftUnitToProfunctorIso pm.tensor pm.tensorUnit).hom_inv_id Y)
      (op W)) x
  let fwd (y : PartialFunctor.CosieveElem
      (PartialFunctor.tensorLeftUnit pm.tensor pm.tensorUnit) Y W) : W ⟶ Y :=
    (((PartialFunctor.profunctorIsoOfIso pm.leftUnitor).hom.app Y).app (op W) y).hom ≫
      eqToHom (((PartialFunctor.profunctorIsoOfIso pm.leftUnitor).hom.app Y).app (op W) y).dom_eq
  exact (congrArg fwd hcancel).trans (Category.assoc _ _ _)

private lemma pmPentagon (X₁ X₂ X₃ X₄ W A B : C)
    (p₁ : (pm.tensor.toProfunctor.obj (X₁, X₂)).obj (op A))
    (p₂ : (pm.tensor.toProfunctor.obj (A, X₃)).obj (op B))
    (p₃ : (pm.tensor.toProfunctor.obj (B, X₄)).obj (op W)) :
    pentagonLeftStep pm.tensor.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W B
      ((((pmAssociator (C := C)).hom.app ((X₁, X₂), X₃)).app (op B))
        (assocLeftProf.mk pm.tensor.toProfunctor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
    pentagonRightStep pm.tensor.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W A p₁
      ((((pmAssociator (C := C)).hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk pm.tensor.toProfunctor A X₃ X₄ W B p₂ p₃)) := by
  let T := pm.tensor
  let s₁₂ := p₁.apex; let h₁₂ : T.dom.obj s₁₂ = (X₁, X₂) := p₁.dom_eq
  let f₁ : A ⟶ T.toFun.obj s₁₂ := p₁.hom
  let q₂ := PartialFunctor.CosieveElem.push T
    ((f₁, 𝟙 X₃) : (A, X₃) ⟶ (T.toFun.obj s₁₂, X₃)) p₂
  let s₁₂_₃ := q₂.apex; let h₁₂_₃ : T.dom.obj s₁₂_₃ = (T.toFun.obj s₁₂, X₃) := q₂.dom_eq
  let f₂ : B ⟶ T.toFun.obj s₁₂_₃ := q₂.hom
  let q₃ := PartialFunctor.CosieveElem.push T
    ((f₂, 𝟙 X₄) : (B, X₄) ⟶ (T.toFun.obj s₁₂_₃, X₄)) p₃
  let s₁₂₃_₄ := q₃.apex; let h₁₂₃_₄ : T.dom.obj s₁₂₃_₄ = (T.toFun.obj s₁₂_₃, X₄) := q₃.dom_eq
  let f₃ : W ⟶ T.toFun.obj s₁₂₃_₄ := q₃.hom
  let L₁ : (PartialFunctor.tensorAssocLeft T).Apex := ⟨s₁₂_₃, (s₁₂, X₃), h₁₂_₃⟩
  let R₁ := pm.associator.hom.obj L₁
  let α₁ : T.toFun.obj s₁₂_₃ ⟶ T.toFun.obj R₁.fst := pm.associator.natIso.hom.app L₁
  have hR₁_dom : T.dom.obj R₁.snd.2 = (X₂, X₃) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator L₁ h₁₂
  have hR₁_fst : T.dom.obj R₁.fst = (X₁, T.toFun.obj R₁.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator L₁ h₁₂
  let q_R1_4 := PartialFunctor.CosieveElem.push T
    ((α₁, 𝟙 X₄) : (T.toFun.obj s₁₂_₃, X₄) ⟶ (T.toFun.obj R₁.fst, X₄)) q₃
  let s_R1_4 := q_R1_4.apex
  let h_R1_4 : T.dom.obj s_R1_4 = (T.toFun.obj R₁.fst, X₄) := q_R1_4.dom_eq
  have hqR14_eq : PartialFunctor.CosieveElem.push T
      ((f₂ ≫ α₁, 𝟙 X₄) : (B, X₄) ⟶ (T.toFun.obj R₁.fst, X₄)) p₃ = q_R1_4 := by
    have hcomp : ((f₂ ≫ α₁, 𝟙 X₄) : (B, X₄) ⟶ (T.toFun.obj R₁.fst, X₄)) =
        CategoryStruct.comp (X := (B, X₄)) (Y := (T.toFun.obj s₁₂_₃, X₄))
          (Z := (T.toFun.obj R₁.fst, X₄))
          ((f₂, 𝟙 X₄) : (B, X₄) ⟶ (T.toFun.obj s₁₂_₃, X₄))
          ((α₁, 𝟙 X₄) : (T.toFun.obj s₁₂_₃, X₄) ⟶ (T.toFun.obj R₁.fst, X₄)) :=
      Prod.ext rfl (Category.id_comp (𝟙 X₄)).symm
    exact (congrArg (fun k ↦ PartialFunctor.CosieveElem.push T k
      (p₃ : PartialFunctor.CosieveElem T (B, X₄) W)) hcomp).trans
      (PartialFunctor.CosieveElem.push_comp T
        ((f₂, 𝟙 X₄) : (B, X₄) ⟶ (T.toFun.obj s₁₂_₃, X₄))
        ((α₁, 𝟙 X₄) : (T.toFun.obj s₁₂_₃, X₄) ⟶ (T.toFun.obj R₁.fst, X₄))
        (p₃ : PartialFunctor.CosieveElem T (B, X₄) W))
  have hqR14_hom : q_R1_4.hom = f₃ ≫ T.toFun.map (T.liftDomHom h₁₂₃_₄ h_R1_4 (α₁, 𝟙 X₄)) := by
    have h := PartialFunctor.CosieveElem.push_eq_of_dom T h₁₂₃_₄ h_R1_4
      ((α₁, 𝟙 X₄) : (T.toFun.obj s₁₂_₃, X₄) ⟶ (T.toFun.obj R₁.fst, X₄)) f₃
    simpa [q_R1_4] using PartialFunctor.cosieveElem_hom_eq_of_eq h
  let L₂ : (PartialFunctor.tensorAssocLeft T).Apex := ⟨s_R1_4, (R₁.fst, X₄), h_R1_4⟩
  let R₂ := pm.associator.hom.obj L₂
  let α₂ : T.toFun.obj s_R1_4 ⟶ T.toFun.obj R₂.fst := pm.associator.natIso.hom.app L₂
  have hR₂_snd : T.dom.obj R₂.snd.2 = (T.toFun.obj R₁.snd.2, X₄) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator L₂ hR₁_fst
  have hR₂_fst : T.dom.obj R₂.fst = (X₁, T.toFun.obj R₂.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator L₂ hR₁_fst
  let L₃ : (PartialFunctor.tensorAssocLeft T).Apex := ⟨R₂.snd.2, (R₁.snd.2, X₄), hR₂_snd⟩
  let R₃ := pm.associator.hom.obj L₃
  let α₃ : T.toFun.obj R₂.snd.2 ⟶ T.toFun.obj R₃.fst := pm.associator.natIso.hom.app L₃
  have hR₃_dom : T.dom.obj R₃.snd.2 = (X₃, X₄) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator L₃ hR₁_dom
  have hR₃_fst : T.dom.obj R₃.fst = (X₂, T.toFun.obj R₃.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator L₃ hR₁_dom
  -- Evaluate LHS
  have hL_assoc2 : (((pmAssociator (C := C)).hom.app ((X₁, T.toFun.obj R₁.snd.2), X₄)).app (op W))
      (assocLeftProf.mk T.toProfunctor X₁ (T.toFun.obj R₁.snd.2) X₄ W B
        (⟨R₁.fst, hR₁_fst, f₂ ≫ α₁⟩ : PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₁.snd.2) B)
        p₃) =
      assocRightProf.mk T.toProfunctor X₁ (T.toFun.obj R₁.snd.2) X₄ W (T.toFun.obj R₂.snd.2)
        (⟨R₂.snd.2, hR₂_snd, 𝟙 _⟩ :
          PartialFunctor.CosieveElem T (T.toFun.obj R₁.snd.2, X₄) (T.toFun.obj R₂.snd.2))
        (⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩ :
          PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₂.snd.2) W) := by
    let mkR2 (q : PartialFunctor.CosieveElem T (T.toFun.obj R₁.fst, X₄) W) :
        ((assocRightProf T.toProfunctor).obj (X₁, (T.toFun.obj R₁.snd.2, X₄))).obj (op W) :=
      let L : (PartialFunctor.tensorAssocLeft T).Apex := ⟨q.apex, (R₁.fst, X₄), q.dom_eq⟩
      let R := pm.associator.hom.obj L
      assocRightProf.mk T.toProfunctor X₁ (T.toFun.obj R₁.snd.2) X₄ W (T.toFun.obj R.snd.2)
        ⟨R.snd.2, PartialFunctor.assoc_snd_snd_dom_of pm.associator L hR₁_fst, 𝟙 _⟩
        ⟨R.fst, PartialFunctor.assoc_fst_dom_of pm.associator L hR₁_fst,
          q.hom ≫ pm.associator.natIso.hom.app L⟩
    exact (pmAssociator_hom_mk
      (⟨R₁.fst, hR₁_fst, f₂ ≫ α₁⟩ : PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₁.snd.2) B)
      p₃).trans (congrArg mkR2 hqR14_eq)
  have hL : pentagonLeftStep T.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W B
      ((((pmAssociator (C := C)).hom.app ((X₁, X₂), X₃)).app (op B))
        (assocLeftProf.mk T.toProfunctor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      TripleAssocRight.mk T.toProfunctor X₁ X₂ X₃ X₄ W (T.toFun.obj R₃.snd.2) (T.toFun.obj R₂.snd.2)
        ⟨R₃.snd.2, hR₃_dom, 𝟙 _⟩ ⟨R₃.fst, hR₃_fst, α₃⟩
        ⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩ := by
    refine (congrArg (fun z ↦ pentagonLeftStep T.toProfunctor (pmAssociator (C := C))
      X₁ X₂ X₃ X₄ W B z p₃) (pmAssociator_hom_mk p₁ p₂)).trans ?_
    refine (assocRightProf.desc_mk (P := T.toProfunctor) _ _ _).trans ?_
    refine (congrArg (assocRightProf.desc (P := T.toProfunctor) _ _) hL_assoc2).trans ?_
    refine (assocRightProf.desc_mk (P := T.toProfunctor) _ _ _).trans ?_
    refine (congrArg (TripleAssocRight.ofInner T.toProfunctor X₁ X₂ X₃ X₄ W (T.toFun.obj R₂.snd.2)
      (⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩ :
        PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₂.snd.2) W))
      (pmAssociator_hom_mk_id R₁.snd.2 R₂.snd.2 hR₁_dom hR₂_snd (𝟙 _))).trans ?_
    refine (assocRightProf.desc_mk (P := T.toProfunctor) _ _ _).trans ?_
    exact congrArg (fun k ↦ TripleAssocRight.mk T.toProfunctor X₁ X₂ X₃ X₄ W
      (T.toFun.obj R₃.snd.2) (T.toFun.obj R₂.snd.2) ⟨R₃.snd.2, hR₃_dom, 𝟙 _⟩
      ⟨R₃.fst, hR₃_fst, k⟩ ⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩) (Category.id_comp α₃)
  -- Reduce RHS along f₁ via naturality of pmAssociator
  have hR_shift : pentagonRightStep T.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W A p₁
      ((((pmAssociator (C := C)).hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk T.toProfunctor A X₃ X₄ W B p₂ p₃)) =
      pentagonRightStep T.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W (T.toFun.obj s₁₂)
        ⟨s₁₂, h₁₂, 𝟙 _⟩
        ((((pmAssociator (C := C)).hom.app ((T.toFun.obj s₁₂, X₃), X₄)).app (op W))
          (assocLeftProf.mk T.toProfunctor (T.toFun.obj s₁₂) X₃ X₄ W B q₂ p₃)) := by
    have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pmAssociator (C := C)).hom.naturality
        (((f₁, 𝟙 X₃), 𝟙 X₄) : ((A, X₃), X₄) ⟶ ((T.toFun.obj s₁₂, X₃), X₄))) (op W))
      (assocLeftProf.mk T.toProfunctor A X₃ X₄ W B p₂ p₃)
    dsimp only [T] at hnat
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
      Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
    change (((pmAssociator (C := C)).hom.app ((pm.tensor.toFun.obj s₁₂, X₃), X₄)).app (op W))
        (assocLeftProf.mk pm.tensor.toProfunctor (pm.tensor.toFun.obj s₁₂) X₃ X₄ W B
          ((pm.tensor.toProfunctor.map (f₁, 𝟙 X₃)).app (op B) p₂)
          ((pm.tensor.toProfunctor.map (𝟙 B, 𝟙 X₄)).app (op W) p₃)) = _ at hnat
    have hpid : (pm.tensor.toProfunctor.map ((𝟙 B, 𝟙 X₄) : (B, X₄) ⟶ (B, X₄))).app (op W) p₃ = p₃ :=
      PartialFunctor.CosieveElem.push_id pm.tensor p₃
    rw [hpid] at hnat
    refine Eq.trans ?_ (congrArg (pentagonRightStep T.toProfunctor (pmAssociator (C := C))
      X₁ X₂ X₃ X₄ W (T.toFun.obj s₁₂) ⟨s₁₂, h₁₂, 𝟙 _⟩) hnat.symm)
    refine assocRightProf.inductionOn
      ((((pmAssociator (C := C)).hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk T.toProfunctor A X₃ X₄ W B p₂ p₃)) fun D s₁ s₂ ↦ ?_
    have hsid : (T.toProfunctor.map ((𝟙 X₃, 𝟙 X₄) : (X₃, X₄) ⟶ (X₃, X₄))).app (op D) s₁ = s₁ :=
      PartialFunctor.CosieveElem.push_id T s₁
    have hmk := assocLeftProf.mk_eq_of_map (P := T.toProfunctor)
      (X := X₁) (Y := X₂) (Z := D) (W := W) f₁
      (⟨s₁₂, h₁₂, 𝟙 _⟩ : PartialFunctor.CosieveElem T (X₁, X₂) (T.toFun.obj s₁₂)) s₂
    have hp1 : (T.toProfunctor.obj (X₁, X₂)).map f₁.op
        (⟨s₁₂, h₁₂, 𝟙 _⟩ : PartialFunctor.CosieveElem T (X₁, X₂) (T.toFun.obj s₁₂)) = p₁ := by
      apply PartialFunctor.CosieveElem.ext
      change (f₁ ≫ 𝟙 _) ≫ eqToHom rfl = f₁; simp
    rw [hp1] at hmk
    let F (a : (T.toProfunctor.obj (X₃, X₄)).obj (op D))
        (b : ((assocLeftProf T.toProfunctor).obj ((X₁, X₂), D)).obj (op W)) :
        TripleAssocRight T.toProfunctor X₁ X₂ X₃ X₄ W :=
      assocRightProf.desc
        (fun E u₁ u₂ ↦ TripleAssocRight.mk T.toProfunctor X₁ X₂ X₃ X₄ W D E a u₁ u₂)
        (fun {E E'} g u₁ u₂ ↦ by
          have h := TripleAssocRight.mk_eq_of_map (P := T.toProfunctor)
            (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (W := W) (𝟙 D) g a u₁ u₂
          have ha : (T.toProfunctor.obj (X₃, X₄)).map (𝟙 D).op a = a :=
            ConcreteCategory.congr_hom ((T.toProfunctor.obj (X₃, X₄)).map_id _) a
          have hu : (T.toProfunctor.map ((𝟙 X₂, 𝟙 D) : (X₂, D) ⟶ (X₂, D))).app (op E') u₁ = u₁ :=
            PartialFunctor.CosieveElem.push_id T u₁
          rw [ha, hu] at h; exact h)
        ((((pmAssociator (C := C)).hom.app ((X₁, X₂), D)).app (op W)) b)
    exact congrArg₂ F hsid.symm hmk
  let M₁ : (PartialFunctor.tensorAssocLeft T).Apex := ⟨s₁₂₃_₄, (s₁₂_₃, X₄), h₁₂₃_₄⟩
  let N₁ := pm.associator.hom.obj M₁
  let β₁ : T.toFun.obj s₁₂₃_₄ ⟶ T.toFun.obj N₁.fst := pm.associator.natIso.hom.app M₁
  have hN₁_dom : T.dom.obj N₁.snd.2 = (X₃, X₄) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator M₁ h₁₂_₃
  have hN₁_eq : T.dom.obj N₁.fst = (T.toFun.obj s₁₂, T.toFun.obj N₁.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator M₁ h₁₂_₃
  let M₂ : (PartialFunctor.tensorAssocLeft T).Apex :=
    ⟨N₁.fst, (s₁₂, T.toFun.obj N₁.snd.2), hN₁_eq⟩
  let N₂ := pm.associator.hom.obj M₂
  let β₂ : T.toFun.obj N₁.fst ⟶ T.toFun.obj N₂.fst := pm.associator.natIso.hom.app M₂
  have hN₂_snd : T.dom.obj N₂.snd.2 = (X₂, T.toFun.obj N₁.snd.2) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator M₂ h₁₂
  have hN₂_fst : T.dom.obj N₂.fst = (X₁, T.toFun.obj N₂.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator M₂ h₁₂
  have hR : pentagonRightStep T.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W A p₁
      ((((pmAssociator (C := C)).hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk T.toProfunctor A X₃ X₄ W B p₂ p₃)) =
      TripleAssocRight.mk T.toProfunctor X₁ X₂ X₃ X₄ W (T.toFun.obj N₁.snd.2) (T.toFun.obj N₂.snd.2)
        ⟨N₁.snd.2, hN₁_dom, 𝟙 _⟩ ⟨N₂.snd.2, hN₂_snd, 𝟙 _⟩
        ⟨N₂.fst, hN₂_fst, (f₃ ≫ β₁) ≫ β₂⟩ := by
    refine hR_shift.trans ?_
    refine (congrArg (pentagonRightStep T.toProfunctor (pmAssociator (C := C)) X₁ X₂ X₃ X₄ W
      (T.toFun.obj s₁₂) ⟨s₁₂, h₁₂, 𝟙 _⟩) (pmAssociator_hom_mk q₂ p₃)).trans ?_
    refine (assocRightProf.desc_mk (P := T.toProfunctor) _ _ _).trans ?_
    refine (congrArg (assocRightProf.desc (P := T.toProfunctor) _ _)
      (pmAssociator_hom_mk_id s₁₂ N₁.fst h₁₂ hN₁_eq (f₃ ≫ β₁))).trans ?_
    exact assocRightProf.desc_mk (P := T.toProfunctor) _ _ _
  rw [hL, hR]
  -- Apply coend relation in TripleAssocRight and pm.pentagon
  let e₃₄ : R₃.snd.2 ⟶ N₁.snd.2 := T.liftDomHom hR₃_dom hN₁_dom (𝟙 (X₃, X₄))
  let e₂₃₄ : R₃.fst ⟶ N₂.snd.2 :=
    T.liftDomHom hR₃_fst hN₂_snd (𝟙 X₂, T.toFun.map e₃₄)
  have hs₃₄ : R₃.snd.2 = N₁.snd.2 :=
    Functor.IsDiscreteOpfibration.obj_injective_of_full T.dom (hR₃_dom.trans hN₁_dom.symm)
  have hs₂₃₄ : R₃.fst = N₂.snd.2 :=
    Functor.IsDiscreteOpfibration.obj_injective_of_full T.dom
      (hR₃_fst.trans ((congrArg (X₂, ·) (congrArg T.toFun.obj hs₃₄)).trans hN₂_snd.symm))
  let g₁ : T.toFun.obj R₃.snd.2 ⟶ T.toFun.obj N₁.snd.2 := T.toFun.map e₃₄
  let g₂ : T.toFun.obj R₂.snd.2 ⟶ T.toFun.obj N₂.snd.2 := α₃ ≫ T.toFun.map e₂₃₄
  have he₃₄ : e₃₄ = eqToHom hs₃₄ := T.dom.map_injective (by
    dsimp only [e₃₄]
    rw [PartialFunctor.map_liftDomHom, eqToHom_map, Category.id_comp, eqToHom_trans])
  have he₂₃₄ : e₂₃₄ = eqToHom hs₂₃₄ := T.dom.map_injective (by
    dsimp only [e₂₃₄]
    rw [PartialFunctor.map_liftDomHom, he₃₄, eqToHom_map, eqToHom_map]
    have hpair : ∀ {a b : C} (h : a = b),
        ((𝟙 X₂, eqToHom h) : (X₂, a) ⟶ (X₂, b)) = eqToHom (congrArg (X₂, ·) h) := by
      rintro a _ rfl; rfl
    rw [hpair (congrArg T.toFun.obj hs₃₄), eqToHom_trans, eqToHom_trans])
  have hstep := TripleAssocRight.mk_eq_of_map (P := T.toProfunctor)
    (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (W := W) g₁ g₂
    (⟨N₁.snd.2, hN₁_dom, 𝟙 _⟩ : PartialFunctor.CosieveElem T (X₃, X₄) (T.toFun.obj N₁.snd.2))
    (⟨R₃.fst, hR₃_fst, eqToHom (congrArg T.toFun.obj hs₂₃₄.symm)⟩ :
      PartialFunctor.CosieveElem T (X₂, T.toFun.obj R₃.snd.2) (T.toFun.obj N₂.snd.2))
    (⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩ :
      PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₂.snd.2) W)
  have h1 : (T.toProfunctor.obj (X₃, X₄)).map g₁.op
      (⟨N₁.snd.2, hN₁_dom, 𝟙 _⟩ : PartialFunctor.CosieveElem T (X₃, X₄) (T.toFun.obj N₁.snd.2)) =
      ⟨R₃.snd.2, hR₃_dom, 𝟙 _⟩ := by
    apply PartialFunctor.CosieveElem.ext
    change (g₁ ≫ 𝟙 _) ≫ eqToHom (congrArg T.toFun.obj hs₃₄.symm) = 𝟙 _
    simp only [g₁, he₃₄, eqToHom_map, Category.comp_id, eqToHom_trans, eqToHom_refl]
  have h2 : (T.toProfunctor.obj (X₂, T.toFun.obj R₃.snd.2)).map g₂.op
      (⟨R₃.fst, hR₃_fst, eqToHom (congrArg T.toFun.obj hs₂₃₄.symm)⟩ :
        PartialFunctor.CosieveElem T (X₂, T.toFun.obj R₃.snd.2) (T.toFun.obj N₂.snd.2)) =
      ⟨R₃.fst, hR₃_fst, α₃⟩ := by
    apply PartialFunctor.CosieveElem.ext
    change ((α₃ ≫ T.toFun.map e₂₃₄) ≫ eqToHom (congrArg T.toFun.obj hs₂₃₄.symm)) ≫ eqToHom rfl = α₃
    simp only [he₂₃₄, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h3 : (T.toProfunctor.map ((𝟙 X₂, g₁) :
        (X₂, T.toFun.obj R₃.snd.2) ⟶ (X₂, T.toFun.obj N₁.snd.2))).app (op (T.toFun.obj N₂.snd.2))
      (⟨R₃.fst, hR₃_fst, eqToHom (congrArg T.toFun.obj hs₂₃₄.symm)⟩ :
        PartialFunctor.CosieveElem T (X₂, T.toFun.obj R₃.snd.2) (T.toFun.obj N₂.snd.2)) =
      ⟨N₂.snd.2, hN₂_snd, 𝟙 _⟩ := by
    change PartialFunctor.CosieveElem.push T ((𝟙 X₂, g₁) :
      (X₂, T.toFun.obj R₃.snd.2) ⟶ (X₂, T.toFun.obj N₁.snd.2)) _ = _
    rw [PartialFunctor.CosieveElem.push_eq_of_dom T hR₃_fst hN₂_snd]
    apply PartialFunctor.CosieveElem.ext
    change (eqToHom (congrArg T.toFun.obj hs₂₃₄.symm) ≫ T.toFun.map e₂₃₄) ≫ eqToHom rfl = 𝟙 _
    simp only [he₂₃₄, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h4 : (T.toProfunctor.map ((𝟙 X₁, g₂) :
        (X₁, T.toFun.obj R₂.snd.2) ⟶ (X₁, T.toFun.obj N₂.snd.2))).app (op W)
      (⟨R₂.fst, hR₂_fst, q_R1_4.hom ≫ α₂⟩ :
        PartialFunctor.CosieveElem T (X₁, T.toFun.obj R₂.snd.2) W) =
      ⟨N₂.fst, hN₂_fst, (f₃ ≫ β₁) ≫ β₂⟩ := by
    change PartialFunctor.CosieveElem.push T ((𝟙 X₁, g₂) :
      (X₁, T.toFun.obj R₂.snd.2) ⟶ (X₁, T.toFun.obj N₂.snd.2)) _ = _
    rw [PartialFunctor.CosieveElem.push_eq_of_dom T hR₂_fst hN₂_fst]
    apply PartialFunctor.CosieveElem.ext
    have hpent := pm.pentagon s₁₂ s₁₂_₃ s₁₂₃_₄ s_R1_4 h₁₂ h₁₂_₃ h₁₂₃_₄ h_R1_4
    change ((q_R1_4.hom ≫ α₂) ≫ T.toFun.map (T.liftDomHom hR₂_fst hN₂_fst (𝟙 X₁, g₂))) ≫
      eqToHom rfl = (f₃ ≫ β₁) ≫ β₂
    rw [hqR14_hom]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    exact congrArg (f₃ ≫ ·) hpent
  rw [h1, h2, h3, h4] at hstep
  exact hstep

private lemma pmTriangle (X Y W A B : C) (j : (uliftYoneda.{u}.obj pm.tensorUnit).obj (op A))
    (p₁ : (pm.tensor.toProfunctor.obj (X, A)).obj (op B))
    (p₂ : (pm.tensor.toProfunctor.obj (B, Y)).obj (op W)) :
    assocRightProf.desc
      (fun C' q₁ q₂ ↦ (((tensorLeft pm.tensor.toProfunctor X).map
        ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'))
          (ULift.up.{v} (leftUnitorProf.mk pm.tensor.toProfunctor
            (uliftYoneda.{u}.obj pm.tensorUnit) Y C' A j q₁))).down).app (op W)) q₂)
      (fun {C' C''} g q₁ q₂ ↦ by
        let u : ((Profunctor.ulift.{v} (leftUnitorProf pm.tensor.toProfunctor
            (uliftYoneda.{u}.obj pm.tensorUnit))).obj Y).obj (op C'') :=
          ULift.up.{v} (leftUnitorProf.mk pm.tensor.toProfunctor
            (uliftYoneda.{u}.obj pm.tensorUnit) Y C'' A j q₁)
        have hdown := congrArg ULift.down
          (ConcreteCategory.congr_hom (((pmLeftUnitor (C := C)).hom.app Y).naturality g.op) u)
        change ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'))
            (ULift.up.{v} (leftUnitorProf.mk pm.tensor.toProfunctor
              (uliftYoneda.{u}.obj pm.tensorUnit) Y C' A j
              ((pm.tensor.toProfunctor.obj (A, Y)).map g.op q₁)))).down =
          g ≫ ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'')) u).down at hdown
        simp only [hdown, (tensorLeft pm.tensor.toProfunctor X).map_comp]; rfl)
      ((((pmAssociator (C := C)).hom.app ((X, A), Y)).app (op W))
        (assocLeftProf.mk pm.tensor.toProfunctor X A Y W B p₁ p₂)) =
    (((tensorRight pm.tensor.toProfunctor Y).map
      ((((pmRightUnitor (C := C)).hom.app X).app (op B))
        (ULift.up.{v} (rightUnitorProf.mk pm.tensor.toProfunctor
          (uliftYoneda.{u}.obj pm.tensorUnit) X B A j p₁))).down).app (op W)) p₂ := by
  let T := pm.tensor; let I := pm.tensorUnit
  let p₁' := PartialFunctor.CosieveElem.push T ((𝟙 X, j.down) : (X, A) ⟶ (X, I)) p₁
  let s₁ := p₁'.apex; let h₁ : T.dom.obj s₁ = (X, I) := p₁'.dom_eq
  let u₁ : B ⟶ T.toFun.obj s₁ := p₁'.hom
  let q₂ := PartialFunctor.CosieveElem.push T
    ((u₁, 𝟙 Y) : (B, Y) ⟶ (T.toFun.obj s₁, Y)) p₂
  let s₂ := q₂.apex; let h₂ : T.dom.obj s₂ = (T.toFun.obj s₁, Y) := q₂.dom_eq
  let u₂ : W ⟶ T.toFun.obj s₂ := q₂.hom
  let L : (PartialFunctor.tensorAssocLeft T).Apex := ⟨s₂, (s₁, Y), h₂⟩
  let R := pm.associator.hom.obj L
  have hR_snd : T.dom.obj R.snd.2 = (I, Y) :=
    PartialFunctor.assoc_snd_snd_dom_of pm.associator L h₁
  have hR_fst : T.dom.obj R.fst = (X, T.toFun.obj R.snd.2) :=
    PartialFunctor.assoc_fst_dom_of pm.associator L h₁
  let rX : T.toFun.obj s₁ ⟶ X :=
    pm.rightUnitor.natIso.hom.app ⟨s₁, X, h₁⟩ ≫
      eqToHom (Functor.congr_obj pm.rightUnitor.hdom_hom ⟨s₁, X, h₁⟩)
  let lY : T.toFun.obj R.snd.2 ⟶ Y :=
    pm.leftUnitor.natIso.hom.app ⟨R.snd.2, Y, hR_snd⟩ ≫
      eqToHom (Functor.congr_obj pm.leftUnitor.hdom_hom ⟨R.snd.2, Y, hR_snd⟩)
  let yXY := PartialFunctor.CosieveElem.push T ((rX, 𝟙 Y) : (T.toFun.obj s₁, Y) ⟶ (X, Y)) q₂
  let sXY := yXY.apex; let hXY : T.dom.obj sXY = (X, Y) := yXY.dom_eq
  -- Evaluate RHS
  have hRHS : (((tensorRight T.toProfunctor Y).map
      ((((pmRightUnitor (C := C)).hom.app X).app (op B))
        (ULift.up.{v} (rightUnitorProf.mk T.toProfunctor
          (uliftYoneda.{u}.obj I) X B A j p₁))).down).app (op W)) p₂ =
      ⟨sXY, hXY, u₂ ≫ T.toFun.map (T.liftDomHom h₂ hXY (rX, 𝟙 Y))⟩ := by
    rw [pmRightUnitor_hom_mk j p₁]
    change PartialFunctor.CosieveElem.push T ((u₁ ≫ rX, 𝟙 Y) : (B, Y) ⟶ (X, Y)) p₂ = _
    have hcomp : ((u₁ ≫ rX, 𝟙 Y) : (B, Y) ⟶ (X, Y)) =
        CategoryStruct.comp (X := (B, Y)) (Y := (T.toFun.obj s₁, Y)) (Z := (X, Y))
          ((u₁, 𝟙 Y) : (B, Y) ⟶ (T.toFun.obj s₁, Y))
          ((rX, 𝟙 Y) : (T.toFun.obj s₁, Y) ⟶ (X, Y)) :=
      Prod.ext rfl (Category.id_comp (𝟙 Y)).symm
    exact ((congrArg (fun k ↦ PartialFunctor.CosieveElem.push T k
      (p₂ : PartialFunctor.CosieveElem T (B, Y) W)) hcomp).trans
      (PartialFunctor.CosieveElem.push_comp T
        ((u₁, 𝟙 Y) : (B, Y) ⟶ (T.toFun.obj s₁, Y))
        ((rX, 𝟙 Y) : (T.toFun.obj s₁, Y) ⟶ (X, Y))
        (p₂ : PartialFunctor.CosieveElem T (B, Y) W))).trans
      (PartialFunctor.CosieveElem.push_eq_of_dom T h₂ hXY
        ((rX, 𝟙 Y) : (T.toFun.obj s₁, Y) ⟶ (X, Y)) u₂)
  -- Shift LHS along j.down using naturality of pmAssociator
  have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((pmAssociator (C := C)).hom.naturality
      (((𝟙 X, j.down), 𝟙 Y) : ((X, A), Y) ⟶ ((X, I), Y))) (op W))
    (assocLeftProf.mk T.toProfunctor X A Y W B p₁ p₂)
  dsimp only [T] at hnat
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
    Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
  change (((pmAssociator (C := C)).hom.app ((X, I), Y)).app (op W))
      (assocLeftProf.mk pm.tensor.toProfunctor X I Y W B
        ((pm.tensor.toProfunctor.map (𝟙 X, j.down)).app (op B) p₁)
        ((pm.tensor.toProfunctor.map (𝟙 B, 𝟙 Y)).app (op W) p₂)) = _ at hnat
  have hp2id : (pm.tensor.toProfunctor.map ((𝟙 B, 𝟙 Y) : (B, Y) ⟶ (B, Y))).app (op W) p₂ = p₂ :=
    PartialFunctor.CosieveElem.push_id pm.tensor p₂
  rw [hp2id] at hnat
  refine Eq.trans (b := assocRightProf.desc
      (fun C' q₁ q₂ ↦ (((tensorLeft T.toProfunctor X).map
        ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'))
          (ULift.up.{v} (leftUnitorProf.mk T.toProfunctor
            (uliftYoneda.{u}.obj I) Y C' I (ULift.up (𝟙 I)) q₁))).down).app (op W)) q₂)
      (fun {C' C''} g q₁ q₂ ↦ by
        let u : ((Profunctor.ulift.{v} (leftUnitorProf T.toProfunctor
            (uliftYoneda.{u}.obj I))).obj Y).obj (op C'') :=
          ULift.up.{v} (leftUnitorProf.mk T.toProfunctor
            (uliftYoneda.{u}.obj I) Y C'' I (ULift.up (𝟙 I)) q₁)
        have hdown := congrArg ULift.down
          (ConcreteCategory.congr_hom (((pmLeftUnitor (C := C)).hom.app Y).naturality g.op) u)
        change ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'))
            (ULift.up.{v} (leftUnitorProf.mk T.toProfunctor
              (uliftYoneda.{u}.obj I) Y C' I (ULift.up (𝟙 I))
              ((T.toProfunctor.obj (I, Y)).map g.op q₁)))).down =
          g ≫ ((((pmLeftUnitor (C := C)).hom.app Y).app (op C'')) u).down at hdown
        simp only [hdown, (tensorLeft T.toProfunctor X).map_comp]; rfl)
      ((((pmAssociator (C := C)).hom.app ((X, I), Y)).app (op W))
        (assocLeftProf.mk T.toProfunctor X I Y W B p₁' p₂))) ?_ ?_
  · refine Eq.trans ?_ (congrArg (assocRightProf.desc _ _) hnat.symm)
    refine assocRightProf.inductionOn
      ((((pmAssociator (C := C)).hom.app ((X, A), Y)).app (op W))
        (assocLeftProf.mk T.toProfunctor X A Y W B p₁ p₂)) fun C' q₁ q₂' ↦ ?_
    have hq2id : (T.toProfunctor.map ((𝟙 X, 𝟙 C') : (X, C') ⟶ (X, C'))).app (op W) q₂' = q₂' :=
      PartialFunctor.CosieveElem.push_id T q₂'
    have hmk := leftUnitorProf.mk_eq_of_map (P := T.toProfunctor)
      (J := uliftYoneda.{u}.obj I) (Y := Y) (W := C') j.down (ULift.up (𝟙 I)) q₁
    have hj : (uliftYoneda.{u}.obj I).map j.down.op (ULift.up (𝟙 I)) = j :=
      ULift.ext (Category.comp_id j.down)
    rw [hj] at hmk
    let G (a : ((leftUnitorProf T.toProfunctor (uliftYoneda.{u}.obj I)).obj Y).obj (op C'))
        (b : (T.toProfunctor.obj (X, C')).obj (op W)) :
        (T.toProfunctor.obj (X, Y)).obj (op W) :=
      (((tensorLeft T.toProfunctor X).map
        ((((pmLeftUnitor (C := C)).hom.app Y).app (op C')) (ULift.up.{v} a)).down).app (op W)) b
    exact congrArg₂ G hmk hq2id.symm
  · refine (congrArg (assocRightProf.desc _ _) (pmAssociator_hom_mk p₁' p₂)).trans ?_
    refine Eq.trans ?_ hRHS.symm
    refine (congrArg
      (fun k : T.toFun.obj R.snd.2 ⟶ Y ↦
        (((tensorLeft T.toProfunctor X).map k).app (op W))
          (⟨R.fst, hR_fst, u₂ ≫ pm.associator.natIso.hom.app L⟩ :
            PartialFunctor.CosieveElem T (X, T.toFun.obj R.snd.2) W))
      ((pmLeftUnitor_hom_mk_id R.snd.2 hR_snd (𝟙 _)).trans (Category.id_comp _))).trans ?_
    change PartialFunctor.CosieveElem.push T ((𝟙 X, lY) : (X, T.toFun.obj R.snd.2) ⟶ (X, Y))
        ⟨R.fst, hR_fst, u₂ ≫ pm.associator.natIso.hom.app L⟩ = _
    rw [PartialFunctor.CosieveElem.push_eq_of_dom T hR_fst hXY
      ((𝟙 X, lY) : (X, T.toFun.obj R.snd.2) ⟶ (X, Y))]
    apply PartialFunctor.CosieveElem.ext
    change ((u₂ ≫ pm.associator.natIso.hom.app L) ≫
        T.toFun.map (T.liftDomHom hR_fst hXY (𝟙 X, lY))) ≫ eqToHom rfl =
      u₂ ≫ T.toFun.map (T.liftDomHom h₂ hXY (rX, 𝟙 Y))
    simp only [eqToHom_refl, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (u₂ ≫ ·) (pm.triangle s₁ s₂ sXY h₁ h₂ hXY))

end ToPromonoidal

/-- Every cosieve partially monoidal category `C` carries a canonical promonoidal structure with
binary tensor profunctor `pm.tensor.toProfunctor` and unit presheaf `uliftYoneda.obj pm.tensorUnit`.
-/
@[instance_reducible]
noncomputable def toPromonoidalCategory (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] : PromonoidalCategory.{v} C where
  tensor := pm.tensor.toProfunctor
  unit := uliftYoneda.{u}.obj pm.tensorUnit
  associator := pmAssociator
  leftUnitor := pmLeftUnitor
  rightUnitor := pmRightUnitor
  pentagon := pmPentagon
  triangle := pmTriangle

@[simp]
lemma toPromonoidalCategory_tensor (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    (toPromonoidalCategory C).tensor = pm.tensor.toProfunctor :=
  Eq.symm rfl

@[simp]
lemma toPromonoidalCategory_unit (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    (toPromonoidalCategory C).unit = uliftYoneda.{u}.obj pm.tensorUnit :=
  Eq.symm rfl

/-- Explicit representation of `(toPromonoidalCategory C).unit` by `pm.tensorUnit`. -/
def toPromonoidalCategoryUnitRepresentableBy (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    (toPromonoidalCategory C).unit.RepresentableBy pm.tensorUnit where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

/-- The unit presheaf of `toPromonoidalCategory C` is representable. -/
theorem toPromonoidalCategory_unit_isRepresentable (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] :
    (toPromonoidalCategory C).unit.IsRepresentable :=
  (toPromonoidalCategoryUnitRepresentableBy C).isRepresentable

/-- Every fiber of `(toPromonoidalCategory C).tensor` is either representable (on the object image
of `pm.tensor.dom`) or empty (outside it). -/
theorem toPromonoidalCategory_tensor_isRepresentable_or_isEmpty (C : Type u) [Category.{v} C]
    [pm : PartiallyMonoidalCategory C] [pm.tensor.IsCosieve] (p : C × C) :
    PartialFunctor.representableProperty.{u} (toPromonoidalCategory C).tensor p ∨
      ∀ d : Cᵒᵖ, IsEmpty (((toPromonoidalCategory C).tensor.obj p).obj d) := by
  by_cases h : ∃ s : pm.tensor.Apex, pm.tensor.dom.obj s = p
  · obtain ⟨s, hs⟩ := h
    exact Or.inl ⟨pm.tensor.toFun.obj s, ⟨PartialFunctor.toProfunctorObjIso pm.tensor s hs⟩⟩
  · exact Or.inr (PartialFunctor.toProfunctor_obj_isEmpty pm.tensor h)

/-- Non-vacuity witness: there exists a non-discrete, strictly partial cosieve
`PartiallyMonoidalCategory` whose induced `PromonoidalCategory` via `toPromonoidalCategory` has
both a representable tensor fiber and a pointwise empty tensor fiber. -/
theorem exists_strictly_partial_promonoidal :
    ∃ (C : Type) (_ : SmallCategory C) (pm : PartiallyMonoidalCategory C) (_ : pm.tensor.IsCosieve),
      (∃ (x y : C) (_ : x ⟶ y), x ≠ y) ∧
      (∃ q : C × C, PartialFunctor.representableProperty.{0} (toPromonoidalCategory C).tensor q) ∧
      (∃ p : C × C, ∀ d : Cᵒᵖ, IsEmpty (((toPromonoidalCategory C).tensor.obj p).obj d)) := by
  obtain ⟨C, hC, pm, hcos, hnd, ⟨p, hp⟩⟩ := exists_strictly_partial_cosieve
  let _ : SmallCategory C := hC
  let _ : PartiallyMonoidalCategory C := pm
  let _ : pm.tensor.IsCosieve := hcos
  let L := pm.leftUnitor.inv.obj pm.tensorUnit
  have hdom : pm.tensor.dom.obj L.fst = (pm.tensorUnit, pm.tensorUnit) :=
    L.eq.trans (Prod.ext rfl (Functor.congr_obj pm.leftUnitor.hdom_inv pm.tensorUnit))
  refine ⟨C, hC, pm, hcos, hnd,
    ⟨(pm.tensorUnit, pm.tensorUnit),
      ⟨pm.tensor.toFun.obj L.fst, ⟨PartialFunctor.toProfunctorObjIso pm.tensor L.fst hdom⟩⟩⟩,
    ⟨p, PartialFunctor.toProfunctor_obj_isEmpty pm.tensor hp⟩⟩

end PartiallyMonoidalCategory

end CategoryTheory
