module

public import PaperLib.CategoryTheory.Monoidal.Promonoidal
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteBifibration
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Partially Monoidal Categories, Opisofibrations, and Bénabou Cosieves

Partially monoidal categories (Gogioso--Genovese) and their correspondence with promonoidal
categories via Bénabou's equivalence between cosieve partial functors and representable-or-empty
profunctors:

1. **Opisofibrations (`CategoryTheory.Functor.IsOpisofibration`)**: strict lifting of target
   isomorphisms along `Functor.IsHomLift`, implied by `Functor.IsDiscreteOpfibration`, closed under
   identity, composition, products, and `PullbackCat`, with replete object image and automatic
   object-injectivity of full discrete opfibrations.
2. **Partial functors (`CategoryTheory.PartialFunctor`) and cosieves**: spans
   `C ⟵[dom] Apex ⟶[toFun] D` whose left leg is full, faithful, and an opisofibration, with
   morphisms, isomorphisms, identity, pullback composition, products, `IsCosieve`, and Bénabou's
   correspondence (`toProfunctor`, `ofRepresentable`, `ofRepresentableOrEmpty`,
   `Iso.toProfunctorIso`, `isoOfToProfunctorIso`, `ofRepresentableOrEmptyToProfunctorIso`).
3. **Partially monoidal categories (`CategoryTheory.PartiallyMonoidalCategory`)**: partial tensor
   product, unit object, associator and unitor partial-functor isomorphisms, pentagon and triangle
   coherence laws, the maximal representable partial tensor with its span functor into
   `Profunctor.Sections`, and total plus strictly partial cosieve witnesses.

## Main declarations

* `CategoryTheory.Functor.IsOpisofibration`, `CategoryTheory.Functor.isOpisofibration_iff`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.isOpisofibration`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.obj_injective_of_full`,
  `CategoryTheory.Functor.IsOpisofibration.essImage_iff_exists_obj`.
* `CategoryTheory.PartialFunctor`, `CategoryTheory.PartialFunctor.Hom`,
  `CategoryTheory.PartialFunctor.Iso`, `CategoryTheory.PartialFunctor.ofFunctor`,
  `CategoryTheory.PartialFunctor.id`, `CategoryTheory.PartialFunctor.comp`,
  `CategoryTheory.PartialFunctor.prod`, `CategoryTheory.PartialFunctor.IsCosieve`,
  `CategoryTheory.PartialFunctor.toProfunctor`, `CategoryTheory.PartialFunctor.ofRepresentable`,
  `CategoryTheory.PartialFunctor.ofRepresentableOrEmpty`.
* `CategoryTheory.PartiallyMonoidalCategory`,
  `CategoryTheory.PromonoidalCategory.representablePartialTensor`,
  `CategoryTheory.PromonoidalCategory.representableToSections`,
  `CategoryTheory.PartiallyMonoidalCategory.ofMonoidalCategory`,
  `CategoryTheory.PartiallyMonoidalCategory.exists_strictly_partial_cosieve`.

## References

* James Hefford, Aleks Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*,
  arXiv:2206.09678 (2022) (source licensed under CC BY 4.0).
-/

public section

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

namespace CategoryTheory

open Opposite

/-! ### Section 1: Opisofibrations and Pullback Stability -/

section Opisofibrations
namespace Functor

variable {S : Type u₁} [Category.{v₁} S] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D]

/-- A functor `F : S ⥤ C` is an *opisofibration* if every isomorphism `e : F.obj s ≅ c` in `C`
lifts to an isomorphism `e' : s ≅ s'` in `S` with `F.IsHomLift e.hom e'.hom`. -/
class IsOpisofibration (F : S ⥤ C) : Prop where
  /-- Every isomorphism `F.obj s ≅ c` lifts to an isomorphism `s ≅ s'` with `F.IsHomLift`. -/
  exists_iso_lift : ∀ ⦃s : S⦄ ⦃c : C⦄ (e : F.obj s ≅ c),
    ∃ (s' : S) (e' : s ≅ s'), F.IsHomLift e.hom e'.hom

/-- Characterization of `Functor.IsOpisofibration` by strict lifting of outgoing isomorphisms. -/
lemma isOpisofibration_iff (F : S ⥤ C) :
    F.IsOpisofibration ↔
      ∀ ⦃s : S⦄ ⦃c : C⦄ (e : F.obj s ≅ c), ∃ (s' : S) (e' : s ≅ s'), F.IsHomLift e.hom e'.hom :=
  ⟨fun h ↦ h.exists_iso_lift, fun h ↦ ⟨h⟩⟩

/-- Every full discrete opfibration is strictly injective on objects. -/
theorem IsDiscreteOpfibration.obj_injective_of_full (F : S ⥤ C) [F.IsDiscreteOpfibration]
    [F.Full] : Function.Injective F.obj := by
  intro s₁ s₂ h
  let u : s₁ ⟶ s₂ := F.preimage (eqToHom h)
  have _ : F.IsHomLift (𝟙 (F.obj s₁)) u :=
    CategoryTheory.IsHomLift.of_commsq F (𝟙 (F.obj s₁)) u rfl h.symm (by simp [u])
  have _ : F.IsHomLift (𝟙 (F.obj s₁)) (𝟙 s₁) := CategoryTheory.IsHomLift.id rfl
  exact (IsDiscreteOpfibration.eq_of_isHomLift F (𝟙 (F.obj s₁)) u (𝟙 s₁)).1.symm

/-- Every discrete opfibration is an opisofibration. -/
theorem IsDiscreteOpfibration.isOpisofibration (F : S ⥤ C) [F.IsDiscreteOpfibration] :
    F.IsOpisofibration := by
  refine ⟨fun s c e ↦ ?_⟩
  let s' := IsDiscreteOpfibration.liftObj F s e.hom
  let φ := IsDiscreteOpfibration.liftHom F s e.hom
  have hφ : F.IsHomLift e.hom φ := inferInstance
  have hc : F.obj s' = c := IsDiscreteOpfibration.liftObj_proj F s e.hom
  let uinv : F.obj s' ⟶ F.obj s := eqToHom hc ≫ e.inv
  let ψ := IsDiscreteOpfibration.liftHom F s' uinv
  have _ : F.IsHomLift (eqToHom hc.symm ≫ uinv) ψ :=
    CategoryTheory.IsHomLift.of_commsq F _ ψ hc (IsDiscreteOpfibration.liftObj_proj F s' uinv)
      (by simp [CategoryTheory.IsHomLift.fac' F uinv ψ])
  have _ : F.IsHomLift (𝟙 (F.obj s)) (φ ≫ ψ) := by
    rw [← (by simp [uinv] : e.hom ≫ eqToHom hc.symm ≫ uinv = 𝟙 (F.obj s))]
    exact CategoryTheory.IsHomLift.comp F e.hom (eqToHom hc.symm ≫ uinv) φ ψ
  have _ : F.IsHomLift (𝟙 (F.obj s)) (𝟙 s) := CategoryTheory.IsHomLift.id rfl
  obtain ⟨hs'', hφψ⟩ := IsDiscreteOpfibration.eq_of_isHomLift F (𝟙 (F.obj s)) (φ ≫ ψ) (𝟙 s)
  let ψ' : s' ⟶ s := ψ ≫ eqToHom hs''
  have _ : F.IsHomLift uinv ψ' := CategoryTheory.IsHomLift.of_commsq F uinv ψ' rfl rfl
    (by simp [ψ', CategoryTheory.IsHomLift.fac' F uinv ψ, eqToHom_map])
  have _ : F.IsHomLift (e.hom ≫ eqToHom hc.symm) φ :=
    CategoryTheory.IsHomLift.of_commsq F _ φ rfl rfl
      (by simp [CategoryTheory.IsHomLift.fac' F e.hom φ])
  have _ : F.IsHomLift (𝟙 (F.obj s')) (ψ' ≫ φ) := by
    rw [← (by simp [uinv, Category.assoc] : uinv ≫ e.hom ≫ eqToHom hc.symm = 𝟙 (F.obj s'))]
    exact CategoryTheory.IsHomLift.comp F uinv (e.hom ≫ eqToHom hc.symm) ψ' φ
  have _ : F.IsHomLift (𝟙 (F.obj s')) (𝟙 s') := CategoryTheory.IsHomLift.id rfl
  obtain ⟨_, hψ'φ⟩ := IsDiscreteOpfibration.eq_of_isHomLift F (𝟙 (F.obj s')) (ψ' ≫ φ) (𝟙 s')
  exact ⟨s', ⟨φ, ψ', by simpa [ψ', Category.assoc] using hφψ, by simpa using hψ'φ⟩, hφ⟩

/-- Instance form of `IsDiscreteOpfibration.isOpisofibration`. -/
instance IsDiscreteOpfibration.instIsOpisofibration (F : S ⥤ C) [F.IsDiscreteOpfibration] :
    F.IsOpisofibration := IsDiscreteOpfibration.isOpisofibration F

/-- The object image of an opisofibration is replete (closed under isomorphisms). -/
lemma IsOpisofibration.mem_image_of_iso (F : S ⥤ C) [F.IsOpisofibration] {s : S} {c : C}
    (e : F.obj s ≅ c) : ∃ s' : S, F.obj s' = c :=
  let ⟨s', e', _⟩ := IsOpisofibration.exists_iso_lift (F := F) e
  ⟨s', CategoryTheory.IsHomLift.codomain_eq F e.hom e'.hom⟩

/-- For an opisofibration `F : S ⥤ C`, essential image agrees with strict object image. -/
theorem IsOpisofibration.essImage_iff_exists_obj (F : S ⥤ C) [F.IsOpisofibration] (c : C) :
    F.essImage c ↔ ∃ s : S, F.obj s = c :=
  ⟨fun ⟨_, ⟨e⟩⟩ ↦ IsOpisofibration.mem_image_of_iso F e, fun ⟨s, h⟩ ↦ ⟨s, ⟨eqToIso h⟩⟩⟩

/-- The identity functor is an opisofibration. -/
instance instIsOpisofibrationId (X : Type u₁) [Category.{v₁} X] : (𝟭 X).IsOpisofibration :=
  IsDiscreteOpfibration.isOpisofibration (𝟭 X)

/-- Opisofibrations are closed under composition. -/
instance instIsOpisofibrationComp (F : S ⥤ C) (G : C ⥤ D) [F.IsOpisofibration]
    [G.IsOpisofibration] : (F ⋙ G).IsOpisofibration := by
  refine ⟨fun s d e ↦ ?_⟩
  obtain ⟨c', e₁, _⟩ := IsOpisofibration.exists_iso_lift (F := G) e
  obtain ⟨s', e₂, _⟩ := IsOpisofibration.exists_iso_lift (F := F) e₁
  refine ⟨s', e₂, CategoryTheory.IsHomLift.of_commsq (F ⋙ G) e.hom e₂.hom rfl (by
    rw [comp_obj, CategoryTheory.IsHomLift.codomain_eq F e₁.hom e₂.hom,
      CategoryTheory.IsHomLift.codomain_eq G e.hom e₁.hom]) ?_⟩
  have hf₁ := CategoryTheory.IsHomLift.fac' G e.hom e₁.hom
  have hf₂ := CategoryTheory.IsHomLift.fac' F e₁.hom e₂.hom
  simp only [comp_obj, comp_map, eqToHom_refl, Category.id_comp] at hf₁ hf₂ ⊢
  rw [hf₂, G.map_comp, hf₁]; simp [Category.assoc, eqToHom_map]

private lemma eqToHom_prod_fst {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {a b : C₁ × C₂} (h : a = b) : (eqToHom h).1 = eqToHom (congrArg _root_.Prod.fst h) := by
  subst h; rfl

private lemma eqToHom_prod_snd {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {a b : C₁ × C₂} (h : a = b) : (eqToHom h).2 = eqToHom (congrArg _root_.Prod.snd h) := by
  subst h; rfl

private lemma prod_isHomLift_fst {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄} [Category.{v₄} C₂]
    (F : S ⥤ C) (G : S₂ ⥤ C₂) {s y : S × S₂} {c : C × C₂} (u : (F.prod G).obj s ⟶ c) (φ : s ⟶ y)
    [(F.prod G).IsHomLift u φ] : F.IsHomLift u.1 φ.1 :=
  CategoryTheory.IsHomLift.of_commsq F u.1 φ.1 rfl
    (congrArg _root_.Prod.fst (CategoryTheory.IsHomLift.codomain_eq (F.prod G) u φ)) (by
      have hf := congrArg _root_.Prod.fst (CategoryTheory.IsHomLift.fac' (F.prod G) u φ)
      simp only [prod_comp, eqToHom_prod_fst] at hf
      change F.map φ.1 = _ at hf; rw [hf]; simp [Category.assoc])

private lemma prod_isHomLift_snd {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄} [Category.{v₄} C₂]
    (F : S ⥤ C) (G : S₂ ⥤ C₂) {s y : S × S₂} {c : C × C₂} (u : (F.prod G).obj s ⟶ c) (φ : s ⟶ y)
    [(F.prod G).IsHomLift u φ] : G.IsHomLift u.2 φ.2 :=
  CategoryTheory.IsHomLift.of_commsq G u.2 φ.2 rfl
    (congrArg _root_.Prod.snd (CategoryTheory.IsHomLift.codomain_eq (F.prod G) u φ)) (by
      have hf := congrArg _root_.Prod.snd (CategoryTheory.IsHomLift.fac' (F.prod G) u φ)
      simp only [prod_comp, eqToHom_prod_snd] at hf
      change G.map φ.2 = _ at hf; rw [hf]; simp [Category.assoc])

private lemma isHomLift_prod_mk {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄} [Category.{v₄} C₂]
    (F : S ⥤ C) (G : S₂ ⥤ C₂) {s y : S × S₂} {c : C × C₂} {u : (F.prod G).obj s ⟶ c}
    {φ : s ⟶ y} [F.IsHomLift u.1 φ.1] [G.IsHomLift u.2 φ.2] : (F.prod G).IsHomLift u φ := by
  refine CategoryTheory.IsHomLift.of_commsq (F.prod G) u φ rfl
    (Prod.ext (CategoryTheory.IsHomLift.codomain_eq F u.1 φ.1)
      (CategoryTheory.IsHomLift.codomain_eq G u.2 φ.2)) ?_
  have hf₁ := CategoryTheory.IsHomLift.fac' F u.1 φ.1
  have hf₂ := CategoryTheory.IsHomLift.fac' G u.2 φ.2
  simp only [eqToHom_refl, Category.id_comp] at hf₁ hf₂ ⊢
  refine Prod.ext ?_ ?_
  · simp only [prod_comp, eqToHom_prod_fst]; change F.map φ.1 ≫ _ = _; simp [hf₁]
  · simp only [prod_comp, eqToHom_prod_snd]; change G.map φ.2 ≫ _ = _; simp [hf₂]

/-- Product of two opisofibrations is an opisofibration. -/
instance instIsOpisofibrationProd {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄}
    [Category.{v₄} C₂] (F : S ⥤ C) (G : S₂ ⥤ C₂) [F.IsOpisofibration] [G.IsOpisofibration] :
    (F.prod G).IsOpisofibration := by
  refine ⟨fun s c e ↦ ?_⟩
  let e₁ : F.obj s.1 ≅ c.1 :=
    ⟨e.hom.1, e.inv.1, congrArg _root_.Prod.fst e.hom_inv_id, congrArg _root_.Prod.fst e.inv_hom_id⟩
  let e₂ : G.obj s.2 ≅ c.2 :=
    ⟨e.hom.2, e.inv.2, congrArg _root_.Prod.snd e.hom_inv_id, congrArg _root_.Prod.snd e.inv_hom_id⟩
  obtain ⟨s₁', e₁', h₁⟩ := IsOpisofibration.exists_iso_lift (F := F) e₁
  obtain ⟨s₂', e₂', h₂⟩ := IsOpisofibration.exists_iso_lift (F := G) e₂
  have _ : F.IsHomLift e.hom.1 (e₁'.prod e₂').hom.1 := h₁
  have _ : G.IsHomLift e.hom.2 (e₁'.prod e₂').hom.2 := h₂
  exact ⟨(s₁', s₂'), e₁'.prod e₂', isHomLift_prod_mk F G⟩

/-- Product of two discrete opfibrations is a discrete opfibration. -/
instance instIsDiscreteOpfibrationProd {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄}
    [Category.{v₄} C₂] (F : S ⥤ C) (G : S₂ ⥤ C₂) [F.IsDiscreteOpfibration]
    [G.IsDiscreteOpfibration] : (F.prod G).IsDiscreteOpfibration := by
  refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro s c u
    exact ⟨(IsDiscreteOpfibration.liftObj F s.1 u.1, IsDiscreteOpfibration.liftObj G s.2 u.2),
      (IsDiscreteOpfibration.liftHom F s.1 u.1, IsDiscreteOpfibration.liftHom G s.2 u.2),
      isHomLift_prod_mk F G⟩
  · intro s y₁ y₂ c u φ₁ φ₂ _ _
    have _ := prod_isHomLift_fst F G u φ₁; have _ := prod_isHomLift_fst F G u φ₂
    have _ := prod_isHomLift_snd F G u φ₁; have _ := prod_isHomLift_snd F G u φ₂
    obtain ⟨hy₁, hφ₁⟩ := IsDiscreteOpfibration.eq_of_isHomLift F u.1 φ₁.1 φ₂.1
    obtain ⟨hy₂, hφ₂⟩ := IsDiscreteOpfibration.eq_of_isHomLift G u.2 φ₁.2 φ₂.2
    have hy : y₁ = y₂ := Prod.ext hy₁ hy₂; subst hy
    exact ⟨rfl, Prod.ext (by simpa using hφ₁) (by simpa using hφ₂)⟩

/-- Pullback of an opisofibration along any functor is an opisofibration. -/
instance instIsOpisofibrationPullbackSnd (p : S ⥤ C) [p.IsOpisofibration] (F : D ⥤ C) :
    (PullbackCat.sndFunctor p F).IsOpisofibration := by
  refine ⟨fun a t' e ↦ ?_⟩
  let e' : a.snd ≅ t' := e
  let eC : p.obj a.fst ≅ F.obj t' := eqToIso a.eq ≪≫ F.mapIso e'
  obtain ⟨x', ex, _⟩ := IsOpisofibration.exists_iso_lift (F := p) eC
  have hcod : p.obj x' = F.obj t' := CategoryTheory.IsHomLift.codomain_eq p eC.hom ex.hom
  have hx' : p.IsHomLift (F.map e'.hom) ex.hom :=
    CategoryTheory.IsHomLift.of_commsq p (F.map e'.hom) ex.hom a.eq hcod
      (by simp [CategoryTheory.IsHomLift.fac' p eC.hom ex.hom, eC, Category.assoc])
  have _ : p.IsHomLift eC.inv ex.inv := CategoryTheory.IsHomLift.inv_lift_inv p eC ex
  have hxinv : p.IsHomLift (F.map e'.inv) ex.inv :=
    CategoryTheory.IsHomLift.of_commsq p (F.map e'.inv) ex.inv hcod a.eq
      (by simp [CategoryTheory.IsHomLift.fac' p eC.inv ex.inv, eC, Category.assoc])
  let eb : a ≅ ⟨x', t', hcod⟩ :=
    ⟨⟨ex.hom, e'.hom, hx'⟩, ⟨ex.inv, e'.inv, hxinv⟩,
      PullbackCat.hom_ext ex.hom_inv_id e'.hom_inv_id,
      PullbackCat.hom_ext ex.inv_hom_id e'.inv_hom_id⟩
  exact ⟨⟨x', t', hcod⟩, eb, CategoryTheory.IsHomLift.of_commsq (PullbackCat.sndFunctor p F) e.hom
    eb.hom rfl rfl (by change e.hom ≫ eqToHom rfl = eqToHom rfl ≫ e.hom; simp)⟩

private lemma pullback_snd_homLift_fst (p : S ⥤ C) (F : D ⥤ C) {a b : PullbackCat p F} {t' : D}
    (g : a.snd ⟶ t') (φ : a ⟶ b) (h : (PullbackCat.sndFunctor p F).IsHomLift g φ) :
    ∃ hcod : b.snd = t', φ.snd ≫ eqToHom hcod = g ∧
      p.IsHomLift (eqToHom a.eq ≫ F.map g) φ.fst := by
  have hsnd : b.snd = t' := CategoryTheory.IsHomLift.codomain_eq (PullbackCat.sndFunctor p F) g φ
  have hφsnd : φ.snd ≫ eqToHom hsnd = g := by
    have hf := CategoryTheory.IsHomLift.fac' (PullbackCat.sndFunctor p F) g φ
    change φ.snd = eqToHom rfl ≫ g ≫ eqToHom hsnd.symm at hf; simp [hf]
  refine ⟨hsnd, hφsnd, CategoryTheory.IsHomLift.of_commsq p _ φ.fst rfl (by rw [b.eq, hsnd]) ?_⟩
  rw [CategoryTheory.IsHomLift.fac' p (F.map φ.snd) φ.fst, Category.assoc, Category.assoc]
  have h1 : eqToHom b.eq.symm ≫ eqToHom (by rw [b.eq, hsnd]) = F.map (eqToHom hsnd) := by
    rw [eqToHom_map, eqToHom_trans]
  rw [h1, ← F.map_comp, hφsnd]; simp

/-- Pullback of a discrete opfibration along any functor is a discrete opfibration. -/
instance instIsDiscreteOpfibrationPullbackSnd (p : S ⥤ C) [p.IsDiscreteOpfibration] (F : D ⥤ C) :
    (PullbackCat.sndFunctor p F).IsDiscreteOpfibration := by
  refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro a t' g
    let g' : a.snd ⟶ t' := g
    let u : p.obj a.fst ⟶ F.obj t' := eqToHom a.eq ≫ F.map g'
    let hcod : p.obj (IsDiscreteOpfibration.liftObj p a.fst u) = F.obj t' :=
      IsDiscreteOpfibration.liftObj_proj p a.fst u
    have hfg : p.IsHomLift (F.map g') (IsDiscreteOpfibration.liftHom p a.fst u) :=
      CategoryTheory.IsHomLift.of_commsq p (F.map g') _ a.eq hcod (by
        have hfac := CategoryTheory.IsHomLift.fac' p u (IsDiscreteOpfibration.liftHom p a.fst u)
        simp only [eqToHom_refl, Category.id_comp] at hfac
        rw [hfac, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    let φ : a ⟶ (⟨IsDiscreteOpfibration.liftObj p a.fst u, t', hcod⟩ : PullbackCat p F) :=
      ⟨IsDiscreteOpfibration.liftHom p a.fst u, g', hfg⟩
    exact ⟨_, φ, CategoryTheory.IsHomLift.of_commsq (PullbackCat.sndFunctor p F) g φ rfl rfl
      (by change g ≫ eqToHom rfl = eqToHom rfl ≫ g; simp)⟩
  · intro a b₁ b₂ t' g φ₁ φ₂ h₁ h₂
    obtain ⟨hsnd₁, hφsnd₁, _⟩ := pullback_snd_homLift_fst p F g φ₁ h₁
    obtain ⟨hsnd₂, hφsnd₂, _⟩ := pullback_snd_homLift_fst p F g φ₂ h₂
    obtain ⟨hfst, hφfst⟩ :=
      IsDiscreteOpfibration.eq_of_isHomLift p (eqToHom a.eq ≫ F.map g) φ₁.fst φ₂.fst
    have hb : b₁ = b₂ := PullbackCat.ext hfst (hsnd₁.trans hsnd₂.symm); subst hb
    refine ⟨rfl, PullbackCat.hom_ext (by simpa using hφfst) ?_⟩
    simpa using (cancel_mono (eqToHom hsnd₁)).mp (hφsnd₁.trans hφsnd₂.symm)

/-- The second projection of `PullbackCat p F` is faithful whenever `p` is faithful. -/
instance PullbackCat.instFaithfulSndFunctor (p : S ⥤ C) [p.Faithful] (F : D ⥤ C) :
    (PullbackCat.sndFunctor p F).Faithful where
  map_injective {a b φ₁ φ₂} h := by
    have hsnd : φ₁.snd = φ₂.snd := h
    have hmap : p.map φ₁.fst = p.map φ₂.fst :=
      calc p.map φ₁.fst = eqToHom a.eq ≫ F.map φ₁.snd ≫ eqToHom b.eq.symm :=
            CategoryTheory.IsHomLift.fac' p (F.map φ₁.snd) φ₁.fst
        _ = eqToHom a.eq ≫ F.map φ₂.snd ≫ eqToHom b.eq.symm := by rw [hsnd]
        _ = p.map φ₂.fst := (CategoryTheory.IsHomLift.fac' p (F.map φ₂.snd) φ₂.fst).symm
    exact PullbackCat.hom_ext (p.map_injective hmap) hsnd

/-- The second projection of `PullbackCat p F` is full whenever `p` is full. -/
instance PullbackCat.instFullSndFunctor (p : S ⥤ C) [p.Full] (F : D ⥤ C) :
    (PullbackCat.sndFunctor p F).Full where
  map_surjective {a b} g :=
    let g' : a.snd ⟶ b.snd := g
    let f : a.fst ⟶ b.fst := p.preimage (eqToHom a.eq ≫ F.map g' ≫ eqToHom b.eq.symm)
    ⟨⟨f, g', CategoryTheory.IsHomLift.of_commsq p (F.map g') f a.eq b.eq (by simp [f])⟩, rfl⟩

/-- The inclusion of a replete full subcategory (closed under isomorphisms) is an opisofibration. -/
theorem isOpisofibration_objectProperty_ι (P : ObjectProperty C)
    (hP : ∀ ⦃x y : C⦄, (x ≅ y) → P x → P y) : P.ι.IsOpisofibration :=
  ⟨fun s c e ↦
    let e' : s ≅ (⟨c, hP e s.property⟩ : P.FullSubcategory) :=
      ⟨ObjectProperty.homMk e.hom, ObjectProperty.homMk e.inv,
        by ext; exact e.hom_inv_id, by ext; exact e.inv_hom_id⟩
    ⟨_, e', CategoryTheory.IsHomLift.of_commsq P.ι e.hom e'.hom rfl rfl (by simp [e'])⟩⟩

/-- The inclusion of a cosieve full subcategory is a discrete opfibration. -/
theorem isDiscreteOpfibration_objectProperty_ι (P : ObjectProperty C)
    (hP : ∀ ⦃x y : C⦄, (x ⟶ y) → P x → P y) : P.ι.IsDiscreteOpfibration := by
  refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro s c u
    let φ : s ⟶ (⟨c, hP u s.property⟩ : P.FullSubcategory) := ObjectProperty.homMk u
    exact ⟨_, φ, CategoryTheory.IsHomLift.of_commsq P.ι u φ rfl rfl (by simp [φ])⟩
  · intro s y₁ y₂ c u φ₁ φ₂ _ _
    have hy : y₁ = y₂ := ObjectProperty.FullSubcategory.ext
      ((CategoryTheory.IsHomLift.codomain_eq P.ι u φ₁).trans
        (CategoryTheory.IsHomLift.codomain_eq P.ι u φ₂).symm)
    subst hy
    refine ⟨rfl, by simpa using P.ι.map_injective (by
      simpa using (CategoryTheory.IsHomLift.fac' P.ι u φ₁).trans
        (CategoryTheory.IsHomLift.fac' P.ι u φ₂).symm)⟩

end Functor
end Opisofibrations

/-! ### Section 2: Partial Functors, Cosieves, and Bénabou's Correspondence -/

section PartialFunctors

/-- A *partial functor* from `C` to `D` is a span `C ⟵[dom] Apex ⟶[toFun] D` whose domain leg
`dom` is full, faithful, and an opisofibration. -/
structure PartialFunctor.{uA, vA, uC, vC, uD, vD}
    (C : Type uC) [Category.{vC} C] (D : Type uD) [Category.{vD} D] :
    Type (max uC vC uD vD (uA + 1) (vA + 1)) where
  /-- Domain category (apex of the partial-functor span). -/
  Apex : Type uA
  /-- Category structure on the apex. -/
  apexCategory : Category.{vA} Apex := by infer_instance
  /-- Inclusion leg into the source category `C`. -/
  dom : Apex ⥤ C
  /-- Action leg into the target category `D`. -/
  toFun : Apex ⥤ D
  /-- Fullness of `dom`. -/
  domFull : dom.Full := by infer_instance
  /-- Faithfulness of `dom`. -/
  domFaithful : dom.Faithful := by infer_instance
  /-- Opisofibration property of `dom`. -/
  domOpisofib : dom.IsOpisofibration := by infer_instance

attribute [instance] PartialFunctor.apexCategory PartialFunctor.domFull
  PartialFunctor.domFaithful PartialFunctor.domOpisofib

namespace PartialFunctor

section Morphisms
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism of partial functors `F ⟶ G`: an apex functor commuting with `dom` and a natural
transformation `F.toFun ⟶ functor ⋙ G.toFun`. -/
structure Hom (F : PartialFunctor.{u₃, v₃} C D) (G : PartialFunctor.{u₄, v₄} C D) where
  /-- Functor between apex categories. -/
  functor : F.Apex ⥤ G.Apex
  /-- Strict compatibility with the domain legs. -/
  hdom : functor ⋙ G.dom = F.dom
  /-- Natural transformation on the action legs. -/
  natTrans : F.toFun ⟶ functor ⋙ G.toFun

/-- Identity morphism of a partial functor. -/
@[expose, simps]
def Hom.id (F : PartialFunctor.{u₃, v₃} C D) : Hom F F where
  functor := 𝟭 F.Apex; hdom := Functor.id_comp F.dom; natTrans := 𝟙 F.toFun

/-- Composition of partial-functor morphisms. -/
@[expose, simps]
def Hom.comp {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    {H : PartialFunctor.{u, v} C D} (α : Hom F G) (β : Hom G H) : Hom F H where
  functor := α.functor ⋙ β.functor
  hdom := by rw [Functor.assoc, β.hdom, α.hdom]
  natTrans := α.natTrans ≫ Functor.whiskerLeft α.functor β.natTrans

/-- An isomorphism of partial functors `F ≅ G`: inverse apex functors commuting strictly with
`dom` and a natural isomorphism `F.toFun ≅ hom ⋙ G.toFun`. -/
structure Iso (F : PartialFunctor.{u₃, v₃} C D) (G : PartialFunctor.{u₄, v₄} C D) where
  /-- Forward functor between apexes. -/
  hom : F.Apex ⥤ G.Apex
  /-- Inverse functor between apexes. -/
  inv : G.Apex ⥤ F.Apex
  /-- Strict domain compatibility for `hom`. -/
  hdom_hom : hom ⋙ G.dom = F.dom
  /-- Strict domain compatibility for `inv`. -/
  hdom_inv : inv ⋙ F.dom = G.dom
  /-- Natural isomorphism between the action legs. -/
  natIso : F.toFun ≅ hom ⋙ G.toFun

/-- Reflexivity of partial-functor isomorphism. -/
@[expose, simps]
def Iso.refl (F : PartialFunctor.{u₃, v₃} C D) : Iso F F where
  hom := 𝟭 F.Apex; inv := 𝟭 F.Apex
  hdom_hom := Functor.id_comp F.dom; hdom_inv := Functor.id_comp F.dom
  natIso := CategoryTheory.Iso.refl F.toFun

/-- Transitivity of partial-functor isomorphism. -/
@[expose, simps]
def Iso.trans {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    {H : PartialFunctor.{u, v} C D} (e₁ : Iso F G) (e₂ : Iso G H) : Iso F H where
  hom := e₁.hom ⋙ e₂.hom; inv := e₂.inv ⋙ e₁.inv
  hdom_hom := by rw [Functor.assoc, e₂.hdom_hom, e₁.hdom_hom]
  hdom_inv := by rw [Functor.assoc, e₁.hdom_inv, e₂.hdom_inv]
  natIso := e₁.natIso ≪≫ Functor.isoWhiskerLeft e₁.hom e₂.natIso

private noncomputable def isoOverDom {A : Type u₃} [Category.{v₃} A] {C : Type u₁} [Category.{v₁} C]
    (dom : A ⥤ C) [dom.Full] [dom.Faithful] {F G : A ⥤ A} (h : F ⋙ dom = G ⋙ dom) : F ≅ G :=
  NatIso.ofComponents (fun x ↦ dom.preimageIso (eqToIso (Functor.congr_obj h x))) (fun f ↦
    dom.map_injective (by
      have hnat := (eqToIso h).hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Functor.map_preimage,
        Functor.preimageIso_hom, eqToIso.hom] at hnat ⊢
      simpa using hnat))

/-- Canonical unit natural isomorphism `𝟭 F.Apex ≅ e.hom ⋙ e.inv`. -/
noncomputable def Iso.unitIso {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    (e : Iso F G) : 𝟭 F.Apex ≅ e.hom ⋙ e.inv :=
  isoOverDom F.dom (by rw [Functor.id_comp, Functor.assoc, e.hdom_inv, e.hdom_hom])

/-- Canonical counit natural isomorphism `e.inv ⋙ e.hom ≅ 𝟭 G.Apex`. -/
noncomputable def Iso.counitIso {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    (e : Iso F G) : e.inv ⋙ e.hom ≅ 𝟭 G.Apex :=
  isoOverDom G.dom (by rw [Functor.id_comp, Functor.assoc, e.hdom_hom, e.hdom_inv])

/-- Equivalence of apex categories induced by an isomorphism of partial functors. -/
noncomputable def Iso.apexEquiv {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    (e : Iso F G) : F.Apex ≌ G.Apex := Equivalence.mk e.hom e.inv e.unitIso e.counitIso

/-- Symmetry of partial-functor isomorphism. -/
noncomputable def Iso.symm {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    (e : Iso F G) : Iso G F where
  hom := e.inv; inv := e.hom; hdom_hom := e.hdom_inv; hdom_inv := e.hdom_hom
  natIso := (Functor.isoWhiskerRight e.counitIso G.toFun).symm ≪≫
    Functor.associator e.inv e.hom G.toFun ≪≫ (Functor.isoWhiskerLeft e.inv e.natIso).symm

/-- Underlying forward morphism of a partial-functor isomorphism. -/
@[expose, simps]
def Iso.toHom {F : PartialFunctor.{u₃, v₃} C D} {G : PartialFunctor.{u₄, v₄} C D}
    (e : Iso F G) : Hom F G where
  functor := e.hom; hdom := e.hdom_hom; natTrans := e.natIso.hom

/-- Lift a morphism `f : a ⟶ b` in `C` to `x ⟶ y` in `F.Apex` given `F.dom.obj x = a` and
`F.dom.obj y = b`. -/
@[expose]
noncomputable def liftDomHom (F : PartialFunctor.{u₃, v₃} C D) {x y : F.Apex} {a b : C}
    (hx : F.dom.obj x = a) (hy : F.dom.obj y = b) (f : a ⟶ b) : x ⟶ y :=
  F.dom.preimage (eqToHom hx ≫ f ≫ eqToHom hy.symm)

@[simp] lemma map_liftDomHom (F : PartialFunctor.{u₃, v₃} C D) {x y : F.Apex} {a b : C}
    (hx : F.dom.obj x = a) (hy : F.dom.obj y = b) (f : a ⟶ b) :
    F.dom.map (F.liftDomHom hx hy f) = eqToHom hx ≫ f ≫ eqToHom hy.symm := F.dom.map_preimage _

@[simp] lemma liftDomHom_id (F : PartialFunctor.{u₃, v₃} C D) {x : F.Apex} {a : C}
    (hx : F.dom.obj x = a) : F.liftDomHom hx hx (𝟙 a) = 𝟙 x := F.dom.map_injective (by simp)

@[simp] lemma liftDomHom_comp (F : PartialFunctor.{u₃, v₃} C D) {x y z : F.Apex} {a b c : C}
    (hx : F.dom.obj x = a) (hy : F.dom.obj y = b) (hz : F.dom.obj z = c) (f : a ⟶ b) (g : b ⟶ c) :
    F.liftDomHom hx hy f ≫ F.liftDomHom hy hz g = F.liftDomHom hx hz (f ≫ g) :=
  F.dom.map_injective (by simp [Category.assoc])

end Morphisms

section Constructions

/-- Product of two full functors is full. -/
lemma prod_full {S₁ : Type u₁} [Category.{v₁} S₁] {C₁ : Type u₂} [Category.{v₂} C₁]
    {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄} [Category.{v₄} C₂]
    (F : S₁ ⥤ C₁) (G : S₂ ⥤ C₂) [F.Full] [G.Full] : (F.prod G).Full where
  map_surjective {_ _} f :=
    ⟨(F.preimage f.1, G.preimage f.2), Prod.ext (F.map_preimage f.1) (G.map_preimage f.2)⟩

/-- Product of two faithful functors is faithful. -/
lemma prod_faithful {S₁ : Type u₁} [Category.{v₁} S₁] {C₁ : Type u₂} [Category.{v₂} C₁]
    {S₂ : Type u₃} [Category.{v₃} S₂] {C₂ : Type u₄} [Category.{v₄} C₂]
    (F : S₁ ⥤ C₁) (G : S₂ ⥤ C₂) [F.Faithful] [G.Faithful] : (F.prod G).Faithful where
  map_injective {_ _ _ _} h :=
    Prod.ext (F.map_injective (congrArg _root_.Prod.fst h))
      (G.map_injective (congrArg _root_.Prod.snd h))

/-- Embed a total functor `F : C ⥤ D` as a partial functor with `Apex = C` and `dom = 𝟭 C`. -/
@[expose, simps]
def ofFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : PartialFunctor.{u₁, v₁} C D where
  Apex := C; dom := 𝟭 C; toFun := F

/-- Identity partial functor on `C`. -/
@[expose]
def id (C : Type u₁) [Category.{v₁} C] : PartialFunctor.{u₁, v₁} C C := ofFunctor (𝟭 C)

@[simp] lemma id_Apex (C : Type u₁) [Category.{v₁} C] : (id C).Apex = C := rfl

@[simp] lemma id_dom (C : Type u₁) [Category.{v₁} C] : (id C).dom = 𝟭 C := rfl

@[simp] lemma id_toFun (C : Type u₁) [Category.{v₁} C] : (id C).toFun = 𝟭 C := rfl

/-- Composition of partial functors `F : C ⇀ D` and `G : D ⇀ E` via `PullbackCat G.dom F.toFun`. -/
@[expose, simps]
def comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (F : PartialFunctor.{u₄, v₄} C D) (G : PartialFunctor.{u, v} D E) :
    PartialFunctor.{max u u₄, max v v₄} C E where
  Apex := Functor.PullbackCat G.dom F.toFun
  dom := Functor.PullbackCat.sndFunctor G.dom F.toFun ⋙ F.dom
  toFun := Functor.PullbackCat.fstFunctor G.dom F.toFun ⋙ G.toFun

/-- Product of two partial functors. -/
@[expose, simps]
def prod {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
    (F : PartialFunctor.{u, v} C₁ D₁) (G : PartialFunctor.{w, v₁} C₂ D₂) :
    PartialFunctor.{max u w, max v v₁} (C₁ × C₂) (D₁ × D₂) where
  Apex := F.Apex × G.Apex; dom := F.dom.prod G.dom; toFun := F.toFun.prod G.toFun
  domFull := prod_full F.dom G.dom; domFaithful := prod_faithful F.dom G.dom

/-- A partial functor `F` is a *cosieve* (Bénabou) if `F.dom` is a discrete opfibration. -/
abbrev IsCosieve {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : PartialFunctor.{u₃, v₃} C D) : Prop := F.dom.IsDiscreteOpfibration

instance instIsCosieveOfFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : (ofFunctor F).IsCosieve := by change (𝟭 C).IsDiscreteOpfibration; infer_instance

instance instIsCosieveId (C : Type u₁) [Category.{v₁} C] : (id C).IsCosieve :=
  instIsCosieveOfFunctor (𝟭 C)

instance instIsCosieveComp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (F : PartialFunctor.{u₄, v₄} C D) (G : PartialFunctor.{u, v} D E)
    [F.IsCosieve] [G.IsCosieve] : (F.comp G).IsCosieve := by
  change (Functor.PullbackCat.sndFunctor G.dom F.toFun ⋙ F.dom).IsDiscreteOpfibration
  infer_instance

instance instIsCosieveProd {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
    (F : PartialFunctor.{u, v} C₁ D₁) (G : PartialFunctor.{w, v₁} C₂ D₂)
    [F.IsCosieve] [G.IsCosieve] : (F.prod G).IsCosieve := by
  change (F.dom.prod G.dom).IsDiscreteOpfibration; infer_instance

end Constructions

section BenabouCorrespondence
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Elements of the profunctor associated to a cosieve partial functor `F`. -/
structure CosieveElem (F : PartialFunctor.{u₃, v₃} C D) (c : C) (d : D) : Type (max u₃ v₂) where
  /-- Apex object witnessing that `c` is in the domain of `F`. -/
  apex : F.Apex
  /-- Strict identification `F.dom.obj apex = c`. -/
  dom_eq : F.dom.obj apex = c
  /-- Morphism `d ⟶ F.toFun.obj apex` in `D`. -/
  hom : d ⟶ F.toFun.obj apex

/-- Extensionality for `CosieveElem` when `F` is a cosieve. -/
lemma CosieveElem.ext {F : PartialFunctor.{u₃, v₃} C D} [F.IsCosieve] {c : C} {d : D}
    {x y : CosieveElem F c d}
    (h : x.hom ≫ eqToHom (congrArg F.toFun.obj
      (Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom (x.dom_eq.trans y.dom_eq.symm))) =
      y.hom) : x = y := by
  rcases x with ⟨sx, hx, fx⟩; rcases y with ⟨sy, hy, fy⟩
  have hs := Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom (hx.trans hy.symm)
  subst hs; simp only [eqToHom_refl, Category.comp_id] at h; subst h; rfl

/-- Push a `CosieveElem F c d` forward along `f : c ⟶ c'`. -/
@[expose]
noncomputable def CosieveElem.push (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    {c c' : C} {d : D} (f : c ⟶ c') (x : CosieveElem F c d) : CosieveElem F c' d where
  apex := Functor.IsDiscreteOpfibration.liftObj F.dom x.apex (eqToHom x.dom_eq ≫ f)
  dom_eq := Functor.IsDiscreteOpfibration.liftObj_proj F.dom x.apex (eqToHom x.dom_eq ≫ f)
  hom := x.hom ≫ F.toFun.map
    (Functor.IsDiscreteOpfibration.liftHom F.dom x.apex (eqToHom x.dom_eq ≫ f))

/-- Pushing a `CosieveElem` along `f : a ⟶ b` into a known target apex `y` over `b`. -/
lemma CosieveElem.push_eq_of_dom (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    {x y : F.Apex} {a b : C} {d : D} (hx : F.dom.obj x = a) (hy : F.dom.obj y = b)
    (f : a ⟶ b) (u : d ⟶ F.toFun.obj x) :
    CosieveElem.push F f ⟨x, hx, u⟩ = ⟨y, hy, u ≫ F.toFun.map (F.liftDomHom hx hy f)⟩ := by
  apply CosieveElem.ext
  have _ : F.dom.IsHomLift (eqToHom hx ≫ f)
      (Functor.IsDiscreteOpfibration.liftHom F.dom x (eqToHom hx ≫ f)) := inferInstance
  have _ : F.dom.IsHomLift (eqToHom hx ≫ f) (F.liftDomHom hx hy f) :=
    CategoryTheory.IsHomLift.of_commsq F.dom (eqToHom hx ≫ f) (F.liftDomHom hx hy f) rfl hy
      (by simp [Category.assoc])
  obtain ⟨hs, hφ⟩ := Functor.IsDiscreteOpfibration.eq_of_isHomLift F.dom (eqToHom hx ≫ f)
    (Functor.IsDiscreteOpfibration.liftHom F.dom x (eqToHom hx ≫ f)) (F.liftDomHom hx hy f)
  change (u ≫ F.toFun.map _) ≫ eqToHom (congrArg F.toFun.obj hs) = _
  rw [Category.assoc, ← eqToHom_map F.toFun hs, ← F.toFun.map_comp, hφ]

lemma CosieveElem.push_id (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve] {c : C} {d : D}
    (x : CosieveElem F c d) : CosieveElem.push F (𝟙 c) x = x := by
  rcases x with ⟨s, hs, fx⟩
  rw [CosieveElem.push_eq_of_dom F hs hs (𝟙 c) fx, liftDomHom_id, F.toFun.map_id, Category.comp_id]

lemma CosieveElem.push_comp (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve] {c c' c'' : C}
    {d : D} (f : c ⟶ c') (g : c' ⟶ c'') (x : CosieveElem F c d) :
    CosieveElem.push F (f ≫ g) x = CosieveElem.push F g (CosieveElem.push F f x) := by
  rcases x with ⟨s, hs, fx⟩
  let y₁ := CosieveElem.push F f ⟨s, hs, fx⟩
  let y₂ := CosieveElem.push F g y₁
  rw [CosieveElem.push_eq_of_dom F hs y₁.dom_eq f fx,
    CosieveElem.push_eq_of_dom F y₁.dom_eq y₂.dom_eq g _,
    CosieveElem.push_eq_of_dom F hs y₂.dom_eq (f ≫ g) fx,
    ← liftDomHom_comp F hs y₁.dom_eq y₂.dom_eq f g, F.toFun.map_comp, Category.assoc]

/-- The profunctor `C ↛ D` associated to a cosieve partial functor `F` (Bénabou). -/
@[expose]
noncomputable def toProfunctor (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve] :
    Profunctor.{max u₃ v₂} C D where
  obj c :=
    { obj := fun d ↦ CosieveElem F c d.unop
      map := fun g ↦ TypeCat.ofHom fun x ↦ ⟨x.apex, x.dom_eq, g.unop ≫ x.hom⟩
      map_id := fun _ ↦ by ext x; cases x; simp
      map_comp := fun _ _ ↦ by ext x; cases x; simp [Category.assoc] }
  map f :=
    { app := fun _ ↦ TypeCat.ofHom (CosieveElem.push F f)
      naturality := fun _ _ _ ↦ by
        ext x; apply CosieveElem.ext; simp [CosieveElem.push, Category.assoc] }
  map_id _ := by ext _ x; exact CosieveElem.push_id F x
  map_comp f g := by ext _ x; exact CosieveElem.push_comp F f g x

@[simp] lemma toProfunctor_obj_obj (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    (c : C) (d : Dᵒᵖ) : ((F.toProfunctor.obj c).obj d) = CosieveElem F c d.unop := rfl

lemma toProfunctor_obj_map (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    (c : C) {d d' : Dᵒᵖ} (g : d ⟶ d') (x : CosieveElem F c d.unop) :
    (F.toProfunctor.obj c).map g x = ⟨x.apex, x.dom_eq, g.unop ≫ x.hom⟩ := rfl

lemma toProfunctor_map_app (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    {c c' : C} (f : c ⟶ c') (d : Dᵒᵖ) (x : CosieveElem F c d.unop) :
    (F.toProfunctor.map f).app d x = CosieveElem.push F f x := rfl

/-- On `c = F.dom.obj s`, `F.toProfunctor.obj c` is representable by `F.toFun.obj s`. -/
noncomputable def toProfunctorObjIso (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    {c : C} (s : F.Apex) (hs : F.dom.obj s = c) :
    F.toProfunctor.obj c ≅ uliftYoneda.{u₃}.obj (F.toFun.obj s) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := TypeCat.ofHom fun x ↦ ULift.up (x.hom ≫ eqToHom (congrArg F.toFun.obj
          (Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom (x.dom_eq.trans hs.symm))))
        inv := TypeCat.ofHom fun g ↦ ⟨s, hs, g.down⟩
        hom_inv_id := by
          ext x; apply CosieveElem.ext
          change (x.hom ≫ eqToHom _) ≫ eqToHom _ = x.hom
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        inv_hom_id := by ext g; change ULift.up (g.down ≫ eqToHom _) = g; simp })
    (fun {d d'} g ↦ by
      ext x; change ULift.up ((g.unop ≫ x.hom) ≫ eqToHom _) =
        ULift.up (g.unop ≫ x.hom ≫ eqToHom _); rw [Category.assoc])

/-- Outside the object image of a cosieve partial functor `F`, `F.toProfunctor.obj c` is empty. -/
lemma toProfunctor_obj_isEmpty (F : PartialFunctor.{u₃, v₃} C D) [F.IsCosieve]
    {c : C} (hc : ¬ ∃ s : F.Apex, F.dom.obj s = c) (d : Dᵒᵖ) :
    IsEmpty ((F.toProfunctor.obj c).obj d) := ⟨fun x ↦ hc ⟨x.apex, x.dom_eq⟩⟩

/-- Predicate selecting objects `c` where `P.obj c` is representable via `uliftYoneda.{w}`. -/
@[expose]
def representableProperty (P : Profunctor.{max w v₂} C D) : ObjectProperty C :=
  fun c ↦ ∃ d : D, Nonempty (P.obj c ≅ uliftYoneda.{w}.obj d)

/-- The representable locus of any profunctor `P` is closed under isomorphisms. -/
lemma representableProperty_iso_closed (P : Profunctor.{max w v₂} C D) {x y : C} (e : x ≅ y)
    (hx : representableProperty.{w} P x) : representableProperty.{w} P y := by
  obtain ⟨d, ⟨iso⟩⟩ := hx; exact ⟨d, ⟨(P.mapIso e).symm ≪≫ iso⟩⟩

/-- Chosen representing object for `c` in `(representableProperty P).FullSubcategory`. -/
@[expose]
noncomputable def representableObj (P : Profunctor.{max w v₂} C D)
    (c : (representableProperty.{w} P).FullSubcategory) : D := Classical.choose c.property

/-- Chosen representing isomorphism `P.obj c.obj ≅ uliftYoneda.obj (representableObj P c)`. -/
@[expose]
noncomputable def representableIso (P : Profunctor.{max w v₂} C D)
    (c : (representableProperty.{w} P).FullSubcategory) :
    P.obj c.obj ≅ uliftYoneda.{w}.obj (representableObj.{w} P c) :=
  Classical.choice (Classical.choose_spec c.property)

/-- Canonical partial functor `C ⇀ D` extracted from the representable locus of `P`. -/
@[expose]
noncomputable def ofRepresentable (P : Profunctor.{max w v₂} C D) :
    PartialFunctor.{u₁, v₁} C D where
  Apex := (representableProperty.{w} P).FullSubcategory
  dom := (representableProperty.{w} P).ι
  toFun :=
    { obj := representableObj.{w} P
      map := fun {x y} f ↦ uliftYoneda.{w}.preimage
        ((representableIso.{w} P x).inv ≫ P.map ((representableProperty.{w} P).ι.map f) ≫
          (representableIso.{w} P y).hom)
      map_id := fun _ ↦ uliftYoneda.{w}.map_injective (by simp)
      map_comp := fun _ _ ↦ uliftYoneda.{w}.map_injective (by simp [Category.assoc]) }
  domOpisofib := Functor.isOpisofibration_objectProperty_ι (representableProperty.{w} P)
    (fun _ _ e h ↦ representableProperty_iso_closed.{w} P e h)

@[simp] lemma ofRepresentable_dom_obj (P : Profunctor.{max w v₂} C D)
    (x : (ofRepresentable.{w} P).Apex) : (ofRepresentable.{w} P).dom.obj x = x.obj := rfl

@[simp] lemma ofRepresentable_toFun_obj (P : Profunctor.{max w v₂} C D)
    (x : (ofRepresentable.{w} P).Apex) :
    (ofRepresentable.{w} P).toFun.obj x = representableObj.{w} P x := rfl

/-- Universal element `u_x ∈ (P.obj x.obj).obj (op (representableObj P x))`. -/
@[expose]
noncomputable def representableUnivElem (P : Profunctor.{max w v₂} C D)
    (x : (representableProperty.{w} P).FullSubcategory) :
    (P.obj x.obj).obj (op (representableObj.{w} P x)) :=
  (representableIso.{w} P x).inv.app (op (representableObj.{w} P x)) (ULift.up (𝟙 _))

lemma representableIso_hom_univElem (P : Profunctor.{max w v₂} C D)
    (x : (representableProperty.{w} P).FullSubcategory) :
    (representableIso.{w} P x).hom.app (op (representableObj.{w} P x))
      (representableUnivElem.{w} P x) = ULift.up (𝟙 (representableObj.{w} P x)) := by
  have h := congrArg (fun f ↦ f (ULift.up.{w} (𝟙 (representableObj.{w} P x))))
    (NatTrans.congr_app (representableIso.{w} P x).inv_hom_id (op (representableObj.{w} P x)))
  simp [representableUnivElem] at h ⊢

lemma ofRepresentable_toFun_map_naturality (P : Profunctor.{max w v₂} C D)
    {x y : (representableProperty.{w} P).FullSubcategory} (f : x ⟶ y) :
    (P.map ((representableProperty.{w} P).ι.map f)).app (op (representableObj.{w} P x))
        (representableUnivElem.{w} P x) =
      (P.obj y.obj).map ((ofRepresentable.{w} P).toFun.map f).op
        (representableUnivElem.{w} P y) := by
  let k : representableObj.{w} P x ⟶ representableObj.{w} P y := (ofRepresentable.{w} P).toFun.map f
  apply ((representableIso.{w} P y).app (op (representableObj.{w} P x))).toEquiv.injective
  have hpre : uliftYoneda.{w}.map k = (representableIso.{w} P x).inv ≫
      P.map ((representableProperty.{w} P).ι.map f) ≫ (representableIso.{w} P y).hom :=
    uliftYoneda.{w}.map_preimage _
  have h1 : (representableIso.{w} P y).hom.app (op (representableObj.{w} P x))
      ((P.map ((representableProperty.{w} P).ι.map f)).app (op (representableObj.{w} P x))
        (representableUnivElem.{w} P x)) =
      (uliftYoneda.{w}.map k).app (op (representableObj.{w} P x))
        (ULift.up.{w} (𝟙 (representableObj.{w} P x))) :=
    congrArg (fun η ↦ (η.app (op (representableObj.{w} P x)))
      (ULift.up.{w} (𝟙 (representableObj.{w} P x)))) hpre.symm
  have h2 : (representableIso.{w} P y).hom.app (op (representableObj.{w} P x))
      ((P.obj y.obj).map k.op (representableUnivElem.{w} P y)) =
      ((uliftYoneda.{w}.obj (representableObj.{w} P y)).map k.op)
        ((representableIso.{w} P y).hom.app (op (representableObj.{w} P y))
          (representableUnivElem.{w} P y)) :=
    ConcreteCategory.congr_hom ((representableIso.{w} P y).hom.naturality k.op)
      (representableUnivElem.{w} P y)
  change (representableIso.{w} P y).hom.app _ _ =
    (representableIso.{w} P y).hom.app _ ((P.obj y.obj).map k.op (representableUnivElem.{w} P y))
  rw [h1, h2, representableIso_hom_univElem]; change ULift.up (𝟙 _ ≫ k) = ULift.up (k ≫ 𝟙 _); simp

/-- If every fiber `P.obj c` is representable or empty, the representable locus is a cosieve. -/
lemma representableProperty_cosieve_of_representable_or_empty (P : Profunctor.{max w v₂} C D)
    (hP : ∀ c : C, representableProperty.{w} P c ∨ ∀ d : Dᵒᵖ, IsEmpty ((P.obj c).obj d))
    {x y : C} (f : x ⟶ y) (hx : representableProperty.{w} P x) :
    representableProperty.{w} P y := by
  rcases hP y with hy | hempty
  · exact hy
  · obtain ⟨d, ⟨iso⟩⟩ := hx
    exact ((hempty (op d)).false ((P.map f).app (op d) (iso.inv.app (op d) (ULift.up (𝟙 d))))).elim

/-- Partial functor associated to a representable-or-empty profunctor (Bénabou). -/
noncomputable abbrev ofRepresentableOrEmpty (P : Profunctor.{max w v₂} C D)
    (_hP : ∀ c : C, representableProperty.{w} P c ∨ ∀ d : Dᵒᵖ, IsEmpty ((P.obj c).obj d)) :
    PartialFunctor.{u₁, v₁} C D := ofRepresentable.{w} P

/-- The partial functor of a representable-or-empty profunctor is a cosieve. -/
theorem ofRepresentableOrEmpty_isCosieve (P : Profunctor.{max w v₂} C D)
    (hP : ∀ c : C, representableProperty.{w} P c ∨ ∀ d : Dᵒᵖ, IsEmpty ((P.obj c).obj d)) :
    (ofRepresentableOrEmpty.{w} P hP).IsCosieve :=
  Functor.isDiscreteOpfibration_objectProperty_ι (representableProperty.{w} P)
    (fun _ _ f hx ↦ representableProperty_cosieve_of_representable_or_empty.{w} P hP f hx)

private lemma CosieveElem.hom_eq_of_eq {F : PartialFunctor.{u₃, v₃} C D} {c : C} {d : D}
    {x y : CosieveElem F c d} (h : x = y) :
    x.hom ≫ eqToHom (congrArg F.toFun.obj (congrArg CosieveElem.apex h)) = y.hom := by
  subst h; simp

/-- An isomorphism between cosieve partial functors induces an isomorphism of profunctors. -/
noncomputable def Iso.toProfunctorIso {F G : PartialFunctor.{u₃, v₃} C D} [F.IsCosieve]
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
        simpa [y] using CosieveElem.hom_eq_of_eq hpushF
      change (⟨e.hom.obj y.apex, _, y.hom ≫ e.natIso.hom.app y.apex⟩ : CosieveElem G c' d.unop) =
        CosieveElem.push G f ⟨e.hom.obj s, _, u ≫ e.natIso.hom.app s⟩
      rw [hpushG, hlift, hyhom]; apply CosieveElem.ext
      have hnat := e.natIso.hom.naturality (F.liftDomHom hs y.dom_eq f)
      simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.assoc] at hnat ⊢
      rw [hnat])

/-- Conversely, any isomorphism `α : F.toProfunctor ≅ G.toProfunctor` between the profunctors of
two cosieve partial functors induces a partial-functor isomorphism `PartialFunctor.Iso F G`. -/
noncomputable def isoOfToProfunctorIso {F G : PartialFunctor.{u₃, v₃} C D} [F.IsCosieve]
    [G.IsCosieve] (α : F.toProfunctor ≅ G.toProfunctor) : Iso F G :=
  let evalF := fun x ↦ (α.hom.app (F.dom.obj x)).app (op (F.toFun.obj x)) ⟨x, rfl, 𝟙 _⟩
  let evalG := fun y ↦ (α.inv.app (G.dom.obj y)).app (op (G.toFun.obj y)) ⟨y, rfl, 𝟙 _⟩
  let homF : F.Apex ⥤ G.Apex :=
    { obj := fun x ↦ (evalF x).apex
      map := fun f ↦ G.liftDomHom (evalF _).dom_eq (evalF _).dom_eq (F.dom.map f)
      map_id := fun _ ↦ by simp, map_comp := fun _ _ ↦ by simp }
  let invF : G.Apex ⥤ F.Apex :=
    { obj := fun y ↦ (evalG y).apex
      map := fun f ↦ F.liftDomHom (evalG _).dom_eq (evalG _).dom_eq (G.dom.map f)
      map_id := fun _ ↦ by simp, map_comp := fun _ _ ↦ by simp }
  { hom := homF, inv := invF
    hdom_hom := Functor.ext (fun x ↦ (evalF x).dom_eq) (fun _ _ f ↦ by simp [homF])
    hdom_inv := Functor.ext (fun y ↦ (evalG y).dom_eq) (fun _ _ f ↦ by simp [invF])
    natIso := NatIso.ofComponents
      (fun x ↦
        let m := (evalF x).hom
        let eG : CosieveElem G (F.dom.obj x) (G.toFun.obj (evalF x).apex) :=
          ⟨(evalF x).apex, (evalF x).dom_eq, 𝟙 _⟩
        let back := (α.inv.app (F.dom.obj x)).app (op (G.toFun.obj (evalF x).apex)) eG
        let n : G.toFun.obj (evalF x).apex ⟶ F.toFun.obj x := back.hom ≫ eqToHom
          (congrArg F.toFun.obj (Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom
            back.dom_eq))
        { hom := m, inv := n
          hom_inv_id := by
            have hnat := ConcreteCategory.congr_hom ((α.inv.app (F.dom.obj x)).naturality m.op) eG
            have hid : (α.inv.app (F.dom.obj x)).app (op (F.toFun.obj x)) (evalF x) =
                ⟨x, rfl, 𝟙 _⟩ := ConcreteCategory.congr_hom (NatTrans.congr_app
              (NatTrans.congr_app α.hom_inv_id (F.dom.obj x)) (op (F.toFun.obj x))) ⟨x, rfl, 𝟙 _⟩
            have hmeG : (G.toProfunctor.obj (F.dom.obj x)).map m.op eG = evalF x := by
              apply CosieveElem.ext; change (m ≫ 𝟙 _) ≫ eqToHom rfl = m; simp
            change (α.inv.app (F.dom.obj x)).app (op (F.toFun.obj x))
              ((G.toProfunctor.obj (F.dom.obj x)).map m.op eG) =
              (F.toProfunctor.obj (F.dom.obj x)).map m.op back at hnat
            rw [hmeG, hid] at hnat
            have hEq : (⟨back.apex, back.dom_eq, m ≫ back.hom⟩ :
                CosieveElem F (F.dom.obj x) (F.toFun.obj x)) = ⟨x, rfl, 𝟙 _⟩ := hnat.symm
            simpa [n, Category.assoc] using CosieveElem.hom_eq_of_eq hEq
          inv_hom_id := by
            have hnat := ConcreteCategory.congr_hom
              ((α.hom.app (F.dom.obj x)).naturality n.op) ⟨x, rfl, 𝟙 _⟩
            have hid : (α.hom.app (F.dom.obj x)).app (op (G.toFun.obj (evalF x).apex)) back = eG :=
              ConcreteCategory.congr_hom (NatTrans.congr_app
                (NatTrans.congr_app α.inv_hom_id (F.dom.obj x))
                (op (G.toFun.obj (evalF x).apex))) eG
            have hnx : (F.toProfunctor.obj (F.dom.obj x)).map n.op ⟨x, rfl, 𝟙 _⟩ = back := by
              apply CosieveElem.ext
              have hb : back.apex = x :=
                Functor.IsDiscreteOpfibration.obj_injective_of_full F.dom back.dom_eq
              rcases back with ⟨ba, hba, bhom⟩; dsimp only at hb; subst hb
              change ((bhom ≫ eqToHom rfl) ≫ 𝟙 _) ≫ eqToHom rfl = bhom; simp
            change (α.hom.app (F.dom.obj x)).app (op (G.toFun.obj (evalF x).apex))
              ((F.toProfunctor.obj (F.dom.obj x)).map n.op ⟨x, rfl, 𝟙 _⟩) =
              (G.toProfunctor.obj (F.dom.obj x)).map n.op (evalF x) at hnat
            rw [hnx, hid] at hnat
            have hEq : (⟨(evalF x).apex, (evalF x).dom_eq, n ≫ m⟩ :
                CosieveElem G (F.dom.obj x) (G.toFun.obj (evalF x).apex)) = eG := hnat.symm
            simpa [eG] using CosieveElem.hom_eq_of_eq hEq })
      (fun {x y} f ↦ by
        have hnat1 : (α.hom.app (F.dom.obj y)).app (op (F.toFun.obj x))
            (CosieveElem.push F (F.dom.map f) ⟨x, rfl, 𝟙 _⟩) =
            CosieveElem.push G (F.dom.map f) (evalF x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (α.hom.naturality (F.dom.map f)) (op (F.toFun.obj x))) ⟨x, rfl, 𝟙 _⟩
        have hnat2 : (α.hom.app (F.dom.obj y)).app (op (F.toFun.obj x))
            ((F.toProfunctor.obj (F.dom.obj y)).map (F.toFun.map f).op ⟨y, rfl, 𝟙 _⟩) =
            (G.toProfunctor.obj (F.dom.obj y)).map (F.toFun.map f).op (evalF y) :=
          ConcreteCategory.congr_hom
            ((α.hom.app (F.dom.obj y)).naturality (F.toFun.map f).op) ⟨y, rfl, 𝟙 _⟩
        have hpushF : CosieveElem.push F (F.dom.map f) ⟨x, rfl, 𝟙 _⟩ =
            (F.toProfunctor.obj (F.dom.obj y)).map (F.toFun.map f).op ⟨y, rfl, 𝟙 _⟩ := by
          rw [CosieveElem.push_eq_of_dom F rfl rfl (F.dom.map f) (𝟙 _),
            (F.dom.map_injective (by simp) : F.liftDomHom rfl rfl (F.dom.map f) = f)]
          apply CosieveElem.ext
          change (𝟙 _ ≫ F.toFun.map f) ≫ eqToHom rfl = F.toFun.map f ≫ 𝟙 _; simp
        have hpushG := CosieveElem.push_eq_of_dom G (evalF x).dom_eq (evalF y).dom_eq
          (F.dom.map f) (evalF x).hom
        rw [hpushF] at hnat1
        have hEq : (⟨(evalF y).apex, (evalF y).dom_eq, F.toFun.map f ≫ (evalF y).hom⟩ :
            CosieveElem G (F.dom.obj y) (F.toFun.obj x)) =
            ⟨(evalF y).apex, (evalF y).dom_eq, (evalF x).hom ≫ G.toFun.map (homF.map f)⟩ :=
          hnat2.symm.trans (hnat1.trans hpushG)
        simpa using CosieveElem.hom_eq_of_eq hEq) }

/-- For a representable-or-empty profunctor `P : Profunctor.{max u₁ v₂} C D`, `P` is naturally
isomorphic to `(ofRepresentableOrEmpty P hP).toProfunctor`. -/
noncomputable def ofRepresentableOrEmptyToProfunctorIso (P : Profunctor.{max u₁ v₂} C D)
    (hP : ∀ c : C, representableProperty.{u₁} P c ∨ ∀ d : Dᵒᵖ, IsEmpty ((P.obj c).obj d)) :
    let _ : (ofRepresentableOrEmpty.{u₁} P hP).IsCosieve := ofRepresentableOrEmpty_isCosieve P hP
    P ≅ (ofRepresentableOrEmpty.{u₁} P hP).toProfunctor := by
  let _ : (ofRepresentableOrEmpty.{u₁} P hP).IsCosieve := ofRepresentableOrEmpty_isCosieve P hP
  let F := ofRepresentableOrEmpty.{u₁} P hP
  refine NatIso.ofComponents (fun c ↦ ?_) (fun {c c'} f ↦ ?_)
  · by_cases hc : representableProperty.{u₁} P c
    · exact representableIso.{u₁} P ⟨c, hc⟩ ≪≫ (toProfunctorObjIso F ⟨c, hc⟩ rfl).symm
    · have hempty : ∀ d : Dᵒᵖ, IsEmpty ((P.obj c).obj d) := (hP c).resolve_left hc
      have hemptyF : ∀ d : Dᵒᵖ, IsEmpty ((F.toProfunctor.obj c).obj d) :=
        toProfunctor_obj_isEmpty F (fun ⟨s, hs⟩ ↦ hc (hs ▸ s.property))
      exact NatIso.ofComponents
        (fun d ↦ ⟨TypeCat.ofHom fun x ↦ (hempty d).elim x,
          TypeCat.ofHom fun x ↦ (hemptyF d).elim x,
          by ext x; exact (hempty d).elim x, by ext x; exact (hemptyF d).elim x⟩)
        (fun _ ↦ by ext x; exact (hempty _).elim x)
  · ext d x
    by_cases hc : representableProperty.{u₁} P c
    · have hc' := representableProperty_cosieve_of_representable_or_empty.{u₁} P hP f hc
      simp only [dite_eq_left hc, dite_eq_left hc', NatTrans.comp_app]
      let sx : (representableProperty.{u₁} P).FullSubcategory := ⟨c, hc⟩
      let sy : (representableProperty.{u₁} P).FullSubcategory := ⟨c', hc'⟩
      have hsx : F.dom.obj sx = c := rfl; have hsy : F.dom.obj sy = c' := rfl
      let f' : sx ⟶ sy := ObjectProperty.homMk f
      have hpush := CosieveElem.push_eq_of_dom F hsx hsy f
        (((representableIso.{u₁} P sx).hom.app d) x).down
      have hlift : F.liftDomHom hsx hsy f = f' :=
        F.dom.map_injective ((F.map_liftDomHom hsx hsy f).trans
          (by change eqToHom rfl ≫ f ≫ eqToHom rfl = f; simp))
      change (⟨sy, hsy, (((representableIso.{u₁} P sy).hom.app d) ((P.map f).app d x)).down⟩ :
          CosieveElem F c' d.unop) =
        CosieveElem.push F f ⟨sx, hsx, (((representableIso.{u₁} P sx).hom.app d) x).down⟩
      rw [hpush, hlift]; apply CosieveElem.ext
      have hpre : uliftYoneda.{u₁}.map (F.toFun.map f') =
          (representableIso.{u₁} P sx).inv ≫ P.map f ≫ (representableIso.{u₁} P sy).hom :=
        uliftYoneda.{u₁}.map_preimage _
      have happ : (uliftYoneda.{u₁}.map (F.toFun.map f')).app d
            ((representableIso.{u₁} P sx).hom.app d x) =
          (representableIso.{u₁} P sy).hom.app d ((P.map f).app d
            ((representableIso.{u₁} P sx).inv.app d
              ((representableIso.{u₁} P sx).hom.app d x))) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hpre d)
          ((representableIso.{u₁} P sx).hom.app d x)
      have hinv : (representableIso.{u₁} P sx).inv.app d
          ((representableIso.{u₁} P sx).hom.app d x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (representableIso.{u₁} P sx).hom_inv_id d) x
      rw [hinv] at happ
      have hdown : (((representableIso.{u₁} P sy).hom.app d) ((P.map f).app d x)).down =
          (((representableIso.{u₁} P sx).hom.app d) x).down ≫ F.toFun.map f' :=
        congrArg ULift.down happ.symm
      dsimp only; rw [eqToHom_refl]; exact (Category.comp_id _).trans hdown
    · exact ((hP c).resolve_left hc d).elim x

end BenabouCorrespondence
end PartialFunctor
end PartialFunctors

/-! ### Section 3: Partially Monoidal Categories and Promonoidal Correspondence -/

section PartiallyMonoidal

/-- Left unit insertion `c ↦ (I, c)` into `C × C`. -/
@[expose, simps]
def leftUnitFunctor {C : Type u} [Category.{v} C] (I : C) : C ⥤ C × C where
  obj c := (I, c); map f := (𝟙 I, f)

/-- Right unit insertion `c ↦ (c, I)` into `C × C`. -/
@[expose, simps]
def rightUnitFunctor {C : Type u} [Category.{v} C] (I : C) : C ⥤ C × C where
  obj c := (c, I); map f := (f, 𝟙 I)

lemma inverseAssociator_isDiscreteOpfibration (C : Type u) [Category.{v} C] :
    (prod.inverseAssociator C C C).IsDiscreteOpfibration := by
  refine Functor.IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro _ c u
    exact ⟨(c.1.1, (c.1.2, c.2)), (u.1.1, (u.1.2, u.2)),
      CategoryTheory.IsHomLift.of_commsq _ u _ rfl rfl (by simp)⟩
  · intro _ y₁ y₂ _ u φ₁ φ₂ _ _
    have h := (CategoryTheory.IsHomLift.codomain_eq (prod.inverseAssociator C C C) u φ₁).trans
      (CategoryTheory.IsHomLift.codomain_eq (prod.inverseAssociator C C C) u φ₂).symm
    have hy : y₁ = y₂ := Prod.ext (congrArg (fun p ↦ p.1.1) h)
      (Prod.ext (congrArg (fun p ↦ p.1.2) h) (congrArg (fun p ↦ p.2) h))
    subst hy; refine ⟨rfl, ?_⟩
    have heq : (prod.inverseAssociator C C C).map φ₁ = (prod.inverseAssociator C C C).map φ₂ := by
      simpa using (CategoryTheory.IsHomLift.fac' (prod.inverseAssociator C C C) u φ₁).trans
        (CategoryTheory.IsHomLift.fac' (prod.inverseAssociator C C C) u φ₂).symm
    simpa using (prod.inverseAssociator C C C).map_injective heq

namespace PartialFunctor

variable {C : Type u} [Category.{v} C]

/-- Left-associated ternary partial functor `(T × id) ∘ T : (C × C) × C ⇀ C`. -/
abbrev tensorAssocLeft (T : PartialFunctor.{u, v} (C × C) C) :
    PartialFunctor.{u, v} ((C × C) × C) C := (T.prod (PartialFunctor.id C)).comp T

/-- Right-associated ternary partial functor `(id × T) ∘ T : C × (C × C) ⇀ C`. -/
abbrev tensorAssocRight (T : PartialFunctor.{u, v} (C × C) C) :
    PartialFunctor.{u, v} (C × (C × C)) C := ((PartialFunctor.id C).prod T).comp T

/-- Right-associated ternary partial functor reindexed along `prod.inverseAssociator C C C`. -/
abbrev tensorAssocRightReindexed (T : PartialFunctor.{u, v} (C × C) C) :
    PartialFunctor.{u, v} ((C × C) × C) C where
  Apex := (tensorAssocRight T).Apex
  dom := (tensorAssocRight T).dom ⋙ prod.inverseAssociator C C C
  toFun := (tensorAssocRight T).toFun
  domOpisofib :=
    let _ := inverseAssociator_isDiscreteOpfibration C
    inferInstance

instance instIsCosieveTensorAssocRightReindexed (T : PartialFunctor.{u, v} (C × C) C)
    [T.IsCosieve] : (tensorAssocRightReindexed T).IsCosieve := by
  let _ := inverseAssociator_isDiscreteOpfibration C
  change ((tensorAssocRight T).dom ⋙ prod.inverseAssociator C C C).IsDiscreteOpfibration
  infer_instance

/-- Left unit composite partial functor `(I ⊠ -) : C ⇀ C`. -/
abbrev tensorLeftUnit (T : PartialFunctor.{u, v} (C × C) C) (I : C) :
    PartialFunctor.{u, v} C C := (PartialFunctor.ofFunctor (leftUnitFunctor I)).comp T

/-- Right unit composite partial functor `(- ⊠ I) : C ⇀ C`. -/
abbrev tensorRightUnit (T : PartialFunctor.{u, v} (C × C) C) (I : C) :
    PartialFunctor.{u, v} C C := (PartialFunctor.ofFunctor (rightUnitFunctor I)).comp T

lemma assoc_snd_fst {T : PartialFunctor.{u, v} (C × C) C}
    (a : Iso (tensorAssocLeft T) (tensorAssocRightReindexed T))
    (L : (tensorAssocLeft T).Apex) :
    (a.hom.obj L).snd.1 = (T.dom.obj L.snd.1).1 :=
  congrArg (fun p ↦ p.1.1) (Functor.congr_obj a.hdom_hom L)

lemma assoc_snd_snd_dom {T : PartialFunctor.{u, v} (C × C) C}
    (a : Iso (tensorAssocLeft T) (tensorAssocRightReindexed T))
    (L : (tensorAssocLeft T).Apex) :
    T.dom.obj (a.hom.obj L).snd.2 = ((T.dom.obj L.snd.1).2, L.snd.2) :=
  Prod.ext (congrArg (fun p ↦ p.1.2) (Functor.congr_obj a.hdom_hom L))
    (congrArg (fun p ↦ p.2) (Functor.congr_obj a.hdom_hom L))

lemma assoc_fst_dom {T : PartialFunctor.{u, v} (C × C) C}
    (a : Iso (tensorAssocLeft T) (tensorAssocRightReindexed T))
    (L : (tensorAssocLeft T).Apex) :
    T.dom.obj (a.hom.obj L).fst = ((T.dom.obj L.snd.1).1, T.toFun.obj (a.hom.obj L).snd.2) :=
  (a.hom.obj L).eq.trans (Prod.ext (assoc_snd_fst a L) rfl)

lemma assoc_snd_snd_dom_of {T : PartialFunctor.{u, v} (C × C) C}
    (a : Iso (tensorAssocLeft T) (tensorAssocRightReindexed T))
    (L : (tensorAssocLeft T).Apex) {x y : C} (h : T.dom.obj L.snd.1 = (x, y)) :
    T.dom.obj (a.hom.obj L).snd.2 = (y, L.snd.2) := by
  rw [assoc_snd_snd_dom a L, h]

lemma assoc_fst_dom_of {T : PartialFunctor.{u, v} (C × C) C}
    (a : Iso (tensorAssocLeft T) (tensorAssocRightReindexed T))
    (L : (tensorAssocLeft T).Apex) {x y : C} (h : T.dom.obj L.snd.1 = (x, y)) :
    T.dom.obj (a.hom.obj L).fst = (x, T.toFun.obj (a.hom.obj L).snd.2) := by
  rw [assoc_fst_dom a L, h]

end PartialFunctor

/-- A *partially monoidal category* (Gogioso--Genovese) consists of a category `C`, a binary
partial tensor functor `tensor : C × C ⇀ C`, a unit object `tensorUnit : C`, partial-functor
isomorphisms for associativity and left/right units, and the pentagon and triangle coherence laws.
-/
class PartiallyMonoidalCategory (C : Type u) [Category.{v} C] where
  /-- Binary partial tensor product `C × C ⇀ C`. -/
  tensor : PartialFunctor.{u, v} (C × C) C
  /-- Monoidal unit object `I : C`. -/
  tensorUnit : C
  /-- Associator partial-functor isomorphism `(tensor × id) ∘ tensor ≅ (id × tensor) ∘ tensor`. -/
  associator : PartialFunctor.Iso (PartialFunctor.tensorAssocLeft tensor)
    (PartialFunctor.tensorAssocRightReindexed tensor)
  /-- Left unitor partial-functor isomorphism `(I ⊠ -) ≅ id C`. -/
  leftUnitor : PartialFunctor.Iso (PartialFunctor.tensorLeftUnit tensor tensorUnit)
    (PartialFunctor.id C)
  /-- Right unitor partial-functor isomorphism `(- ⊠ I) ≅ id C`. -/
  rightUnitor : PartialFunctor.Iso (PartialFunctor.tensorRightUnit tensor tensorUnit)
    (PartialFunctor.id C)
  /-- Pentagon coherence law on every fourfold defined left-associated tuple. -/
  pentagon : ∀ {X₁ X₂ X₃ X₄ : C} (s₁₂ s₁₂_₃ s₁₂₃_₄ s_R1_4 : tensor.Apex)
    (h₁₂ : tensor.dom.obj s₁₂ = (X₁, X₂))
    (h₁₂_₃ : tensor.dom.obj s₁₂_₃ = (tensor.toFun.obj s₁₂, X₃))
    (h₁₂₃_₄ : tensor.dom.obj s₁₂₃_₄ = (tensor.toFun.obj s₁₂_₃, X₄))
    (h_R1_4 : tensor.dom.obj s_R1_4 =
      (tensor.toFun.obj (associator.hom.obj ⟨s₁₂_₃, (s₁₂, X₃), h₁₂_₃⟩).fst, X₄)),
    let L₁ : (PartialFunctor.tensorAssocLeft tensor).Apex := ⟨s₁₂_₃, (s₁₂, X₃), h₁₂_₃⟩
    let R₁ := associator.hom.obj L₁
    let α₁ : tensor.toFun.obj s₁₂_₃ ⟶ tensor.toFun.obj R₁.fst := associator.natIso.hom.app L₁
    let L₂ : (PartialFunctor.tensorAssocLeft tensor).Apex := ⟨s_R1_4, (R₁.fst, X₄), h_R1_4⟩
    let R₂ := associator.hom.obj L₂
    let α₂ : tensor.toFun.obj s_R1_4 ⟶ tensor.toFun.obj R₂.fst := associator.natIso.hom.app L₂
    have hR₁_dom : tensor.dom.obj R₁.snd.2 = (X₂, X₃) :=
      PartialFunctor.assoc_snd_snd_dom_of associator L₁ h₁₂
    have hR₁_fst : tensor.dom.obj R₁.fst = (X₁, tensor.toFun.obj R₁.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator L₁ h₁₂
    have hR₂_snd : tensor.dom.obj R₂.snd.2 = (tensor.toFun.obj R₁.snd.2, X₄) :=
      PartialFunctor.assoc_snd_snd_dom_of associator L₂ hR₁_fst
    let L₃ : (PartialFunctor.tensorAssocLeft tensor).Apex := ⟨R₂.snd.2, (R₁.snd.2, X₄), hR₂_snd⟩
    let R₃ := associator.hom.obj L₃
    let α₃ : tensor.toFun.obj R₂.snd.2 ⟶ tensor.toFun.obj R₃.fst := associator.natIso.hom.app L₃
    let M₁ : (PartialFunctor.tensorAssocLeft tensor).Apex := ⟨s₁₂₃_₄, (s₁₂_₃, X₄), h₁₂₃_₄⟩
    let N₁ := associator.hom.obj M₁
    let β₁ : tensor.toFun.obj s₁₂₃_₄ ⟶ tensor.toFun.obj N₁.fst := associator.natIso.hom.app M₁
    have hN₁_eq : tensor.dom.obj N₁.fst = (tensor.toFun.obj s₁₂, tensor.toFun.obj N₁.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator M₁ h₁₂_₃
    let M₂ : (PartialFunctor.tensorAssocLeft tensor).Apex :=
      ⟨N₁.fst, (s₁₂, tensor.toFun.obj N₁.snd.2), hN₁_eq⟩
    let N₂ := associator.hom.obj M₂
    let β₂ : tensor.toFun.obj N₁.fst ⟶ tensor.toFun.obj N₂.fst := associator.natIso.hom.app M₂
    have hR₃_dom : tensor.dom.obj R₃.snd.2 = (X₃, X₄) :=
      PartialFunctor.assoc_snd_snd_dom_of associator L₃ hR₁_dom
    have hN₁_dom : tensor.dom.obj N₁.snd.2 = (X₃, X₄) :=
      PartialFunctor.assoc_snd_snd_dom_of associator M₁ h₁₂_₃
    have hR₃_fst : tensor.dom.obj R₃.fst = (X₂, tensor.toFun.obj R₃.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator L₃ hR₁_dom
    have hN₂_snd : tensor.dom.obj N₂.snd.2 = (X₂, tensor.toFun.obj N₁.snd.2) :=
      PartialFunctor.assoc_snd_snd_dom_of associator M₂ h₁₂
    have hR₂_fst : tensor.dom.obj R₂.fst = (X₁, tensor.toFun.obj R₂.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator L₂ hR₁_fst
    have hN₂_fst : tensor.dom.obj N₂.fst = (X₁, tensor.toFun.obj N₂.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator M₂ h₁₂
    let e₃₄ : R₃.snd.2 ⟶ N₁.snd.2 := tensor.liftDomHom hR₃_dom hN₁_dom (𝟙 (X₃, X₄))
    let e₂₃₄ : R₃.fst ⟶ N₂.snd.2 :=
      tensor.liftDomHom hR₃_fst hN₂_snd (𝟙 X₂, tensor.toFun.map e₃₄)
    tensor.toFun.map (tensor.liftDomHom h₁₂₃_₄ h_R1_4 (α₁, 𝟙 X₄)) ≫ α₂ ≫
      tensor.toFun.map (tensor.liftDomHom hR₂_fst hN₂_fst (𝟙 X₁, α₃ ≫ tensor.toFun.map e₂₃₄)) =
      β₁ ≫ β₂
  /-- Triangle coherence law on every defined `(X ⊠ I) ⊠ Y` and `X ⊠ Y`. -/
  triangle : ∀ {X Y : C} (s₁ s₂ sXY : tensor.Apex)
    (h₁ : tensor.dom.obj s₁ = (X, tensorUnit))
    (h₂ : tensor.dom.obj s₂ = (tensor.toFun.obj s₁, Y))
    (hXY : tensor.dom.obj sXY = (X, Y)),
    let L : (PartialFunctor.tensorAssocLeft tensor).Apex := ⟨s₂, (s₁, Y), h₂⟩
    let R := associator.hom.obj L
    have hR_snd : tensor.dom.obj R.snd.2 = (tensorUnit, Y) :=
      PartialFunctor.assoc_snd_snd_dom_of associator L h₁
    have hR_fst : tensor.dom.obj R.fst = (X, tensor.toFun.obj R.snd.2) :=
      PartialFunctor.assoc_fst_dom_of associator L h₁
    let rX : tensor.toFun.obj s₁ ⟶ X :=
      rightUnitor.natIso.hom.app ⟨s₁, X, h₁⟩ ≫
        eqToHom (Functor.congr_obj rightUnitor.hdom_hom ⟨s₁, X, h₁⟩)
    let lY : tensor.toFun.obj R.snd.2 ⟶ Y :=
      leftUnitor.natIso.hom.app ⟨R.snd.2, Y, hR_snd⟩ ≫
        eqToHom (Functor.congr_obj leftUnitor.hdom_hom ⟨R.snd.2, Y, hR_snd⟩)
    associator.natIso.hom.app L ≫
      tensor.toFun.map (tensor.liftDomHom hR_fst hXY (𝟙 X, lY)) =
      tensor.toFun.map (tensor.liftDomHom h₂ hXY (rX, 𝟙 Y))

namespace PromonoidalCategory

/-- Maximal representable partial tensor `C × C ⇀ C` of any promonoidal category `C`. -/
@[expose]
noncomputable def representablePartialTensor (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] : PartialFunctor.{u, v} (C × C) C :=
  PartialFunctor.ofRepresentable.{u} (PromonoidalCategory.tensor (C := C))

/-- Canonical span functor from the maximal representable partial tensor into
`Profunctor.Sections tensor`, sending `(b, c)` to its universal element `u_{b,c}`. -/
@[expose]
noncomputable def representableToSections (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    (representablePartialTensor C).Apex ⥤
      Profunctor.Sections (PromonoidalCategory.tensor (C := C)) :=
  Profunctor.Sections.liftSpan (PromonoidalCategory.tensor (C := C))
    (representablePartialTensor C).dom (representablePartialTensor C).toFun
    (PartialFunctor.representableUnivElem.{u} (PromonoidalCategory.tensor (C := C)))
    (fun _ _ f ↦ PartialFunctor.ofRepresentable_toFun_map_naturality.{u}
      (PromonoidalCategory.tensor (C := C)) f)

/-- Strict left-leg commutation of `representableToSections` in `Span(Cat)`. -/
@[simp] theorem representableToSections_comp_leftProj (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    representableToSections C ⋙ Profunctor.Sections.leftProj (PromonoidalCategory.tensor (C := C)) =
      (representablePartialTensor C).dom := rfl

/-- Strict right-leg commutation of `representableToSections` in `Span(Cat)`. -/
@[simp] theorem representableToSections_comp_rightProj (C : Type u) [Category.{v} C]
    [PromonoidalCategory.{v} C] :
    representableToSections C ⋙
        Profunctor.Sections.rightProj (PromonoidalCategory.tensor (C := C)) =
      (representablePartialTensor C).toFun := rfl

end PromonoidalCategory

namespace PartiallyMonoidalCategory

lemma pullback_id_naturality {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (T : C × C ⥤ C) (F : D ⥤ C × C) (G : D ⥤ C)
    (η : ∀ x : D, T.obj (F.obj x) ⟶ G.obj x)
    (hη : ∀ {x y : D} (g : x ⟶ y), T.map (F.map g) ≫ η y = η x ≫ G.map g)
    {x y : Functor.PullbackCat (𝟭 (C × C)) F} (f : x ⟶ y) :
    T.map f.fst ≫ eqToHom (congrArg T.obj y.eq) ≫ η y.snd =
      (eqToHom (congrArg T.obj x.eq) ≫ η x.snd) ≫ G.map f.snd := by
  have hf : f.fst = eqToHom x.eq ≫ F.map f.snd ≫ eqToHom y.eq.symm :=
    CategoryTheory.IsHomLift.fac' (𝟭 (C × C)) (F.map f.snd) f.fst
  rw [hf, T.map_comp, T.map_comp, Category.assoc, Category.assoc, Category.assoc]
  rw [eqToHom_map T x.eq]; congr 1
  rw [eqToHom_map T y.eq.symm, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
    Category.id_comp]
  exact hη f.snd

private def pullbackIdSection {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (F : D ⥤ C) : D ⥤ Functor.PullbackCat (𝟭 C) F where
  obj d := ⟨F.obj d, d, rfl⟩
  map f := ⟨F.map f, f, CategoryTheory.IsHomLift.of_commsq (𝟭 C) (F.map f) (F.map f) rfl rfl
    (by simp)⟩
  map_id _ := Functor.PullbackCat.hom_ext (F.map_id _) rfl
  map_comp _ _ := Functor.PullbackCat.hom_ext (F.map_comp _ _) rfl

private lemma id_preimage_eq {C : Type u₁} [Category.{v₁} C] {a b : C} (f : a ⟶ b) :
    (𝟭 C).preimage f = f := (𝟭 C).map_preimage f

open MonoidalCategory in
/-- Every monoidal category canonically defines a total cosieve `PartiallyMonoidalCategory`. -/
@[instance_reducible]
def ofMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PartiallyMonoidalCategory C where
  tensor := PartialFunctor.ofFunctor (MonoidalCategory.tensor C)
  tensorUnit := 𝟙_ C
  associator :=
    { hom := Functor.PullbackCat.sndFunctor (𝟭 (C × C)) ((MonoidalCategory.tensor C).prod (𝟭 C)) ⋙
        prod.associator C C C ⋙ pullbackIdSection ((𝟭 C).prod (MonoidalCategory.tensor C))
      inv := Functor.PullbackCat.sndFunctor (𝟭 (C × C)) ((𝟭 C).prod (MonoidalCategory.tensor C)) ⋙
        prod.inverseAssociator C C C ⋙ pullbackIdSection ((MonoidalCategory.tensor C).prod (𝟭 C))
      hdom_hom := rfl, hdom_inv := rfl
      natIso := NatIso.ofComponents
        (fun x ↦ eqToIso (congrArg (MonoidalCategory.tensor C).obj x.eq) ≪≫
          MonoidalCategory.associator x.snd.1.1 x.snd.1.2 x.snd.2)
        (fun f ↦ pullback_id_naturality (MonoidalCategory.tensor C)
          ((MonoidalCategory.tensor C).prod (𝟭 C))
          ({ obj := fun p : (C × C) × C ↦ p.1.1 ⊗ (p.1.2 ⊗ p.2)
             map := fun {p q : (C × C) × C} (g : p ⟶ q) ↦ g.1.1 ⊗ₘ (g.1.2 ⊗ₘ g.2) } :
            ((C × C) × C) ⥤ C)
          (fun p : (C × C) × C ↦ (MonoidalCategory.associator p.1.1 p.1.2 p.2).hom)
          (fun {p q : (C × C) × C} (g : p ⟶ q) ↦
            MonoidalCategory.associator_naturality g.1.1 g.1.2 g.2) f) }
  leftUnitor :=
    { hom := Functor.PullbackCat.sndFunctor (𝟭 (C × C)) (leftUnitFunctor (𝟙_ C))
      inv := pullbackIdSection (leftUnitFunctor (𝟙_ C))
      hdom_hom := rfl, hdom_inv := rfl
      natIso := NatIso.ofComponents
        (fun x ↦ eqToIso (congrArg (MonoidalCategory.tensor C).obj x.eq) ≪≫
          MonoidalCategory.leftUnitor (C := C) x.snd)
        (fun f ↦ pullback_id_naturality (MonoidalCategory.tensor C) (leftUnitFunctor (𝟙_ C)) (𝟭 C)
          (fun c ↦ (MonoidalCategory.leftUnitor c).hom)
          (fun g ↦ by
            change (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ _).hom = (λ_ _).hom ≫ g
            rw [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.leftUnitor_naturality g) f) }
  rightUnitor :=
    { hom := Functor.PullbackCat.sndFunctor (𝟭 (C × C)) (rightUnitFunctor (𝟙_ C))
      inv := pullbackIdSection (rightUnitFunctor (𝟙_ C))
      hdom_hom := rfl, hdom_inv := rfl
      natIso := NatIso.ofComponents
        (fun x ↦ eqToIso (congrArg (MonoidalCategory.tensor C).obj x.eq) ≪≫
          MonoidalCategory.rightUnitor (C := C) x.snd)
        (fun f ↦ pullback_id_naturality (MonoidalCategory.tensor C) (rightUnitFunctor (𝟙_ C)) (𝟭 C)
          (fun c ↦ (MonoidalCategory.rightUnitor c).hom)
          (fun g ↦ by
            change (g ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ g
            rw [MonoidalCategory.tensorHom_id]
            exact MonoidalCategory.rightUnitor_naturality g) f) }
  pentagon := by
    intro X₁ X₂ X₃ X₄ s₁₂ s₁₂_₃ s₁₂₃_₄ s_R1_4 h₁₂ h₁₂_₃ h₁₂₃_₄ h_R1_4
    dsimp only [PartialFunctor.ofFunctor, PartialFunctor.liftDomHom, pullbackIdSection] at *
    cases h₁₂; cases h₁₂_₃; cases h₁₂₃_₄; cases h_R1_4
    dsimp [NatIso.ofComponents, PartialFunctor.ofFunctor, PartialFunctor.id, PartialFunctor.prod,
      PartialFunctor.comp, PartialFunctor.tensorAssocLeft, PartialFunctor.tensorAssocRight,
      Iso.trans, eqToIso, Functor.comp, prod.associator]
    simp only [Functor.PullbackCat.sndFunctor_def, Category.id_comp, id_preimage_eq]
    change (𝟙 _ ≫ (𝟙 _ ≫ (α_ X₁ X₂ X₃).hom) ≫ 𝟙 _ ⊗ₘ 𝟙 _ ≫ 𝟙 _) ≫
        (𝟙 _ ≫ (α_ X₁ (X₂ ⊗ X₃) X₄).hom) ≫
        (𝟙 _ ≫ 𝟙 _ ⊗ₘ 𝟙 _ ≫ ((𝟙 _ ≫ (α_ X₂ X₃ X₄).hom) ≫
          (𝟙 _ ≫ 𝟙 _ ⊗ₘ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ⊗ₘ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)) ≫ 𝟙 _) =
      (𝟙 _ ≫ (α_ (X₁ ⊗ X₂) X₃ X₄).hom) ≫ 𝟙 _ ≫ (α_ X₁ X₂ (X₃ ⊗ X₄)).hom
    simp [MonoidalCategory.pentagon]
  triangle := by
    intro X Y s₁ s₂ sXY h₁ h₂ hXY
    dsimp only [PartialFunctor.ofFunctor, PartialFunctor.liftDomHom, pullbackIdSection] at *
    cases h₁; cases h₂; cases hXY
    dsimp [NatIso.ofComponents, PartialFunctor.ofFunctor, PartialFunctor.id, PartialFunctor.prod,
      PartialFunctor.comp, PartialFunctor.tensorAssocLeft, PartialFunctor.tensorAssocRight,
      PartialFunctor.tensorLeftUnit, PartialFunctor.tensorRightUnit, Iso.trans, eqToIso,
      Functor.comp, prod.associator, leftUnitFunctor, rightUnitFunctor]
    simp only [Functor.PullbackCat.sndFunctor_def, Category.comp_id, id_preimage_eq]
    change (𝟙 _ ≫ (α_ X (𝟙_ C) Y).hom) ≫ (𝟙 X ⊗ₘ 𝟙 _ ≫ (𝟙 _ ≫ (λ_ Y).hom) ≫ 𝟙 Y) =
      (𝟙 _ ≫ (𝟙 _ ≫ (ρ_ X).hom) ≫ 𝟙 X ⊗ₘ 𝟙 Y)
    simp [MonoidalCategory.triangle]

/-- The partial tensor of `ofMonoidalCategory` is a cosieve. -/
instance instIsCosieveOfMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (ofMonoidalCategory C).tensor.IsCosieve :=
  inferInstanceAs (PartialFunctor.ofFunctor (MonoidalCategory.tensor C)).IsCosieve

/-- Existence of a non-discrete, strictly partial cosieve `PartiallyMonoidalCategory` (realized on
`(Fin 2)ᵒᵖ` with unit `op 0` and `(op 1, op 1)` outside the domain of `tensor`). -/
theorem exists_strictly_partial_cosieve :
    ∃ (C : Type) (_ : SmallCategory C) (pm : PartiallyMonoidalCategory C),
      pm.tensor.IsCosieve ∧
      (∃ (x y : C) (_ : x ⟶ y), x ≠ y) ∧
      (∃ p : C × C, ¬ ∃ s : pm.tensor.Apex, pm.tensor.dom.obj s = p) := by
  let C := (Fin 2)ᵒᵖ
  let P : ObjectProperty (C × C) := fun p ↦ p.1.unop = 0 ∨ p.2.unop = 0
  have hcos : ∀ ⦃x y : C × C⦄, (x ⟶ y) → P x → P y := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨f, g⟩ (h | h)
    · left; exact Fin.le_zero_iff.mp (h ▸ f.unop.le)
    · right; exact Fin.le_zero_iff.mp (h ▸ g.unop.le)
  have hdis : P.ι.IsDiscreteOpfibration := Functor.isDiscreteOpfibration_objectProperty_ι P hcos
  let T : PartialFunctor.{0, 0} (C × C) C :=
    { Apex := P.FullSubcategory, dom := P.ι
      toFun :=
        { obj := fun x ↦ op (max x.obj.1.unop x.obj.2.unop)
          map := fun f ↦ op (homOfLE (max_le_max (P.ι.map f).1.unop.le (P.ι.map f).2.unop.le)) }
      domOpisofib := Functor.IsDiscreteOpfibration.isOpisofibration P.ι }
  have hiff : ∀ a b c : Fin 2,
      (a = 0 ∨ b = 0) ∧ (max a b = 0 ∨ c = 0) ↔ (b = 0 ∨ c = 0) ∧ (a = 0 ∨ max b c = 0) := by
    decide
  let pm : PartiallyMonoidalCategory C :=
    { tensor := T, tensorUnit := op (0 : Fin 2)
      associator :=
        { hom :=
            { obj := fun x ↦
                have hx1 : x.fst.obj.1.unop = max x.snd.1.obj.1.unop x.snd.1.obj.2.unop :=
                  congrArg (fun p : C × C ↦ p.1.unop) x.eq
                have hx2 : x.fst.obj.2.unop = x.snd.2.unop :=
                  congrArg (fun p : C × C ↦ p.2.unop) x.eq
                have h := (hiff x.snd.1.obj.1.unop x.snd.1.obj.2.unop x.snd.2.unop).mp
                  ⟨x.snd.1.property, by simpa only [P, hx1, hx2] using x.fst.property⟩
                ⟨⟨(x.snd.1.obj.1, op (max x.snd.1.obj.2.unop x.snd.2.unop)), h.2⟩,
                 (x.snd.1.obj.1, ⟨(x.snd.1.obj.2, x.snd.2), h.1⟩), rfl⟩
              map := fun f ↦
                ⟨ObjectProperty.homMk ((P.ι.map f.snd.1).1,
                  op (homOfLE (max_le_max (P.ι.map f.snd.1).2.unop.le f.snd.2.unop.le))),
                 ((P.ι.map f.snd.1).1, ObjectProperty.homMk ((P.ι.map f.snd.1).2, f.snd.2)),
                 CategoryTheory.IsHomLift.of_commsq _ _ _ rfl rfl
                   (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩ }
          inv :=
            { obj := fun y ↦
                have hy1 : y.fst.obj.1.unop = y.snd.1.unop :=
                  congrArg (fun p : C × C ↦ p.1.unop) y.eq
                have hy2 : y.fst.obj.2.unop = max y.snd.2.obj.1.unop y.snd.2.obj.2.unop :=
                  congrArg (fun p : C × C ↦ p.2.unop) y.eq
                have h := (hiff y.snd.1.unop y.snd.2.obj.1.unop y.snd.2.obj.2.unop).mpr
                  ⟨y.snd.2.property, by simpa only [P, hy1, hy2] using y.fst.property⟩
                ⟨⟨(op (max y.snd.1.unop y.snd.2.obj.1.unop), y.snd.2.obj.2), h.2⟩,
                 (⟨(y.snd.1, y.snd.2.obj.1), h.1⟩, y.snd.2.obj.2), rfl⟩
              map := fun f ↦
                ⟨ObjectProperty.homMk (op (homOfLE (max_le_max f.snd.1.unop.le
                  (P.ι.map f.snd.2).1.unop.le)), (P.ι.map f.snd.2).2),
                 (ObjectProperty.homMk (f.snd.1, (P.ι.map f.snd.2).1), (P.ι.map f.snd.2).2),
                 CategoryTheory.IsHomLift.of_commsq _ _ _ rfl rfl
                   (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩ }
          hdom_hom := rfl, hdom_inv := rfl
          natIso := NatIso.ofComponents (fun x ↦ eqToIso (by
            have h1 : x.fst.obj.1.unop = max x.snd.1.obj.1.unop x.snd.1.obj.2.unop :=
              congrArg (fun p : C × C ↦ p.1.unop) x.eq
            have h2 : x.fst.obj.2.unop = x.snd.2.unop := congrArg (fun p : C × C ↦ p.2.unop) x.eq
            change op (max x.fst.obj.1.unop x.fst.obj.2.unop) =
              op (max x.snd.1.obj.1.unop (max x.snd.1.obj.2.unop x.snd.2.unop))
            rw [h1, h2, max_assoc])) (fun _ ↦ Subsingleton.elim _ _) }
      leftUnitor :=
        { hom := Functor.PullbackCat.sndFunctor T.dom (leftUnitFunctor (op (0 : Fin 2)))
          inv := { obj := fun c ↦ ⟨⟨(op 0, c), Or.inl rfl⟩, c, rfl⟩
                   map := fun f ↦ ⟨ObjectProperty.homMk (𝟙 (op (0 : Fin 2)), f), f,
                     CategoryTheory.IsHomLift.of_commsq _ _ _ rfl rfl
                       (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩ }
          hdom_hom := rfl, hdom_inv := rfl
          natIso := NatIso.ofComponents (fun x ↦ eqToIso (by
            have h1 : x.fst.obj.1.unop = 0 := congrArg (fun p : C × C ↦ p.1.unop) x.eq
            have h2 : x.fst.obj.2.unop = x.snd.unop := congrArg (fun p : C × C ↦ p.2.unop) x.eq
            change op (max x.fst.obj.1.unop x.fst.obj.2.unop) = x.snd
            rw [h1, h2, max_eq_right (Fin.zero_le _)]; rfl)) (fun _ ↦ Subsingleton.elim _ _) }
      rightUnitor :=
        { hom := Functor.PullbackCat.sndFunctor T.dom (rightUnitFunctor (op (0 : Fin 2)))
          inv := { obj := fun c ↦ ⟨⟨(c, op 0), Or.inr rfl⟩, c, rfl⟩
                   map := fun f ↦ ⟨ObjectProperty.homMk (f, 𝟙 (op (0 : Fin 2))), f,
                     CategoryTheory.IsHomLift.of_commsq _ _ _ rfl rfl
                       (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩ }
          hdom_hom := rfl, hdom_inv := rfl
          natIso := NatIso.ofComponents (fun x ↦ eqToIso (by
            have h1 : x.fst.obj.1.unop = x.snd.unop := congrArg (fun p : C × C ↦ p.1.unop) x.eq
            have h2 : x.fst.obj.2.unop = 0 := congrArg (fun p : C × C ↦ p.2.unop) x.eq
            change op (max x.fst.obj.1.unop x.fst.obj.2.unop) = x.snd
            rw [h1, h2, max_eq_left (Fin.zero_le _)]; rfl)) (fun _ ↦ Subsingleton.elim _ _) }
      pentagon := fun _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _
      triangle := fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _ }
  have h10 : op (1 : Fin 2) ≠ op (0 : Fin 2) := fun h ↦ by cases congrArg unop h
  refine ⟨C, inferInstance, pm, hdis,
    ⟨op (1 : Fin 2), op (0 : Fin 2), op (homOfLE (Fin.zero_le 1)), h10⟩,
    ⟨(op (1 : Fin 2), op (1 : Fin 2)), fun ⟨s, hs⟩ ↦ ?_⟩⟩
  rcases s.property with h1 | h2
  · exact h10 (congrArg op ((congrArg (fun p : C × C ↦ p.1.unop) hs).symm.trans h1))
  · exact h10 (congrArg op ((congrArg (fun p : C × C ↦ p.2.unop) hs).symm.trans h2))

end PartiallyMonoidalCategory
end PartiallyMonoidal
end CategoryTheory
