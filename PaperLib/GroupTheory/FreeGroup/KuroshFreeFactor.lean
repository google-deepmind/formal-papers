module

public import PaperLib.GroupTheory.FreeGroup.FreeFactorSplitting
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

import Mathlib.Order.Prod.Lex.Basic

/-!
# Kurosh Free-Factor Intersection in Free Groups

This module proves the Kurosh free-factor intersection property for free groups via a two-stage
spanning arborescence in the action groupoid of cosets of a subgroup: if `A` is a free factor of a
free group `G` and `B ≤ G` is any subgroup, then `(A ⊓ B).subgroupOf B` is a free factor of `B`.

## Main results

* `IsFreeGroup.spanningTreeEndBasis`: explicit `FreeGroupBasis` of the vertex group at the root
  of a spanning arborescence in a free groupoid.
* `IsFreeGroup.isFreeFactor_inf_subgroupOf`: if `A` is a free factor of a free group `G` and
  `B ≤ G`, then `(A ⊓ B).subgroupOf B` is a free factor of `B`.
* `IsFreeGroup.isFreeFactor_of_le_isFreeFactor`: if `A` is a free factor of `G` and `A ≤ P`, then
  `A.subgroupOf P` is a free factor of `P`.
* `IsFreeGroup.isFreeFactor_inf`: the intersection of two free factors of a free group is a free
  factor.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory CategoryTheory.ActionCategory Quiver

namespace IsFreeGroup

section SpanningTreeBasis

variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
  (T : WideSubquiver (Symmetrify <| IsFreeGroupoid.Generators G))

/-- View a vertex of `T` as an object of `G`. -/
abbrev ofTree (a : T) : G := a

private abbrev toTree (a : G) : T := a

private abbrev ofTreeGen (a : T) : IsFreeGroupoid.Generators G := a

private abbrev toTreeGen (a : IsFreeGroupoid.Generators G) : T := a

/-- View a vertex of `IsFreeGroupoid.Generators G` as an object of `G`. -/
public abbrev ofGen (a : IsFreeGroupoid.Generators G) : G := a

/-- Morphism in `G` attached to an edge of the symmetrized generating quiver. -/
def treeEdgeHom {a b : T} (f : a ⟶ b) : ofTree T a ⟶ ofTree T b :=
  match f.val with
  | Sum.inl (e : ofTreeGen T a ⟶ ofTreeGen T b) => IsFreeGroupoid.of e
  | Sum.inr (e : ofTreeGen T b ⟶ ofTreeGen T a) => Groupoid.inv (IsFreeGroupoid.of e)

private lemma treeEdgeHom_inl {a b : T} (f : a ⟶ b) (e : ofTreeGen T a ⟶ ofTreeGen T b)
    (hf : f.val = Sum.inl e) : treeEdgeHom T f = IsFreeGroupoid.of e := by
  dsimp only [treeEdgeHom]; rw [hf]

private lemma treeEdgeHom_inr {a b : T} (f : a ⟶ b) (e : ofTreeGen T b ⟶ ofTreeGen T a)
    (hf : f.val = Sum.inr e) : treeEdgeHom T f = Groupoid.inv (IsFreeGroupoid.of e) := by
  dsimp only [treeEdgeHom]; rw [hf]

variable [Arborescence T]

/-- Root object of the spanning arborescence `T` viewed in `G`. -/
abbrev treeRoot : G := ofTree T (Quiver.root T)

/-- Morphism in `G` obtained by composing a path in `T` from the root. -/
def homOfPath : ∀ {a : T}, Path (Quiver.root T) a → (treeRoot T ⟶ ofTree T a)
  | _, Path.nil => 𝟙 (treeRoot T)
  | _, Path.cons p f => homOfPath p ≫ treeEdgeHom T f

/-- Canonical tree morphism from `treeRoot T` to `a : G`. -/
noncomputable def treeHom (a : G) : treeRoot T ⟶ a :=
  homOfPath T (default : Path (Quiver.root T) (toTree T a))

theorem treeHom_eq {a : T} (p : Path (Quiver.root T) a) :
    treeHom T (ofTree T a) = homOfPath T p :=
  congrArg (homOfPath T) (Unique.default_eq p)

@[simp]
theorem treeHom_root : treeHom T (treeRoot T) = 𝟙 (treeRoot T) :=
  treeHom_eq T Path.nil

/-- Conjugating any morphism `p : a ⟶ b` by tree paths to obtain an endomorphism at `treeRoot T`. -/
noncomputable def loopOfHom {a b : G} (p : a ⟶ b) : End (treeRoot T) :=
  .of (treeHom T a ≫ p ≫ Groupoid.inv (treeHom T b))

lemma loopOfHom_id (a : G) : loopOfHom T (𝟙 a) = 1 := by
  ext : 1
  dsimp only [loopOfHom]
  rw [Category.id_comp, Groupoid.comp_inv, End.one_asHom]

lemma loopOfHom_comp {a b c : G} (p : a ⟶ b) (q : b ⟶ c) :
    loopOfHom T (p ≫ q) = loopOfHom T q * loopOfHom T p := by
  ext : 1
  dsimp only [loopOfHom]
  rw [End.mul_asHom]
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc (Groupoid.inv (treeHom T b)) (treeHom T b), Groupoid.inv_comp,
    Category.id_comp]

lemma loopOfHom_inv {a b : G} (p : a ⟶ b) :
    loopOfHom T (Groupoid.inv p) = (loopOfHom T p)⁻¹ := by
  apply mul_left_cancel (a := loopOfHom T p)
  rw [← loopOfHom_comp, Groupoid.inv_comp, loopOfHom_id, mul_inv_cancel]

lemma loopOfHom_eq_id {a b : IsFreeGroupoid.Generators G} (e : a ⟶ b)
    (he : e ∈ wideSubquiverSymmetrify T a b) :
    loopOfHom T (IsFreeGroupoid.of e : ofGen a ⟶ ofGen b) = 1 := by
  ext : 1
  dsimp only [loopOfHom]
  rw [End.one_asHom]
  suffices h : treeHom T (ofGen a) ≫ (IsFreeGroupoid.of e : ofGen a ⟶ ofGen b) =
      treeHom T (ofGen b) by
    rw [← Category.assoc, h, Groupoid.comp_inv]
  rcases he with he | he
  · exact (treeHom_eq T
      (Path.cons (default : Path (Quiver.root T) (toTreeGen T a)) ⟨Sum.inl e, he⟩)).symm
  · have hstep :=
      treeHom_eq T (Path.cons (default : Path (Quiver.root T) (toTreeGen T b)) ⟨Sum.inr e, he⟩)
    have hstep' : treeHom T (ofGen a) =
        treeHom T (ofGen b) ≫ Groupoid.inv (IsFreeGroupoid.of e : ofGen a ⟶ ofGen b) := hstep
    rw [hstep', Category.assoc, Groupoid.inv_comp, Category.comp_id]

lemma loopOfHom_ne_one_of_ne_id {a : G} {p : a ⟶ a} (hp : p ≠ 𝟙 a) :
    loopOfHom T p ≠ 1 := by
  intro h1
  apply hp
  have hEq : treeHom T a ≫ p ≫ Groupoid.inv (treeHom T a) = 𝟙 (treeRoot T) := by
    have := congrArg End.asHom h1
    simpa only [loopOfHom, End.one_asHom] using this
  have h2 := congrArg (fun f ↦ Groupoid.inv (treeHom T a) ≫ f ≫ treeHom T a) hEq
  simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id, Category.id_comp] at h2
  rwa [← Category.assoc, Groupoid.inv_comp, Category.id_comp] at h2

private lemma loopOfHom_root_self (p : treeRoot T ⟶ treeRoot T) :
    loopOfHom T p = .of p := by
  ext : 1
  dsimp only [loopOfHom]
  have hinv : Groupoid.inv (𝟙 (treeRoot T)) = 𝟙 (treeRoot T) := by
    simpa only [Category.id_comp] using Groupoid.comp_inv (𝟙 (treeRoot T))
  rw [treeHom_root, hinv, Category.id_comp, Category.comp_id]

private lemma functor_map_homOfPath_eq_one {X : Type u} [Group X]
    (F' : G ⥤ CategoryTheory.SingleObj X)
    (hF' : ∀ {a b : IsFreeGroupoid.Generators G} (e : a ⟶ b),
      e ∈ wideSubquiverSymmetrify T a b → F'.map (IsFreeGroupoid.of e) = 1)
    {a : T} (p : Path (Quiver.root T) a) : F'.map (homOfPath T p) = 1 := by
  induction p with
  | nil => rw [homOfPath, F'.map_id, CategoryTheory.SingleObj.id_as_one]
  | cons p e ih =>
    rw [homOfPath, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul, ih, mul_one]
    rcases e with ⟨e | e, eT⟩
    · exact hF' e (Or.inl eT)
    · let e' : ofTreeGen T _ ⟶ ofTreeGen T _ := e
      have hmul : F'.map (IsFreeGroupoid.of e' : ofTree T _ ⟶ ofTree T _) *
          F'.map (Groupoid.inv (IsFreeGroupoid.of e' : ofTree T _ ⟶ ofTree T _)) =
          (1 : X) := by
        rw [← CategoryTheory.SingleObj.comp_as_mul, ← F'.map_comp, Groupoid.inv_comp, F'.map_id,
          CategoryTheory.SingleObj.id_as_one]
      have he : F'.map (treeEdgeHom T ⟨Sum.inr e, eT⟩) =
          (F'.map (IsFreeGroupoid.of e' : ofTree T _ ⟶ ofTree T _) : X)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [he, hF' e' (Or.inr eT), inv_one]

/-- Explicit `FreeGroupBasis` for `End (treeRoot T)` on the non-tree edges of a spanning
arborescence `T` in a free groupoid. -/
noncomputable def spanningTreeEndBasis :
    FreeGroupBasis
      ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ :
        Set (Total (IsFreeGroupoid.Generators G)))
      (End (treeRoot T)) := by
  classical
  refine FreeGroupBasis.ofUniqueLift
    ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ :
      Set (Total (IsFreeGroupoid.Generators G)))
    (fun e ↦ loopOfHom T (IsFreeGroupoid.of e.val.hom)) ?_
  intro X _ f
  let f' : (a b : IsFreeGroupoid.Generators G) → (a ⟶ b) → X := fun a b e ↦
    if h : e ∈ wideSubquiverSymmetrify T a b then 1 else f ⟨⟨a, b, e⟩, h⟩
  rcases IsFreeGroupoid.unique_lift f' with ⟨F', hF', uF'⟩
  let φ : End (treeRoot T) →* X :=
    { toFun := fun y ↦ F'.map y.asHom
      map_one' := by rw [End.one_asHom, F'.map_id, CategoryTheory.SingleObj.id_as_one]
      map_mul' := fun y₁ y₂ ↦ by
        rw [End.mul_asHom, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul] }
  refine ⟨φ, ?_, ?_⟩
  · have hTree : ∀ {a b : IsFreeGroupoid.Generators G} (e : a ⟶ b),
        e ∈ wideSubquiverSymmetrify T a b → F'.map (IsFreeGroupoid.of e) = 1 := fun e he ↦ by
      rw [hF' _ _ e]; simp only [f', he, ↓reduceDIte]
    have hHom : ∀ z : G, F'.map (treeHom T z) = 1 :=
      fun z ↦ functor_map_homOfPath_eq_one T F' hTree (default : Path (Quiver.root T) (toTree T z))
    rintro ⟨⟨a, b, e⟩, h⟩
    have hinv : F'.map (Groupoid.inv (treeHom T (ofGen b))) = (1 : X) := by
      let q := treeHom T (ofGen b)
      have hmul : F'.map q * F'.map (Groupoid.inv q) = (1 : X) := by
        rw [← CategoryTheory.SingleObj.comp_as_mul, ← F'.map_comp, Groupoid.inv_comp, F'.map_id,
          CategoryTheory.SingleObj.id_as_one]
      rwa [hHom (ofGen b), one_mul] at hmul
    let eHom : ofGen a ⟶ ofGen b := IsFreeGroupoid.of e
    have h1 : φ (loopOfHom T eHom) = F'.map eHom := by
      dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, loopOfHom]
      rw [F'.map_comp, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul,
        CategoryTheory.SingleObj.comp_as_mul, hHom, hinv, one_mul, mul_one]
    refine (h1.trans (hF' a b e)).trans ?_
    dsimp only [f']
    split_ifs with h'
    · exact (h h').elim
    · rfl
  · intro E hE
    let FE : G ⥤ CategoryTheory.SingleObj X :=
      { obj := fun _ ↦ ()
        map := fun p ↦ E (loopOfHom T p)
        map_id := fun a ↦ by rw [loopOfHom_id, E.map_one, CategoryTheory.SingleObj.id_as_one]
        map_comp := fun p q ↦ by
          rw [loopOfHom_comp, E.map_mul, CategoryTheory.SingleObj.comp_as_mul] }
    have hFE : FE = F' := by
      apply uF'
      intro a b e
      change E (loopOfHom T (IsFreeGroupoid.of e)) = dite _ _ _
      split_ifs with h
      · rw [loopOfHom_eq_id T e h, E.map_one]
      · exact hE ⟨⟨a, b, e⟩, h⟩
    ext x
    have hloop : loopOfHom T x.asHom = x := by
      ext : 1
      dsimp only [loopOfHom]
      have hinv : Groupoid.inv (𝟙 (treeRoot T)) = 𝟙 (treeRoot T) := by
        simpa only [Category.id_comp] using Groupoid.comp_inv (𝟙 (treeRoot T))
      rw [treeHom_root, hinv, Category.id_comp, Category.comp_id]
    have hx := congrArg (fun H : G ⥤ CategoryTheory.SingleObj X ↦ H.map x.asHom) hFE
    change E (loopOfHom T x.asHom) = φ x at hx
    rwa [hloop] at hx

theorem spanningTreeEndBasis_apply
    (e : ↥((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ :
      Set (Total (IsFreeGroupoid.Generators G)))) :
    spanningTreeEndBasis T e = loopOfHom T (IsFreeGroupoid.of e.val.hom) := by
  classical
  change (FreeGroup.lift (fun x : ↥((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ :
      Set (Total (IsFreeGroupoid.Generators G))) ↦
    loopOfHom T (IsFreeGroupoid.of x.val.hom))) (FreeGroup.of e) = _
  exact FreeGroup.lift_apply_of

end SpanningTreeBasis

end IsFreeGroup

section KuroshFreeGroup

private structure FreeAct (X V : Type u) [MulAction (FreeGroup X) V] : Type u where
  toAct : ActionCategory (FreeGroup X) V

private lemma freeAct_eq_objEquiv {X V : Type u} [MulAction (FreeGroup X) V] (v : FreeAct X V) :
    v = ⟨ActionCategory.objEquiv (FreeGroup X) V v.toAct.back⟩ := by
  cases v with | mk v₁ => cases v₁; rfl

private instance instGroupoidFreeAct (X V : Type u) [MulAction (FreeGroup X) V] :
    Groupoid (FreeAct X V) where
  Hom a b := a.toAct ⟶ b.toAct
  id a := 𝟙 a.toAct
  comp f g := f ≫ g
  inv f := Groupoid.inv f
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

private def freeActHom {X V : Type u} [MulAction (FreeGroup X) V] {a b : FreeAct X V}
    (g : FreeGroup X) (h : g • a.toAct.back = b.toAct.back) : a ⟶ b :=
  (⟨g, h⟩ : a.toAct ⟶ b.toAct)

private lemma freeActHom_ext {X V : Type u} [MulAction (FreeGroup X) V] {a b : FreeAct X V}
    {p q : a ⟶ b} (h : p.hom = q.hom) : p = q := by
  cases p; cases q; congr

private def actHom {G V : Type u} [Group G] [MulAction G V]
    {a b : ActionCategory G V} (p : a ⟶ b) : G := p.hom

private lemma actionCategory_inv_hom {X V : Type u} [MulAction (FreeGroup X) V]
    {a b : ActionCategory (FreeGroup X) V} (p : a ⟶ b) :
    actHom (Groupoid.inv p) = (actHom p)⁻¹ := by
  have hmul := ActionCategory.comp_hom (Groupoid.inv p) p
  have h1 : actHom (Groupoid.inv p ≫ p) = 1 := by
    change (Groupoid.inv p ≫ p).hom = (1 : FreeGroup X)
    rw [Groupoid.inv_comp, ActionCategory.id_hom]
  have hmul' : actHom p * actHom (Groupoid.inv p) = 1 :=
    (show actHom p * actHom (Groupoid.inv p) = (Groupoid.inv p ≫ p).hom from hmul.symm).trans h1
  exact eq_inv_of_mul_eq_one_right hmul'

private instance instIsFreeGroupoidFreeAct (X V : Type u) [MulAction (FreeGroup X) V] :
    IsFreeGroupoid (FreeAct X V) where
  quiverGenerators :=
    ⟨fun a b ↦ { e : X // FreeGroup.of e • a.toAct.back = b.toAct.back }⟩
  of := fun e ↦ freeActHom (FreeGroup.of e.val) e.property
  unique_lift := by
    intro H _ f
    let f' : X → (V → H) ⋊[_root_.mulAutArrow] FreeGroup X := fun e ↦
      ⟨fun b ↦ @f ⟨Functor.elementsMk _ () ((FreeGroup.of e)⁻¹ • b)⟩
          ⟨Functor.elementsMk _ () b⟩ ⟨e, smul_inv_smul _ b⟩,
        FreeGroup.of e⟩
    let F' : FreeGroup X →* (V → H) ⋊[_root_.mulAutArrow] FreeGroup X := FreeGroup.lift f'
    have hF' : ∀ x, F' (FreeGroup.of x) = f' x := fun _ ↦ FreeGroup.lift_apply_of
    have uF' : ∀ (F'' : FreeGroup X →* (V → H) ⋊[_root_.mulAutArrow] FreeGroup X),
        (∀ x, F'' (FreeGroup.of x) = f' x) → F'' = F' :=
      fun F'' hF'' ↦ FreeGroup.ext_hom _ _ fun x ↦ (hF'' x).trans (hF' x).symm
    have hRight : SemidirectProduct.rightHom.comp F' = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun x ↦ by simp [hF', f']
    let U := ActionCategory.uncurry F' (DFunLike.ext_iff.mp hRight)
    let uncur : FreeAct X V ⥤ CategoryTheory.SingleObj H :=
      { obj := fun _ ↦ ()
        map := fun {a b} p ↦ U.map p
        map_id := fun a ↦ U.map_id a.toAct
        map_comp := fun p q ↦ U.map_comp p q }
    refine ⟨uncur, ?_, ?_⟩
    · intro a b e
      cases a with | mk a₁ => cases a₁ with | mk a₀ =>
      cases b with | mk b₁ => cases b₁ with | mk b₀ =>
      change V at a₀ b₀
      rcases e with ⟨e, h⟩
      change (F' (FreeGroup.of e)).left b₀ = _
      rw [hF']
      have hba : (FreeGroup.of e)⁻¹ • b₀ = a₀ := inv_smul_eq_iff.mpr h.symm
      subst hba
      rfl
    · intro E hE
      let E' : ActionCategory (FreeGroup X) V ⥤ CategoryTheory.SingleObj H :=
        { obj := fun _ ↦ ()
          map := fun {a b} p ↦ E.map (show (⟨a⟩ : FreeAct X V) ⟶ ⟨b⟩ from p)
          map_id := fun a ↦ E.map_id ⟨a⟩
          map_comp := fun p q ↦ E.map_comp p q }
      have hcur : ActionCategory.curry E' = F' := by
        apply uF'
        intro e
        ext b
        · change @CategoryTheory.Functor.map (FreeAct X V) _ (CategoryTheory.SingleObj H) _ E
              ⟨Functor.elementsMk _ () ((FreeGroup.of e)⁻¹ • b)⟩
              ⟨Functor.elementsMk _ () b⟩ (ActionCategory.homOfPair b (FreeGroup.of e)) =
            (f' e).left b
          convert! hE ⟨Functor.elementsMk _ () ((FreeGroup.of e)⁻¹ • b)⟩
            ⟨Functor.elementsMk _ () b⟩ ⟨e, smul_inv_smul _ b⟩
        · rfl
      refine Functor.hext (fun _ ↦ rfl) ?_
      intro a b p
      induction a with | mk a
      induction b with | mk b
      revert a b p
      refine ActionCategory.cases ?_
      intro t g
      refine heq_of_eq ?_
      change E.map (ActionCategory.homOfPair t g) = (F' g).left t
      rw [← hcur]
      rfl

private lemma isFreeFactor_closure_image {G : Type u} [Group G] {ι : Type u}
    (b : FreeGroupBasis ι G) (J : Set ι) :
    Group.IsFreeFactor G (Subgroup.closure (b '' J)) := by
  classical
  let H_J : Subgroup G := Subgroup.closure (b '' J)
  let H_rest : Subgroup G := Subgroup.closure (b '' Jᶜ)
  let ePart : ↥J ⊕ ↥(Jᶜ) ≃ ι := Equiv.Set.sumCompl J
  let fwd : FreeGroup (↥J ⊕ ↥(Jᶜ)) →* Monoid.Coprod (FreeGroup (↥J)) (FreeGroup (↥(Jᶜ))) :=
    FreeGroup.lift (Sum.elim (fun x ↦ Monoid.Coprod.inl (FreeGroup.of x))
      (fun x ↦ Monoid.Coprod.inr (FreeGroup.of x)))
  let bwd : Monoid.Coprod (FreeGroup (↥J)) (FreeGroup (↥(Jᶜ))) →* FreeGroup (↥J ⊕ ↥(Jᶜ)) :=
    Monoid.Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr)
  let eSum : FreeGroup (↥J ⊕ ↥(Jᶜ)) ≃* Monoid.Coprod (FreeGroup (↥J)) (FreeGroup (↥(Jᶜ))) :=
    MonoidHom.toMulEquiv fwd bwd
      (FreeGroup.ext_hom _ _ fun x ↦ by cases x <;> simp [fwd, bwd])
      (Monoid.Coprod.hom_ext
        (FreeGroup.ext_hom _ _ fun x ↦ by simp [fwd, bwd])
        (FreeGroup.ext_hom _ _ fun x ↦ by simp [fwd, bwd]))
  let eFree : Monoid.Coprod (FreeGroup (↥J)) (FreeGroup (↥(Jᶜ))) ≃* G :=
    eSum.symm.trans ((FreeGroup.freeGroupCongr ePart).trans b.repr.symm)
  have hinl (e : ↥J) : eFree (Monoid.Coprod.inl (FreeGroup.of e)) = b e.val := by
    have h1 : eSum.symm (Monoid.Coprod.inl (FreeGroup.of e)) = FreeGroup.of (Sum.inl e) := by
      simp [eSum, bwd]
    change b.repr.symm (FreeGroup.freeGroupCongr ePart
      (eSum.symm (Monoid.Coprod.inl (FreeGroup.of e)))) = _
    rw [h1]
    rfl
  have hinr (e : ↥(Jᶜ)) : eFree (Monoid.Coprod.inr (FreeGroup.of e)) = b e.val := by
    have h1 : eSum.symm (Monoid.Coprod.inr (FreeGroup.of e)) = FreeGroup.of (Sum.inr e) := by
      simp [eSum, bwd]
    change b.repr.symm (FreeGroup.freeGroupCongr ePart
      (eSum.symm (Monoid.Coprod.inr (FreeGroup.of e)))) = _
    rw [h1]
    rfl
  have hL : Subgroup.map (eFree.toMonoidHom.comp Monoid.Coprod.inl) ⊤ = H_J := by
    rw [← FreeGroup.closure_range_of (↥J), MonoidHom.map_closure, ← Set.range_comp]
    refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
    · rintro _ ⟨e, rfl⟩
      change eFree (Monoid.Coprod.inl (FreeGroup.of e)) ∈ H_J
      rw [hinl e]
      exact Subgroup.subset_closure ⟨e.val, e.property, rfl⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [← hinl ⟨e, he⟩]
      exact Subgroup.subset_closure ⟨⟨e, he⟩, rfl⟩
  have hR : Subgroup.map (eFree.toMonoidHom.comp Monoid.Coprod.inr) ⊤ = H_rest := by
    rw [← FreeGroup.closure_range_of (↥(Jᶜ)), MonoidHom.map_closure, ← Set.range_comp]
    refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
    · rintro _ ⟨e, rfl⟩
      change eFree (Monoid.Coprod.inr (FreeGroup.of e)) ∈ H_rest
      rw [hinr e]
      exact Subgroup.subset_closure ⟨e.val, e.property, rfl⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [← hinr ⟨e, he⟩]
      exact Subgroup.subset_closure ⟨⟨e, he⟩, rfl⟩
  let eL : FreeGroup (↥J) ≃* H_J :=
    (MulEquiv.ofBijective (eFree.toMonoidHom.comp Monoid.Coprod.inl).rangeRestrict
      ⟨fun _ _ h ↦ Monoid.Coprod.inl_injective (eFree.injective (congrArg Subtype.val h)),
       MonoidHom.rangeRestrict_surjective _⟩).trans
      (MulEquiv.subgroupCongr (by rw [MonoidHom.range_eq_map, hL]))
  let eR : FreeGroup (↥(Jᶜ)) ≃* H_rest :=
    (MulEquiv.ofBijective (eFree.toMonoidHom.comp Monoid.Coprod.inr).rangeRestrict
      ⟨fun _ _ h ↦ Monoid.Coprod.inr_injective (eFree.injective (congrArg Subtype.val h)),
       MonoidHom.rangeRestrict_surjective _⟩).trans
      (MulEquiv.subgroupCongr (by rw [MonoidHom.range_eq_map, hR]))
  exact Group.isFreeFactor_iff.mpr
    ⟨H_rest, Monoid.Coprod.bijective_of_mulEquiv_congr eFree eL eR (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

private lemma freeAct_isFreeFactor_inf_aux {ιA ιK : Type u}
    (B : Subgroup (FreeGroup (ιA ⊕ ιK))) :
    Group.IsFreeFactor B
      (((FreeGroup.map Sum.inl : FreeGroup ιA →* FreeGroup (ιA ⊕ ιK)).range ⊓ B).subgroupOf B) := by
  classical
  let X := ιA ⊕ ιK
  let F := FreeGroup X
  let inl : FreeGroup ιA →* F := FreeGroup.map Sum.inl
  let A : Subgroup F := inl.range
  let V := F ⧸ B
  let r₀ : V := (1 : F)
  let inOrb (v : V) : Prop := ∃ a : FreeGroup ιA, inl a • r₀ = v
  let lenSetA (v : V) : Set ℕ :=
    { n : ℕ | ∃ w : List (ιA × Bool), w.length = n ∧ (inl (FreeGroup.mk w)) • r₀ = v }
  let lenSetTot (v : V) : Set ℕ :=
    { n : ℕ | ∃ w : List (X × Bool), w.length = n ∧ (FreeGroup.mk w) • r₀ = v }
  let dA (v : V) : ℕ := sInf (lenSetA v)
  let dTot (v : V) : ℕ := sInf (lenSetTot v)
  have hlenTot_ne : ∀ v : V, (lenSetTot v).Nonempty := fun v ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨w, hw⟩ := Quot.exists_rep g
    refine ⟨w.length, w, rfl, ?_⟩
    have hgw : FreeGroup.mk w = g := hw
    rw [hgw]
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
    rw [mul_one]
  have hA_step : ∀ v : V, inOrb v → v ≠ r₀ →
      ∃ (u : FreeAct X V)
        (e : Quiver.Hom (V := Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V)))
          u ⟨ActionCategory.objEquiv F V v⟩),
        inOrb u.toAct.back ∧ dA u.toAct.back < dA v ∧
          ∃ a : ιA, (match e with | .inl e => e.val | .inr e => e.val) = Sum.inl a := by
    intro v ⟨a, ha⟩ hne
    have hneA : (lenSetA v).Nonempty := by
      obtain ⟨w, hw⟩ := Quot.exists_rep a
      exact ⟨w.length, w, rfl, (show FreeGroup.mk w = a from hw) ▸ ha⟩
    obtain ⟨w, hwlen, hwa⟩ := Nat.sInf_mem hneA
    cases w with
    | nil =>
      exfalso
      apply hne
      have : FreeGroup.mk ([] : List (ιA × Bool)) = 1 := rfl
      rw [this, map_one, one_smul] at hwa
      exact hwa.symm
    | cons p t =>
      rcases p with ⟨x, b⟩
      let v' : V := (inl (FreeGroup.mk t)) • r₀
      have hv'Orb : inOrb v' := ⟨FreeGroup.mk t, rfl⟩
      have hdA_lt : dA v' < dA v := by
        dsimp only [dA]
        rw [← hwlen, List.length_cons]
        exact Nat.lt_succ_of_le (Nat.sInf_le ⟨t, rfl, rfl⟩)
      have hcons : FreeGroup.mk ((x, b) :: t) = FreeGroup.mk [(x, b)] * FreeGroup.mk t := rfl
      rw [hcons, map_mul, mul_smul] at hwa
      let u : FreeAct X V := ⟨ActionCategory.objEquiv F V v'⟩
      cases b with
      | true =>
        have hstep : FreeGroup.of (Sum.inl x : X) • v' = v := by
          simpa [show inl (FreeGroup.mk [(x, true)]) = FreeGroup.of (Sum.inl x : X)
            from rfl, v'] using hwa
        exact ⟨u, Sum.inl ⟨Sum.inl x, hstep⟩, hv'Orb, hdA_lt, x, rfl⟩
      | false =>
        have hstep : FreeGroup.of (Sum.inl x : X) • v = v' := by
          have hinv : (FreeGroup.of (Sum.inl x : X))⁻¹ • v' = v := by
            simpa [show inl (FreeGroup.mk [(x, false)]) =
              (FreeGroup.of (Sum.inl x : X))⁻¹ from rfl, v'] using hwa
          rw [← hinv, smul_inv_smul]
        exact ⟨u, Sum.inr ⟨Sum.inl x, hstep⟩, hv'Orb, hdA_lt, x, rfl⟩
  have hTot_step : ∀ v : V, v ≠ r₀ →
      ∃ (u : FreeAct X V)
        (e : Quiver.Hom (V := Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V)))
          u ⟨ActionCategory.objEquiv F V v⟩),
        dTot u.toAct.back < dTot v := by
    intro v hne
    obtain ⟨w, hwlen, hwa⟩ := Nat.sInf_mem (hlenTot_ne v)
    cases w with
    | nil =>
      exfalso
      apply hne
      have : FreeGroup.mk ([] : List (X × Bool)) = 1 := rfl
      rw [this, one_smul] at hwa
      exact hwa.symm
    | cons p t =>
      rcases p with ⟨x, b⟩
      let v' : V := (FreeGroup.mk t) • r₀
      have hd_lt : dTot v' < dTot v := by
        dsimp only [dTot]
        rw [← hwlen, List.length_cons]
        exact Nat.lt_succ_of_le (Nat.sInf_le ⟨t, rfl, rfl⟩)
      have hcons : FreeGroup.mk ((x, b) :: t) = FreeGroup.mk [(x, b)] * FreeGroup.mk t := rfl
      rw [hcons, mul_smul] at hwa
      let u : FreeAct X V := ⟨ActionCategory.objEquiv F V v'⟩
      cases b with
      | true =>
        have hstep : FreeGroup.of x • v' = v := by
          simpa [show FreeGroup.mk [(x, true)] = FreeGroup.of x from rfl, v'] using hwa
        exact ⟨u, Sum.inl ⟨x, hstep⟩, hd_lt⟩
      | false =>
        have hstep : FreeGroup.of x • v = v' := by
          have hinv : (FreeGroup.of x)⁻¹ • v' = v := by
            simpa [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from rfl, v'] using hwa
          rw [← hinv, smul_inv_smul]
        exact ⟨u, Sum.inr ⟨x, hstep⟩, hd_lt⟩
  let parent (v : FreeAct X V) (hv : v.toAct.back ≠ r₀) :
      Σ u : FreeAct X V,
        Quiver.Hom (V := Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V))) u v :=
    if hOrb : inOrb v.toAct.back then
      let h := hA_step v.toAct.back hOrb hv
      ⟨h.choose, by rcases v with ⟨⟨vb⟩⟩; exact h.choose_spec.choose⟩
    else
      let h := hTot_step v.toAct.back hv
      ⟨h.choose, by rcases v with ⟨⟨vb⟩⟩; exact h.choose_spec.choose⟩
  let T : WideSubquiver (Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V))) :=
    fun u v ↦ { e | ∃ hv : v.toAct.back ≠ r₀, (parent v hv).1 = u ∧ HEq (parent v hv).2 e }
  let μ (v : FreeAct X V) : ℕ ×ₗ ℕ :=
    toLex (if inOrb v.toAct.back then 0 else 1,
      if inOrb v.toAct.back then dA v.toAct.back else dTot v.toAct.back)
  have hμ_lt : ∀ {u v : FreeAct X V}, (Quiver.Hom (V := T) u v) → μ u < μ v := by
    rintro u v ⟨e, hv, rfl, he⟩
    dsimp only [parent]
    split_ifs with hOrb
    · have hspec := (hA_step v.toAct.back hOrb hv).choose_spec.choose_spec
      have huOrb : inOrb (hA_step v.toAct.back hOrb hv).choose.toAct.back := hspec.1
      have hlt : dA (hA_step v.toAct.back hOrb hv).choose.toAct.back < dA v.toAct.back := hspec.2.1
      simp only [μ, hOrb, huOrb, ↓reduceIte]
      exact Prod.Lex.right _ hlt
    · have hspec := (hTot_step v.toAct.back hv).choose_spec.choose_spec
      by_cases huOrb : inOrb (hTot_step v.toAct.back hv).choose.toAct.back
      · simp only [μ, hOrb, huOrb, ↓reduceIte]
        exact Prod.Lex.left _ _ zero_lt_one
      · simp only [μ, hOrb, huOrb, ↓reduceIte]
        exact Prod.Lex.right _ hspec
  let rootAct : FreeAct X V := ⟨ActionCategory.objEquiv F V r₀⟩
  have huniq : ∀ b : T, Unique (Quiver.Path (V := T) rootAct b) := fun b ↦
    ⟨Classical.inhabited_of_nonempty (by
      induction b using (InvImage.wf μ wellFounded_lt).induction with
      | h v ih =>
        by_cases hv : v.toAct.back = r₀
        · have hvEq : v = rootAct :=
            (freeAct_eq_objEquiv v).trans
              (congrArg (fun x ↦ (⟨ActionCategory.objEquiv F V x⟩ : FreeAct X V)) hv)
          subst hvEq
          exact ⟨Quiver.Path.nil⟩
        · let eT : Quiver.Hom (V := T) (parent v hv).1 v :=
            ⟨(parent v hv).2, hv, rfl, HEq.rfl⟩
          obtain ⟨p⟩ := ih (parent v hv).1 (hμ_lt eT)
          exact ⟨p.cons eT⟩), by
      have hμ_le : ∀ {a c : FreeAct X V}, Quiver.Path (V := T) a c → μ a ≤ μ c := by
        intro a c p
        induction p with
        | nil => exact le_rfl
        | cons _ e ih => exact le_of_lt (lt_of_le_of_lt ih (hμ_lt e))
      have huniq_arr : ∀ {a₁ a₂ c : FreeAct X V} (e₁ : Quiver.Hom (V := T) a₁ c)
          (e₂ : Quiver.Hom (V := T) a₂ c), a₁ = a₂ ∧ HEq e₁ e₂ := by
        rintro a₁ a₂ c ⟨e₁, hv₁, rfl, he₁⟩ ⟨e₂, hv₂, h2, he₂⟩
        refine ⟨h2, ?_⟩
        subst h2
        exact Subtype.heq_iff_coe_eq (fun _ ↦ by rfl) |>.mpr (eq_of_heq (he₁.symm.trans he₂))
      suffices ∀ (p q : Quiver.Path (V := T) rootAct b), p = q by
        intro p; exact this p _
      intro p q
      induction p with
      | nil =>
        rcases q with _ | ⟨q, f⟩
        · rfl
        · exact False.elim (lt_irrefl _ (lt_of_le_of_lt (hμ_le q) (hμ_lt f)))
      | cons p e ih =>
        rcases q with _ | ⟨q, f⟩
        · exact False.elim (lt_irrefl _ (lt_of_le_of_lt (hμ_le p) (hμ_lt e)))
        · rcases huniq_arr e f with ⟨rfl, ⟨⟩⟩
          rw [ih]⟩
  let _ : Quiver.Arborescence T := { root := rootAct, uniquePath := huniq }
  let S_total : Set (Total (IsFreeGroupoid.Generators (FreeAct X V))) :=
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  let bEnd : FreeGroupBasis (↥(S_totalᶜ)) (End (IsFreeGroup.treeRoot T)) :=
    IsFreeGroup.spanningTreeEndBasis T
  let eRoot : End (IsFreeGroup.treeRoot T) ≃* End (ActionCategory.objEquiv F V r₀) :=
    { toFun := fun f ↦ End.of f.asHom
      invFun := fun f ↦ End.of f.asHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eEnd : End (IsFreeGroup.treeRoot T) ≃* B :=
    eRoot.trans (ActionCategory.endMulEquivSubgroup B)
  let bB : FreeGroupBasis (↥(S_totalᶜ)) B := bEnd.map eEnd
  let J_A0 : Set (↥(S_totalᶜ)) :=
    { e | inOrb e.val.left.toAct.back ∧ ∃ a : ιA, e.val.hom.val = Sum.inl a }
  let H_A0 : Subgroup B := Subgroup.closure (bB '' J_A0)
  have hb_freeFactor : Group.IsFreeFactor B H_A0 := isFreeFactor_closure_image bB J_A0
  have hparent_inOrb : ∀ (v : FreeAct X V) (hv : v.toAct.back ≠ r₀) (hOrb : inOrb v.toAct.back),
      (parent v hv).1 = (hA_step v.toAct.back hOrb hv).choose ∧
      ∃ a : ιA, (match (parent v hv).2 with | .inl e => e.val | .inr e => e.val) = Sum.inl a := by
    intro v hv hOrb
    cases v with | mk v₁ => cases v₁ with | mk vb =>
    rename_i obj
    cases obj
    rcases (hA_step _ hOrb hv).choose_spec.choose_spec.2.2 with ⟨a, ha⟩
    have hpar : parent _ hv =
        ⟨(hA_step _ hOrb hv).choose, (hA_step _ hOrb hv).choose_spec.choose⟩ := by
      dsimp only [parent]; simp only [hOrb, ↓reduceDIte]
    have hfst : (parent _ hv).1 = (hA_step _ hOrb hv).choose := congrArg Sigma.fst hpar
    have hsnd : HEq (parent _ hv).2 (hA_step _ hOrb hv).choose_spec.choose :=
      (Sigma.ext_iff.mp hpar).2
    refine ⟨hfst, a, ?_⟩
    have hlbl : ∀ {u₁ u₂ : FreeAct X V}
        (e₁ : Quiver.Hom (V := Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V)))
          u₁ { toAct := { obj := PUnit.unit, val := vb } })
        (e₂ : Quiver.Hom (V := Quiver.Symmetrify (IsFreeGroupoid.Generators (FreeAct X V)))
          u₂ { toAct := { obj := PUnit.unit, val := vb } }),
        u₁ = u₂ → HEq e₁ e₂ →
        Sum.elim (fun e ↦ e.val) (fun e ↦ e.val) e₁ =
            Sum.elim (fun e ↦ e.val) (fun e ↦ e.val) e₂ := by
      rintro u _ e₁ e₂ rfl h
      cases eq_of_heq h
      rfl
    trans Sum.elim (fun e ↦ e.val) (fun e ↦ e.val) (parent _ hv).2
    · cases (parent _ hv).2 <;> rfl
    · rw [hlbl _ _ hfst hsnd]
      cases h : (hA_step _ hOrb hv).choose_spec.choose <;> (rw [h] at ha; exact ha)
  have hT_path_inA : ∀ {v : FreeAct X V} (hv : inOrb v.toAct.back),
      (IsFreeGroup.treeHom T v).hom ∈ A := by
    intro v hv
    induction v using (InvImage.wf μ wellFounded_lt).induction with
    | h w ih =>
      by_cases hw : w.toAct.back = r₀
      · have hwEq : w = rootAct :=
          (freeAct_eq_objEquiv w).trans
            (congrArg (fun x ↦ (⟨ActionCategory.objEquiv F V x⟩ : FreeAct X V)) hw)
        subst hwEq
        rw [show rootAct = IsFreeGroup.treeRoot T from rfl, IsFreeGroup.treeHom_root T]
        exact (ActionCategory.id_hom (IsFreeGroup.treeRoot T).toAct).symm ▸ Subgroup.one_mem A
      · let eT : Quiver.Hom (V := T) (parent w hw).1 w := ⟨(parent w hw).2, hw, rfl, HEq.rfl⟩
        let p0 : Quiver.Path (V := T) (Quiver.root T) (parent w hw).1 :=
          (huniq (parent w hw).1).default
        have hhom : IsFreeGroup.treeHom T w =
            IsFreeGroup.treeHom T (parent w hw).1 ≫ IsFreeGroup.treeEdgeHom T eT := by
          have h1 := IsFreeGroup.treeHom_eq T (p0.cons eT)
          have h2 : IsFreeGroup.homOfPath T (p0.cons eT) =
              IsFreeGroup.homOfPath T p0 ≫ IsFreeGroup.treeEdgeHom T eT := rfl
          have h3 := (IsFreeGroup.treeHom_eq T p0).symm
          exact h1.trans (h2.trans (by rw [h3]))
        rw [hhom]
        change (CategoryStruct.comp (obj := ActionCategory (FreeGroup X) V)
          (IsFreeGroup.treeHom T (parent w hw).1) (IsFreeGroup.treeEdgeHom T eT)).hom ∈ A
        rw [ActionCategory.comp_hom]
        obtain ⟨hp1, a, hmatch⟩ := hparent_inOrb w hw hv
        have hspec := (hA_step w.toAct.back hv hw).choose_spec.choose_spec
        have hpu : inOrb (parent w hw).1.toAct.back := by
          rw [hp1]; exact hspec.1
        have hprev : (IsFreeGroup.treeHom T (parent w hw).1).hom ∈ A :=
          ih (parent w hw).1 (hμ_lt eT) hpu
        refine Subgroup.mul_mem A ?_ hprev
        rcases hev : eT.val with g | g
        · rw [IsFreeGroup.treeEdgeHom_inl T eT g hev]
          have hgev : (parent w hw).2 = Sum.inl g := hev
          rw [hgev] at hmatch
          have hg : g.val = Sum.inl a := hmatch
          change FreeGroup.of g.val ∈ A
          rw [hg]
          exact ⟨FreeGroup.of a, rfl⟩
        · rw [IsFreeGroup.treeEdgeHom_inr T eT g hev]
          have hgev : (parent w hw).2 = Sum.inr g := hev
          rw [hgev] at hmatch
          have hg : g.val = Sum.inl a := hmatch
          let p : w.toAct ⟶ (parent w hw).1.toAct :=
            (IsFreeGroupoid.of g : IsFreeGroup.ofTree T w ⟶ IsFreeGroup.ofTree T (parent w hw).1)
          change actHom (Groupoid.inv p) ∈ A
          rw [actionCategory_inv_hom p]
          have hp1' : actHom p = FreeGroup.of (Sum.inl a) := by
            change FreeGroup.of g.val = _; rw [hg]
          rw [hp1']
          exact A.inv_mem ⟨FreeGroup.of a, rfl⟩
  have hH_A0_eq : H_A0 = (A ⊓ B).subgroupOf B := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨e, ⟨hOrb, a, ha⟩, rfl⟩
      let eHom : IsFreeGroup.ofGen e.val.left ⟶ IsFreeGroup.ofGen e.val.right :=
        IsFreeGroupoid.of e.val.hom
      have he_end : bB e = eEnd (IsFreeGroup.loopOfHom T eHom) := by
        dsimp only [bB, bEnd]
        rw [FreeGroupBasis.map_apply, IsFreeGroup.spanningTreeEndBasis_apply]
      refine ⟨?_, (bB e).property⟩
      change ((bB e : B) : F) ∈ A
      rw [he_end]
      change ((CategoryStruct.comp (obj := ActionCategory (FreeGroup X) V)
          (IsFreeGroup.treeHom T (IsFreeGroup.ofGen e.val.left))
          (CategoryStruct.comp (obj := ActionCategory (FreeGroup X) V)
            eHom (Groupoid.inv (IsFreeGroup.treeHom T (IsFreeGroup.ofGen e.val.right))))).hom) ∈ A
      rw [ActionCategory.comp_hom, ActionCategory.comp_hom]
      have hOrbR : inOrb e.val.right.toAct.back := by
        rcases hOrb with ⟨a₀, ha₀⟩
        have heq : FreeGroup.of e.val.hom.val • e.val.left.toAct.back =
            e.val.right.toAct.back := e.val.hom.property
        rw [ha, ← ha₀, ← mul_smul] at heq
        refine ⟨FreeGroup.of a * a₀, ?_⟩
        dsimp only [inl]
        rw [map_mul, FreeGroup.map.of]
        exact heq
      have h1 : (IsFreeGroup.treeHom T (IsFreeGroup.ofGen e.val.left)).hom ∈ A :=
        hT_path_inA hOrb
      have h2 : eHom.hom ∈ A := by
        change FreeGroup.of e.val.hom.val ∈ A; rw [ha]; exact ⟨FreeGroup.of a, rfl⟩
      have h3 : (Groupoid.inv (IsFreeGroup.treeHom T (IsFreeGroup.ofGen e.val.right))).hom ∈ A := by
        let p : (IsFreeGroup.treeRoot T).toAct ⟶ (IsFreeGroup.ofGen e.val.right).toAct :=
          IsFreeGroup.treeHom T (IsFreeGroup.ofGen e.val.right)
        change actHom (Groupoid.inv p) ∈ A
        rw [actionCategory_inv_hom p]
        exact A.inv_mem (hT_path_inA hOrbR)
      exact A.mul_mem (A.mul_mem h3 h2) h1
    · rintro ⟨x, hxB⟩ ⟨⟨a, rfl⟩, -⟩
      obtain ⟨w, hw⟩ := Quot.exists_rep a
      have haw : FreeGroup.mk w = a := hw
      have hwB : (inl (FreeGroup.mk w)) • r₀ = r₀ := by
        change QuotientGroup.mk (inl (FreeGroup.mk w) * (1 : F)) = QuotientGroup.mk (1 : F)
        rw [mul_one, haw, QuotientGroup.eq]
        simpa using hxB
      have hstep : ∀ (l : List (ιA × Bool)) (c y : V), inOrb c →
          (∀ hcy : (inl (FreeGroup.mk l)) • c = y,
            eEnd (IsFreeGroup.loopOfHom T
              (freeActHom (a := ⟨ActionCategory.objEquiv F V c⟩)
                (b := ⟨ActionCategory.objEquiv F V y⟩) (inl (FreeGroup.mk l)) hcy)) ∈ H_A0) := by
        intro l
        induction l with
        | nil =>
          intro c y _ hcy
          have h1 : inl (FreeGroup.mk ([] : List (ιA × Bool))) = 1 := by
            change inl 1 = 1; exact map_one _
          have hcy' : c = y := by simpa [h1] using hcy
          subst hcy'
          have hp : freeActHom (X := X) (V := V)
              (a := ⟨ActionCategory.objEquiv F V c⟩) (b := ⟨ActionCategory.objEquiv F V c⟩)
              (inl (FreeGroup.mk [])) hcy = 𝟙 _ := by
            apply freeActHom_ext; exact h1
          rw [hp, IsFreeGroup.loopOfHom_id, map_one]
          exact H_A0.one_mem
        | cons q t ih =>
          rcases q with ⟨a₁, b₁⟩
          intro c y hcOrb hcy
          have hcons :
              FreeGroup.mk ((a₁, b₁) :: t) = FreeGroup.mk [(a₁, b₁)] * FreeGroup.mk t := rfl
          rw [hcons, map_mul, mul_smul] at hcy
          let c₁ : V := (inl (FreeGroup.mk t)) • c
          have hc₁Orb : inOrb c₁ := by
            rcases hcOrb with ⟨a₀, ha₀⟩
            exact ⟨FreeGroup.mk t * a₀, by simp [c₁, ← ha₀, mul_smul]⟩
          let p₁ : (⟨ActionCategory.objEquiv F V c⟩ : FreeAct X V) ⟶
              ⟨ActionCategory.objEquiv F V c₁⟩ :=
            freeActHom (inl (FreeGroup.mk t)) rfl
          let p₂ : (⟨ActionCategory.objEquiv F V c₁⟩ : FreeAct X V) ⟶
              ⟨ActionCategory.objEquiv F V y⟩ :=
            freeActHom (inl (FreeGroup.mk [(a₁, b₁)])) hcy
          have hfac : freeActHom (X := X) (V := V)
              (a := ⟨ActionCategory.objEquiv F V c⟩) (b := ⟨ActionCategory.objEquiv F V y⟩)
              (inl (FreeGroup.mk ((a₁, b₁) :: t)))
              (by rw [hcons, map_mul, mul_smul]; exact hcy) = p₁ ≫ p₂ := by
            apply freeActHom_ext
            change _ = (CategoryStruct.comp (obj := ActionCategory (FreeGroup X) V) p₁ p₂).hom
            rw [ActionCategory.comp_hom]
            change inl (FreeGroup.mk ((a₁, b₁) :: t)) =
              inl (FreeGroup.mk [(a₁, b₁)]) * inl (FreeGroup.mk t)
            rw [hcons, map_mul]
          rw [hfac, IsFreeGroup.loopOfHom_comp, map_mul]
          refine H_A0.mul_mem ?_ (ih c c₁ hcOrb rfl)
          cases b₁ with
          | true =>
            let eG : Total (IsFreeGroupoid.Generators (FreeAct X V)) :=
              ⟨⟨ActionCategory.objEquiv F V c₁⟩, ⟨ActionCategory.objEquiv F V y⟩,
                ⟨Sum.inl a₁, hcy⟩⟩
            have hp2 : p₂ = IsFreeGroupoid.of eG.hom := rfl
            rw [hp2]
            by_cases heT : eG ∈ S_total
            · rw [IsFreeGroup.loopOfHom_eq_id T eG.hom heT, map_one]
              exact H_A0.one_mem
            · have hb : bB ⟨eG, heT⟩ =
                  eEnd (IsFreeGroup.loopOfHom T (IsFreeGroupoid.of eG.hom)) := by
                dsimp only [bB, bEnd]
                rw [FreeGroupBasis.map_apply, IsFreeGroup.spanningTreeEndBasis_apply]
              rw [← hb]
              exact Subgroup.subset_closure ⟨⟨eG, heT⟩, ⟨hc₁Orb, a₁, rfl⟩, rfl⟩
          | false =>
            have hy' : FreeGroup.of (Sum.inl a₁ : X) • y = c₁ := by
              have hinv : (FreeGroup.of (Sum.inl a₁ : X))⁻¹ • c₁ = y := hcy
              rw [← hinv, smul_inv_smul]
            have hyOrb : inOrb y := by
              rcases hc₁Orb with ⟨a₀, ha₀⟩
              refine ⟨(FreeGroup.of a₁)⁻¹ * a₀, ?_⟩
              rw [map_mul, mul_smul, ha₀]
              exact hcy
            let eG : Total (IsFreeGroupoid.Generators (FreeAct X V)) :=
              ⟨⟨ActionCategory.objEquiv F V y⟩, ⟨ActionCategory.objEquiv F V c₁⟩,
                ⟨Sum.inl a₁, hy'⟩⟩
            have hp2 : p₂ = Groupoid.inv (IsFreeGroupoid.of eG.hom) := rfl
            rw [hp2, IsFreeGroup.loopOfHom_inv, map_inv]
            refine H_A0.inv_mem ?_
            by_cases heT : eG ∈ S_total
            · rw [IsFreeGroup.loopOfHom_eq_id T eG.hom heT, map_one]
              exact H_A0.one_mem
            · have hb : bB ⟨eG, heT⟩ =
                  eEnd (IsFreeGroup.loopOfHom T (IsFreeGroupoid.of eG.hom)) := by
                dsimp only [bB, bEnd]
                rw [FreeGroupBasis.map_apply, IsFreeGroup.spanningTreeEndBasis_apply]
              rw [← hb]
              exact Subgroup.subset_closure ⟨⟨eG, heT⟩, ⟨hyOrb, a₁, rfl⟩, rfl⟩
      have hres := hstep w r₀ r₀ ⟨1, by simp⟩ hwB
      have hval : eEnd (IsFreeGroup.loopOfHom T
          (freeActHom (a := IsFreeGroup.treeRoot T) (b := IsFreeGroup.treeRoot T)
            (inl (FreeGroup.mk w)) hwB)) = ⟨inl a, hxB⟩ := by
        apply Subtype.ext
        have hloop : IsFreeGroup.loopOfHom T
            (freeActHom (a := IsFreeGroup.treeRoot T) (b := IsFreeGroup.treeRoot T)
              (inl (FreeGroup.mk w)) hwB) =
            CategoryTheory.End.of
              (freeActHom (a := IsFreeGroup.treeRoot T) (b := IsFreeGroup.treeRoot T)
                (inl (FreeGroup.mk w)) hwB) :=
          IsFreeGroup.loopOfHom_root_self T _
        rw [hloop]
        exact haw ▸ rfl
      change ⟨inl a, hxB⟩ ∈ H_A0
      rw [← hval]
      exact hres
  rwa [← hH_A0_eq]

/-- **Kurosh free-factor intersection in free groups**: if `A` is a free factor of a free group `G`
and `B ≤ G` is any subgroup, then `(A ⊓ B).subgroupOf B` is a free factor of `B`. -/
theorem IsFreeGroup.isFreeFactor_inf_subgroupOf {G : Type u} [Group G] [IsFreeGroup G]
    {A B : Subgroup G} (hA : Group.IsFreeFactor G A) :
    Group.IsFreeFactor B ((A ⊓ B).subgroupOf B) := by
  obtain ⟨K, hAK⟩ := Group.isFreeFactor_iff.mp hA
  let eAK := MulEquiv.ofBijective _ hAK
  have _ : IsFreeGroup A := inferInstance
  have _ : IsFreeGroup K := inferInstance
  let ιA := IsFreeGroup.Generators A
  let ιK := IsFreeGroup.Generators K
  let e : FreeGroup (ιA ⊕ ιK) ≃* G :=
    (IsFreeGroup.freeGroupSumEquivCoprod ιA ιK).trans
      ((MulEquiv.coprodCongr (IsFreeGroup.toFreeGroup A).symm
        (IsFreeGroup.toFreeGroup K).symm).trans eAK)
  have hmap : ∀ u : FreeGroup ιA,
      e (FreeGroup.map Sum.inl u) = (((IsFreeGroup.toFreeGroup A).symm u : A) : G) := fun u ↦ by
    change eAK (MulEquiv.coprodCongr (IsFreeGroup.toFreeGroup A).symm
      (IsFreeGroup.toFreeGroup K).symm
      (IsFreeGroup.freeGroupSumEquivCoprod ιA ιK (FreeGroup.map Sum.inl u))) = _
    rw [IsFreeGroup.freeGroupSumEquivCoprod_apply_map_inl]
    rfl
  let B' : Subgroup (FreeGroup (ιA ⊕ ιK)) := B.comap e.toMonoidHom
  let A' : Subgroup (FreeGroup (ιA ⊕ ιK)) := (FreeGroup.map Sum.inl : FreeGroup ιA →* _).range
  have hA' : A' = A.comap e.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      change e (FreeGroup.map Sum.inl a) ∈ A
      rw [hmap a]
      exact ((IsFreeGroup.toFreeGroup A).symm a).property
    · intro hxA
      let a : FreeGroup ιA := IsFreeGroup.toFreeGroup A ⟨e x, hxA⟩
      have hex : e (FreeGroup.map Sum.inl a) = e x := by
        rw [hmap a]
        simp [a]
      exact ⟨a, e.injective hex⟩
  have hB'ff := freeAct_isFreeFactor_inf_aux B'
  have hBmap : B'.map e.toMonoidHom = B :=
    Subgroup.map_comap_eq_self fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩
  let eB : B' ≃* B := (e.subgroupMap B').trans (MulEquiv.subgroupCongr hBmap)
  have heB_val : ∀ z : B', (eB z : G) = e z.val := fun _ ↦ rfl
  have hMap := hB'ff.map_mulEquiv eB
  have hEq : Subgroup.map eB.toMonoidHom ((A' ⊓ B').subgroupOf B') = (A ⊓ B).subgroupOf B := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hxB'⟩, ⟨hxA', _⟩, hxy⟩
      have hyx : e x = y := (heB_val ⟨x, hxB'⟩).symm.trans (congrArg Subtype.val hxy)
      subst hyx
      rw [hA'] at hxA'
      exact ⟨hxA', hy⟩
    · rintro ⟨hyA, _⟩
      have hyB' : e.symm y ∈ B' := by
        change e (e.symm y) ∈ B
        rwa [e.apply_symm_apply]
      refine ⟨⟨e.symm y, hyB'⟩, ⟨?_, hyB'⟩, ?_⟩
      · rw [hA']
        simpa using hyA
      · exact Subtype.ext ((heB_val ⟨e.symm y, hyB'⟩).trans (e.apply_symm_apply y))
  change Group.IsFreeFactor (↥B) (Subgroup.map eB.toMonoidHom ((A' ⊓ B').subgroupOf B')) at hMap
  rwa [hEq] at hMap

/-- **Kurosh free-factor inheritance**: if `A` is a free factor of a free group `G` and `A ≤ P`,
then `A.subgroupOf P` is a free factor of `P`. -/
theorem IsFreeGroup.isFreeFactor_of_le_isFreeFactor {G : Type u} [Group G] [IsFreeGroup G]
    {A P : Subgroup G} (hA : Group.IsFreeFactor G A) (hAP : A ≤ P) :
    Group.IsFreeFactor P (A.subgroupOf P) := by
  have h := isFreeFactor_inf_subgroupOf (B := P) hA
  rwa [inf_eq_left.mpr hAP] at h

/-- The intersection of two free factors of a free group `G` is again a free factor of `G`. -/
theorem IsFreeGroup.isFreeFactor_inf {G : Type u} [Group G] [IsFreeGroup G]
    {A B : Subgroup G} (hA : Group.IsFreeFactor G A) (hB : Group.IsFreeFactor G B) :
    Group.IsFreeFactor G (A ⊓ B) :=
  Group.IsFreeFactor.trans inf_le_right (isFreeFactor_inf_subgroupOf hA) hB

end KuroshFreeGroup

end
