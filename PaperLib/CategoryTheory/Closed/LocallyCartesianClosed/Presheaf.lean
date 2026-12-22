module

public import PaperLib.CategoryTheory.HigherToposAlgebra.UniversalColimit
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Local Cartesian Closure and Universal Colimits in Presheaf Categories and Simplicial Sets

This module establishes that every locally Cartesian closed category has pullback-preserving slice
base-change functors `Over.pullback f` and universal colimits of every existing shape, constructs
an explicit dependent-product slice pushforward `overPushforward f` right adjoint to
`Over.pullback f` in any functor-to-types category `D ⥤ Type (max w v u)` (including all presheaf
categories `Cᵒᵖ ⥤ Type (max w v u)`), and specializes local Cartesian closure and universal
colimits to simplicial sets `SSet.{u}` with concrete nontrivial witnesses.

## Main definitions

- **Slice pushforward for `D ⥤ Type (max w v u)` (`PaperLib.CategoryTheory.FunctorToTypes`)**:
  - `PaperLib.CategoryTheory.FunctorToTypes.chosenPullbacks`,
    `PaperLib.CategoryTheory.FunctorToTypes.OverPushforwardObj`,
    `PaperLib.CategoryTheory.FunctorToTypes.overPushforwardObjFunctor`,
    `PaperLib.CategoryTheory.FunctorToTypes.overPushforward`,
    `PaperLib.CategoryTheory.FunctorToTypes.overPullbackPushforwardAdj`.
- **Simplicial sets (`PaperLib.SSet`)**:
  - `PaperLib.SSet.chosenPullbacks`.

## Main results

- **Universal colimits from local Cartesian closure (`PaperLib.CategoryTheory`)**:
  - `PaperLib.CategoryTheory.IsLocallyCartesianClosed.isLeftAdjoint_pullback`,
    `PaperLib.CategoryTheory.IsLocallyCartesianClosed.preservesColimitsOfSize_pullback`,
    `PaperLib.CategoryTheory.IsLocallyCartesianClosed.preservesFiniteColimits_pullback`,
    `PaperLib.CategoryTheory.IsLocallyCartesianClosed.hasUniversalColimitsOfShape`.
- **Local Cartesian closure and universal colimits for `D ⥤ Type (max w v u)`**:
  - `PaperLib.CategoryTheory.FunctorToTypes.isLocallyCartesianClosed`,
    `PaperLib.CategoryTheory.FunctorToTypes.preservesColimitsOfSize_pullback`,
    `PaperLib.CategoryTheory.FunctorToTypes.preservesFiniteColimits_pullback`,
    `PaperLib.CategoryTheory.FunctorToTypes.hasUniversalColimitsOfShape`.
- **Simplicial sets (`PaperLib.SSet`)**:
  - `PaperLib.SSet.isLocallyCartesianClosed`,
    `PaperLib.SSet.preservesColimitsOfSize_pullback`,
    `PaperLib.SSet.preservesFiniteColimits_pullback`,
    `PaperLib.SSet.hasUniversalColimitsOfShape`.

## References

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Universitext, Springer-Verlag, New York, 1992.
- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  Oxford University Press, 2002, DOI: `10.1093/oso/9780198515982.001.0001`.
* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

public section

universe w'' w' w v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

/-! ### 1. Universal Colimits from Local Cartesian Closure -/

section LCCUniversalColimits

/-- In a locally Cartesian closed category `C`, every slice base-change functor `Over.pullback f`
is a left adjoint. -/
theorem IsLocallyCartesianClosed.isLeftAdjoint_pullback
    {C : Type*} [Category* C] [ChosenPullbacks C] (h : IsLocallyCartesianClosed C)
    {Y X : C} (f : Y ⟶ X) : (Over.pullback f).IsLeftAdjoint := by
  have hL : (ChosenPullbacksAlong.pullback f).IsLeftAdjoint :=
    isLocallyCartesianClosed_iff.mp h f
  exact ⟨(ChosenPullbacksAlong.pullback f).rightAdjoint,
    ⟨(Adjunction.ofIsLeftAdjoint (ChosenPullbacksAlong.pullback f)).ofNatIsoLeft
      (ChosenPullbacksAlong.pullbackIsoOverPullback f)⟩⟩

/-- In a locally Cartesian closed category `C`, every slice base-change functor `Over.pullback f`
preserves colimits of arbitrary size. -/
theorem IsLocallyCartesianClosed.preservesColimitsOfSize_pullback
    {C : Type*} [Category* C] [ChosenPullbacks C] (h : IsLocallyCartesianClosed C)
    {Y X : C} (f : Y ⟶ X) : PreservesColimitsOfSize.{w', w} (Over.pullback f) := by
  have : (Over.pullback f).IsLeftAdjoint := h.isLeftAdjoint_pullback f
  exact (Adjunction.ofIsLeftAdjoint (Over.pullback f)).leftAdjoint_preservesColimits

/-- In a locally Cartesian closed category `C`, every slice base-change functor `Over.pullback f`
preserves finite colimits. -/
theorem IsLocallyCartesianClosed.preservesFiniteColimits_pullback
    {C : Type*} [Category* C] [ChosenPullbacks C] (h : IsLocallyCartesianClosed C)
    {Y X : C} (f : Y ⟶ X) : PreservesFiniteColimits (Over.pullback f) := by
  have : PreservesColimitsOfSize.{0, 0} (Over.pullback f) :=
    h.preservesColimitsOfSize_pullback f
  exact PreservesColimitsOfSize.preservesFiniteColimits (Over.pullback f)

/-- Every locally Cartesian closed category `C` has universal colimits of every shape `J` for
which `C` admits colimits of shape `J`. -/
theorem IsLocallyCartesianClosed.hasUniversalColimitsOfShape
    {C : Type u} [Category.{v} C] [ChosenPullbacks C] (h : IsLocallyCartesianClosed C)
    (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    HasUniversalColimitsOfShape J C := by
  rw [hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback]
  intro T S f
  have : PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
    h.preservesColimitsOfSize_pullback f
  infer_instance

end LCCUniversalColimits

/-! ### 2. Explicit Slice Pushforward and Local Cartesian Closure for `D ⥤ Type (max w v u)` -/

namespace FunctorToTypes

open ConcreteCategory

section ChosenPullbacksDef

/-- Canonical `ChosenPullbacks` structure on the functor category `D ⥤ Type (max w v u)`, given
along every natural transformation `f : P ⟶ Q` by `ChosenPullbacksAlong.ofHasPullbacksAlong f`. -/
@[expose, instance_reducible]
noncomputable def chosenPullbacks (D : Type u) [Category.{v} D] :
    ChosenPullbacks (D ⥤ Type (max w v u)) :=
  fun {_ _} f ↦ ChosenPullbacksAlong.ofHasPullbacksAlong f

/-- Definitional unfolding of `FunctorToTypes.chosenPullbacks`. -/
theorem chosenPullbacks_def (D : Type u) [Category.{v} D] :
    @chosenPullbacks.{w, v, u} D _ =
      fun {_ _} f ↦ ChosenPullbacksAlong.ofHasPullbacksAlong f := rfl

/-- Evaluating `FunctorToTypes.chosenPullbacks D` on a morphism `f` gives
`ChosenPullbacksAlong.ofHasPullbacksAlong f`. -/
@[simp, grind =]
lemma chosenPullbacks_apply (D : Type u) [Category.{v} D]
    {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) :
    chosenPullbacks D f = ChosenPullbacksAlong.ofHasPullbacksAlong f := rfl

end ChosenPullbacksDef

section SlicePushforward

variable {D : Type u} [Category.{v} D]

/-- Sections of `Y : Over P` over the comma fiber `(d ↓ D) ×_Q P` of a morphism `f : P ⟶ Q` in
`D ⥤ Type (max w v u)`. Each element over `d : D` consists of a base point `base : Q.obj d` and a
natural family of lifts `sec α p hp : Y.left.obj d'` for all morphisms `α : d ⟶ d'` and points
`p : P.obj d'` satisfying `f.app d' p = Q.map α base`. -/
structure OverPushforwardObj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) (d : D) :
    Type (max w v u) where
  /-- Base point in `Q.obj d`. -/
  base : Q.obj d
  /-- Section assigning a point in `Y.left.obj d'` to each `(α : d ⟶ d', p : P.obj d')` in the
  fiber over `Q.map α base`. -/
  sec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d'), f.app d' p = Q.map α base → Y.left.obj d'
  /-- Compatibility with the projection `Y.hom : Y.left ⟶ P`. -/
  hom_sec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d') (hp : f.app d' p = Q.map α base),
    Y.hom.app d' (sec α p hp) = p
  /-- Naturality of the section along morphisms `β : d' ⟶ d''` in `D`. -/
  naturality : ∀ {d' d'' : D} (α : d ⟶ d') (β : d' ⟶ d'') (p : P.obj d')
    (hp : f.app d' p = Q.map α base),
    Y.left.map β (sec α p hp) =
      sec (α ≫ β) (P.map β p)
        (by
          rw [← types_comp_apply (P.map β) (f.app d''), congr_hom (f.naturality β) p,
            types_comp_apply, hp, Q.map_comp, types_comp_apply])

/-- Extensionality for `OverPushforwardObj`: two local sections agree if and only if they have the
same base point and evaluate identically on every `(α : d ⟶ d', p)` over it. -/
@[ext]
lemma OverPushforwardObj.ext {P Q : D ⥤ Type (max w v u)} {f : P ⟶ Q} {Y : Over P} {d : D}
    {s t : OverPushforwardObj f Y d}
    (hbase : s.base = t.base)
    (hsec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d')
      (hs : f.app d' p = Q.map α s.base) (ht : f.app d' p = Q.map α t.base),
      s.sec α p hs = t.sec α p ht) :
    s = t := by
  cases s with
  | mk bs ss hs ns =>
    cases t with
    | mk bt st ht nt =>
      dsimp at hbase
      subst hbase
      congr
      funext d' α p h
      exact hsec α p h h

private lemma OverPushforwardObj.sec_congr {P Q : D ⥤ Type (max w v u)} {f : P ⟶ Q}
    {Y : Over P} {d : D} {s t : OverPushforwardObj f Y d} (hst : s = t)
    {d' : D} {α α' : d ⟶ d'} (hα : α = α') {p p' : P.obj d'} (hp : p = p')
    (hs : f.app d' p = Q.map α s.base) (ht : f.app d' p' = Q.map α' t.base) :
    s.sec α p hs = t.sec α' p' ht := by
  subst hst; subst hα; subst hp; rfl

/-- Presheaf of local sections `(d ↦ OverPushforwardObj f Y d) : D ⥤ Type (max w v u)`
associated to `f : P ⟶ Q` and `Y : Over P`. -/
@[expose]
def overPushforwardObjFunctor {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) :
    D ⥤ Type (max w v u) where
  obj d := OverPushforwardObj f Y d
  map {d₁ d₂} γ := ↾fun s ↦
    { base := Q.map γ s.base
      sec := fun {d'} α p hp ↦
        s.sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply])
      hom_sec := fun {d'} α p hp ↦
        s.hom_sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply])
      naturality := fun {d' d''} α β p hp ↦ by
        refine (s.naturality (γ ≫ α) β p
          (by rw [hp, Q.map_comp, types_comp_apply])).trans ?_
        have hsec : ∀ (δ : d₁ ⟶ d''), (γ ≫ α) ≫ β = δ →
            ∀ (h' : f.app d'' (P.map β p) = Q.map δ s.base),
            s.sec ((γ ≫ α) ≫ β) (P.map β p)
              (by
                rw [← types_comp_apply (P.map β) (f.app d''),
                  congr_hom (f.naturality β) p, types_comp_apply, hp, Q.map_comp,
                  types_comp_apply, Q.map_comp, types_comp_apply]) =
              s.sec δ (P.map β p) h' := by
          rintro δ rfl _; rfl
        exact hsec (γ ≫ α ≫ β) (Category.assoc γ α β) _ }
  map_id d := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
    apply OverPushforwardObj.ext
    · simp
    · intro d' α p hs ht
      change s.sec (𝟙 d ≫ α) p _ = s.sec α p ht
      have hsec : ∀ (δ : d ⟶ d'), 𝟙 d ≫ α = δ →
          ∀ (h₁ : f.app d' p = Q.map (𝟙 d ≫ α) s.base)
          (h₂ : f.app d' p = Q.map δ s.base),
          s.sec (𝟙 d ≫ α) p h₁ = s.sec δ p h₂ := by
        rintro δ rfl _ _; rfl
      exact hsec α (Category.id_comp α) _ ht
  map_comp {d₁ d₂ d₃} γ₁ γ₂ :=
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · simp
      · intro d' α p hs ht
        change s.sec ((γ₁ ≫ γ₂) ≫ α) p _ = s.sec (γ₁ ≫ γ₂ ≫ α) p _
        have hsec : ∀ (δ : d₁ ⟶ d'), (γ₁ ≫ γ₂) ≫ α = δ →
            ∀ (h₁ : f.app d' p = Q.map ((γ₁ ≫ γ₂) ≫ α) s.base)
            (h₂ : f.app d' p = Q.map δ s.base),
            s.sec ((γ₁ ≫ γ₂) ≫ α) p h₁ = s.sec δ p h₂ := by
          rintro δ rfl _ _; rfl
        exact hsec (γ₁ ≫ γ₂ ≫ α) (Category.assoc γ₁ γ₂ α) _ _

/-- Dependent product (pushforward) functor `Over P ⥤ Over Q` along `f : P ⟶ Q` in the functor
category `D ⥤ Type (max w v u)`. -/
@[expose]
def overPushforward {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) : Over P ⥤ Over Q where
  obj Y := Over.mk
    ({ app := fun _ ↦ ↾fun s ↦ s.base
       naturality := fun _ _ _ ↦ rfl } : overPushforwardObjFunctor f Y ⟶ Q)
  map {Y Y'} g := Over.homMk
    ({ app := fun d ↦ ↾fun s ↦
        { base := s.base
          sec := fun {d'} α p hp ↦ g.left.app d' (s.sec α p hp)
          hom_sec := fun {d'} α p hp ↦ by
            have hw : (g.left ≫ Y'.hom).app d' (s.sec α p hp) =
                Y.hom.app d' (s.sec α p hp) := congr_hom (congr_app (Over.w g) d') _
            exact hw.trans (s.hom_sec α p hp)
          naturality := fun {d' d''} α β p hp ↦ by
            have hnat : Y'.left.map β (g.left.app d' (s.sec α p hp)) =
                g.left.app d'' (Y.left.map β (s.sec α p hp)) :=
              (congr_hom (g.left.naturality β) (s.sec α p hp)).symm
            rw [hnat, s.naturality α β p hp] }
       naturality := fun {d₁ d₂} γ ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
          apply OverPushforwardObj.ext
          · rfl
          · intro d' α p _ _
            rfl } : overPushforwardObjFunctor f Y ⟶ overPushforwardObjFunctor f Y')
    rfl
  map_id Y := Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · rfl
      · intro d' α p _ _
        rfl
  map_comp g h := Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · rfl
      · intro d' α p _ _
        rfl

/-- Definitional description of `(overPushforward f).obj Y`. -/
theorem overPushforward_obj_def {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) :
    (overPushforward f).obj Y =
      Over.mk
        ({ app := fun _ ↦ ↾fun s ↦ s.base
           naturality := fun _ _ _ ↦ rfl } : overPushforwardObjFunctor f Y ⟶ Q) :=
  rfl

/-- Underlying presheaf of `(overPushforward f).obj Y` evaluates at `d : D` to
`OverPushforwardObj f Y d`. -/
lemma overPushforward_obj_left_obj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    (d : D) : ((overPushforward f).obj Y).left.obj d = OverPushforwardObj f Y d := rfl

/-- Base coordinate of the functorial action of `(overPushforward f).obj Y` along
`γ : d₁ ⟶ d₂`. -/
@[simp, grind =]
lemma overPushforward_obj_left_map_base {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    {d₁ d₂ : D} (γ : d₁ ⟶ d₂) (s : OverPushforwardObj f Y d₁) :
    (((overPushforward f).obj Y).left.map γ s).base = Q.map γ s.base := rfl

/-- Section coordinate of the functorial action of `(overPushforward f).obj Y` along
`γ : d₁ ⟶ d₂`. -/
@[simp, grind =]
lemma overPushforward_obj_left_map_sec {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    {d₁ d₂ d' : D} (γ : d₁ ⟶ d₂) (s : OverPushforwardObj f Y d₁) (α : d₂ ⟶ d') (p : P.obj d')
    (hp : f.app d' p = Q.map α (Q.map γ s.base)) :
    (((overPushforward f).obj Y).left.map γ s).sec α p hp =
      s.sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply]) := rfl

/-- Structure map of `(overPushforward f).obj Y` at `d : D` projects to `.base`. -/
@[simp, grind =]
lemma overPushforward_obj_hom_app {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) (d : D)
    (s : OverPushforwardObj f Y d) :
    ((overPushforward f).obj Y).hom.app d s = s.base := rfl

/-- Base coordinate of `(overPushforward f).map g` at `d : D`. -/
@[simp, grind =]
lemma overPushforward_map_left_app_base {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {Y Y' : Over P} (g : Y ⟶ Y') (d : D) (s : OverPushforwardObj f Y d) :
    (((overPushforward f).map g).left.app d s).base = s.base := rfl

/-- Section coordinate of `(overPushforward f).map g` at `d : D`. -/
@[simp, grind =]
lemma overPushforward_map_left_app_sec {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {Y Y' : Over P} (g : Y ⟶ Y') {d d' : D} (s : OverPushforwardObj f Y d)
    (α : d ⟶ d') (p : P.obj d') (hp : f.app d' p = Q.map α s.base) :
    (((overPushforward f).map g).left.app d s).sec α p hp =
      g.left.app d' (s.sec α p hp) := rfl

private noncomputable def evalPullbackIsLimit {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) :
    IsLimit (PullbackCone.mk
      ((pullback.fst X.hom f).app d)
      ((pullback.snd X.hom f).app d)
      (by
        change ((evaluation D (Type (max w v u))).obj d).map (pullback.fst X.hom f) ≫
            ((evaluation D (Type (max w v u))).obj d).map X.hom =
          ((evaluation D (Type (max w v u))).obj d).map (pullback.snd X.hom f) ≫
            ((evaluation D (Type (max w v u))).obj d).map f
        rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])) :=
  isLimitPullbackConeMapOfIsLimit ((evaluation D (Type (max w v u))).obj d)
    pullback.condition (pullbackIsPullback X.hom f)

private noncomputable def evalPullbackPt {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback X.hom f).obj d :=
  (PullbackCone.IsLimit.equivPullbackObj (evalPullbackIsLimit f X d)).symm ⟨(x, p), h⟩

private lemma evalPullbackPt_fst {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback.fst X.hom f).app d (evalPullbackPt f X d x p h) = x :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst (evalPullbackIsLimit f X d) ⟨(x, p), h⟩

private lemma evalPullbackPt_snd {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback.snd X.hom f).app d (evalPullbackPt f X d x p h) = p :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd (evalPullbackIsLimit f X d) ⟨(x, p), h⟩

private lemma evalPullback_ext {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) {z₁ z₂ : (pullback X.hom f).obj d}
    (hfst : (pullback.fst X.hom f).app d z₁ = (pullback.fst X.hom f).app d z₂)
    (hsnd : (pullback.snd X.hom f).app d z₁ = (pullback.snd X.hom f).app d z₂) :
    z₁ = z₂ :=
  PullbackCone.IsLimit.type_ext (evalPullbackIsLimit f X d) hfst hsnd

private lemma map_evalPullbackPt {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) {d' d'' : D} (β : d' ⟶ d'') (x : X.left.obj d') (p : P.obj d')
    (h : X.hom.app d' x = f.app d' p)
    (h' : X.hom.app d'' (X.left.map β x) = f.app d'' (P.map β p)) :
    (pullback X.hom f).map β (evalPullbackPt f X d' x p h) =
      evalPullbackPt f X d'' (X.left.map β x) (P.map β p) h' := by
  apply evalPullback_ext f X d''
  · have hnat : (pullback.fst X.hom f).app d''
        ((pullback X.hom f).map β (evalPullbackPt f X d' x p h)) =
        X.left.map β ((pullback.fst X.hom f).app d' (evalPullbackPt f X d' x p h)) :=
      congr_hom ((pullback.fst X.hom f).naturality β) (evalPullbackPt f X d' x p h)
    rw [hnat, evalPullbackPt_fst, evalPullbackPt_fst]
  · have hnat : (pullback.snd X.hom f).app d''
        ((pullback X.hom f).map β (evalPullbackPt f X d' x p h)) =
        P.map β ((pullback.snd X.hom f).app d' (evalPullbackPt f X d' x p h)) :=
      congr_hom ((pullback.snd X.hom f).naturality β) (evalPullbackPt f X d' x p h)
    rw [hnat, evalPullbackPt_snd, evalPullbackPt_snd]

private lemma toFun_fiber_eq {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) {d d' : D} (α : d ⟶ d') (x : X.left.obj d) (p : P.obj d')
    (hp : f.app d' p = Q.map α (X.hom.app d x)) :
    X.hom.app d' (X.left.map α x) = f.app d' p := by
  have hnat : X.hom.app d' (X.left.map α x) = Q.map α (X.hom.app d x) :=
    congr_hom (X.hom.naturality α) x
  exact hnat.trans hp.symm

private lemma invFun_fiber_eq {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (v : X ⟶ (overPushforward f).obj Y)
    (d : D) (z : (pullback X.hom f).obj d) :
    f.app d ((pullback.snd X.hom f).app d z) =
      Q.map (𝟙 d) (v.left.app d ((pullback.fst X.hom f).app d z)).base := by
  have hcond : (pullback.fst X.hom f ≫ X.hom).app d z =
      (pullback.snd X.hom f ≫ f).app d z :=
    congr_hom (congr_app (pullback.condition (f := X.hom) (g := f)) d) z
  have hv : (v.left.app d ((pullback.fst X.hom f).app d z)).base =
      X.hom.app d ((pullback.fst X.hom f).app d z) :=
    congr_hom (congr_app (Over.w v) d) _
  rw [hv, Q.map_id, types_id_apply]
  exact hcond.symm

private noncomputable def homEquivToFun {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (u : (Over.pullback f).obj X ⟶ Y) :
    X ⟶ (overPushforward f).obj Y :=
  Over.homMk
    { app := fun d ↦ ↾fun x ↦
        { base := X.hom.app d x
          sec := fun {d'} α p hp ↦
            u.left.app d' (evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp))
          hom_sec := fun {d'} α p hp ↦ by
            let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp)
            have hw : (u.left ≫ Y.hom).app d' z = ((Over.pullback f).obj X).hom.app d' z :=
              congr_hom (congr_app (Over.w u) d') z
            exact hw.trans (evalPullbackPt_snd f X d' (X.left.map α x) p
              (toFun_fiber_eq f X α x p hp))
          naturality := fun {d' d''} α β p hp ↦ by
            let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp)
            have hnat : Y.left.map β (u.left.app d' z) =
                u.left.app d'' ((pullback X.hom f).map β z) :=
              (congr_hom (u.left.naturality β) z).symm
            rw [hnat, map_evalPullbackPt f X β (X.left.map α x) p
                (toFun_fiber_eq f X α x p hp) (by
              rw [← types_comp_apply (X.left.map α) (X.left.map β), ← X.left.map_comp]
              exact toFun_fiber_eq f X (α ≫ β) x (P.map β p)
                (by
                  rw [← types_comp_apply (P.map β) (f.app d''),
                    congr_hom (f.naturality β) p, types_comp_apply, hp, Q.map_comp,
                    types_comp_apply]))]
            congr 1
            apply evalPullback_ext f X d''
            · simp only [evalPullbackPt_fst, X.left.map_comp, types_comp_apply]
            · simp only [evalPullbackPt_snd] }
      naturality := fun {d₁ d₂} γ ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
          apply OverPushforwardObj.ext
          · exact congr_hom (X.hom.naturality γ) x
          · intro d' α p hs ht
            change u.left.app d'
                (evalPullbackPt f X d' (X.left.map α (X.left.map γ x)) p _) =
              u.left.app d' (evalPullbackPt f X d' (X.left.map (γ ≫ α) x) p _)
            congr 1
            apply evalPullback_ext f X d'
            · simp only [evalPullbackPt_fst, X.left.map_comp, types_comp_apply]
            · simp only [evalPullbackPt_snd] }
    rfl

private noncomputable def homEquivInvFun {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (v : X ⟶ (overPushforward f).obj Y) :
    (Over.pullback f).obj X ⟶ Y :=
  Over.homMk
    { app := fun d ↦ ↾fun z ↦
        (v.left.app d ((pullback.fst X.hom f).app d z)).sec (𝟙 d)
          ((pullback.snd X.hom f).app d z) (invFun_fiber_eq f v d z)
      naturality := fun {d d'} β ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z ↦ by
          let x : X.left.obj d := (pullback.fst X.hom f).app d z
          let p : P.obj d := (pullback.snd X.hom f).app d z
          let z' : (pullback X.hom f).obj d' := (pullback X.hom f).map β z
          have hfst : (pullback.fst X.hom f).app d' z' = X.left.map β x :=
            congr_hom ((pullback.fst X.hom f).naturality β) z
          have hsnd : (pullback.snd X.hom f).app d' z' = P.map β p :=
            congr_hom ((pullback.snd X.hom f).naturality β) z
          have hvnat : v.left.app d' (X.left.map β x) =
              ((overPushforward f).obj Y).left.map β (v.left.app d x) :=
            congr_hom (v.left.naturality β) x
          change (v.left.app d' ((pullback.fst X.hom f).app d' z')).sec (𝟙 d')
              ((pullback.snd X.hom f).app d' z') (invFun_fiber_eq f v d' z') =
            Y.left.map β ((v.left.app d x).sec (𝟙 d) p (invFun_fiber_eq f v d z))
          rw [(v.left.app d x).naturality (𝟙 d) β p (invFun_fiber_eq f v d z)]
          have hr : (v.left.app d' ((pullback.fst X.hom f).app d' z')).sec (𝟙 d')
              ((pullback.snd X.hom f).app d' z') (invFun_fiber_eq f v d' z') =
              (((overPushforward f).obj Y).left.map β (v.left.app d x)).sec (𝟙 d')
                (P.map β p)
                (by
                  have hv' : (v.left ≫ ((overPushforward f).obj Y).hom).app d x =
                      X.hom.app d x :=
                    congr_hom (congr_app (Over.w v) d) x
                  have hv : (v.left.app d x).base = X.hom.app d x := hv'
                  have hcond : X.hom.app d x = f.app d p :=
                    congr_hom (congr_app (pullback.condition (f := X.hom) (g := f)) d) z
                  erw [overPushforward_obj_left_map_base]
                  rw [hv, hcond, Q.map_id, types_id_apply,
                    ← types_comp_apply (P.map β) (f.app d'), congr_hom (f.naturality β) p,
                    types_comp_apply]) :=
            OverPushforwardObj.sec_congr (by rw [hfst, hvnat]) rfl hsnd _ _
          rw [hr]
          erw [overPushforward_obj_left_map_sec]
          exact OverPushforwardObj.sec_congr rfl
            ((Category.comp_id β).trans (Category.id_comp β).symm) rfl _ _ }
    (by
      ext d z
      exact (v.left.app d ((pullback.fst X.hom f).app d z)).hom_sec (𝟙 d)
        ((pullback.snd X.hom f).app d z) (invFun_fiber_eq f v d z))

/-- Canonical adjunction `Over.pullback f ⊣ overPushforward f` for any morphism `f : P ⟶ Q` in the
functor category `D ⥤ Type (max w v u)`. -/
noncomputable def overPullbackPushforwardAdj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) :
    Over.pullback f ⊣ overPushforward f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := homEquivToFun f
          invFun := homEquivInvFun f
          left_inv := fun u ↦ by
            refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
              ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z ↦ ?_
            change u.left.app d _ = u.left.app d z
            congr 1
            apply evalPullback_ext f X d
            · rw [evalPullbackPt_fst, X.left.map_id, types_id_apply]
            · rw [evalPullbackPt_snd]
          right_inv := fun v ↦ by
            refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
              ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
            apply OverPushforwardObj.ext
            · exact (congr_hom (congr_app (Over.w v) d) x).symm
            · intro d' α p hs ht
              dsimp [homEquivToFun, homEquivInvFun]
              let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hvnat : v.left.app d' (X.left.map α x) =
                  ((overPushforward f).obj Y).left.map α (v.left.app d x) :=
                congr_hom (v.left.naturality α) x
              have hfst : (pullback.fst X.hom f).app d' z = X.left.map α x :=
                evalPullbackPt_fst f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hsnd : (pullback.snd X.hom f).app d' z = p :=
                evalPullbackPt_snd f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hproof : f.app d' p =
                  Q.map (𝟙 d')
                    (((overPushforward f).obj Y).left.map α (v.left.app d x)).base := by
                erw [overPushforward_obj_left_map_base]
                rw [Q.map_id, types_id_apply]
                exact ht
              have heq : (v.left.app d' ((pullback.fst X.hom f).app d' z)).sec (𝟙 d')
                  ((pullback.snd X.hom f).app d' z) (invFun_fiber_eq f v d' z) =
                  (((overPushforward f).obj Y).left.map α (v.left.app d x)).sec
                    (𝟙 d') p hproof :=
                OverPushforwardObj.sec_congr (by rw [hfst, hvnat]) rfl hsnd _ _
              refine heq.trans ?_
              erw [overPushforward_obj_left_map_sec]
              exact OverPushforwardObj.sec_congr rfl (Category.comp_id α) rfl _ ht }
      homEquiv_naturality_left_symm := fun {X' X Y} h v ↦ by
        refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
          ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z' ↦ ?_
        dsimp [homEquivInvFun]
        have hfst : (pullback.fst X.hom f).app d (((Over.pullback f).map h).left.app d z') =
            h.left.app d ((pullback.fst X'.hom f).app d z') := by
          exact congr_hom (congr_app (pullback.lift_fst (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left) (pullback.snd X'.hom f) _) d) z'
        have hsnd : (pullback.snd X.hom f).app d (((Over.pullback f).map h).left.app d z') =
            (pullback.snd X'.hom f).app d z' := by
          exact congr_hom (congr_app (pullback.lift_snd (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left) (pullback.snd X'.hom f) _) d) z'
        change (v.left.app d (h.left.app d ((pullback.fst X'.hom f).app d z'))).sec (𝟙 d)
            ((pullback.snd X'.hom f).app d z') _ =
          (v.left.app d ((pullback.fst X.hom f).app d
            (((Over.pullback f).map h).left.app d z'))).sec (𝟙 d)
            ((pullback.snd X.hom f).app d (((Over.pullback f).map h).left.app d z')) _
        exact OverPushforwardObj.sec_congr (congrArg (v.left.app d) hfst.symm) rfl hsnd.symm _ _
      homEquiv_naturality_right := fun {X Y Y'} u g ↦ by
        refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
          ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
        apply OverPushforwardObj.ext
        · rfl
        · intro d' α p _ _
          rfl }

/-- Every functor-to-types category `D ⥤ Type (max w v u)` is locally Cartesian closed with
respect to `FunctorToTypes.chosenPullbacks D`. -/
theorem isLocallyCartesianClosed (D : Type u) [Category.{v} D] :
    @IsLocallyCartesianClosed (D ⥤ Type (max w v u)) _ (chosenPullbacks D) :=
  (@isLocallyCartesianClosed_iff (D ⥤ Type (max w v u)) _ (chosenPullbacks D)).mpr
    fun {_ _} f ↦ ⟨overPushforward f, ⟨overPullbackPushforwardAdj f⟩⟩

/-- Every slice base-change functor `Over.pullback f` in `D ⥤ Type (max w v u)` preserves colimits
of arbitrary size. -/
theorem preservesColimitsOfSize_pullback {D : Type u} [Category.{v} D]
    {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) :
    PreservesColimitsOfSize.{w'', w'} (Over.pullback f) :=
  (overPullbackPushforwardAdj f).leftAdjoint_preservesColimits

/-- Every slice base-change functor `Over.pullback f` in `D ⥤ Type (max w v u)` preserves finite
colimits. -/
theorem preservesFiniteColimits_pullback {D : Type u} [Category.{v} D]
    {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) :
    PreservesFiniteColimits (Over.pullback f) := by
  have : PreservesColimitsOfSize.{0, 0} (Over.pullback f) :=
    preservesColimitsOfSize_pullback f
  exact PreservesColimitsOfSize.preservesFiniteColimits (Over.pullback f)

/-- Every functor-to-types category `D ⥤ Type (max w v u)` has universal colimits of every
shape `J` for which `Type (max w v u)` has colimits of shape `J`. -/
theorem hasUniversalColimitsOfShape (J : Type w') [Category.{w''} J]
    (D : Type u) [Category.{v} D] [HasColimitsOfShape J (Type (max w v u))] :
    HasUniversalColimitsOfShape J (D ⥤ Type (max w v u)) :=
  @IsLocallyCartesianClosed.hasUniversalColimitsOfShape
    (D ⥤ Type (max w v u)) _ (chosenPullbacks D) (isLocallyCartesianClosed D) J _ _

end SlicePushforward

end FunctorToTypes

end PaperLib.CategoryTheory

/-! ### 3. Specialization to Simplicial Sets `SSet.{u}` and Concrete Witnesses -/

namespace PaperLib.SSet

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.SSet
open PaperLib.CategoryTheory

/-- Canonical `ChosenPullbacks` structure on the category `SSet.{u}` of simplicial sets. -/
@[expose, instance_reducible]
noncomputable def chosenPullbacks : ChosenPullbacks _root_.SSet.{u} :=
  FunctorToTypes.chosenPullbacks.{u, 0, 0} SimplexCategoryᵒᵖ

/-- Definitional unfolding of `PaperLib.SSet.chosenPullbacks`. -/
theorem chosenPullbacks_def :
    (chosenPullbacks.{u} : ChosenPullbacks _root_.SSet.{u}) =
      (FunctorToTypes.chosenPullbacks.{u, 0, 0} SimplexCategoryᵒᵖ :
        ChosenPullbacks _root_.SSet.{u}) :=
  rfl

/-- Evaluating `PaperLib.SSet.chosenPullbacks` on a morphism `f : P ⟶ Q` gives
`ChosenPullbacksAlong.ofHasPullbacksAlong f`. -/
@[simp, grind =]
lemma chosenPullbacks_apply {P Q : _root_.SSet.{u}} (f : P ⟶ Q) :
    chosenPullbacks f = ChosenPullbacksAlong.ofHasPullbacksAlong f := rfl

/-- The category `SSet.{u}` of simplicial sets is locally Cartesian closed with respect to
`PaperLib.SSet.chosenPullbacks`. -/
theorem isLocallyCartesianClosed :
    @IsLocallyCartesianClosed _root_.SSet.{u} _ chosenPullbacks.{u} :=
  FunctorToTypes.isLocallyCartesianClosed SimplexCategoryᵒᵖ

/-- Every slice base-change functor `Over.pullback f` in `SSet.{u}` preserves colimits of
arbitrary size. -/
theorem preservesColimitsOfSize_pullback {P Q : _root_.SSet.{u}} (f : P ⟶ Q) :
    _root_.CategoryTheory.Limits.PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
  FunctorToTypes.preservesColimitsOfSize_pullback f

/-- Every slice base-change functor `Over.pullback f` in `SSet.{u}` preserves finite colimits. -/
theorem preservesFiniteColimits_pullback {P Q : _root_.SSet.{u}} (f : P ⟶ Q) :
    _root_.CategoryTheory.Limits.PreservesFiniteColimits (Over.pullback f) :=
  FunctorToTypes.preservesFiniteColimits_pullback f

/-- The category `SSet.{u}` of simplicial sets has universal colimits of every shape `J` for which
`Type u` has colimits of shape `J` (in particular, all `u`-small shapes `J`). -/
theorem hasUniversalColimitsOfShape (J : Type w') [Category.{w''} J]
    [HasColimitsOfShape J (Type u)] :
    HasUniversalColimitsOfShape J _root_.SSet.{u} :=
  FunctorToTypes.hasUniversalColimitsOfShape J SimplexCategoryᵒᵖ

open Simplicial

/-- Concrete nontrivial witness in `SSet.{u}`: along the `0`-vertex map
`i₀ = SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]`, the pullback functor
`Over.pullback i₀` is a left adjoint and preserves finite colimits, while the pushforward of the
two-point constant simplicial set over `Δ[0]` admits two distinct `0`-simplices over vertex `0`
and a unique `0`-simplex over vertex `1`. -/
private theorem witness_const_zero_pushforward :
    let i₀ : (Δ[0] : _root_.SSet.{u}) ⟶ Δ[1] := _root_.SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let Y : Over (Δ[0] : _root_.SSet.{u}) :=
      Over.mk (_root_.SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) ⟶ Δ[0])
    (Over.pullback i₀).IsLeftAdjoint ∧
    _root_.CategoryTheory.Limits.PreservesFiniteColimits (Over.pullback i₀) ∧
    Nontrivial
      { s : ((FunctorToTypes.overPushforward i₀).obj Y).left _⦋0⦌ //
          s.base = stdSimplex.obj₀Equiv.symm 0 } ∧
    (∃ s : ((FunctorToTypes.overPushforward i₀).obj Y).left _⦋0⦌,
      s.base = stdSimplex.obj₀Equiv.symm 1) ∧
    (∀ s₁ s₂ : ((FunctorToTypes.overPushforward i₀).obj Y).left _⦋0⦌,
      s₁.base = stdSimplex.obj₀Equiv.symm 1 →
      s₂.base = stdSimplex.obj₀Equiv.symm 1 → s₁ = s₂) := by
  intro i₀ Y
  refine ⟨⟨FunctorToTypes.overPushforward i₀, ⟨FunctorToTypes.overPullbackPushforwardAdj i₀⟩⟩,
    preservesFiniteColimits_pullback i₀, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨{ base := stdSimplex.obj₀Equiv.symm 0
                sec := fun _ _ _ ↦ ULift.up true
                hom_sec := fun {d'} _ _ _ ↦ by
                  obtain ⟨⟨n⟩⟩ := d'
                  exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
                naturality := fun _ _ _ _ ↦ rfl }, rfl⟩,
             ⟨{ base := stdSimplex.obj₀Equiv.symm 0
                sec := fun _ _ _ ↦ ULift.up false
                hom_sec := fun {d'} _ _ _ ↦ by
                  obtain ⟨⟨n⟩⟩ := d'
                  exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
                naturality := fun _ _ _ _ ↦ rfl }, rfl⟩, ?_⟩⟩
    intro h
    have hp : i₀.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        Δ[1].map (𝟙 (Opposite.op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.ext _ _ fun _ ↦ rfl
    have hsec := FunctorToTypes.OverPushforwardObj.sec_congr (congrArg Subtype.val h)
      (d' := Opposite.op ⦋0⦌) (α := 𝟙 _) (α' := 𝟙 _) rfl
      (p := stdSimplex.obj₀Equiv.symm 0) (p' := stdSimplex.obj₀Equiv.symm 0) rfl hp hp
    have := congrArg ULift.down hsec
    cases this
  · refine ⟨{ base := stdSimplex.obj₀Equiv.symm 1
              sec := fun {d'} α p hp ↦ ?_
              hom_sec := fun {d'} α p hp ↦ by
                obtain ⟨⟨n⟩⟩ := d'
                exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
              naturality := fun {d' d''} α β p hp ↦ ?_ }, rfl⟩
    · exfalso
      obtain ⟨⟨n⟩⟩ := d'
      have h0 : (i₀.app (Opposite.op ⦋n⦌) p) ⟨0, Nat.zero_lt_succ _⟩ = 0 := rfl
      have h1 : (Δ[1].map α (stdSimplex.obj₀Equiv.symm 1)) ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
      have heq := congrArg (fun x : Δ[1] _⦋n⦌ ↦ x ⟨0, Nat.zero_lt_succ _⟩) hp
      rw [h0, h1] at heq
      cases heq
    · exfalso
      obtain ⟨⟨n⟩⟩ := d'
      have h0 : (i₀.app (Opposite.op ⦋n⦌) p) ⟨0, Nat.zero_lt_succ _⟩ = 0 := rfl
      have h1 : (Δ[1].map α (stdSimplex.obj₀Equiv.symm 1)) ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
      have heq := congrArg (fun x : Δ[1] _⦋n⦌ ↦ x ⟨0, Nat.zero_lt_succ _⟩) hp
      rw [h0, h1] at heq
      cases heq
  · intro s₁ s₂ h₁ h₂
    apply FunctorToTypes.OverPushforwardObj.ext (h₁.trans h₂.symm)
    intro d' α p hs ht
    exfalso
    obtain ⟨⟨n⟩⟩ := d'
    have h0 : (i₀.app (Opposite.op ⦋n⦌) p) ⟨0, Nat.zero_lt_succ _⟩ = 0 := rfl
    have h1 : (Δ[1].map α (stdSimplex.obj₀Equiv.symm 1)) ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
    rw [h₁] at hs
    have heq := congrArg (fun x : Δ[1] _⦋n⦌ ↦ x ⟨0, Nat.zero_lt_succ _⟩) hs
    rw [h0, h1] at heq
    cases heq

end PaperLib.SSet
