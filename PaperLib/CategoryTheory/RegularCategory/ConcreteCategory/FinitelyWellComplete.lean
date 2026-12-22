module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.StrongSubobject

/-!
# Wide Pullbacks of Strong Monomorphisms and Finite Well-Completeness

This module formalizes wide pullbacks (intersections) of strong monomorphisms
`PaperLib.CategoryTheory.HasWidePullbacksOfStrongMono` and Cassidy–Hébert–Kelly finite
well-completeness `PaperLib.CategoryTheory.FinitelyWellComplete` in an arbitrary category, proves
that any category admitting wide pullbacks of strong monomorphisms admits wide pullbacks of
arbitrary-universe families of strong subobjects, and establishes Wyler's theorem that every
category topological over `Type u` has wide pullbacks of arbitrary families of monomorphisms and is
finitely well-complete. It also provides concrete instances on `Type u` and `MarkedSet.{u}`
together with nontrivial positive and negative witnesses.

## Main declarations

- `PaperLib.CategoryTheory.HasWidePullbacksOfStrongMono`,
  `PaperLib.CategoryTheory.FinitelyWellComplete`: categories admitting wide pullbacks of arbitrary
  families of strong monomorphisms and Cassidy–Hébert–Kelly finitely well-complete categories.
- `PaperLib.CategoryTheory.isLimitOfWideCospanMono`,
  `PaperLib.CategoryTheory.mono_π_none_of_isLimit_wideCospan`,
  `PaperLib.CategoryTheory.HasWidePullbacksOfStrongMono.hasLimit_wideCospan_strongSubobject`,
  `PaperLib.CategoryTheory.FinitelyWellComplete.hasLimit_wideCospan_strongSubobject`: limit
  criteria for wide cospans of monomorphisms and arbitrary-universe intersections of strong
  subobjects.
- `PaperLib.CategoryTheory.TopologicalOver.hasLimit_wideCospan_of_mono`,
  `PaperLib.CategoryTheory.TopologicalOver.hasWidePullbacksOfStrongMono`,
  `PaperLib.CategoryTheory.TopologicalOver.finitelyWellComplete`: Wyler's theorem on wide
  pullbacks of monomorphisms and finite well-completeness of categories topological over `Type u`.
- `PaperLib.CategoryTheory.hasWidePullbacksOfStrongMono_type`,
  `PaperLib.CategoryTheory.instFinitelyWellCompleteType`,
  `PaperLib.CategoryTheory.MarkedSet.instFinitelyWellComplete`: concrete instances and nontrivial
  positive and negative witnesses.
-/

public section

section WidePullbacksAndWellCompleteness

open CategoryTheory Category Limits

namespace PaperLib.CategoryTheory

/- Universe variables `w`, `v`, `u'` denote an arbitrary indexing universe `w` and the morphism
universe `v` and object universe `u'` of `B`. -/
universe w v u'

variable {B : Type u'} [Category.{v} B]

/-- A category `B` *has wide pullbacks (intersections) of strong monomorphisms* if for every
indexing type `I : Type (max u' v)` and every family `arrows : ∀ i : I, objs i ⟶ X` of strong
monomorphisms in `B`, the wide cospan `WidePullbackShape.wideCospan X objs arrows` has a limit in
`B`. -/
def HasWidePullbacksOfStrongMono (B : Type u') [Category.{v} B] : Prop :=
  ∀ ⦃I : Type (max u' v)⦄ {X : B} {objs : I → B} (arrows : ∀ i : I, objs i ⟶ X),
    (∀ i : I, StrongMono (arrows i)) →
      HasLimit (WidePullbackShape.wideCospan X objs arrows)

/-- Unfolding characterization of `PaperLib.CategoryTheory.HasWidePullbacksOfStrongMono`. -/
@[grind =]
lemma hasWidePullbacksOfStrongMono_iff :
    HasWidePullbacksOfStrongMono B ↔
      ∀ ⦃I : Type (max u' v)⦄ {X : B} {objs : I → B} (arrows : ∀ i : I, objs i ⟶ X),
        (∀ i : I, StrongMono (arrows i)) →
          HasLimit (WidePullbackShape.wideCospan X objs arrows) :=
  Iff.rfl

/-- An ordinary category `B` is *finitely well-complete* (in the sense of Cassidy–Hébert–Kelly) if
`B` has all finite limits (`HasFiniteLimits B`) and wide pullbacks (intersections) of arbitrary
families of strong monomorphisms (`HasWidePullbacksOfStrongMono B`). -/
class FinitelyWellComplete (B : Type u') [Category.{v} B] : Prop where
  /-- `B` has all finite limits. -/
  hasFiniteLimits : HasFiniteLimits B := by infer_instance
  /-- `B` has wide pullbacks (intersections) of arbitrary families of strong monomorphisms. -/
  hasWidePullbacks_strongMono : HasWidePullbacksOfStrongMono B

attribute [scoped instance] FinitelyWellComplete.hasFiniteLimits

/-- Unfolding characterization of `PaperLib.CategoryTheory.FinitelyWellComplete`. -/
@[grind =]
lemma finitelyWellComplete_iff :
    FinitelyWellComplete B ↔ HasFiniteLimits B ∧ HasWidePullbacksOfStrongMono B :=
  ⟨fun h ↦ ⟨h.hasFiniteLimits, h.hasWidePullbacks_strongMono⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A cone `c` over `WidePullbackShape.wideCospan X objs arrows` for a family of monomorphisms
`arrows i` is a limit cone whenever `c.π.app none` is a monomorphism and every cone `s` admits a
morphism `u : s.pt ⟶ c.pt` factoring `s.π.app none` through `c.π.app none`. -/
noncomputable def isLimitOfWideCospanMono {I : Type w} {X : B} {objs : I → B}
    (arrows : ∀ i : I, objs i ⟶ X) (hmono : ∀ i : I, Mono (arrows i))
    (c : Cone (WidePullbackShape.wideCospan X objs arrows)) [Mono (c.π.app none)]
    (hlift : ∀ s : Cone (WidePullbackShape.wideCospan X objs arrows),
      ∃ u : s.pt ⟶ c.pt, u ≫ c.π.app none = s.π.app none) :
    IsLimit c where
  lift s := (hlift s).choose
  fac s j := by
    rcases j with _ | i
    · exact (hlift s).choose_spec
    · have := hmono i
      have hw := c.w (WidePullbackShape.Hom.term i)
      have hsw := s.w (WidePullbackShape.Hom.term i)
      dsimp at hw hsw
      rw [← cancel_mono (arrows i), assoc, hw, (hlift s).choose_spec, ← hsw]
  uniq s u hu := by
    rw [← cancel_mono (c.π.app none), (hlift s).choose_spec]
    exact hu none

/-- Unfolding equation for the `lift` field of `PaperLib.CategoryTheory.isLimitOfWideCospanMono`. -/
lemma isLimitOfWideCospanMono_def {I : Type w} {X : B} {objs : I → B}
    (arrows : ∀ i : I, objs i ⟶ X) (hmono : ∀ i : I, Mono (arrows i))
    (c : Cone (WidePullbackShape.wideCospan X objs arrows)) [Mono (c.π.app none)]
    (hlift : ∀ s : Cone (WidePullbackShape.wideCospan X objs arrows),
      ∃ u : s.pt ⟶ c.pt, u ≫ c.π.app none = s.π.app none) :
    (isLimitOfWideCospanMono arrows hmono c hlift).lift = fun s ↦ (hlift s).choose := by
  rfl

/-- Evaluating `(isLimitOfWideCospanMono arrows hmono c hlift).lift` on a cone `s`. -/
@[simp, grind =]
lemma isLimitOfWideCospanMono_lift {I : Type w} {X : B} {objs : I → B}
    (arrows : ∀ i : I, objs i ⟶ X) (hmono : ∀ i : I, Mono (arrows i))
    (c : Cone (WidePullbackShape.wideCospan X objs arrows)) [Mono (c.π.app none)]
    (hlift : ∀ s : Cone (WidePullbackShape.wideCospan X objs arrows),
      ∃ u : s.pt ⟶ c.pt, u ≫ c.π.app none = s.π.app none)
    (s : Cone (WidePullbackShape.wideCospan X objs arrows)) :
    (isLimitOfWideCospanMono arrows hmono c hlift).lift s = (hlift s).choose := by
  rfl

/-- For any limit cone `c` over `WidePullbackShape.wideCospan X objs arrows` of a family of
monomorphisms `arrows i`, the base projection `c.π.app none : c.pt ⟶ X` is a monomorphism. -/
lemma mono_π_none_of_isLimit_wideCospan {I : Type w} {X : B} {objs : I → B}
    (arrows : ∀ i : I, objs i ⟶ X) (hmono : ∀ i : I, Mono (arrows i))
    {c : Cone (WidePullbackShape.wideCospan X objs arrows)} (hc : IsLimit c) :
    Mono (c.π.app none) := by
  refine ⟨fun f₁ f₂ hf ↦ hc.hom_ext fun k ↦ ?_⟩
  rcases k with _ | i
  · exact hf
  · have := hmono i
    have hw := c.w (WidePullbackShape.Hom.term i)
    dsimp at hw
    rw [← cancel_mono (arrows i), assoc, hw, assoc, hw, hf]

private lemma wideCospanStrongSubobject_leg_comp {I : Type w} {X : B}
    {S : I → StrongSubobject X}
    (s : Cone (WidePullbackShape.wideCospan X (fun i ↦ ((S i).val : B)) (fun i ↦ (S i).val.arrow)))
    {T : StrongSubobject X} {i : I} (h : S i = T) :
    (s.π.app (some i) ≫ eqToHom (congrArg (fun R : StrongSubobject X ↦ (R.val : B)) h)) ≫
      T.val.arrow = s.π.app none := by
  subst h
  simpa using s.w (WidePullbackShape.Hom.term i)

/-- In any category `B` satisfying `HasWidePullbacksOfStrongMono B`, any family of strong
subobjects `S : I → StrongSubobject X` indexed by `I : Type w` in any universe `w` admits a wide
pullback in `B`. -/
lemma HasWidePullbacksOfStrongMono.hasLimit_wideCospan_strongSubobject
    (hB : HasWidePullbacksOfStrongMono B) {I : Type w} {X : B} (S : I → StrongSubobject X) :
    HasLimit (WidePullbackShape.wideCospan X (fun i ↦ ((S i).val : B))
      (fun i ↦ (S i).val.arrow)) := by
  let J : Type (max u' v) := Set.range S
  let objsJ : J → B := fun j ↦ (j.val.val : B)
  let arrowsJ : ∀ j : J, objsJ j ⟶ X := fun j ↦ j.val.val.arrow
  have : HasLimit (WidePullbackShape.wideCospan X objsJ arrowsJ) :=
    hB arrowsJ (fun j ↦ j.val.property)
  let cJ := limit.cone (WidePullbackShape.wideCospan X objsJ arrowsJ)
  let hcJ := limit.isLimit (WidePullbackShape.wideCospan X objsJ arrowsJ)
  have hmonoJ (j : J) : Mono (arrowsJ j) := j.val.property.mono
  have : Mono (cJ.π.app none) := mono_π_none_of_isLimit_wideCospan arrowsJ hmonoJ hcJ
  let cI : Cone (WidePullbackShape.wideCospan X (fun i ↦ ((S i).val : B))
      (fun i ↦ (S i).val.arrow)) :=
    WidePullbackShape.mkCone (cJ.π.app none) (fun i ↦ cJ.π.app (some ⟨S i, ⟨i, rfl⟩⟩))
      (fun i ↦ cJ.w (WidePullbackShape.Hom.term ⟨S i, ⟨i, rfl⟩⟩))
  have : Mono (cI.π.app none) := ‹Mono (cJ.π.app none)›
  refine ⟨⟨⟨cI, isLimitOfWideCospanMono (fun i ↦ (S i).val.arrow) (fun i ↦ (S i).property.mono) cI
    fun s ↦ ?_⟩⟩⟩
  let sJ : Cone (WidePullbackShape.wideCospan X objsJ arrowsJ) :=
    WidePullbackShape.mkCone (s.π.app none)
      (fun j ↦ s.π.app (some j.property.choose) ≫
        eqToHom (congrArg (fun R : StrongSubobject X ↦ (R.val : B)) j.property.choose_spec))
      (fun j ↦ wideCospanStrongSubobject_leg_comp s j.property.choose_spec)
  exact ⟨hcJ.lift sJ, hcJ.fac sJ none⟩

/-- In any finitely well-complete category `B`, any family of strong subobjects
`S : I → StrongSubobject X` indexed by `I : Type w` in any universe `w` admits a wide pullback in
`B`. -/
lemma FinitelyWellComplete.hasLimit_wideCospan_strongSubobject [FinitelyWellComplete B]
    {I : Type w} {X : B} (S : I → StrongSubobject X) :
    HasLimit (WidePullbackShape.wideCospan X (fun i ↦ ((S i).val : B))
      (fun i ↦ (S i).val.arrow)) :=
  FinitelyWellComplete.hasWidePullbacks_strongMono.hasLimit_wideCospan_strongSubobject S

end PaperLib.CategoryTheory

end WidePullbacksAndWellCompleteness

section TopologicalFinitelyWellComplete

open CategoryTheory Category Limits

namespace PaperLib.CategoryTheory.TopologicalOver

/- Universe variables `w`, `v`, `u`, `u'` denote an arbitrary indexing universe `w`, the morphism
universe `v` and object universe `u'` of `B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe w v u u'

variable {B : Type u'} [Category.{v} B]

/-- In a category `B` topological over `Type u` via `U`, any family `arrows : ∀ i : I, objs i ⟶ X`
of monomorphisms indexed by `I : Type w` (in any universe `w`) has a wide pullback (intersection)
in `B`. -/
lemma hasLimit_wideCospan_of_mono (U : B ⥤ Type u) [TopologicalOver U]
    {I : Type w} {X : B} {objs : I → B}
    (arrows : ∀ i : I, objs i ⟶ X) (hmono : ∀ i : I, Mono (arrows i)) :
    HasLimit (WidePullbackShape.wideCospan X objs arrows) := by
  have hinj (i : I) : Function.Injective (U.map (arrows i)) :=
    (mono_iff_injective_map U (arrows i)).1 (hmono i)
  let S : Set (U.obj X) := { x : U.obj X | ∀ i : I, x ∈ Set.range (U.map (arrows i)) }
  let Y : WidePullbackShape I → B := fun j ↦ Option.casesOn j X objs
  let src : ∀ j : WidePullbackShape I, S → U.obj (Y j)
    | none, x => x.val
    | some i, x => (x.property i).choose
  let B₀ : B := initialLiftObj U src
  let e : U.obj B₀ = S := initialLiftMapObj U src
  let π₀ := initialLiftHom U src
  have hInit := isInitialLift_initialLift U src
  have hw (i : I) : π₀ (some i) ≫ arrows i = π₀ none :=
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun b ↦ by
      have h₁ := hInit.map_apply (some i) b
      have h₂ := hInit.map_apply none b
      dsimp [src, Y] at h₁ h₂
      rw [Functor.map_comp, types_comp_apply, h₁, h₂, ((e ▸ b : S).property i).choose_spec]
  let c : Cone (WidePullbackShape.wideCospan X objs arrows) :=
    WidePullbackShape.mkCone (π₀ none) (fun i ↦ π₀ (some i)) hw
  have : Mono (c.π.app none) := (mono_iff_injective_map U (π₀ none)).2 fun b₁ b₂ hb ↦ by
    have hval : (e ▸ b₁ : S) = (e ▸ b₂ : S) :=
      Subtype.ext ((hInit.map_apply none b₁).symm.trans (hb.trans (hInit.map_apply none b₂)))
    simpa only [eqRec_eq_cast, cast_cast, cast_eq] using
      congrArg (fun u : S ↦ (e.symm ▸ u : U.obj B₀)) hval
  refine ⟨⟨⟨c, isLimitOfWideCospanMono arrows hmono c fun s ↦ ?_⟩⟩⟩
  have hmem (z : U.obj s.pt) (i : I) :
      U.map (s.π.app none) z ∈ Set.range (U.map (arrows i)) :=
    ⟨U.map (s.π.app (some i)) z, by
      simpa using ConcreteCategory.congr_hom (congrArg U.map (s.w (.term i))) z⟩
  let g : U.obj s.pt → U.obj B₀ := fun z ↦ e.symm ▸ (⟨U.map (s.π.app none) z, hmem z⟩ : S)
  have hg (j : WidePullbackShape I) (z : U.obj s.pt) :
      U.map (s.π.app j) z = U.map (π₀ j) (g z) := by
    rcases j with _ | i
    · have h₀ := hInit.map_apply none (g z)
      dsimp [src, g] at h₀ ⊢
      simpa only [eqRec_eq_cast, cast_cast, cast_eq] using h₀.symm
    · apply hinj i
      have h₁ := hInit.map_apply (some i) (g z)
      dsimp [src, g] at h₁ ⊢
      rw [h₁]
      simpa [eqRec_eq_cast, cast_cast, cast_eq, (hmem z i).choose_spec] using
        ConcreteCategory.congr_hom (congrArg U.map (s.w (.term i))) z
  exact ⟨hInit.lift g (fun j ↦ ⟨s.π.app j, hg j⟩),
    hInit.lift_comp g (fun j ↦ s.π.app j) hg none⟩

/-- Every category `B` topological over `Type u` via `U` has wide pullbacks (intersections) of
arbitrary families of strong monomorphisms. -/
lemma hasWidePullbacksOfStrongMono (U : B ⥤ Type u) [TopologicalOver U] :
    HasWidePullbacksOfStrongMono B :=
  fun _ _ _ arrows hstrong ↦ hasLimit_wideCospan_of_mono U arrows (fun i ↦ (hstrong i).mono)

/-- Let `B` be topological over `Type u` via `U : B ⥤ Type u`. Then `B` is finitely well-complete
(`FinitelyWellComplete B`). -/
theorem finitelyWellComplete (U : B ⥤ Type u) [TopologicalOver U] :
    FinitelyWellComplete B where
  hasFiniteLimits := TopologicalOver.hasFiniteLimits U
  hasWidePullbacks_strongMono := hasWidePullbacksOfStrongMono U

end PaperLib.CategoryTheory.TopologicalOver

end TopologicalFinitelyWellComplete

section ConcreteWellCompleteWitnesses

open CategoryTheory Category Limits

namespace PaperLib.CategoryTheory

/- Universe `u` denotes the object universe of `Type u` and `MarkedSet.{u}`. -/
universe u

/-- `Type u` has wide pullbacks (intersections) of arbitrary families of strong monomorphisms. -/
lemma hasWidePullbacksOfStrongMono_type : HasWidePullbacksOfStrongMono (Type u) :=
  TopologicalOver.hasWidePullbacksOfStrongMono (𝟭 (Type u))

/- Global `Prop`-valued instances on `Type u` and `MarkedSet.{u}` register `FinitelyWellComplete`
without introducing diamonds. -/

/-- `Type u` is finitely well-complete (`FinitelyWellComplete (Type u)`). -/
instance instFinitelyWellCompleteType : FinitelyWellComplete (Type u) :=
  TopologicalOver.finitelyWellComplete (𝟭 (Type u))

namespace MarkedSet

/-- `MarkedSet.{u}` has wide pullbacks (intersections) of arbitrary families of strong
monomorphisms. -/
lemma hasWidePullbacksOfStrongMono : HasWidePullbacksOfStrongMono MarkedSet.{u} :=
  TopologicalOver.hasWidePullbacksOfStrongMono MarkedSet.forgetFunctor

/-- `MarkedSet.{u}` is finitely well-complete (`FinitelyWellComplete MarkedSet.{u}`). -/
instance instFinitelyWellComplete : FinitelyWellComplete MarkedSet.{u} :=
  TopologicalOver.finitelyWellComplete MarkedSet.forgetFunctor

end MarkedSet

/-- Positive non-vacuity witness for `HasWidePullbacksOfStrongMono` on a nontrivial category. -/
lemma exists_hasWidePullbacksOfStrongMono_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (_ : Nontrivial B), HasWidePullbacksOfStrongMono B :=
  ⟨MarkedSet.{0}, inferInstance,
    ⟨⟨⟨ℕ, fun _ ↦ false⟩, ⟨ℕ, fun _ ↦ true⟩, fun h ↦ by
      injection h with _ hm
      exact Bool.noConfusion (congrFun hm 0)⟩⟩,
    MarkedSet.hasWidePullbacksOfStrongMono⟩

private def nonemptySingletonObj (b : Bool) :
    ObjectProperty.FullSubcategory (fun S : Type ↦ Nonempty S) :=
  ⟨{ x : Bool // x = b }, ⟨⟨b, rfl⟩⟩⟩

private def nonemptySingletonArrow (b : Bool) :
    nonemptySingletonObj b ⟶ ⟨Bool, ⟨true⟩⟩ :=
  ObjectProperty.homMk (TypeCat.ofHom Subtype.val)

private lemma mono_nonemptySingletonArrow (b : Bool) : Mono (nonemptySingletonArrow b) :=
  ⟨fun f₁ f₂ hf ↦ InducedCategory.hom_ext <| ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext <| (TypeCat.ofHom_apply Subtype.val (f₁.hom z)).symm.trans <|
      (ConcreteCategory.congr_hom (InducedCategory.Hom.ext_iff.mp hf) z).trans
        (TypeCat.ofHom_apply Subtype.val (f₂.hom z))⟩

private lemma strongMono_nonemptySingletonArrow (b : Bool) :
    StrongMono (nonemptySingletonArrow b) where
  mono := mono_nonemptySingletonArrow b
  rlp {X Y} e he :=
    { sq_hasLift := fun {u v} sq ↦ by
        have hsurj : Function.Surjective e.hom := fun y₀ ↦ by
          by_contra hy₀
          classical
          let k₁ : Y ⟶ ⟨Bool, ⟨true⟩⟩ := ObjectProperty.homMk (TypeCat.ofHom fun _ ↦ true)
          let k₂ : Y ⟶ ⟨Bool, ⟨true⟩⟩ :=
            ObjectProperty.homMk (TypeCat.ofHom fun y ↦ decide (y ∈ Set.range e.hom))
          have heq : e ≫ k₁ = e ≫ k₂ := InducedCategory.hom_ext
            (ConcreteCategory.hom_ext _ _ fun x ↦ (decide_eq_true ⟨x, rfl⟩).symm)
          have hk := (cancel_epi e).1 heq
          have hval := ConcreteCategory.congr_hom (InducedCategory.Hom.ext_iff.mp hk) y₀
          exact hy₀ (of_decide_eq_true hval.symm)
        have hmem (y : Y.obj) : v.hom y = b := by
          obtain ⟨x, rfl⟩ := hsurj y
          exact (ConcreteCategory.congr_hom (InducedCategory.Hom.ext_iff.mp sq.w) x).symm.trans
            (u.hom x).property
        let w : Y ⟶ nonemptySingletonObj b :=
          ObjectProperty.homMk (TypeCat.ofHom fun y ↦ ⟨v.hom y, hmem y⟩)
        have hw_right : w ≫ nonemptySingletonArrow b = v :=
          InducedCategory.hom_ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
        have : Mono (nonemptySingletonArrow b) := mono_nonemptySingletonArrow b
        have hw_left : e ≫ w = u := by
          rw [← cancel_mono (nonemptySingletonArrow b), assoc, hw_right, sq.w]
        exact CommSq.HasLift.mk' ⟨w, hw_left, hw_right⟩ }

/-- Negative non-tautology witness for `HasWidePullbacksOfStrongMono`: in the full subcategory of
nonempty types, the two singleton strong monomorphisms `{true} ↪ Bool` and `{false} ↪ Bool` admit
no pullback cone. -/
lemma exists_not_hasWidePullbacksOfStrongMono_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (_ : Nontrivial B), ¬ HasWidePullbacksOfStrongMono B := by
  let B := ObjectProperty.FullSubcategory fun S : Type ↦ Nonempty S
  have hnt : Nontrivial B :=
    ⟨⟨⟨Bool, ⟨true⟩⟩, ⟨ℕ, ⟨0⟩⟩, fun h ↦ by
      have hobj : Bool = ℕ := congrArg ObjectProperty.FullSubcategory.obj h
      have : Finite ℕ := hobj ▸ (inferInstance : Finite Bool)
      exact not_finite ℕ⟩⟩
  refine ⟨B, inferInstance, hnt, fun h ↦ ?_⟩
  have hstrong (b : ULift.{1} Bool) : StrongMono (nonemptySingletonArrow b.down) :=
    Bool.casesOn b.down (strongMono_nonemptySingletonArrow false)
      (strongMono_nonemptySingletonArrow true)
  obtain ⟨⟨c, -⟩⟩ := h (fun b : ULift.{1} Bool ↦ nonemptySingletonArrow b.down) hstrong
  obtain ⟨z⟩ := c.pt.property
  have h₁ : (c.π.app none).hom z = true :=
    (congrArg (fun k : c.pt ⟶ ⟨Bool, ⟨true⟩⟩ ↦ (k.hom : c.pt.obj → Bool) z)
      (c.w (.term ⟨true⟩))).symm.trans ((c.π.app (some ⟨true⟩)).hom z).property
  have h₂ : (c.π.app none).hom z = false :=
    (congrArg (fun k : c.pt ⟶ ⟨Bool, ⟨true⟩⟩ ↦ (k.hom : c.pt.obj → Bool) z)
      (c.w (.term ⟨false⟩))).symm.trans ((c.π.app (some ⟨false⟩)).hom z).property
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- Positive non-vacuity witness for `FinitelyWellComplete` on a nontrivial category. -/
lemma exists_finitelyWellComplete_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (_ : Nontrivial B), FinitelyWellComplete B :=
  ⟨MarkedSet.{0}, inferInstance,
    ⟨⟨⟨ℕ, fun _ ↦ false⟩, ⟨ℕ, fun _ ↦ true⟩, fun h ↦ by
      injection h with _ hm
      exact Bool.noConfusion (congrFun hm 0)⟩⟩,
    inferInstance⟩

/-- Negative non-tautology witness for `FinitelyWellComplete`: the discrete category `Discrete ℕ`
on `ℕ` is nontrivial and has no terminal object, hence is not finitely well-complete. -/
lemma exists_not_finitelyWellComplete_nontrivial :
    ∃ (B : Type) (_ : SmallCategory B) (_ : Nontrivial B), ¬ FinitelyWellComplete B := by
  refine ⟨Discrete ℕ, inferInstance,
    ⟨⟨Discrete.mk 0, Discrete.mk 1, fun h ↦ Nat.zero_ne_one (congrArg Discrete.as h)⟩⟩,
    fun h ↦ ?_⟩
  have : HasFiniteLimits (Discrete ℕ) := h.hasFiniteLimits
  have : HasTerminal (Discrete ℕ) := inferInstance
  let f : Discrete.mk 0 ⟶ ⊤_ (Discrete ℕ) := terminal.from _
  let g : Discrete.mk 1 ⟶ ⊤_ (Discrete ℕ) := terminal.from _
  exact Nat.zero_ne_one ((Discrete.eq_of_hom f).trans (Discrete.eq_of_hom g).symm)

end PaperLib.CategoryTheory

end ConcreteWellCompleteWitnesses
