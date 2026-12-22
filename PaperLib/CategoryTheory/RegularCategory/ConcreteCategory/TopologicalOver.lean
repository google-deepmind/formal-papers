module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.InitialLift
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Categories Topological over `Type u`, Limits, and Strong Monomorphisms

This module develops Wyler's theory of categories topological over `Type u` (see also
Adámek–Herrlich–Strecker, *Abstract and Concrete Categories*), including arbitrary-sort initial
source lifts, final sink lifts, completeness and cocompleteness of topological categories with
preservation of limits and colimits by the forgetful functor, Wyler's characterization of
epimorphisms, monomorphisms, and strong monomorphisms (as `U`-initial injections), and concrete
instances and non-vacuity / non-tautology witnesses on `Type u` and `MarkedSet`.

## Main declarations

- `PaperLib.CategoryTheory.TopologicalOver`: typeclass asserting that `U : B ⥤ Type u` exhibits
  `B` as topological over `Type u` (faithful, initial source lifts, `u`-small fibers).
- `PaperLib.CategoryTheory.TopologicalOver.initialLiftObj`,
  `PaperLib.CategoryTheory.TopologicalOver.initialLiftHom`,
  `PaperLib.CategoryTheory.TopologicalOver.exists_isFinalSinkLift`,
  `PaperLib.CategoryTheory.TopologicalOver.finalSinkLiftObj`,
  `PaperLib.CategoryTheory.TopologicalOver.finalSinkLiftHom`: arbitrary-sort initial source lifts
  and final sink lifts.
- `PaperLib.CategoryTheory.TopologicalOver.hasLimitsOfSize`,
  `PaperLib.CategoryTheory.TopologicalOver.preservesLimitsOfSize`,
  `PaperLib.CategoryTheory.TopologicalOver.hasColimitsOfSize`,
  `PaperLib.CategoryTheory.TopologicalOver.preservesColimitsOfSize`: completeness, cocompleteness,
  and limit/colimit preservation.
- `PaperLib.CategoryTheory.TopologicalOver.epi_iff_surjective_map`,
  `PaperLib.CategoryTheory.TopologicalOver.mono_iff_injective_map`,
  `PaperLib.CategoryTheory.TopologicalOver.strongMono_iff_isInitialInjection`: Wyler's
  characterization of epimorphisms, monomorphisms, and strong monomorphisms.
- `PaperLib.CategoryTheory.MarkedSet`: sets with Boolean markings, topological over `Type u` with
  nontrivial fibers.

## References

* Suddhasattwa Das, Tomoharu Suda, *Dynamics, data and reconstruction*, arXiv:2412.19734 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

private lemma eqRec_symm_apply.{u} {α β : Type u} (e : α = β) (y : β) :
    (e ▸ (e.symm ▸ y : α) : β) = y := by cases e; rfl

private lemma symm_eqRec_apply.{u} {α β : Type u} (e : α = β) (x : α) :
    (e.symm ▸ (e ▸ x : β) : α) = x := by cases e; rfl

section TopologicalCategories
open Category
universe w v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- A functor `U : B ⥤ Type u` exhibits `B` as *topological over `Type u`* (in the sense of Wyler
and Adámek–Herrlich–Strecker) if `U` is faithful, every `U`-structured source
`(f i : X → U.obj (Y i))_{i : ι}` admits an initial lift `(X₀, e : U.obj X₀ = X, f₀)`, and for
every `X : Type u` the fiber `{ A : B // U.obj A = X }` is `u`-small. -/
class TopologicalOver : Prop where
  /-- The forgetful functor `U : B ⥤ Type u` is faithful. -/
  toFaithful : U.Faithful := by infer_instance
  /-- Every `U`-structured source admits an initial lift. -/
  exists_initialLift :
    ∀ ⦃ι : Type (max u u')⦄ {X : Type u} {Y : ι → B} (f : ∀ i : ι, X → U.obj (Y i)),
      ∃ (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ i : ι, X₀ ⟶ Y i), IsInitialLift U f X₀ e f₀
  /-- For every `X : Type u`, the fiber `{ A : B // U.obj A = X }` over `X` is `u`-small. -/
  small_fiber : ∀ X : Type u, Small.{u} { A : B // U.obj A = X } := by infer_instance

attribute [scoped instance] TopologicalOver.toFaithful TopologicalOver.small_fiber

/-- Unfolding characterization of `PaperLib.CategoryTheory.TopologicalOver`. -/
@[grind =]
lemma topologicalOver_iff :
    TopologicalOver U ↔
      U.Faithful ∧
        (∀ ⦃ι : Type (max u u')⦄ {X : Type u} {Y : ι → B} (f : ∀ i : ι, X → U.obj (Y i)),
          ∃ (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ i : ι, X₀ ⟶ Y i), IsInitialLift U f X₀ e f₀) ∧
        (∀ X : Type u, Small.{u} { A : B // U.obj A = X }) :=
  ⟨fun h ↦ ⟨h.toFaithful, h.exists_initialLift, h.small_fiber⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace TopologicalOver

variable [TopologicalOver U]

/-- Every `U`-structured source `f : ∀ i : ι, X → U.obj (Y i)` indexed by an arbitrary sort
`ι : Sort w` in any universe `w` admits an initial lift in `B`. -/
lemma exists_initialLift_sort {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) :
    ∃ (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ i : ι, X₀ ⟶ Y i), IsInitialLift U f X₀ e f₀ := by
  let J : Type (max u u') :=
    { p : Σ A : B, (X → U.obj A) // ∃ i : ι, (⟨Y i, f i⟩ : Σ A : B, (X → U.obj A)) = p }
  obtain ⟨X₀, e, fJ, hJ⟩ :=
    TopologicalOver.exists_initialLift (U := U) (Y := fun p : J ↦ p.val.1) (fun p : J ↦ p.val.2)
  refine ⟨X₀, e, fun i ↦ fJ ⟨⟨Y i, f i⟩, ⟨i, rfl⟩⟩, (isInitialLift_iff U f X₀ e _).2
    ⟨fun i x ↦ hJ.map_apply ⟨⟨Y i, f i⟩, ⟨i, rfl⟩⟩ x,
      fun Z g ↦ (hJ.exists_lift_iff g).trans ⟨fun h i ↦ h ⟨⟨Y i, f i⟩, ⟨i, rfl⟩⟩, ?_⟩⟩⟩
  rintro h ⟨_, ⟨i, rfl⟩⟩; exact h i

/-- Chosen lifted object `X₀ : B` of a `U`-structured source `f`. -/
@[expose] noncomputable def initialLiftObj {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) : B := (exists_initialLift_sort U f).choose

/-- Definitional unfolding of `TopologicalOver.initialLiftObj`. -/
lemma initialLiftObj_def {ι : Sort w} {X : Type u} {Y : ι → B} (f : ∀ i : ι, X → U.obj (Y i)) :
    initialLiftObj U f = (exists_initialLift_sort U f).choose := rfl

/-- Underlying-set identification `U.obj (initialLiftObj U f) = X`. -/
lemma initialLiftMapObj {ι : Sort w} {X : Type u} {Y : ι → B} (f : ∀ i : ι, X → U.obj (Y i)) :
    U.obj (initialLiftObj U f) = X := (exists_initialLift_sort U f).choose_spec.choose

/-- Chosen lifted morphism `initialLiftObj U f ⟶ Y i` for `i : ι`. -/
@[expose] noncomputable def initialLiftHom {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) (i : ι) : initialLiftObj U f ⟶ Y i :=
  (exists_initialLift_sort U f).choose_spec.choose_spec.choose i

/-- Definitional unfolding of `TopologicalOver.initialLiftHom`. -/
lemma initialLiftHom_def {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) (i : ι) :
    initialLiftHom U f i = (exists_initialLift_sort U f).choose_spec.choose_spec.choose i := rfl

/-- `(initialLiftObj U f, initialLiftMapObj U f, initialLiftHom U f)` is an initial lift of `f`. -/
lemma isInitialLift_initialLift {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) :
    IsInitialLift U f (initialLiftObj U f) (initialLiftMapObj U f) (initialLiftHom U f) :=
  (exists_initialLift_sort U f).choose_spec.choose_spec.choose_spec

/-- Evaluating `U.map (initialLiftHom U f i)` at `x` recovers `f i` applied to transported `x`. -/
@[simp, grind =]
lemma map_initialLiftHom_apply {ι : Sort w} {X : Type u} {Y : ι → B}
    (f : ∀ i : ι, X → U.obj (Y i)) (i : ι) (x : U.obj (initialLiftObj U f)) :
    U.map (initialLiftHom U f i) x = f i (initialLiftMapObj U f ▸ x) :=
  (isInitialLift_initialLift U f).map_apply i x

end TopologicalOver
end TopologicalCategories

section TopologicalLimits
open Category Limits
namespace TopologicalOver
universe w w' v u u'

section ConeLifts
variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- Given a diagram `F : J ⥤ B` and a cone `c : Cone (F ⋙ U)` in `Type u`, the cone projections
viewed as functions `c.pt → U.obj (F.obj j)`. -/
@[expose] def coneProjFun {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) (j : J) :
    c.pt → U.obj (F.obj j) := fun x ↦ c.π.app j x

/-- Definitional unfolding of `TopologicalOver.coneProjFun`. -/
lemma coneProjFun_def {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) (j : J) :
    coneProjFun U F c j = fun x ↦ c.π.app j x := rfl

/-- Evaluating `TopologicalOver.coneProjFun U F c j` at `x` gives `c.π.app j x`. -/
@[simp, defeq, grind =]
lemma coneProjFun_apply {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) (j : J)
    (x : c.pt) : coneProjFun U F c j x = c.π.app j x := rfl

variable [TopologicalOver U]

/-- Given a diagram `F : J ⥤ B` and a cone `c : Cone (F ⋙ U)` in `Type u`, the initial lift of the
cone projections `c.π.app j : c.pt → U.obj (F.obj j)` forms a cone over `F` in `B`. -/
@[expose] noncomputable def liftedCone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    (c : Cone (F ⋙ U)) :
    Cone F where
  pt := initialLiftObj U (coneProjFun U F c)
  π :=
    { app j := initialLiftHom U (coneProjFun U F c) j
      naturality j j' k := by
        dsimp; rw [id_comp]
        refine U.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hw := ConcreteCategory.congr_hom (c.w k)
          (initialLiftMapObj U (coneProjFun U F c) ▸ x)
        simpa [Functor.map_comp, map_initialLiftHom_apply] using hw.symm }

/-- Definitional unfolding of `TopologicalOver.liftedCone`. -/
lemma liftedCone_def {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) :
    liftedCone U F c =
      { pt := initialLiftObj U (coneProjFun U F c)
        π := { app := fun j ↦ initialLiftHom U (coneProjFun U F c) j
               naturality := (liftedCone U F c).π.naturality } } := rfl

/-- The apex of `TopologicalOver.liftedCone U F c` is `initialLiftObj U (coneProjFun U F c)`. -/
lemma liftedCone_pt {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) :
    (liftedCone U F c).pt = initialLiftObj U (coneProjFun U F c) := rfl

/-- The `j`-th projection of `TopologicalOver.liftedCone U F c` is
`initialLiftHom U (coneProjFun U F c) j`. -/
lemma liftedCone_π_app {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) (j : J) :
    (liftedCone U F c).π.app j = initialLiftHom U (coneProjFun U F c) j := rfl

/-- Underlying-set identification `U.obj (liftedCone U F c).pt = c.pt`. -/
lemma map_liftedCone_pt {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) :
    U.obj (liftedCone U F c).pt = c.pt := initialLiftMapObj U (coneProjFun U F c)

/-- `TopologicalOver.liftedCone U F c` is an initial lift of `coneProjFun U F c`. -/
lemma isInitialLift_liftedCone {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cone (F ⋙ U)) :
    IsInitialLift U (coneProjFun U F c) (liftedCone U F c).pt (map_liftedCone_pt U F c)
      (fun j ↦ (liftedCone U F c).π.app j) := isInitialLift_initialLift U (coneProjFun U F c)

/-- If `c : Cone (F ⋙ U)` is a limit cone in `Type u`, then `U.mapCone (liftedCone U F c)` is a
limit cone in `Type u`. -/
noncomputable def isLimitMapConeLiftedCone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    {c : Cone (F ⋙ U)} (hc : IsLimit c) : IsLimit (U.mapCone (liftedCone U F c)) where
  lift s := ↾(fun z : s.pt ↦
    ((map_liftedCone_pt U F c).symm ▸ (hc.lift s z : c.pt) : U.obj (liftedCone U F c).pt))
  fac s j := ConcreteCategory.hom_ext _ _ fun z ↦ by
    have h₁ := (isInitialLift_liftedCone U F c).map_apply j
      ((map_liftedCone_pt U F c).symm ▸ (hc.lift s z : c.pt))
    have h₂ := ConcreteCategory.congr_hom (hc.fac s j) z
    dsimp [coneProjFun] at h₁ h₂ ⊢; rw [h₁, eqRec_symm_apply]; exact h₂
  uniq s m hm := ConcreteCategory.hom_ext _ _ fun z ↦ by
    let e := map_liftedCone_pt U F c
    let m' : s.pt ⟶ c.pt := ↾(fun w : s.pt ↦ (e ▸ (m w : U.obj (liftedCone U F c).pt) : c.pt))
    have hm' : m' = hc.lift s := hc.uniq s m' fun j ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
      have h₁ := (isInitialLift_liftedCone U F c).map_apply j (m w)
      have h₂ := ConcreteCategory.congr_hom (hm j) w
      dsimp [m', coneProjFun] at h₁ h₂ ⊢; exact h₁.symm.trans h₂
    have h₃ : (e.symm ▸ (e ▸ (m z : U.obj (liftedCone U F c).pt) : c.pt) :
        U.obj (liftedCone U F c).pt) = (e.symm ▸ (hc.lift s z : c.pt)) :=
      congrArg (fun u : c.pt ↦ (e.symm ▸ u : U.obj (liftedCone U F c).pt))
        (ConcreteCategory.congr_hom hm' z)
    dsimp at h₃ ⊢; rwa [symm_eqRec_apply] at h₃

/-- If `c : Cone (F ⋙ U)` is a limit cone in `Type u`, then `liftedCone U F c` is a limit cone for
`F` in `B`. -/
noncomputable def isLimitLiftedCone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    {c : Cone (F ⋙ U)} (hc : IsLimit c) : IsLimit (liftedCone U F c) where
  lift s := (isInitialLift_liftedCone U F c).lift
    (fun z ↦ (map_liftedCone_pt U F c).symm ▸ (hc.lift (U.mapCone s) z : c.pt))
    (fun j ↦ ⟨s.π.app j, fun z ↦ by
      have h₁ := (isInitialLift_liftedCone U F c).map_apply j
        ((map_liftedCone_pt U F c).symm ▸ (hc.lift (U.mapCone s) z : c.pt))
      have h₂ := ConcreteCategory.congr_hom (hc.fac (U.mapCone s) j) z
      dsimp [coneProjFun] at h₁ h₂; rw [eqRec_symm_apply] at h₁; exact h₂.symm.trans h₁.symm⟩)
  fac s j := (isInitialLift_liftedCone U F c).lift_comp
    (fun z ↦ (map_liftedCone_pt U F c).symm ▸ (hc.lift (U.mapCone s) z : c.pt))
    (fun j ↦ s.π.app j) (fun j z ↦ by
      have h₁ := (isInitialLift_liftedCone U F c).map_apply j
        ((map_liftedCone_pt U F c).symm ▸ (hc.lift (U.mapCone s) z : c.pt))
      have h₂ := ConcreteCategory.congr_hom (hc.fac (U.mapCone s) j) z
      dsimp [coneProjFun] at h₁ h₂; rw [eqRec_symm_apply] at h₁; exact h₂.symm.trans h₁.symm) j
  uniq s m hm := by
    let e := map_liftedCone_pt U F c
    have hInit := isInitialLift_liftedCone U F c
    let m' : (U.mapCone s).pt ⟶ c.pt :=
      ↾(fun w : U.obj s.pt ↦ (e ▸ (U.map m w : U.obj (liftedCone U F c).pt) : c.pt))
    have hm' : m' = hc.lift (U.mapCone s) :=
      hc.uniq (U.mapCone s) m' fun j ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have h₁ := hInit.map_apply j (U.map m w)
        have h₂ := ConcreteCategory.congr_hom (congrArg U.map (hm j)) w
        rw [Functor.map_comp, types_comp_apply] at h₂
        dsimp [m', coneProjFun] at h₁ h₂ ⊢; exact h₁.symm.trans h₂
    refine U.map_injective <| ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have h₃ : (e.symm ▸ (e ▸ (U.map m z : U.obj (liftedCone U F c).pt) : c.pt) :
        U.obj (liftedCone U F c).pt) = e.symm ▸ (hc.lift (U.mapCone s) z : c.pt) :=
      congrArg (fun u : c.pt ↦ (e.symm ▸ u : U.obj (liftedCone U F c).pt))
        (ConcreteCategory.congr_hom hm' z)
    rw [symm_eqRec_apply] at h₃; dsimp; rw [hInit.map_lift_apply]; exact h₃

/-- If `F ⋙ U` has a limit in `Type u`, then `F` has a limit in `B`. -/
lemma hasLimit_of_hasLimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ B) [HasLimit (F ⋙ U)] :
    HasLimit F :=
  ⟨⟨⟨liftedCone U F (limit.cone (F ⋙ U)), isLimitLiftedCone U F (limit.isLimit (F ⋙ U))⟩⟩⟩

/-- If `F ⋙ U` has a limit in `Type u`, then `U` preserves the limit of `F`. -/
lemma preservesLimit_of_hasLimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    [HasLimit (F ⋙ U)] : PreservesLimit F U :=
  preservesLimit_of_preserves_limit_cone (isLimitLiftedCone U F (limit.isLimit (F ⋙ U)))
    (isLimitMapConeLiftedCone U F (limit.isLimit (F ⋙ U)))

include U in
/-- Whenever `Type u` has limits of shape `J`, `B` has limits of shape `J`. -/
lemma hasLimitsOfShape (J : Type w) [Category.{w'} J] [HasLimitsOfShape J (Type u)] :
    HasLimitsOfShape J B := ⟨fun F ↦ hasLimit_of_hasLimit_comp U F⟩

/-- Whenever `Type u` has limits of shape `J`, `U` preserves limits of shape `J`. -/
lemma preservesLimitsOfShape (J : Type w) [Category.{w'} J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J U := ⟨fun {F} ↦ preservesLimit_of_hasLimit_comp U F⟩

include U in
/-- Whenever `Type u` has limits of size `.{w, w'}`, `B` has limits of size `.{w, w'}`. -/
lemma hasLimitsOfSize [HasLimitsOfSize.{w, w'} (Type u)] : HasLimitsOfSize.{w, w'} B :=
  ⟨fun J _ ↦ hasLimitsOfShape U J⟩

/-- Whenever `Type u` has limits of size `.{w, w'}`, `U` preserves limits of size `.{w, w'}`. -/
lemma preservesLimitsOfSize [HasLimitsOfSize.{w, w'} (Type u)] : PreservesLimitsOfSize.{w, w'} U :=
  ⟨fun {J} _ ↦ preservesLimitsOfShape U J⟩

include U in
/-- Every category `B` topological over `Type u` has all finite limits. -/
lemma hasFiniteLimits : HasFiniteLimits B := ⟨fun J _ _ ↦ hasLimitsOfShape U J⟩

/-- For any category `B` topological over `Type u`, `U` preserves all finite limits. -/
lemma preservesFiniteLimits : PreservesFiniteLimits U := ⟨fun J _ _ ↦ preservesLimitsOfShape U J⟩

end ConeLifts

section SmallLimits
variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type v) [TopologicalOver U]

include U in
/-- When `B` is locally `v`-small and topological over `Type v` via `U : B ⥤ Type v`, `B` has all
small limits `HasLimitsOfSize.{v, v} B`. -/
lemma hasLimits : HasLimitsOfSize.{v, v} B := hasLimitsOfSize U

/-- When `B` is locally `v`-small and topological over `Type v` via `U : B ⥤ Type v`, `U` preserves
all small limits `PreservesLimitsOfSize.{v, v} U`. -/
lemma preservesLimits : PreservesLimitsOfSize.{v, v} U := preservesLimitsOfSize U

end SmallLimits
end TopologicalOver
end TopologicalLimits

section TopologicalColimits
open Category Limits
namespace TopologicalOver
universe w w' v u u'

section CoconeLifts
variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)

/-- Given a diagram `F : J ⥤ B` and a cocone `c : Cocone (F ⋙ U)` in `Type u`, the cocone
injections viewed as functions `U.obj (F.obj j) → c.pt`. -/
@[expose] def coconeInjFun {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) (j : J) :
    U.obj (F.obj j) → c.pt := fun x ↦ c.ι.app j x

/-- Definitional unfolding of `TopologicalOver.coconeInjFun`. -/
lemma coconeInjFun_def {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) (j : J) :
    coconeInjFun U F c j = fun x ↦ c.ι.app j x := rfl

/-- Evaluating `TopologicalOver.coconeInjFun U F c j` at `x` gives `c.ι.app j x`. -/
@[simp, defeq, grind =]
lemma coconeInjFun_apply {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) (j : J)
    (x : U.obj (F.obj j)) : coconeInjFun U F c j x = c.ι.app j x := rfl

variable [TopologicalOver U]

/-- Every `U`-structured sink `g : ∀ i : ι, U.obj (X i) → Y` admits a final sink lift in `B`,
constructed as the initial lift of the source of all compatible `SinkCoconeTarget U Y` pairs. -/
lemma exists_isFinalSinkLift {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) :
    ∃ (Y₀ : B) (e : U.obj Y₀ = Y) (g₀ : ∀ i : ι, X i ⟶ Y₀), IsFinalSinkLift U g Y₀ e g₀ := by
  let src (t : { t : SinkCoconeTarget U Y // SinkCoconeTarget.IsCompatible U g t }) :
      Y → U.obj t.val.obj := t.val.map
  let Y₀ : B := initialLiftObj U src
  let e : U.obj Y₀ = Y := initialLiftMapObj U src
  let f₀ := initialLiftHom U src
  have hInit := isInitialLift_initialLift U src
  have hg_lift (i : ι) : ∃ gᵢ : X i ⟶ Y₀, ∀ x : U.obj (X i), U.map gᵢ x = e.symm ▸ g i x := by
    refine hInit.exists_lift (fun x ↦ e.symm ▸ g i x) fun t ↦ ⟨t.property.liftHom i, fun x ↦ ?_⟩
    rw [t.property.map_liftHom_apply i x, hInit.map_apply, eqRec_symm_apply]
  choose g₀ hg₀ using hg_lift
  refine ⟨Y₀, e, g₀, (isFinalSinkLift_iff U g Y₀ e g₀).2
    ⟨hg₀, fun Z h ↦ ⟨fun ⟨h₀, hh₀⟩ i ↦ ⟨g₀ i ≫ h₀, fun x ↦ by simp [hh₀]⟩, fun hk ↦ ?_⟩⟩⟩
  let t₀ : { t : SinkCoconeTarget U Y // SinkCoconeTarget.IsCompatible U g t } :=
    ⟨{ obj := Z, map := fun y ↦ h (e.symm ▸ y) },
      (SinkCoconeTarget.isCompatible_iff U g _).2 fun i ↦ by
        obtain ⟨k, hkᵢ⟩ := hk i; exact ⟨k, fun x ↦ (hkᵢ x).trans (congrArg h (hg₀ i x))⟩⟩
  refine ⟨f₀ t₀, fun y ↦ ?_⟩
  have hmap := hInit.map_apply t₀ y; dsimp [src, t₀] at hmap; rw [hmap, symm_eqRec_apply]

/-- Chosen lifted object realizing the final sink lift of `g : ∀ i : ι, U.obj (X i) → Y`. -/
@[expose] noncomputable def finalSinkLiftObj {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) : B := (exists_isFinalSinkLift U g).choose

/-- Definitional unfolding of `TopologicalOver.finalSinkLiftObj`. -/
lemma finalSinkLiftObj_def {ι : Sort w} {X : ι → B} {Y : Type u} (g : ∀ i : ι, U.obj (X i) → Y) :
    finalSinkLiftObj U g = (exists_isFinalSinkLift U g).choose := rfl

/-- Underlying-set identification `U.obj (finalSinkLiftObj U g) = Y`. -/
lemma finalSinkLiftMapObj {ι : Sort w} {X : ι → B} {Y : Type u} (g : ∀ i : ι, U.obj (X i) → Y) :
    U.obj (finalSinkLiftObj U g) = Y := (exists_isFinalSinkLift U g).choose_spec.choose

/-- Chosen sink morphism `X i ⟶ finalSinkLiftObj U g` for `i : ι`. -/
@[expose] noncomputable def finalSinkLiftHom {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (i : ι) : X i ⟶ finalSinkLiftObj U g :=
  (exists_isFinalSinkLift U g).choose_spec.choose_spec.choose i

/-- Definitional unfolding of `TopologicalOver.finalSinkLiftHom`. -/
lemma finalSinkLiftHom_def {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (i : ι) :
    finalSinkLiftHom U g i = (exists_isFinalSinkLift U g).choose_spec.choose_spec.choose i := rfl

/-- `(finalSinkLiftObj U g, finalSinkLiftMapObj U g, finalSinkLiftHom U g)` is a final sink lift of
`g`. -/
lemma isFinalSinkLift_finalSinkLift {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) :
    IsFinalSinkLift U g (finalSinkLiftObj U g) (finalSinkLiftMapObj U g) (finalSinkLiftHom U g) :=
  (exists_isFinalSinkLift U g).choose_spec.choose_spec.choose_spec

/-- Evaluating `U.map (finalSinkLiftHom U g i)` at `x` recovers `g i x` transported along
`(finalSinkLiftMapObj U g).symm`. -/
@[simp, grind =]
lemma map_finalSinkLiftHom_apply {ι : Sort w} {X : ι → B} {Y : Type u}
    (g : ∀ i : ι, U.obj (X i) → Y) (i : ι) (x : U.obj (X i)) :
    U.map (finalSinkLiftHom U g i) x = (finalSinkLiftMapObj U g).symm ▸ g i x :=
  (isFinalSinkLift_finalSinkLift U g).map_apply i x

/-- Given a diagram `F : J ⥤ B` and a cocone `c : Cocone (F ⋙ U)` in `Type u`, the final sink lift
of the cocone injections `c.ι.app j : U.obj (F.obj j) → c.pt` forms a cocone over `F` in `B`. -/
@[expose] noncomputable def liftedCocone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    (c : Cocone (F ⋙ U)) :
    Cocone F where
  pt := finalSinkLiftObj U (coconeInjFun U F c)
  ι :=
    { app j := finalSinkLiftHom U (coconeInjFun U F c) j
      naturality j j' k := by
        dsimp; rw [comp_id]
        refine U.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hw := ConcreteCategory.congr_hom (c.w k) x
        simpa [Functor.map_comp, map_finalSinkLiftHom_apply] using
          congrArg (fun y : c.pt ↦
            ((finalSinkLiftMapObj U (coconeInjFun U F c)).symm ▸ y :
              U.obj (finalSinkLiftObj U (coconeInjFun U F c)))) hw }

/-- Definitional unfolding of `TopologicalOver.liftedCocone`. -/
lemma liftedCocone_def {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) :
    liftedCocone U F c =
      { pt := finalSinkLiftObj U (coconeInjFun U F c)
        ι := { app := fun j ↦ finalSinkLiftHom U (coconeInjFun U F c) j
               naturality := (liftedCocone U F c).ι.naturality } } := rfl

/-- The nadir of `TopologicalOver.liftedCocone U F c` is
`finalSinkLiftObj U (coconeInjFun U F c)`. -/
lemma liftedCocone_pt {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) :
    (liftedCocone U F c).pt = finalSinkLiftObj U (coconeInjFun U F c) := rfl

/-- The `j`-th injection of `TopologicalOver.liftedCocone U F c` is
`finalSinkLiftHom U (coconeInjFun U F c) j`. -/
lemma liftedCocone_ι_app {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) (j : J) :
    (liftedCocone U F c).ι.app j = finalSinkLiftHom U (coconeInjFun U F c) j := rfl

/-- Underlying-set identification `U.obj (liftedCocone U F c).pt = c.pt`. -/
lemma map_liftedCocone_pt {J : Type w} [Category.{w'} J] (F : J ⥤ B) (c : Cocone (F ⋙ U)) :
    U.obj (liftedCocone U F c).pt = c.pt := finalSinkLiftMapObj U (coconeInjFun U F c)

/-- `TopologicalOver.liftedCocone U F c` is a final sink lift of `coconeInjFun U F c`. -/
lemma isFinalSinkLift_liftedCocone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    (c : Cocone (F ⋙ U)) :
    IsFinalSinkLift U (coconeInjFun U F c) (liftedCocone U F c).pt (map_liftedCocone_pt U F c)
      (fun j ↦ (liftedCocone U F c).ι.app j) :=
  isFinalSinkLift_finalSinkLift U (coconeInjFun U F c)

/-- If `c : Cocone (F ⋙ U)` is a colimit cocone in `Type u`, then
`U.mapCocone (liftedCocone U F c)` is a colimit cocone in `Type u`. -/
noncomputable def isColimitMapCoconeLiftedCocone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    {c : Cocone (F ⋙ U)} (hc : IsColimit c) : IsColimit (U.mapCocone (liftedCocone U F c)) where
  desc s := ↾(fun y : U.obj (liftedCocone U F c).pt ↦
    (hc.desc s (map_liftedCocone_pt U F c ▸ y : c.pt) : s.pt))
  fac s j := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h₁ := (isFinalSinkLift_liftedCocone U F c).map_apply j x
    have h₂ := ConcreteCategory.congr_hom (hc.fac s j) x
    dsimp [coconeInjFun] at h₁ h₂ ⊢; rw [h₁, eqRec_symm_apply]; exact h₂
  uniq s m hm := ConcreteCategory.hom_ext _ _ fun y ↦ by
    let e := map_liftedCocone_pt U F c
    let m' : c.pt ⟶ s.pt :=
      ↾(fun w : c.pt ↦ (m (e.symm ▸ w : U.obj (liftedCocone U F c).pt) : s.pt))
    have hm' : m' = hc.desc s := hc.uniq s m' fun j ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have h₁ := (isFinalSinkLift_liftedCocone U F c).map_apply j x
      have h₂ := ConcreteCategory.congr_hom (hm j) x
      dsimp [m', coconeInjFun] at h₁ h₂ ⊢; rw [← h₁]; exact h₂
    have h₃ : m (e.symm ▸ (e ▸ y : c.pt) : U.obj (liftedCocone U F c).pt) = hc.desc s (e ▸ y) :=
      ConcreteCategory.congr_hom hm' (e ▸ y)
    dsimp at h₃ ⊢; rwa [symm_eqRec_apply] at h₃

/-- If `c : Cocone (F ⋙ U)` is a colimit cocone in `Type u`, then `liftedCocone U F c` is a colimit
cocone for `F` in `B`. -/
noncomputable def isColimitLiftedCocone {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    {c : Cocone (F ⋙ U)} (hc : IsColimit c) : IsColimit (liftedCocone U F c) where
  desc s := (isFinalSinkLift_liftedCocone U F c).lift
    (fun y ↦ hc.desc (U.mapCocone s) (map_liftedCocone_pt U F c ▸ y))
    (fun j ↦ ⟨s.ι.app j, fun x ↦ by
      have h₁ := (isFinalSinkLift_liftedCocone U F c).map_apply j x
      have h₂ := ConcreteCategory.congr_hom (hc.fac (U.mapCocone s) j) x
      rw [h₁]; dsimp [coconeInjFun] at h₂ ⊢; rw [eqRec_symm_apply]; exact h₂.symm⟩)
  fac s j := (isFinalSinkLift_liftedCocone U F c).lift_comp
    (fun y ↦ hc.desc (U.mapCocone s) (map_liftedCocone_pt U F c ▸ y))
    (fun j ↦ s.ι.app j) (fun j x ↦ by
      have h₁ := (isFinalSinkLift_liftedCocone U F c).map_apply j x
      have h₂ := ConcreteCategory.congr_hom (hc.fac (U.mapCocone s) j) x
      rw [h₁]; dsimp [coconeInjFun] at h₂ ⊢; rw [eqRec_symm_apply]; exact h₂.symm) j
  uniq s m hm := by
    let e := map_liftedCocone_pt U F c
    have hFinal := isFinalSinkLift_liftedCocone U F c
    let m' : c.pt ⟶ (U.mapCocone s).pt :=
      ↾(fun w : c.pt ↦ U.map m (e.symm ▸ w : U.obj (liftedCocone U F c).pt))
    have hm' : m' = hc.desc (U.mapCocone s) :=
      hc.uniq (U.mapCocone s) m' fun j ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        have h₁ := hFinal.map_apply j x
        have h₂ := ConcreteCategory.congr_hom (congrArg U.map (hm j)) x
        rw [Functor.map_comp, types_comp_apply] at h₂
        dsimp [m', coconeInjFun] at h₁ h₂ ⊢; rw [← h₁]; exact h₂
    refine U.map_injective <| ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    have h₃ : U.map m (e.symm ▸ (e ▸ y : c.pt) : U.obj (liftedCocone U F c).pt) =
        hc.desc (U.mapCocone s) (e ▸ y) := ConcreteCategory.congr_hom hm' (e ▸ y)
    rw [symm_eqRec_apply] at h₃; dsimp; rw [hFinal.map_lift_apply]; exact h₃

/-- If `F ⋙ U` has a colimit in `Type u`, then `F` has a colimit in `B`. -/
lemma hasColimit_of_hasColimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    [HasColimit (F ⋙ U)] : HasColimit F :=
  ⟨⟨⟨liftedCocone U F (colimit.cocone (F ⋙ U)),
    isColimitLiftedCocone U F (colimit.isColimit (F ⋙ U))⟩⟩⟩

/-- If `F ⋙ U` has a colimit in `Type u`, then `U` preserves the colimit of `F`. -/
lemma preservesColimit_of_hasColimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ B)
    [HasColimit (F ⋙ U)] : PreservesColimit F U :=
  preservesColimit_of_preserves_colimit_cocone
    (isColimitLiftedCocone U F (colimit.isColimit (F ⋙ U)))
    (isColimitMapCoconeLiftedCocone U F (colimit.isColimit (F ⋙ U)))

include U in
/-- Whenever `Type u` has colimits of shape `J`, `B` has colimits of shape `J`. -/
lemma hasColimitsOfShape (J : Type w) [Category.{w'} J] [HasColimitsOfShape J (Type u)] :
    HasColimitsOfShape J B := ⟨fun F ↦ hasColimit_of_hasColimit_comp U F⟩

/-- Whenever `Type u` has colimits of shape `J`, `U` preserves colimits of shape `J`. -/
lemma preservesColimitsOfShape (J : Type w) [Category.{w'} J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J U := ⟨fun {F} ↦ preservesColimit_of_hasColimit_comp U F⟩

include U in
/-- Whenever `Type u` has colimits of size `.{w, w'}`, `B` has colimits of size `.{w, w'}`. -/
lemma hasColimitsOfSize [HasColimitsOfSize.{w, w'} (Type u)] : HasColimitsOfSize.{w, w'} B :=
  ⟨fun J _ ↦ hasColimitsOfShape U J⟩

/-- Whenever `Type u` has colimits of size `.{w, w'}`, `U` preserves colimits of size `.{w, w'}`. -/
lemma preservesColimitsOfSize [HasColimitsOfSize.{w, w'} (Type u)] :
    PreservesColimitsOfSize.{w, w'} U := ⟨fun {J} _ ↦ preservesColimitsOfShape U J⟩

include U in
/-- Every category `B` topological over `Type u` has all finite colimits. -/
lemma hasFiniteColimits : HasFiniteColimits B := ⟨fun J _ _ ↦ hasColimitsOfShape U J⟩

/-- For any category `B` topological over `Type u`, `U` preserves all finite colimits. -/
lemma preservesFiniteColimits : PreservesFiniteColimits U :=
  ⟨fun J _ _ ↦ preservesColimitsOfShape U J⟩

end CoconeLifts

section SmallColimits
variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type v) [TopologicalOver U]

include U in
/-- When `B` is locally `v`-small and topological over `Type v` via `U : B ⥤ Type v`, `B` has all
small colimits `HasColimitsOfSize.{v, v} B`. -/
lemma hasColimits : HasColimitsOfSize.{v, v} B := hasColimitsOfSize U

/-- When `B` is locally `v`-small and topological over `Type v` via `U : B ⥤ Type v`, `U` preserves
all small colimits `PreservesColimitsOfSize.{v, v} U`. -/
lemma preservesColimits : PreservesColimitsOfSize.{v, v} U := preservesColimitsOfSize U

end SmallColimits
end TopologicalOver
end TopologicalColimits

section StrongMonomorphisms
open Category Limits
universe v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u) [TopologicalOver U]

namespace TopologicalOver

/-- In a category `B` topological over `Type u`, every set `S : Type u` has an indiscrete lift
`indiscreteObj U S : B` (the initial lift of the empty source on `S`), into which every function
`U.obj Z → S` lifts to a morphism `Z ⟶ indiscreteObj U S`. -/
@[expose] noncomputable def indiscreteObj (S : Type u) : B :=
  initialLiftObj U (Y := Empty.elim) (fun i : Empty ↦ i.elim) (X := S)

/-- Definitional unfolding of `TopologicalOver.indiscreteObj`. -/
lemma indiscreteObj_def (S : Type u) :
    indiscreteObj U S = initialLiftObj U (Y := Empty.elim) (fun i : Empty ↦ i.elim) (X := S) := rfl

/-- Identification `U.obj (indiscreteObj U S) = S`. -/
lemma map_indiscreteObj (S : Type u) : U.obj (indiscreteObj U S) = S :=
  initialLiftMapObj U (Y := Empty.elim) (fun i : Empty ↦ i.elim)

/-- Every function `g : U.obj Z → S` lifts to a morphism `Z ⟶ indiscreteObj U S` in `B`. -/
lemma exists_lift_indiscreteObj {Z : B} {S : Type u} (g : U.obj Z → S) :
    ∃ g₀ : Z ⟶ indiscreteObj U S,
      ∀ z : U.obj Z, U.map g₀ z = (map_indiscreteObj U S).symm ▸ g z :=
  (isInitialLift_initialLift U (Y := Empty.elim) (fun i : Empty ↦ i.elim) (X := S)).exists_lift
    (fun z ↦ (map_indiscreteObj U S).symm ▸ g z) (fun i ↦ i.elim)

/-- In a category `B` topological over `Type u` via `U`, a morphism `e : X ⟶ Y` is an epimorphism
if and only if `U.map e : U.obj X → U.obj Y` is surjective. -/
lemma epi_iff_surjective_map {X Y : B} (e : X ⟶ Y) :
    Epi e ↔ Function.Surjective (U.map e) := by
  refine ⟨fun he y₀ ↦ ?_, fun hsurj ↦ ⟨fun f₁ f₂ hf ↦
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun y ↦ ?_⟩⟩
  · by_contra hy₀; classical
    obtain ⟨k₁, hk₁⟩ := exists_lift_indiscreteObj U (Z := Y) (S := ULift.{u} Bool)
      (fun _ ↦ ULift.up true)
    obtain ⟨k₂, hk₂⟩ := exists_lift_indiscreteObj U (Z := Y) (S := ULift.{u} Bool)
      (fun y ↦ ULift.up (decide (y ∈ Set.range (U.map e))))
    have heq : e ≫ k₁ = e ≫ k₂ := U.map_injective <| ConcreteCategory.hom_ext _ _ fun x ↦ by
      have hmem : U.map e x ∈ Set.range (U.map e) := ⟨x, rfl⟩
      simp only [Functor.map_comp, types_comp_apply, hk₁, hk₂, decide_eq_true hmem]
    have hval := ConcreteCategory.congr_hom (congrArg U.map ((cancel_epi e).1 heq)) y₀
    rw [hk₁ y₀, hk₂ y₀] at hval
    have hcast := congrArg (fun u ↦ ULift.down (map_indiscreteObj U (ULift.{u} Bool) ▸ u)) hval
    dsimp at hcast; rw [eqRec_symm_apply, eqRec_symm_apply] at hcast
    exact hy₀ (of_decide_eq_true hcast.symm)
  · obtain ⟨x, rfl⟩ := hsurj y
    simpa using ConcreteCategory.congr_hom (congrArg U.map hf) x

/-- In a category `B` topological over `Type u` via `U`, a morphism `m : A ⟶ B₀` is a monomorphism
if and only if `U.map m : U.obj A → U.obj B₀` is injective. -/
lemma mono_iff_injective_map {A B₀ : B} (m : A ⟶ B₀) :
    Mono m ↔ Function.Injective (U.map m) := by
  refine ⟨fun hm a₁ a₂ ha ↦ ?_, fun hinj ↦ ⟨fun f₁ f₂ hf ↦
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun z ↦
      hinj (by simpa using ConcreteCategory.congr_hom (congrArg U.map hf) z)⟩⟩
  let src : Bool → PUnit.{u + 1} → U.obj A := fun b _ ↦ cond b a₁ a₂
  let P : B := initialLiftObj U (Y := fun _ : Bool ↦ A) src
  let eP : U.obj P = PUnit.{u + 1} := initialLiftMapObj U (Y := fun _ : Bool ↦ A) src
  let f₀ := initialLiftHom U (Y := fun _ : Bool ↦ A) src
  have hInit := isInitialLift_initialLift U (Y := fun _ : Bool ↦ A) src
  have heq : f₀ true ≫ m = f₀ false ≫ m :=
    U.map_injective <| ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply]
      dsimp [f₀]; rw [hInit.map_apply, hInit.map_apply]; exact ha
  have hval := ConcreteCategory.congr_hom (congrArg U.map ((cancel_mono m).1 heq))
    (eP.symm ▸ PUnit.unit)
  rwa [hInit.map_apply, hInit.map_apply] at hval

end TopologicalOver

namespace IsInitialInjection

/-- Every `U`-initial injection `m : A ⟶ B₀` in a category `B` topological over `Type u` is a
strong monomorphism (`StrongMono m`). -/
lemma strongMono {A B₀ : B} {m : A ⟶ B₀}
    (hm : IsInitialInjection U m) : StrongMono m where
  mono := hm.mono
  rlp {X Y} e he :=
    { sq_hasLift := fun {u v} sq ↦ by
        have hsurj : Function.Surjective (U.map e) :=
          (TopologicalOver.epi_iff_surjective_map U e).1 he
        have hex : ∀ y : U.obj Y, ∃ a : U.obj A, U.map m a = U.map v y := fun y ↦ by
          obtain ⟨x, rfl⟩ := hsurj y
          exact ⟨U.map u x, by simpa using ConcreteCategory.congr_hom (congrArg U.map sq.w) x⟩
        choose g hg using hex
        let w : Y ⟶ A := hm.isInitialMorphism.lift g v (fun y ↦ (hg y).symm)
        have hw_right : w ≫ m = v := hm.isInitialMorphism.lift_comp g v (fun y ↦ (hg y).symm)
        have : Mono m := hm.mono
        have hw_left : e ≫ w = u := by rw [← cancel_mono m, assoc, hw_right, sq.w]
        exact CommSq.HasLift.mk' ⟨w, hw_left, hw_right⟩ }

end IsInitialInjection

namespace TopologicalOver

/-- In a category `B` topological over `Type u` via `U`, every strong monomorphism `m : A ⟶ B₀`
is a `U`-initial injection (`IsInitialInjection U m`). -/
lemma isInitialInjection_of_strongMono {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] :
    IsInitialInjection U m := by
  have hinj : Function.Injective (U.map m) := (mono_iff_injective_map U m).1 inferInstance
  refine (isInitialInjection_iff U m).2 ⟨?_, hinj⟩
  let src : Unit → U.obj A → U.obj B₀ := fun _ x ↦ U.map m x
  let A' : B := initialLiftObj U (Y := fun _ : Unit ↦ B₀) src
  let e' : U.obj A' = U.obj A := initialLiftMapObj U (Y := fun _ : Unit ↦ B₀) src
  let n : A' ⟶ B₀ := initialLiftHom U (Y := fun _ : Unit ↦ B₀) src ()
  have hInit := isInitialLift_initialLift U (Y := fun _ : Unit ↦ B₀) src
  have hqa (a : U.obj A) : U.map m a = U.map n (e'.symm ▸ a) := by
    dsimp [n]; rw [hInit.map_apply]; exact (congrArg (U.map m) (eqRec_symm_apply e' a)).symm
  let q : A ⟶ A' := hInit.lift (fun a ↦ e'.symm ▸ a) (fun _ ↦ ⟨m, hqa⟩)
  have hqn : q ≫ n = m := hInit.lift_comp (fun a ↦ e'.symm ▸ a) (fun _ ↦ m) (fun _ ↦ hqa) ()
  have hepi_q : Epi q := (epi_iff_surjective_map U q).2 fun x ↦
    ⟨e' ▸ x, by dsimp [q]; rw [hInit.map_lift_apply, symm_eqRec_apply]⟩
  have hsq : CommSq (𝟙 A) q m n := ⟨by rw [id_comp, hqn]⟩
  let w : A' ⟶ A := hsq.lift
  have hn_init : IsInitialMorphism U n := (isInitialMorphism_iff U n).2 fun Z g ↦
    (hInit.exists_lift_iff g).trans ⟨fun h ↦ h (), fun h _ ↦ h⟩
  refine (isInitialMorphism_iff U m).2 fun Z g ↦
    ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by simp [hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hn_init.exists_lift (fun z ↦ e'.symm ▸ g z) h fun z ↦ (hh z).trans (hqa (g z))
  refine ⟨k ≫ w, fun z ↦ ?_⟩
  have hqw (a : U.obj A) : U.map w (e'.symm ▸ a) = a := by
    have h₁ := ConcreteCategory.congr_hom (congrArg U.map hsq.fac_left) a
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, types_comp_apply, types_id_apply] at h₁
    dsimp [q] at h₁; rwa [hInit.map_lift_apply] at h₁
  simp only [Functor.map_comp, types_comp_apply, hk z, hqw (g z)]

/-- **Wyler's characterization of strong monomorphisms**: in a category `B` topological over
`Type u` via `U : B ⥤ Type u`, a morphism `m : A ⟶ B₀` is a strong monomorphism (`StrongMono m`)
if and only if `m` is a `U`-initial injection (`IsInitialInjection U m`). -/
theorem strongMono_iff_isInitialInjection {A B₀ : B} (m : A ⟶ B₀) :
    StrongMono m ↔ IsInitialInjection U m :=
  ⟨fun _ ↦ isInitialInjection_of_strongMono U m, fun hm ↦ hm.strongMono⟩

end TopologicalOver
end StrongMonomorphisms

section TopologicalInitialLiftsWitnesses
open Category
universe w u

/-- For any family of functions `f : ∀ i : ι, X → Y i` in `Type u`, `(X, rfl, fun i ↦ ↾(f i))` is
an initial lift of `f` with respect to the identity functor `𝟭 (Type u)`. -/
lemma isInitialLift_id_type {ι : Sort w} {X : Type u} {Y : ι → Type u}
    (f : ∀ i : ι, X → Y i) : IsInitialLift (𝟭 (Type u)) f X rfl (fun i ↦ ↾(f i)) :=
  (isInitialLift_iff _ _ _ _ _).2
    ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun _ i ↦ ⟨↾(fun z : Z ↦ f i (g z)), fun _ ↦ rfl⟩,
      fun _ ↦ ⟨↾g, fun _ ↦ rfl⟩⟩⟩

/-- The fiber `{ A : Type u // (𝟭 (Type u)).obj A = X }` of `𝟭 (Type u)` over any `X : Type u` is a
subsingleton. -/
scoped instance instSubsingletonFiberIdType (X : Type u) :
    Subsingleton { A : Type u // (𝟭 (Type u)).obj A = X } :=
  ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩

/-- `Type u` is topological over `Type u` via the identity functor `𝟭 (Type u)`. -/
instance instTopologicalOverId : TopologicalOver (𝟭 (Type u)) where
  toFaithful := inferInstance
  exists_initialLift _ _ _ f := ⟨_, rfl, fun i ↦ ↾(f i), isInitialLift_id_type f⟩
  small_fiber _ := small_subsingleton _

/-- Every morphism in `Type u` is initial with respect to `𝟭 (Type u)`. -/
lemma isInitialMorphism_id_type {A B₀ : Type u} (m : A ⟶ B₀) :
    IsInitialMorphism (𝟭 (Type u)) m :=
  (isInitialMorphism_iff _ _).2 fun Z g ↦
    ⟨fun _ ↦ ⟨↾(fun z : Z ↦ m (g z)), fun _ ↦ rfl⟩, fun _ ↦ ⟨↾g, fun _ ↦ rfl⟩⟩

/-- A set in `Type u` equipped with a Boolean marking `carrier → Bool`, providing a concrete
category over `Type u` with nontrivial fibers. -/
structure MarkedSet : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The Boolean marking on elements of `carrier`. -/
  mark : carrier → Bool

/-- Morphisms of `MarkedSet` are mark-monotone functions between underlying carriers. -/
instance instCategoryMarkedSet : LargeCategory MarkedSet.{u} where
  Hom A B := { f : A.carrier → B.carrier // ∀ x, A.mark x ≤ B.mark (f x) }
  id A := ⟨id, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun x ↦ (f.property x).trans (g.property (f.val x))⟩

namespace MarkedSet

/-- Extensionality for `PaperLib.CategoryTheory.MarkedSet` along an equality of carriers and
transported markings. -/
@[ext (iff := false)]
lemma ext {A B : MarkedSet.{u}} (hcarrier : A.carrier = B.carrier)
    (hmark : ∀ x : A.carrier, A.mark x = B.mark (hcarrier ▸ x)) : A = B := by
  cases A; cases B; cases hcarrier; congr; funext x; exact hmark x

/-- The forgetful functor `MarkedSet.{u} ⥤ Type u` sending `(carrier, mark)` to `carrier`. -/
@[expose] def forgetFunctor : MarkedSet.{u} ⥤ Type u where
  obj A := A.carrier
  map f := ↾f.val

/-- Definitional unfolding of `MarkedSet.forgetFunctor`. -/
lemma forgetFunctor_def :
    forgetFunctor.{u} = { obj := fun A ↦ A.carrier, map := fun f ↦ ↾f.val } := rfl

/-- The object action of `MarkedSet.forgetFunctor` returns the underlying carrier `A.carrier`. -/
lemma forgetFunctor_obj (A : MarkedSet.{u}) : forgetFunctor.obj A = A.carrier := rfl

/-- Evaluating `MarkedSet.forgetFunctor.map f` at `x` returns `f.1 x`. -/
@[simp, grind =]
lemma forgetFunctor_map_apply {A B : MarkedSet.{u}} (f : A ⟶ B) (x : A.carrier) :
    forgetFunctor.map f x = f.val x := rfl

/-- `MarkedSet.forgetFunctor` is faithful. -/
instance instFaithfulForgetFunctor : (forgetFunctor.{u}).Faithful where
  map_injective h := Subtype.ext (funext (ConcreteCategory.congr_hom h))

/-- Initial lift object in `MarkedSet.{u}` for a structured source `f : ∀ i : ι, X → Y i`. -/
@[expose] noncomputable def sourceLiftObj {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) : MarkedSet.{u} where
  carrier := X
  mark x := by classical exact decide (∀ i : ι, (Y i).mark (f i x) = true)

/-- Definitional unfolding of `MarkedSet.sourceLiftObj`. -/
lemma sourceLiftObj_def {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) : sourceLiftObj f =
      { carrier := X
        mark := fun x ↦ by classical exact decide (∀ i : ι, (Y i).mark (f i x) = true) } := rfl

/-- The underlying carrier of `MarkedSet.sourceLiftObj f` is `X`. -/
@[simp, defeq, grind =]
lemma sourceLiftObj_carrier {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) : (sourceLiftObj f).carrier = X := rfl

/-- Characterization of when an element `x` is marked `true` in `MarkedSet.sourceLiftObj f`. -/
@[grind =]
lemma sourceLiftObj_mark_eq_true_iff {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) (x : (sourceLiftObj f).carrier) :
    (sourceLiftObj f).mark x = true ↔ ∀ i : ι, (Y i).mark (f i x) = true := by
  classical exact decide_eq_true_iff

/-- Initial lift morphisms in `MarkedSet.{u}` for a structured source `f`. -/
@[expose] noncomputable def sourceLiftHom {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) (i : ι) : sourceLiftObj f ⟶ Y i :=
  ⟨f i, fun x ↦ by
    cases h : (sourceLiftObj f).mark x
    · exact Bool.false_le _
    · rw [(sourceLiftObj_mark_eq_true_iff f x).1 h i]⟩

/-- Definitional unfolding of `MarkedSet.sourceLiftHom`. -/
lemma sourceLiftHom_def {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) (i : ι) :
    sourceLiftHom f i = ⟨f i, (sourceLiftHom f i).property⟩ := rfl

/-- The underlying function of `MarkedSet.sourceLiftHom f i` is `f i`. -/
@[simp, defeq, grind =]
lemma sourceLiftHom_val {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) (i : ι) : (sourceLiftHom f i).val = f i := rfl

/-- `(sourceLiftObj f, rfl, sourceLiftHom f)` is an initial lift of `f`. -/
lemma isInitialLift_source {ι : Sort w} {X : Type u} {Y : ι → MarkedSet.{u}}
    (f : ∀ i : ι, X → forgetFunctor.obj (Y i)) :
    IsInitialLift forgetFunctor f (sourceLiftObj f) rfl (sourceLiftHom f) := by
  refine (isInitialLift_iff _ _ _ _ _).2 ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ i ↦
    ⟨g₀ ≫ sourceLiftHom f i, fun z ↦ congrArg (f i) (hg₀ z)⟩,
      fun hh ↦ ⟨⟨g, fun z ↦ ?_⟩, fun _ ↦ rfl⟩⟩⟩
  cases hmz : Z.mark z
  · exact Bool.false_le _
  · rw [(sourceLiftObj_mark_eq_true_iff f (g z)).2 fun i ↦ ?_]
    obtain ⟨hᵢ, hhᵢ⟩ := hh i
    have hle := hᵢ.property z; have hh' : hᵢ.val z = f i (g z) := hhᵢ z
    rw [hmz, hh'] at hle; exact Bool.eq_true_of_true_le hle

/-- `MarkedSet.{u}` is topological over `Type u` via `MarkedSet.forgetFunctor`. -/
instance instTopologicalOver : TopologicalOver forgetFunctor.{u} where
  toFaithful := inferInstance
  exists_initialLift _ _ _ f := ⟨sourceLiftObj f, rfl, sourceLiftHom f, isInitialLift_source f⟩
  small_fiber X := small_of_injective (β := X → Bool) (f := fun A ↦ A.property ▸ A.val.mark)
    fun ⟨⟨_, _⟩, rfl⟩ ⟨⟨_, _⟩, rfl⟩ hm ↦ Subtype.ext (congrArg (MarkedSet.mk X) hm)

/-- Over any nonempty carrier `X`, the fiber of `MarkedSet.forgetFunctor` is nontrivial. -/
lemma nontrivial_fiber (X : Type u) [Nonempty X] :
    Nontrivial { A : MarkedSet.{u} // forgetFunctor.obj A = X } :=
  ⟨⟨⟨X, fun _ ↦ false⟩, rfl⟩, ⟨⟨X, fun _ ↦ true⟩, rfl⟩, fun h ↦ by
    injection h with hA; injection hA with _ hm
    exact Bool.noConfusion (congrFun hm (Classical.arbitrary X))⟩

end MarkedSet

/-- Positive non-vacuity witness for `IsInitialLift` on `MarkedSet.forgetFunctor` over `ℕ`. -/
lemma exists_isInitialLift_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : Nontrivial { A : B // U.obj A = ℕ })
      (X : Type) (_ : Nontrivial X) (Y : ℕ → B) (f : ∀ n : ℕ, X → U.obj (Y n))
      (X₀ : B) (e : U.obj X₀ = X) (f₀ : ∀ n : ℕ, X₀ ⟶ Y n), IsInitialLift U f X₀ e f₀ := by
  let Y₀ : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩
  let f : ℕ → ℕ → MarkedSet.forgetFunctor.obj Y₀ := fun n (x : ℕ) ↦ x + n
  exact ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    ℕ, inferInstance, fun _ ↦ Y₀, f, MarkedSet.sourceLiftObj f, rfl,
    MarkedSet.sourceLiftHom f, MarkedSet.isInitialLift_source f⟩

/-- Negative non-tautology witness for `IsInitialLift` on `ℕ`. -/
lemma exists_not_isInitialLift_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (Y : ℕ → Type) (f : ∀ n : ℕ, X → Y n)
      (X₀ : Type) (e : (𝟭 Type).obj X₀ = X) (f₀ : ∀ n : ℕ, X₀ ⟶ Y n),
      ¬ IsInitialLift (𝟭 Type) f X₀ e f₀ :=
  ⟨ℕ, inferInstance, fun _ ↦ ℕ, fun _ x ↦ x, ℕ, rfl,
    fun _ ↦ ↾(fun _ : ℕ ↦ 0), fun h ↦ Nat.one_ne_zero (h.map_apply 0 (1 : ℕ)).symm⟩

/-- Positive non-vacuity witness for `IsInitialMorphism` on `MarkedSet.forgetFunctor` over `ℕ`. -/
lemma exists_isInitialMorphism_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : Nontrivial { A : B // U.obj A = ℕ })
      (A B₀ : B) (_ : Nontrivial (U.obj A)) (m : A ⟶ B₀), IsInitialMorphism U m := by
  let Y₀ : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩
  let f : PUnit.{1} → ℕ → MarkedSet.forgetFunctor.obj Y₀ := fun _ (x : ℕ) ↦ x + 1
  exact ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    MarkedSet.sourceLiftObj f, Y₀, (inferInstance : Nontrivial ℕ),
    MarkedSet.sourceLiftHom f PUnit.unit, (isInitialMorphism_iff_isInitialLift_punit
      MarkedSet.forgetFunctor _).2 (MarkedSet.isInitialLift_source f)⟩

/-- Negative non-tautology witness for `IsInitialMorphism` on the preorder category `ℕ`. -/
lemma exists_not_isInitialMorphism_nontrivial :
    ∃ (B : Type) (_ : SmallCategory B) (_ : Nontrivial B) (U : B ⥤ Type) (A B₀ : B) (m : A ⟶ B₀),
      ¬ IsInitialMorphism U m := by
  refine ⟨ℕ, inferInstance, inferInstance, (Functor.const ℕ).obj ℕ, 0, 1,
    homOfLE (Nat.zero_le 1), fun hm ↦ ?_⟩
  obtain ⟨g₀, -⟩ := ((isInitialMorphism_iff _ _).1 hm (Z := 1) id).2 ⟨𝟙 1, fun _ ↦ rfl⟩
  exact absurd (leOfHom g₀) (by decide)

/-- Positive non-vacuity witness for `IsInitialInjection` on `MarkedSet.forgetFunctor` over `ℕ`. -/
lemma exists_isInitialInjection_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : Nontrivial { A : B // U.obj A = ℕ })
      (A B₀ : B) (_ : Nontrivial (U.obj A)) (m : A ⟶ B₀), IsInitialInjection U m := by
  let Y₀ : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩
  let f : PUnit.{1} → ℕ → MarkedSet.forgetFunctor.obj Y₀ := fun _ (x : ℕ) ↦ x + 1
  exact ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    MarkedSet.sourceLiftObj f, Y₀, (inferInstance : Nontrivial ℕ),
    MarkedSet.sourceLiftHom f PUnit.unit, (isInitialInjection_iff _ _).2
      ⟨(isInitialMorphism_iff_isInitialLift_punit MarkedSet.forgetFunctor _).2
        (MarkedSet.isInitialLift_source f), fun _ _ h ↦ Nat.succ.inj h⟩⟩

/-- Negative non-tautology witness for `IsInitialInjection` on `ℕ`. -/
lemma exists_not_isInitialInjection_nontrivial :
    ∃ (A B₀ : Type) (_ : Nontrivial A) (m : A ⟶ B₀), ¬ IsInitialInjection (𝟭 Type) m :=
  ⟨ℕ, ℕ, inferInstance, ↾(fun _ : ℕ ↦ 0),
    fun h ↦ Nat.one_ne_zero (h.injective (a₁ := (1 : ℕ)) (a₂ := (0 : ℕ)) rfl)⟩

/-- Positive non-vacuity witness for `IsFinalSinkLift` on `MarkedSet.forgetFunctor` over `ℕ`. -/
lemma exists_isFinalSinkLift_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : Nontrivial { A : B // U.obj A = ℕ })
      (Y : Type) (_ : Nontrivial Y) (X : ℕ → B) (g : ∀ n : ℕ, U.obj (X n) → Y)
      (Y₀ : B) (e : U.obj Y₀ = Y) (g₀ : ∀ n : ℕ, X n ⟶ Y₀), IsFinalSinkLift U g Y₀ e g₀ := by
  let X₀ : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩
  let g : ℕ → MarkedSet.forgetFunctor.obj X₀ → ℕ := fun n (x : ℕ) ↦ x + n
  exact ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    ℕ, inferInstance, fun _ ↦ X₀, g,
    TopologicalOver.finalSinkLiftObj MarkedSet.forgetFunctor g,
    TopologicalOver.finalSinkLiftMapObj MarkedSet.forgetFunctor g,
    TopologicalOver.finalSinkLiftHom MarkedSet.forgetFunctor g,
    TopologicalOver.isFinalSinkLift_finalSinkLift MarkedSet.forgetFunctor g⟩

/-- Negative non-tautology witness for `IsFinalSinkLift` on `ℕ`. -/
lemma exists_not_isFinalSinkLift_nontrivial :
    ∃ (Y : Type) (_ : Nontrivial Y) (X : ℕ → Type) (g : ∀ n : ℕ, X n → Y)
      (Y₀ : Type) (e : (𝟭 Type).obj Y₀ = Y) (g₀ : ∀ n : ℕ, X n ⟶ Y₀),
      ¬ IsFinalSinkLift (𝟭 Type) g Y₀ e g₀ :=
  ⟨ℕ, inferInstance, fun _ ↦ ℕ, fun _ x ↦ x, ℕ, rfl,
    fun _ ↦ ↾(fun _ : ℕ ↦ 0), fun h ↦ Nat.one_ne_zero (h.map_apply 0 (1 : ℕ)).symm⟩

/-- Positive non-vacuity witness for `SinkCoconeTarget.IsCompatible` on
`MarkedSet.forgetFunctor`. -/
lemma exists_isCompatibleSinkCoconeTarget_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : Nontrivial { A : B // U.obj A = ℕ })
      (Y : Type) (_ : Nontrivial Y) (X : ℕ → B) (g : ∀ n : ℕ, U.obj (X n) → Y)
      (t : SinkCoconeTarget U Y), SinkCoconeTarget.IsCompatible U g t :=
  ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    ℕ, inferInstance, fun _ ↦ ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩, fun _ (x : ℕ) ↦ 2 * x,
    ⟨⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩, id⟩, (SinkCoconeTarget.isCompatible_iff _ _ _).2
      fun _ ↦ ⟨⟨fun x ↦ 2 * x, fun x ↦ by simp [Nat.mul_mod_right]⟩, fun _ ↦ rfl⟩⟩

/-- Negative non-tautology witness for `SinkCoconeTarget.IsCompatible` on the preorder category
`ℕ`. -/
lemma exists_not_isCompatibleSinkCoconeTarget_nontrivial :
    ∃ (B : Type) (_ : SmallCategory B) (_ : Nontrivial B) (U : B ⥤ Type)
      (Y : Type) (_ : Nontrivial Y) (X : ℕ → B) (g : ∀ n : ℕ, U.obj (X n) → Y)
      (t : SinkCoconeTarget U Y), ¬ SinkCoconeTarget.IsCompatible U g t :=
  ⟨ℕ, inferInstance, inferInstance, (Functor.const ℕ).obj ℕ, ℕ, inferInstance,
    fun _ ↦ 1, fun _ x ↦ x, ⟨0, id⟩, fun h ↦ absurd (leOfHom (h.liftHom 0)) (by decide)⟩

/-- Positive non-vacuity witness for `TopologicalOver` with nontrivial carrier and fibers. -/
lemma exists_topologicalOver_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (_ : Nontrivial B) (U : B ⥤ Type)
      (_ : Nontrivial { A : B // U.obj A = ℕ }), TopologicalOver U :=
  ⟨MarkedSet.{0}, inferInstance, ⟨⟨⟨ℕ, fun _ ↦ false⟩, ⟨ℕ, fun _ ↦ true⟩, fun h ↦ by
    injection h with _ hm; exact Bool.noConfusion (congrFun hm 0)⟩⟩,
    MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ, inferInstance⟩

/-- Negative non-tautology witness for `TopologicalOver` via the constant functor to `ℕ`. -/
lemma exists_not_topologicalOver_nontrivial : ∃ (U : Type ⥤ Type), ¬ TopologicalOver U := by
  refine ⟨(Functor.const Type).obj ℕ, fun h ↦ ?_⟩
  let f₁ : ℕ ⟶ ℕ := ↾(fun _ : ℕ ↦ 1)
  let f₂ : ℕ ⟶ ℕ := ↾(fun _ : ℕ ↦ 0)
  exact Nat.one_ne_zero (ConcreteCategory.congr_hom (h.toFaithful.map_injective (a₁ := f₁)
    (a₂ := f₂) rfl) 0)

end TopologicalInitialLiftsWitnesses
end PaperLib.CategoryTheory
