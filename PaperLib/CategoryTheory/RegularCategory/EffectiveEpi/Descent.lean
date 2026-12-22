module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Universal
public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import TauCeti.CategoryTheory.EffectiveEpi.Refinement

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Categories of Descent Data, Bénabou–Roubaud Monadicity, and Effective Object Descent

Packages action-form descent data (`TauCeti.DescentDatum`) into
`PaperLib.CategoryTheory.DescentCategory p`, proves the Bénabou–Roubaud isomorphism with
`(Over.mapPullbackAdj p).toMonad.Algebra`, develops Vistoli full faithfulness, base change,
arrow-isomorphism invariance, and cover refinement, and characterizes effective object descent in
Barr-exact categories and `Type u`.

## Main declarations
- `PaperLib.CategoryTheory.DescentCategory`, `PaperLib.CategoryTheory.DescentCategory.forget`,
  `PaperLib.CategoryTheory.DescentCategory.comparison`,
  `PaperLib.CategoryTheory.DescentCategory.IsEffective`,
  `PaperLib.CategoryTheory.DescentCategory.HasEffectiveDescent`: descent category and API.
- `PaperLib.CategoryTheory.DescentCategory.monadObjSwapIso`,
  `PaperLib.CategoryTheory.DescentCategory.toMonadAlgebra`,
  `PaperLib.CategoryTheory.DescentCategory.ofMonadAlgebra`,
  `PaperLib.CategoryTheory.DescentCategory.benabouRoubaudEquiv`,
  `PaperLib.CategoryTheory.DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent`:
  Bénabou–Roubaud monadicity.
- `PaperLib.CategoryTheory.DescentCategory.fullyFaithfulComparison`,
  `PaperLib.CategoryTheory.DescentCategory.pullbackAlong`,
  `PaperLib.CategoryTheory.DescentCategory.comparisonPullbackAlongIso`,
  `PaperLib.CategoryTheory.DescentCategory.transportArrowEquiv`,
  `PaperLib.CategoryTheory.DescentCategory.comparisonTransportArrowIso`,
  `PaperLib.CategoryTheory.DescentCategory.refine`,
  `PaperLib.CategoryTheory.DescentCategory.comparisonRefineIso`,
  `PaperLib.CategoryTheory.DescentCategory.fullyFaithfulRefine`,
  `PaperLib.CategoryTheory.DescentCategory.hasEffectiveDescent_of_comp`,
  `PaperLib.CategoryTheory.IsEffectiveDescent.of_comp_universalEffectiveEpi`: full faithfulness,
  base change, arrow invariance, and cover refinement.
- `PaperLib.CategoryTheory.IsBarrExact.hasEffectiveDescent_iff_isRegularEpi`,
  `PaperLib.CategoryTheory.Types.instRegular`, `PaperLib.CategoryTheory.Types.isBarrExact`,
  `PaperLib.CategoryTheory.Types.hasEffectiveDescent_iff_surjective`: Barr-exact and `Type u`
  characterizations.

## References

* George Janelidze, Manuela Sobral, *Strict monadic topology II: descent for closure spaces*,
  arXiv:2310.16636 (2023) (source licensed under CC0 1.0).
-/

public section

universe v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

section DescentCategoryCore
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
/-- Bundled action-form descent datum `(obj, datum)` over `S'` relative to `p : S' ⟶ S`. -/
@[ext]
structure DescentCategory {S S' : C} (p : S' ⟶ S) where
  /-- The underlying object over `S'`. -/
  obj : Over S'
  /-- The action-form descent datum on `obj` relative to `p`. -/
  datum : TauCeti.DescentDatum p obj
namespace DescentCategory
section Basic
variable {S S' : C} {p : S' ⟶ S}
/-- Category structure on `DescentCategory p`, with morphisms intertwining the descent actions. -/
instance instCategory (p : S' ⟶ S) : Category (DescentCategory p) where
  Hom D E := TauCeti.DescentDatum.Hom D.datum E.datum
  id D := TauCeti.DescentDatum.Hom.id D.datum; comp f g := g.comp f
  id_comp f := TauCeti.DescentDatum.Hom.comp_id f; comp_id f := TauCeti.DescentDatum.Hom.id_comp f
  assoc f g h := (TauCeti.DescentDatum.Hom.comp_assoc h g f).symm

/-- Two morphisms in `DescentCategory p` are equal if their underlying `Over S'` morphisms agree. -/
@[ext] lemma hom_ext {D E : DescentCategory p} {f g : D ⟶ E} (h : f.hom = g.hom) : f = g :=
  TauCeti.DescentDatum.Hom.ext h

/-- The underlying `Over S'` morphism of the identity on `D : DescentCategory p` is `𝟙 D.obj`. -/
@[simp, grind =] lemma id_hom (D : DescentCategory p) : (𝟙 D : D ⟶ D).hom = 𝟙 D.obj :=
  TauCeti.DescentDatum.Hom.id_hom D.datum

/-- The underlying `Over S'` morphism of a composite `f ≫ g` in `DescentCategory p` is
`f.hom ≫ g.hom`. -/
@[simp, grind =] lemma comp_hom {D E F : DescentCategory p} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).hom = f.hom ≫ g.hom := TauCeti.DescentDatum.Hom.comp_hom g f

/-- A morphism in `DescentCategory p` whose `Over S'` morphism is an isomorphism is invertible. -/
lemma isIso_of_isIso_hom {D E : DescentCategory p} (f : D ⟶ E) [IsIso f.hom] : IsIso f :=
  ⟨⟨f.inv, f.inv_comp_self, f.comp_inv_self⟩⟩

/-- Promote `f : D ⟶ E` in `DescentCategory p` with `[IsIso f.hom]` to `D ≅ E`. -/
@[expose]
noncomputable def isoOfHom {D E : DescentCategory p} (f : D ⟶ E) [IsIso f.hom] : D ≅ E :=
  { hom := f, inv := f.inv, hom_inv_id := f.inv_comp_self, inv_hom_id := f.comp_inv_self }

/-- The forward morphism of `isoOfHom f` is `f`. -/
@[simp, grind =]
lemma isoOfHom_hom {D E : DescentCategory p} (f : D ⟶ E) [IsIso f.hom] : (isoOfHom f).hom = f := rfl

/-- The inverse morphism of `isoOfHom f` is `f.inv`. -/
@[simp, grind =] lemma isoOfHom_inv {D E : DescentCategory p} (f : D ⟶ E) [IsIso f.hom] :
    (isoOfHom f).inv = f.inv := rfl

/-- Construct `D ≅ E` in `DescentCategory p` from `e : D.obj ≅ E.obj` intertwining the actions. -/
@[expose]
noncomputable def isoMk {D E : DescentCategory p} (e : D.obj ≅ E.obj)
    (w : pullback.map p (D.obj.hom ≫ p) p (E.obj.hom ≫ p) (𝟙 S') e.hom.left (𝟙 S)
      (by simp) (by simp) ≫ E.datum.act = D.datum.act ≫ e.hom.left) : D ≅ E := isoOfHom ⟨e.hom, w⟩

/-- The underlying `Over S'` morphism of `(isoMk e w).hom` is `e.hom`. -/
@[simp, grind =] lemma isoMk_hom_hom {D E : DescentCategory p} (e : D.obj ≅ E.obj)
    (w : pullback.map p (D.obj.hom ≫ p) p (E.obj.hom ≫ p) (𝟙 S') e.hom.left (𝟙 S)
      (by simp) (by simp) ≫ E.datum.act = D.datum.act ≫ e.hom.left) :
    (isoMk e w).hom.hom = e.hom := rfl

/-- The underlying `Over S'` morphism of `(isoMk e w).inv` is `e.inv`. -/
@[simp, grind =] lemma isoMk_inv_hom {D E : DescentCategory p} (e : D.obj ≅ E.obj)
    (w : pullback.map p (D.obj.hom ≫ p) p (E.obj.hom ≫ p) (𝟙 S') e.hom.left (𝟙 S)
      (by simp) (by simp) ≫ E.datum.act = D.datum.act ≫ e.hom.left) :
    (isoMk e w).inv.hom = e.inv := by simp [isoMk]

/-- The faithful forgetful functor `DescentCategory p ⥤ Over S'` forgetting the descent action. -/
@[expose]
def forget (p : S' ⟶ S) : DescentCategory p ⥤ Over S' where obj D := D.obj; map f := f.hom

/-- Definitional unfolding of `DescentCategory.forget`. -/
lemma forget_def (p : S' ⟶ S) : forget p = { obj := fun D ↦ D.obj, map := fun f ↦ f.hom } := rfl

/-- Applying `forget p` to `D : DescentCategory p` yields `D.obj`. -/
@[simp, grind =] lemma forget_obj (D : DescentCategory p) : (forget p).obj D = D.obj := rfl

/-- Applying `forget p` to a morphism `f` in `DescentCategory p` yields `f.hom`. -/
@[simp, grind =]
lemma forget_map {D E : DescentCategory p} (f : D ⟶ E) : (forget p).map f = f.hom := rfl

/-- `DescentCategory.forget p` is faithful. -/
instance instFaithfulForget (p : S' ⟶ S) : (forget p).Faithful where map_injective := hom_ext

/-- `DescentCategory.forget p` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (p : S' ⟶ S) : (forget p).ReflectsIsomorphisms where
  reflects f _ :=
    have : IsIso f.hom := inferInstanceAs (IsIso ((forget p).map f))
    isIso_of_isIso_hom f

/-- Underlying `Over S'` morphism of an isomorphism in `DescentCategory p` is an isomorphism. -/
instance instIsIsoHomOfIsIso {D E : DescentCategory p} (f : D ⟶ E) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget p).map f))

/-- A morphism `f` in `DescentCategory p` is an isomorphism if and only if `f.hom` is. -/
@[grind =] lemma isIso_iff_isIso_hom {D E : DescentCategory p} (f : D ⟶ E) :
    IsIso f ↔ IsIso f.hom := ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_isIso_hom f⟩

/-- Canonical base-change comparison functor `Over S ⥤ DescentCategory p`. -/
@[expose]
noncomputable def comparison (p : S' ⟶ S) : Over S ⥤ DescentCategory p where
  obj X₀ := ⟨(Over.pullback p).obj X₀, TauCeti.DescentDatum.baseChange p X₀⟩
  map f := TauCeti.DescentDatum.baseChangeHom p f
  map_id := TauCeti.DescentDatum.baseChangeHom_id p
  map_comp := TauCeti.DescentDatum.baseChangeHom_comp p

/-- Definitional unfolding of `DescentCategory.comparison` on objects. -/
lemma comparison_def (p : S' ⟶ S) (X₀ : Over S) :
    (comparison p).obj X₀ = ⟨(Over.pullback p).obj X₀, TauCeti.DescentDatum.baseChange p X₀⟩ := rfl

/-- The underlying `Over S'` object of `(comparison p).obj X₀` is `(Over.pullback p).obj X₀`. -/
@[simp, grind =] lemma comparison_obj_obj (X₀ : Over S) :
    ((comparison p).obj X₀).obj = (Over.pullback p).obj X₀ := rfl

/-- The descent datum of `(comparison p).obj X₀` is `TauCeti.DescentDatum.baseChange p X₀`. -/
@[simp, grind =] lemma comparison_obj_datum (X₀ : Over S) :
    ((comparison p).obj X₀).datum = TauCeti.DescentDatum.baseChange p X₀ := rfl

/-- On morphisms, `comparison p` acts by `TauCeti.DescentDatum.baseChangeHom p`. -/
lemma comparison_map {X₀ Y₀ : Over S} (f : X₀ ⟶ Y₀) :
    (comparison p).map f = TauCeti.DescentDatum.baseChangeHom p f := rfl

/-- The underlying `Over S'` morphism of `(comparison p).map f` is `(Over.pullback p).map f`. -/
@[simp, grind =] lemma comparison_map_hom {X₀ Y₀ : Over S} (f : X₀ ⟶ Y₀) :
    ((comparison p).map f).hom = (Over.pullback p).map f :=
  TauCeti.DescentDatum.baseChangeHom_hom p f

private lemma comparison_map_hom_left {X₀ Y₀ : Over S} (f : X₀ ⟶ Y₀) :
    (((comparison p).map f).hom).left = ((Over.pullback p).map f).left :=
  congrArg Over.Hom.left (comparison_map_hom f)

/-- Strict compatibility `comparison p ⋙ forget p = Over.pullback p`. -/
theorem comparison_comp_forget (p : S' ⟶ S) : comparison p ⋙ forget p = Over.pullback p := by
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X₀ Y₀ f ↦ ?_
  change ((comparison p).map f).hom =
    eqToHom (rfl : (Over.pullback p).obj X₀ = _) ≫ (Over.pullback p).map f ≫
      eqToHom (rfl : (Over.pullback p).obj Y₀ = _)
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id, comparison_map_hom]

/-- Natural isomorphism witnessing `comparison p ⋙ forget p ≅ Over.pullback p`. -/
@[expose]
noncomputable def comparisonForgetIso (p : S' ⟶ S) : comparison p ⋙ forget p ≅ Over.pullback p :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)

/-- The forward component of `comparisonForgetIso p` at `X₀` is the identity morphism. -/
@[simp, grind =] lemma comparisonForgetIso_hom_app (p : S' ⟶ S) (X₀ : Over S) :
    (comparisonForgetIso p).hom.app X₀ = 𝟙 ((Over.pullback p).obj X₀) := rfl

/-- The inverse component of `comparisonForgetIso p` at `X₀` is the identity morphism. -/
@[simp, grind =] lemma comparisonForgetIso_inv_app (p : S' ⟶ S) (X₀ : Over S) :
    (comparisonForgetIso p).inv.app X₀ = 𝟙 ((Over.pullback p).obj X₀) := rfl

/-- An object `D : DescentCategory p` is *effective* if it lies in `(comparison p).essImage`. -/
@[expose]
def IsEffective (D : DescentCategory p) : Prop := (comparison p).essImage D

/-- Definitional unfolding of `DescentCategory.IsEffective`. -/
lemma isEffective_def (D : DescentCategory p) : D.IsEffective = (comparison p).essImage D := rfl

/-- `D : DescentCategory p` is effective if and only if it belongs to `(comparison p).essImage`. -/
@[simp, grind =]
lemma isEffective_iff (D : DescentCategory p) : D.IsEffective ↔ (comparison p).essImage D := Iff.rfl

/-- `D : DescentCategory p` is effective iff `D.datum` is isomorphic over `S'` to a base change. -/
theorem isEffective_iff_exists_baseChange_hom_isIso (D : DescentCategory p) :
    D.IsEffective ↔ ∃ (X₀ : Over S)
      (f : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p X₀) D.datum),
      IsIso f.hom :=
  ⟨fun ⟨X₀, ⟨e⟩⟩ ↦ ⟨X₀, e.hom, inferInstanceAs (IsIso e.hom.hom)⟩,
    fun ⟨X₀, f, hf⟩ ↦ ⟨X₀, ⟨@isoOfHom _ _ _ _ _ _ ((comparison p).obj X₀) D f hf⟩⟩⟩

/-- `p : S' ⟶ S` satisfies *effective object descent* if `comparison p` is an equivalence. -/
@[expose]
def HasEffectiveDescent (p : S' ⟶ S) : Prop := (comparison p).IsEquivalence

/-- Definitional unfolding of `DescentCategory.HasEffectiveDescent`. -/
lemma hasEffectiveDescent_def (p : S' ⟶ S) :
    HasEffectiveDescent p = (comparison p).IsEquivalence := rfl

/-- `HasEffectiveDescent p` holds if and only if `comparison p` is an equivalence of categories. -/
@[simp, grind =] lemma hasEffectiveDescent_iff (p : S' ⟶ S) :
    HasEffectiveDescent p ↔ (comparison p).IsEquivalence := Iff.rfl
end Basic
section BenabouRoubaud
variable {S S' : C}
/-- First-factor projection on the slice monad carrier `X ×_S S'`. -/
@[expose]
noncomputable def monadObjFst (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).obj X).left ⟶ X.left :=
  (((Over.mapPullbackAdj p).counit.app ((Over.map p).obj X)).left)

/-- Definitional unfolding of `DescentCategory.monadObjFst`. -/
lemma monadObjFst_def (p : S' ⟶ S) (X : Over S') :
    monadObjFst p X = (((Over.mapPullbackAdj p).counit.app ((Over.map p).obj X)).left) := rfl

/-- `((Over.mapPullbackAdj p).toMonad.obj X).left` is the pullback of `X.hom ≫ p` and `p`. -/
lemma isPullback_monadObj (p : S' ⟶ S) (X : Over S') :
    IsPullback (monadObjFst p X) ((((Over.mapPullbackAdj p).toMonad).obj X).hom) (X.hom ≫ p) p := by
  have hfst : monadObjFst p X = pullback.fst (((Over.map p).obj X).hom) p :=
    congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p ((Over.map p).obj X))
  have hsnd : ((((Over.mapPullbackAdj p).toMonad).obj X).hom) =
      pullback.snd (((Over.map p).obj X).hom) p := rfl
  rw [hfst, hsnd]; exact IsPullback.of_hasPullback (X.hom ≫ p) p

@[reassoc] private lemma unit_monadObjFst (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).η.app X).left ≫ monadObjFst p X = 𝟙 X.left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj p).left_triangle_components X)

private lemma unit_monadObj_hom (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).η.app X).left ≫
      (((Over.mapPullbackAdj p).toMonad).obj X).hom = X.hom :=
  Over.w (((Over.mapPullbackAdj p).toMonad).η.app X)

@[reassoc] private lemma mu_monadObjFst (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).μ.app X).left ≫ monadObjFst p X =
      monadObjFst p (((Over.mapPullbackAdj p).toMonad).obj X) ≫ monadObjFst p X :=
  congrArg Over.Hom.left
    ((Over.mapPullbackAdj p).counit.naturality
      ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj X)))

private lemma mu_monadObj_hom (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).μ.app X).left ≫
      (((Over.mapPullbackAdj p).toMonad).obj X).hom =
      (((Over.mapPullbackAdj p).toMonad).obj (((Over.mapPullbackAdj p).toMonad).obj X)).hom :=
  Over.w (((Over.mapPullbackAdj p).toMonad).μ.app X)

@[reassoc] private lemma monadMap_monadObjFst (p : S' ⟶ S) {X Y : Over S'} (u : X ⟶ Y) :
    (((Over.mapPullbackAdj p).toMonad).map u).left ≫ monadObjFst p Y =
      monadObjFst p X ≫ u.left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj p).counit.naturality ((Over.map p).map u))

private lemma monadMap_monadObj_hom (p : S' ⟶ S) {X Y : Over S'} (u : X ⟶ Y) :
    (((Over.mapPullbackAdj p).toMonad).map u).left ≫
      (((Over.mapPullbackAdj p).toMonad).obj Y).hom =
      (((Over.mapPullbackAdj p).toMonad).obj X).hom :=
  Over.w (((Over.mapPullbackAdj p).toMonad).map u)

/-- Factor-swap isomorphism `X ×_S S' ≅ S' ×_S X` for `(Over.mapPullbackAdj p).toMonad`. -/
noncomputable def monadObjSwapIso (p : S' ⟶ S) (X : Over S') :
    (((Over.mapPullbackAdj p).toMonad).obj X).left ≅ pullback p (X.hom ≫ p) where
  hom := pullback.lift ((((Over.mapPullbackAdj p).toMonad).obj X).hom)
    (monadObjFst p X) (isPullback_monadObj p X).w.symm
  inv := (isPullback_monadObj p X).lift (pullback.snd p (X.hom ≫ p))
    (pullback.fst p (X.hom ≫ p)) pullback.condition.symm
  hom_inv_id := (isPullback_monadObj p X).hom_ext
    (by rw [assoc, (isPullback_monadObj p X).lift_fst, pullback.lift_snd, id_comp])
    (by rw [assoc, (isPullback_monadObj p X).lift_snd, pullback.lift_fst, id_comp])
  inv_hom_id := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, (isPullback_monadObj p X).lift_snd, id_comp])
    (by rw [assoc, pullback.lift_snd, (isPullback_monadObj p X).lift_fst, id_comp])

/-- Composing `(monadObjSwapIso p X).hom` with `pullback.fst` recovers the structure morphism of
`((Over.mapPullbackAdj p).toMonad).obj X`. -/
@[reassoc (attr := simp)] lemma monadObjSwapIso_hom_fst (p : S' ⟶ S) (X : Over S') :
    (monadObjSwapIso p X).hom ≫ pullback.fst p (X.hom ≫ p) =
      (((Over.mapPullbackAdj p).toMonad).obj X).hom := pullback.lift_fst _ _ _

/-- Composing `(monadObjSwapIso p X).hom` with `pullback.snd` recovers `monadObjFst p X`. -/
@[reassoc (attr := simp)] lemma monadObjSwapIso_hom_snd (p : S' ⟶ S) (X : Over S') :
    (monadObjSwapIso p X).hom ≫ pullback.snd p (X.hom ≫ p) = monadObjFst p X :=
  pullback.lift_snd _ _ _

/-- Composing `(monadObjSwapIso p X).inv` with `monadObjFst p X` recovers `pullback.snd`. -/
@[reassoc (attr := simp)] lemma monadObjSwapIso_inv_monadObjFst (p : S' ⟶ S) (X : Over S') :
    (monadObjSwapIso p X).inv ≫ monadObjFst p X = pullback.snd p (X.hom ≫ p) :=
  (isPullback_monadObj p X).lift_fst _ _ _

/-- Composing `(monadObjSwapIso p X).inv` with the monad carrier structure morphism recovers
`pullback.fst`. -/
@[reassoc (attr := simp)] lemma monadObjSwapIso_inv_hom (p : S' ⟶ S) (X : Over S') :
    (monadObjSwapIso p X).inv ≫ (((Over.mapPullbackAdj p).toMonad).obj X).hom =
      pullback.fst p (X.hom ≫ p) := (isPullback_monadObj p X).lift_snd _ _ _

/-- Bénabou–Roubaud forward functor to `(Over.mapPullbackAdj p).toMonad.Algebra`. -/
@[expose]
noncomputable def toMonadAlgebra (p : S' ⟶ S) :
    DescentCategory p ⥤ (Over.mapPullbackAdj p).toMonad.Algebra where
  obj D :=
    { A := D.obj
      a := Over.homMk ((monadObjSwapIso p D.obj).hom ≫ D.datum.act)
        (by rw [assoc, D.datum.act_hom, monadObjSwapIso_hom_fst])
      unit := by
        ext1
        have hswap : (((Over.mapPullbackAdj p).toMonad).η.app D.obj).left ≫
            (monadObjSwapIso p D.obj).hom = pullback.lift D.obj.hom (𝟙 D.obj.left) (by simp) :=
          pullback.hom_ext
            (by rw [assoc, monadObjSwapIso_hom_fst, pullback.lift_fst, unit_monadObj_hom])
            (by rw [assoc, monadObjSwapIso_hom_snd, pullback.lift_snd, unit_monadObjFst])
        simp only [Over.comp_left, Over.homMk_left, Over.id_left]
        rw [reassoc_of% hswap, D.datum.lift_act]
      assoc := by
        ext1; let X := D.obj; let T := (Over.mapPullbackAdj p).toMonad
        let a : T.obj X ⟶ X := Over.homMk ((monadObjSwapIso p X).hom ≫ D.datum.act)
          (by rw [assoc, D.datum.act_hom, monadObjSwapIso_hom_fst])
        let τ₂ : (T.obj (T.obj X)).left ⟶ pullback p (pullback.fst p (X.hom ≫ p) ≫ p) :=
          pullback.lift (T.obj (T.obj X)).hom (monadObjFst p (T.obj X) ≫ (monadObjSwapIso p X).hom)
            (by rw [assoc, monadObjSwapIso_hom_fst_assoc]; exact (isPullback_monadObj p _).w.symm)
        have hcond : pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ p =
            (pullback.snd _ _ ≫ pullback.snd p (X.hom ≫ p)) ≫ (X.hom ≫ p) := by
          rw [assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]; exact pullback.condition
        have hμ : τ₂ ≫ pullback.lift _ _ hcond = (T.μ.app X).left ≫ (monadObjSwapIso p X).hom :=
          pullback.hom_ext
            (by rw [assoc, pullback.lift_fst, pullback.lift_fst, assoc, monadObjSwapIso_hom_fst,
                mu_monadObj_hom])
            (by rw [assoc, pullback.lift_snd, pullback.lift_snd_assoc, assoc,
                monadObjSwapIso_hom_snd, assoc, monadObjSwapIso_hom_snd, mu_monadObjFst])
        have hmap : τ₂ ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.datum.act)
            (by rw [assoc, reassoc_of% D.datum.act_hom]; exact pullback.condition) =
            (T.map a).left ≫ (monadObjSwapIso p X).hom :=
          pullback.hom_ext
            (by rw [assoc, pullback.lift_fst, pullback.lift_fst, assoc, monadObjSwapIso_hom_fst,
                monadMap_monadObj_hom])
            (by rw [assoc, pullback.lift_snd, pullback.lift_snd_assoc, assoc (T.map a).left,
                monadObjSwapIso_hom_snd, monadMap_monadObjFst]; simp [a])
        have key := τ₂ ≫= D.datum.act_assoc; rw [reassoc_of% hmap, reassoc_of% hμ] at key
        simpa only [X, T, a, Over.comp_left, Over.homMk_left, assoc] using key.symm }
  map {D E} f :=
    { f := f.hom
      h := by
        ext1
        have hnat : (((Over.mapPullbackAdj p).toMonad).map f.hom).left ≫
            (monadObjSwapIso p E.obj).hom = (monadObjSwapIso p D.obj).hom ≫
              pullback.map p (D.obj.hom ≫ p) p (E.obj.hom ≫ p) (𝟙 S') f.hom.left (𝟙 S)
                (by simp) (by simp) :=
          pullback.hom_ext
            (by rw [assoc, monadObjSwapIso_hom_fst, monadMap_monadObj_hom, assoc, pullback.lift_fst,
                comp_id, monadObjSwapIso_hom_fst])
            (by rw [assoc, monadObjSwapIso_hom_snd, monadMap_monadObjFst, assoc, pullback.lift_snd,
                monadObjSwapIso_hom_snd_assoc])
        simp only [Over.comp_left, Over.homMk_left]; rw [reassoc_of% hnat, f.map_act, assoc] }
  map_id D := by ext1; simp
  map_comp {D E F} f g := by ext1; simp

/-- The underlying carrier of `(toMonadAlgebra p).obj D` is `D.obj`. -/
@[simp, grind =] lemma toMonadAlgebra_obj_A (p : S' ⟶ S) (D : DescentCategory p) :
    ((toMonadAlgebra p).obj D).A = D.obj := rfl

/-- The underlying morphism of the algebra structure map of `(toMonadAlgebra p).obj D`. -/
@[simp, grind =] lemma toMonadAlgebra_obj_a_left (p : S' ⟶ S) (D : DescentCategory p) :
    (((toMonadAlgebra p).obj D).a).left = (monadObjSwapIso p D.obj).hom ≫ D.datum.act := rfl

/-- The underlying `Over S'` morphism of `(toMonadAlgebra p).map f` is `f.hom`. -/
@[simp, grind =] lemma toMonadAlgebra_map_f (p : S' ⟶ S) {D E : DescentCategory p} (f : D ⟶ E) :
    ((toMonadAlgebra p).map f).f = f.hom := rfl

/-- Bénabou–Roubaud inverse functor from `(Over.mapPullbackAdj p).toMonad.Algebra`. -/
@[expose]
noncomputable def ofMonadAlgebra (p : S' ⟶ S) :
    (Over.mapPullbackAdj p).toMonad.Algebra ⥤ DescentCategory p where
  obj A :=
    { obj := A.A
      datum :=
        { act := (monadObjSwapIso p A.A).inv ≫ A.a.left
          act_hom := by rw [assoc, Over.w A.a, monadObjSwapIso_inv_hom]
          lift_act := by
            have hswap : pullback.lift A.A.hom (𝟙 A.A.left) (by simp) ≫
                (monadObjSwapIso p A.A).inv = (((Over.mapPullbackAdj p).toMonad).η.app A.A).left :=
              (isPullback_monadObj p A.A).hom_ext
                (by
                  rw [assoc, monadObjSwapIso_inv_monadObjFst, pullback.lift_snd, unit_monadObjFst])
                (by rw [assoc, monadObjSwapIso_inv_hom, pullback.lift_fst, unit_monadObj_hom])
            rw [reassoc_of% hswap]; exact congrArg Over.Hom.left A.unit
          act_assoc := by
            let X := A.A; let T := (Over.mapPullbackAdj p).toMonad
            have hact : ((monadObjSwapIso p X).inv ≫ A.a.left) ≫ X.hom =
                pullback.fst p (X.hom ≫ p) := by rw [assoc, Over.w A.a, monadObjSwapIso_inv_hom]
            let σ₂ : pullback p (pullback.fst p (X.hom ≫ p) ≫ p) ⟶ (T.obj (T.obj X)).left :=
              (isPullback_monadObj p (T.obj X)).lift (pullback.snd _ _ ≫ (monadObjSwapIso p X).inv)
                (pullback.fst _ _)
                (by rw [assoc, monadObjSwapIso_inv_hom_assoc]; exact pullback.condition.symm)
            have hcond : pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ p =
                (pullback.snd _ _ ≫ pullback.snd p (X.hom ≫ p)) ≫ (X.hom ≫ p) := by
              rw [assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]; exact pullback.condition
            have h1 : σ₂ ≫ (T.map A.a).left = pullback.lift (pullback.fst _ _)
                (pullback.snd _ _ ≫ ((monadObjSwapIso p X).inv ≫ A.a.left))
                (by rw [assoc, ← assoc _ X.hom p, hact]; exact pullback.condition) ≫
                (monadObjSwapIso p X).inv := (isPullback_monadObj p X).hom_ext
              (by rw [assoc, monadMap_monadObjFst, (isPullback_monadObj p (T.obj X)).lift_fst_assoc,
                  assoc (pullback.lift _ _ _), monadObjSwapIso_inv_monadObjFst, pullback.lift_snd,
                  assoc])
              (by rw [assoc, monadMap_monadObj_hom, (isPullback_monadObj p (T.obj X)).lift_snd,
                  assoc (pullback.lift _ _ _), monadObjSwapIso_inv_hom, pullback.lift_fst])
            have h2 : σ₂ ≫ (T.μ.app X).left = pullback.lift _ _ hcond ≫ (monadObjSwapIso p X).inv :=
              (isPullback_monadObj p X).hom_ext
                (by rw [assoc, mu_monadObjFst, (isPullback_monadObj p (T.obj X)).lift_fst_assoc,
                    assoc, monadObjSwapIso_inv_monadObjFst, assoc (pullback.lift _ _ _),
                    monadObjSwapIso_inv_monadObjFst, pullback.lift_snd])
                (by rw [assoc, mu_monadObj_hom, (isPullback_monadObj p (T.obj X)).lift_snd,
                    assoc (pullback.lift _ _ _), monadObjSwapIso_inv_hom, pullback.lift_fst])
            have key : (σ₂ ≫ (T.μ.app X).left) ≫ A.a.left = (σ₂ ≫ (T.map A.a).left) ≫ A.a.left :=
              by simpa only [assoc, Over.comp_left] using σ₂ ≫= congrArg Over.Hom.left A.assoc
            rw [h1, h2] at key; simpa only [X, assoc] using key.symm } }
  map {A B} f :=
    { hom := f.f
      map_act := by
        have hnat : pullback.map p (A.A.hom ≫ p) p (B.A.hom ≫ p) (𝟙 S') f.f.left (𝟙 S)
            (by simp) (by simp) ≫ (monadObjSwapIso p B.A).inv =
            (monadObjSwapIso p A.A).inv ≫ (((Over.mapPullbackAdj p).toMonad).map f.f).left :=
          (isPullback_monadObj p B.A).hom_ext
            (by rw [assoc, monadObjSwapIso_inv_monadObjFst, pullback.lift_snd, assoc,
                monadMap_monadObjFst, monadObjSwapIso_inv_monadObjFst_assoc])
            (by rw [assoc, monadObjSwapIso_inv_hom, pullback.lift_fst, comp_id, assoc,
                monadMap_monadObj_hom, monadObjSwapIso_inv_hom])
        rw [reassoc_of% hnat]
        simpa only [assoc, Over.comp_left] using
          (monadObjSwapIso p A.A).inv ≫= congrArg Over.Hom.left f.h }
  map_id A := by ext1; simp
  map_comp {A B G} f g := by ext1; simp

/-- The underlying `Over S'` object of `(ofMonadAlgebra p).obj A` is `A.A`. -/
@[simp, grind =] lemma ofMonadAlgebra_obj_obj (p : S' ⟶ S)
    (A : (Over.mapPullbackAdj p).toMonad.Algebra) : ((ofMonadAlgebra p).obj A).obj = A.A := rfl

/-- The descent action of `(ofMonadAlgebra p).obj A`. -/
@[simp, grind =] lemma ofMonadAlgebra_obj_datum_act (p : S' ⟶ S)
    (A : (Over.mapPullbackAdj p).toMonad.Algebra) :
    (((ofMonadAlgebra p).obj A).datum).act = (monadObjSwapIso p A.A).inv ≫ A.a.left := rfl

/-- The underlying `Over S'` morphism of `(ofMonadAlgebra p).map f` is `f.f`. -/
@[simp, grind =] lemma ofMonadAlgebra_map_hom (p : S' ⟶ S)
    {A B : (Over.mapPullbackAdj p).toMonad.Algebra} (f : A ⟶ B) :
    ((ofMonadAlgebra p).map f).hom = f.f := rfl

/-- Strict compatibility of `toMonadAlgebra p` with the forgetful functors to `Over S'`. -/
theorem toMonadAlgebra_comp_forget (p : S' ⟶ S) :
    toMonadAlgebra p ⋙ (Over.mapPullbackAdj p).toMonad.forget = forget p := rfl

/-- Strict compatibility of `ofMonadAlgebra p` with the forgetful functors to `Over S'`. -/
theorem ofMonadAlgebra_comp_forget (p : S' ⟶ S) :
    ofMonadAlgebra p ⋙ forget p = (Over.mapPullbackAdj p).toMonad.forget := rfl

private lemma descentCategory_eq_of_act_eq {p : S' ⟶ S} {X : Over S'}
    {d₁ d₂ : TauCeti.DescentDatum p X}
    (hact : d₁.act = d₂.act) : (⟨X, d₁⟩ : DescentCategory p) = ⟨X, d₂⟩ := by
  congr 1; ext1; exact hact

private lemma monadAlgebra_eq_of_a_eq {D₀ : Type*} [Category.{v} D₀] {M : Monad D₀}
    {X : D₀} {a₁ a₂ : M.obj X ⟶ X} {u₁ : M.η.app X ≫ a₁ = 𝟙 X}
    {s₁ : M.μ.app X ≫ a₁ = M.map a₁ ≫ a₁} {u₂ : M.η.app X ≫ a₂ = 𝟙 X}
    {s₂ : M.μ.app X ≫ a₂ = M.map a₂ ≫ a₂} (ha : a₁ = a₂) :
    (⟨X, a₁, u₁, s₁⟩ : M.Algebra) = ⟨X, a₂, u₂, s₂⟩ := by subst ha; rfl

/-- **Bénabou–Roubaud Isomorphism (left-inverse law)**: `toMonadAlgebra p ⋙ ofMonadAlgebra p` is
strictly equal to `𝟭 (DescentCategory p)`. -/
theorem toMonadAlgebra_comp_ofMonadAlgebra (p : S' ⟶ S) :
    toMonadAlgebra p ⋙ ofMonadAlgebra p = 𝟭 (DescentCategory p) := by
  have hobj (D : DescentCategory p) : (ofMonadAlgebra p).obj ((toMonadAlgebra p).obj D) = D := by
    cases D with | mk X dat => exact descentCategory_eq_of_act_eq (by simp)
  refine _root_.CategoryTheory.Functor.ext hobj fun D E f ↦ (forget p).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.hom = eqToHom (rfl : D.obj = D.obj) ≫ f.hom ≫ eqToHom (rfl : E.obj = E.obj)
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]

/-- **Bénabou–Roubaud Isomorphism (right-inverse law)**: `ofMonadAlgebra p ⋙ toMonadAlgebra p` is
strictly equal to `𝟭 (Over.mapPullbackAdj p).toMonad.Algebra`. -/
theorem ofMonadAlgebra_comp_toMonadAlgebra (p : S' ⟶ S) :
    ofMonadAlgebra p ⋙ toMonadAlgebra p = 𝟭 (Over.mapPullbackAdj p).toMonad.Algebra := by
  let U := (Over.mapPullbackAdj p).toMonad.forget
  have hobj (A : (Over.mapPullbackAdj p).toMonad.Algebra) :
      (toMonadAlgebra p).obj ((ofMonadAlgebra p).obj A) = A := by
    cases A with | mk X a hu ha => exact monadAlgebra_eq_of_a_eq (Over.OverMorphism.ext (by simp))
  refine _root_.CategoryTheory.Functor.ext hobj fun A B f ↦ U.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.f = eqToHom (rfl : A.A = A.A) ≫ f.f ≫ eqToHom (rfl : B.A = B.A)
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]

/-- **Bénabou–Roubaud Equivalence** between `DescentCategory p` and slice monad algebras. -/
@[expose]
noncomputable def benabouRoubaudEquiv (p : S' ⟶ S) :
    DescentCategory p ≌ (Over.mapPullbackAdj p).toMonad.Algebra :=
  _root_.CategoryTheory.Equivalence.mk (toMonadAlgebra p) (ofMonadAlgebra p)
    (eqToIso (toMonadAlgebra_comp_ofMonadAlgebra p).symm)
    (eqToIso (ofMonadAlgebra_comp_toMonadAlgebra p))

/-- The forward functor of `benabouRoubaudEquiv p` is `toMonadAlgebra p`. -/
@[simp, grind =] lemma benabouRoubaudEquiv_functor (p : S' ⟶ S) :
    (benabouRoubaudEquiv p).functor = toMonadAlgebra p := rfl

/-- The inverse functor of `benabouRoubaudEquiv p` is `ofMonadAlgebra p`. -/
@[simp, grind =] lemma benabouRoubaudEquiv_inverse (p : S' ⟶ S) :
    (benabouRoubaudEquiv p).inverse = ofMonadAlgebra p := rfl

/-- `DescentCategory.toMonadAlgebra p` is an equivalence of categories. -/
instance instIsEquivalenceToMonadAlgebra (p : S' ⟶ S) : (toMonadAlgebra p).IsEquivalence :=
  (benabouRoubaudEquiv p).isEquivalence_functor

/-- `DescentCategory.ofMonadAlgebra p` is an equivalence of categories. -/
instance instIsEquivalenceOfMonadAlgebra (p : S' ⟶ S) : (ofMonadAlgebra p).IsEquivalence :=
  (benabouRoubaudEquiv p).isEquivalence_inverse

/-- **Bénabou–Roubaud Comparison Identity**: `comparison p ⋙ toMonadAlgebra p` equals
`Monad.comparison (Over.mapPullbackAdj p)` strictly. -/
theorem comparison_comp_toMonadAlgebra (p : S' ⟶ S) :
    comparison p ⋙ toMonadAlgebra p = Monad.comparison (Over.mapPullbackAdj p) := by
  let U := (Over.mapPullbackAdj p).toMonad.forget
  have hobj (X₀ : Over S) :
      (toMonadAlgebra p).obj ((comparison p).obj X₀) =
        (Monad.comparison (Over.mapPullbackAdj p)).obj X₀ := by
    let Y := (Over.pullback p).obj X₀
    have hlhs₁ : (((toMonadAlgebra p).obj ((comparison p).obj X₀)).a).left ≫
        pullback.fst X₀.hom p = monadObjFst p Y ≫ pullback.fst X₀.hom p := by
      change ((monadObjSwapIso p Y).hom ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ _ = _
      rw [assoc, TauCeti.DescentDatum.baseChange_act_fst, monadObjSwapIso_hom_snd_assoc]
    have hlhs₂ : (((toMonadAlgebra p).obj ((comparison p).obj X₀)).a).left ≫
        pullback.snd X₀.hom p = (((Over.mapPullbackAdj p).toMonad).obj Y).hom := by
      change ((monadObjSwapIso p Y).hom ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ _ = _
      rw [assoc, TauCeti.DescentDatum.baseChange_act_snd, monadObjSwapIso_hom_fst]
    have hrhs₁ : (((Monad.comparison (Over.mapPullbackAdj p)).obj X₀).a).left ≫
        pullback.fst X₀.hom p = monadObjFst p Y ≫ pullback.fst X₀.hom p := by
      dsimp [Y, Monad.comparison, monadObjFst]
      simp only [Over.mapPullbackAdj_counit_app, Over.homMk_left]
      exact pullback.lift_fst _ _ _
    have hrhs₂ : (((Monad.comparison (Over.mapPullbackAdj p)).obj X₀).a).left ≫
        pullback.snd X₀.hom p = (((Over.mapPullbackAdj p).toMonad).obj Y).hom :=
      Over.w (((Monad.comparison (Over.mapPullbackAdj p)).obj X₀).a)
    exact monadAlgebra_eq_of_a_eq (Over.OverMorphism.ext
      (pullback.hom_ext (hlhs₁.trans hrhs₁.symm) (hlhs₂.trans hrhs₂.symm)))
  refine _root_.CategoryTheory.Functor.ext hobj fun X₀ Y₀ f ↦ U.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change ((comparison p).map f).hom =
    eqToHom (rfl : (Over.pullback p).obj X₀ = _) ≫ (Over.pullback p).map f ≫
      eqToHom (rfl : (Over.pullback p).obj Y₀ = _)
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id, comparison_map_hom]

/-- Natural isomorphism witnessing `comparison p ⋙ toMonadAlgebra p ≅ Monad.comparison _`. -/
noncomputable def comparisonCompToMonadAlgebraIso (p : S' ⟶ S) :
    comparison p ⋙ toMonadAlgebra p ≅ Monad.comparison (Over.mapPullbackAdj p) :=
  eqToIso (comparison_comp_toMonadAlgebra p)

private noncomputable def monadIsoOfLeftAdjointUniq {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {L₁ L₂ : D₁ ⥤ D₂} {R : D₂ ⥤ D₁} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) :
    adj₁.toMonad ≅ adj₂.toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight (Adjunction.leftAdjointUniq adj₁ adj₂) R)
    (fun X ↦ Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ X) fun X ↦ by
      change R.map (adj₁.counit.app (L₁.obj X)) ≫ R.map ((adj₁.leftAdjointUniq adj₂).hom.app X) =
        (R.map (L₁.map (R.map ((adj₁.leftAdjointUniq adj₂).hom.app X))) ≫
          R.map ((adj₁.leftAdjointUniq adj₂).hom.app (R.obj (L₂.obj X)))) ≫
          R.map (adj₂.counit.app (L₂.obj X))
      rw [← R.map_comp, ← R.map_comp, ← R.map_comp, assoc,
        Adjunction.leftAdjointUniq_hom_app_counit adj₁ adj₂ (L₂.obj X)]
      exact congrArg R.map (adj₁.counit.naturality ((adj₁.leftAdjointUniq adj₂).hom.app X)).symm

private noncomputable def comparisonAlgebraEquivCompIso {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {L₁ L₂ : D₁ ⥤ D₂} {R : D₂ ⥤ D₁} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) :
    Monad.comparison adj₁ ⋙
      (Monad.algebraEquivOfIsoMonads (monadIsoOfLeftAdjointUniq adj₁ adj₂)).functor ≅
      Monad.comparison adj₂ :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (R.obj Y)) (by
    change R.map (L₂.map (𝟙 (R.obj Y))) ≫ R.map (adj₂.counit.app Y) =
      (R.map ((adj₁.leftAdjointUniq adj₂).inv.app _) ≫ R.map (adj₁.counit.app Y)) ≫ 𝟙 _
    dsimp
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, id_comp,
      comp_id, Adjunction.leftAdjointUniq_inv_app, ← R.map_comp,
      Adjunction.leftAdjointUniq_hom_app_counit]))
    (fun f ↦ by ext1; change R.map f ≫ 𝟙 _ = 𝟙 _ ≫ R.map f; rw [comp_id, id_comp])

/-- **Bénabou–Roubaud Effective Descent Theorem**: `DescentCategory.HasEffectiveDescent p` holds
iff `p` is a Janelidze–Tholen effective descent morphism (`CategoryTheory.IsEffectiveDescent p`). -/
theorem hasEffectiveDescent_iff_isEffectiveDescent (p : S' ⟶ S) :
    HasEffectiveDescent p ↔ IsEffectiveDescent p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hasEffectiveDescent_iff] at h
    have hcomp : (comparison p ⋙ toMonadAlgebra p).IsEquivalence := inferInstance
    rw [comparison_comp_toMonadAlgebra] at hcomp
    exact (isEffectiveDescent_iff p).mpr
      ⟨{ L := Over.map p, adj := Over.mapPullbackAdj p, eqv := hcomp }⟩
  · obtain ⟨m⟩ := (isEffectiveDescent_iff p).mp h
    have hm : (Monad.comparison m.adj).IsEquivalence := m.eqv
    have hcomp : (Monad.comparison m.adj ⋙
        (Monad.algebraEquivOfIsoMonads
          (monadIsoOfLeftAdjointUniq m.adj (Over.mapPullbackAdj p))).functor).IsEquivalence :=
      inferInstance
    have hK : (Monad.comparison (Over.mapPullbackAdj p)).IsEquivalence :=
      Functor.isEquivalence_of_iso (comparisonAlgebraEquivCompIso m.adj (Over.mapPullbackAdj p))
    rw [← comparison_comp_toMonadAlgebra] at hK
    exact (hasEffectiveDescent_iff p).mpr
      (Functor.isEquivalence_of_comp_right (comparison p) (toMonadAlgebra p))
end BenabouRoubaud
section FullFaithfulnessAndRefinement
variable {S S' : C}
/-- **Vistoli Full Faithfulness**: when `p : S' ⟶ S` is a universally effective epimorphism,
`DescentCategory.comparison p : Over S ⥤ DescentCategory p` is fully faithful. -/
@[expose]
noncomputable def fullyFaithfulComparison (p : S' ⟶ S) [UniversalEffectiveEpi p] :
    (comparison p).FullyFaithful where
  preimage φ := φ.descend; map_preimage := TauCeti.DescentDatum.baseChangeHom_descend
  preimage_map := TauCeti.DescentDatum.Hom.descend_baseChangeHom p

/-- The preimage map of `fullyFaithfulComparison p` sends `φ` to `φ.descend`. -/
@[simp, grind =] lemma fullyFaithfulComparison_preimage (p : S' ⟶ S) [UniversalEffectiveEpi p]
    {X₀ Y₀ : Over S} (φ : (comparison p).obj X₀ ⟶ (comparison p).obj Y₀) :
    (fullyFaithfulComparison p).preimage φ = φ.descend := rfl

/-- `DescentCategory.comparison p` is full when `p` is a universally effective epimorphism. -/
instance instFullComparison (p : S' ⟶ S) [UniversalEffectiveEpi p] : (comparison p).Full :=
  (fullyFaithfulComparison p).full

/-- `DescentCategory.comparison p` is faithful when `p` is a universally effective epimorphism. -/
instance instFaithfulComparison (p : S' ⟶ S) [UniversalEffectiveEpi p] : (comparison p).Faithful :=
  (fullyFaithfulComparison p).faithful

/-- `DescentCategory.comparison p` reflects isomorphisms when `p` is a universally effective
epimorphism. -/
instance instReflectsIsomorphismsComparison (p : S' ⟶ S) [UniversalEffectiveEpi p] :
    (comparison p).ReflectsIsomorphisms := (fullyFaithfulComparison p).reflectsIsomorphisms

/-- When `[UniversalEffectiveEpi p]`, `HasEffectiveDescent p` holds iff all data are effective. -/
theorem hasEffectiveDescent_iff_forall_isEffective (p : S' ⟶ S) [UniversalEffectiveEpi p] :
    HasEffectiveDescent p ↔ ∀ D : DescentCategory p, D.IsEffective := by
  rw [hasEffectiveDescent_iff]
  refine ⟨fun _ D ↦ ⟨(comparison p).objPreimage D, ⟨(comparison p).objObjPreimageIso D⟩⟩,
    fun h ↦ ?_⟩
  have : (comparison p).EssSurj := ⟨h⟩; exact { }

/-- Base-change functor `DescentCategory p ⥤ DescentCategory (pullback.fst q p)`. -/
@[expose]
noncomputable def pullbackAlong (p : S' ⟶ S) {T : C} (q : T ⟶ S) :
    DescentCategory p ⥤ DescentCategory (pullback.fst q p) where
  obj D := ⟨(Over.pullback (pullback.snd q p)).obj D.obj, D.datum.pullbackAlong q⟩
  map f := f.pullbackAlong q; map_id D := TauCeti.DescentDatum.Hom.pullbackAlong_id D.datum q
  map_comp f g := TauCeti.DescentDatum.Hom.pullbackAlong_comp g f q

/-- The underlying slice object of `(pullbackAlong p q).obj D`. -/
@[simp, grind =] lemma pullbackAlong_obj_obj (p : S' ⟶ S) {T : C} (q : T ⟶ S)
    (D : DescentCategory p) :
    ((pullbackAlong p q).obj D).obj = (Over.pullback (pullback.snd q p)).obj D.obj := rfl

/-- The descent datum of `(pullbackAlong p q).obj D` is `D.datum.pullbackAlong q`. -/
@[simp, grind =] lemma pullbackAlong_obj_datum (p : S' ⟶ S) {T : C} (q : T ⟶ S)
    (D : DescentCategory p) : ((pullbackAlong p q).obj D).datum = D.datum.pullbackAlong q := rfl

/-- The underlying slice morphism of `(pullbackAlong p q).map f`. -/
@[simp, grind =] lemma pullbackAlong_map_hom (p : S' ⟶ S) {T : C} (q : T ⟶ S)
    {D E : DescentCategory p} (f : D ⟶ E) :
    ((pullbackAlong p q).map f).hom = (Over.pullback (pullback.snd q p)).map f.hom :=
  TauCeti.DescentDatum.Hom.pullbackAlong_hom f q

private lemma comparisonPullbackAlongIso_sqL (p : S' ⟶ S) {T : C} (q : T ⟶ S) (X₀ : Over S) :
    IsPullback (pullback.fst (((Over.pullback p).obj X₀).hom) (pullback.snd q p) ≫
      pullback.fst X₀.hom p) (pullback.snd _ _) X₀.hom (pullback.fst q p ≫ q) := by
  rw [pullback.condition (f := q) (g := p)]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback X₀.hom p)

private lemma comparisonPullbackAlongIso_sqR (p : S' ⟶ S) {T : C} (q : T ⟶ S) (X₀ : Over S) :
    IsPullback (pullback.fst (((Over.pullback q).obj X₀).hom) (pullback.fst q p) ≫
      pullback.fst X₀.hom q) (pullback.snd _ _) X₀.hom (pullback.fst q p ≫ q) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback X₀.hom q)

private noncomputable def comparisonPullbackAlongIso_eOver (p : S' ⟶ S) {T : C} (q : T ⟶ S)
    (X₀ : Over S) :
    (Over.pullback (pullback.snd q p)).obj ((Over.pullback p).obj X₀) ≅
      (Over.pullback (pullback.fst q p)).obj ((Over.pullback q).obj X₀) :=
  Over.isoMk
    { hom := (comparisonPullbackAlongIso_sqR p q X₀).lift _ _
        (comparisonPullbackAlongIso_sqL p q X₀).w
      inv := (comparisonPullbackAlongIso_sqL p q X₀).lift _ _
        (comparisonPullbackAlongIso_sqR p q X₀).w
      hom_inv_id := (comparisonPullbackAlongIso_sqL p q X₀).hom_ext (by simp) (by simp)
      inv_hom_id := (comparisonPullbackAlongIso_sqR p q X₀).hom_ext (by simp) (by simp) }
    ((comparisonPullbackAlongIso_sqR p q X₀).lift_snd _ _ _)

private lemma comparisonPullbackAlongIso_hw (p : S' ⟶ S) {T : C} (q : T ⟶ S) (X₀ : Over S) :
    pullback.map (pullback.fst q p) _ (pullback.fst q p) _
      (𝟙 _) (comparisonPullbackAlongIso_eOver p q X₀).hom.left (𝟙 T)
      (by simp) (by simp [comparisonPullbackAlongIso_eOver]) ≫
      (TauCeti.DescentDatum.baseChange (pullback.fst q p) ((Over.pullback q).obj X₀)).act =
    ((TauCeti.DescentDatum.baseChange p X₀).pullbackAlong q).act ≫
      (comparisonPullbackAlongIso_eOver p q X₀).hom.left := by
  have he : (comparisonPullbackAlongIso_eOver p q X₀).hom.left =
      (comparisonPullbackAlongIso_sqR p q X₀).lift _ _
        (comparisonPullbackAlongIso_sqL p q X₀).w := rfl
  refine (comparisonPullbackAlongIso_sqR p q X₀).hom_ext ?_ ?_
  · rw [assoc, TauCeti.DescentDatum.baseChange_act_fst_assoc, pullback.lift_snd_assoc,
      he, assoc, (comparisonPullbackAlongIso_sqR p q X₀).lift_fst,
      assoc, (comparisonPullbackAlongIso_sqR p q X₀).lift_fst,
      TauCeti.DescentDatum.pullbackAlong_act_fst_assoc,
      TauCeti.DescentDatum.baseChange_act_fst,
      TauCeti.DescentDatum.pullbackAlongActionComparison_snd_assoc]
  · rw [assoc, TauCeti.DescentDatum.baseChange_act_snd, pullback.lift_fst, comp_id,
      he, assoc, (comparisonPullbackAlongIso_sqR p q X₀).lift_snd,
      TauCeti.DescentDatum.pullbackAlong_act_snd]

/-- Natural isomorphism `comparison p ⋙ pullbackAlong p q ≅ Over.pullback q ⋙ comparison _`. -/
noncomputable def comparisonPullbackAlongIso (p : S' ⟶ S) {T : C} (q : T ⟶ S) :
    comparison p ⋙ pullbackAlong p q ≅ Over.pullback q ⋙ comparison (pullback.fst q p) :=
  NatIso.ofComponents
    (fun X₀ ↦ isoMk (D := (comparison p ⋙ pullbackAlong p q).obj X₀)
      (E := (Over.pullback q ⋙ comparison (pullback.fst q p)).obj X₀)
      (comparisonPullbackAlongIso_eOver p q X₀) (comparisonPullbackAlongIso_hw p q X₀))
    fun {X₀ Y₀} f ↦ by
      apply hom_ext; apply Over.OverMorphism.ext
      rw [comp_hom, comp_hom, Over.comp_left, Over.comp_left, Functor.comp_map, Functor.comp_map,
        congrArg Over.Hom.left (pullbackAlong_map_hom p q _), comparison_map_hom,
        comparison_map_hom_left]
      change ((Over.pullback (pullback.snd q p)).map ((Over.pullback p).map f)).left ≫
          (comparisonPullbackAlongIso_sqR p q Y₀).lift _ _
            (comparisonPullbackAlongIso_sqL p q Y₀).w =
        (comparisonPullbackAlongIso_sqR p q X₀).lift _ _
            (comparisonPullbackAlongIso_sqL p q X₀).w ≫
          ((Over.pullback (pullback.fst q p)).map ((Over.pullback q).map f)).left
      refine (comparisonPullbackAlongIso_sqR p q Y₀).hom_ext ?_ (by simp)
      rw [assoc, (comparisonPullbackAlongIso_sqR p q Y₀).lift_fst]
      simp only [Over.pullback_map_left, pullback.lift_fst_assoc, pullback.lift_fst, assoc]
      simpa only [assoc] using
        ((comparisonPullbackAlongIso_sqR p q X₀).lift_fst _ _
          (comparisonPullbackAlongIso_sqL p q X₀).w =≫ f.left).symm

/-- Functor `DescentCategory p ⥤ DescentCategory p'` induced by `e : Arrow.mk p ≅ Arrow.mk p'`. -/
@[expose]
noncomputable def transportArrow {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : DescentCategory p ⥤ DescentCategory p' where
  obj D := ⟨(Over.map e.hom.left).obj D.obj, D.datum.transportArrow e⟩; map f := f.transportArrow e
  map_id D := TauCeti.DescentDatum.Hom.transportArrow_id e D.datum
  map_comp f g := TauCeti.DescentDatum.Hom.transportArrow_comp e g f

/-- The underlying slice object of `(transportArrow e).obj D`. -/
@[simp, grind =] lemma transportArrow_obj_obj {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') (D : DescentCategory p) :
    ((transportArrow e).obj D).obj = (Over.map e.hom.left).obj D.obj := rfl

/-- The descent datum of `(transportArrow e).obj D` is `D.datum.transportArrow e`. -/
@[simp, grind =] lemma transportArrow_obj_datum {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') (D : DescentCategory p) :
    ((transportArrow e).obj D).datum = D.datum.transportArrow e := rfl

/-- The underlying slice morphism of `(transportArrow e).map f`. -/
@[simp, grind =] lemma transportArrow_map_hom {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') {D E : DescentCategory p} (f : D ⟶ E) :
    ((transportArrow e).map f).hom = (Over.map e.hom.left).map f.hom :=
  TauCeti.DescentDatum.Hom.transportArrow_hom e f

private lemma transportArrow_map_hom_left {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') {D E : DescentCategory p} (f : D ⟶ E) :
    (((transportArrow e).map f).hom).left = f.hom.left :=
  (congrArg Over.Hom.left (transportArrow_map_hom e f)).trans Over.map_map_left

/-- Natural isomorphism `transportArrow e ⋙ transportArrow e.symm ≅ 𝟭 (DescentCategory p)`. -/
noncomputable def transportArrowCompSymmIso {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') :
    transportArrow e ⋙ transportArrow e.symm ≅ 𝟭 (DescentCategory p) :=
  NatIso.ofComponents
    (fun D ↦ @isoOfHom _ _ _ _ _ _ ((transportArrow e ⋙ transportArrow e.symm).obj D) D
      (TauCeti.DescentDatum.transportArrowSymmHom e D.datum)
      (TauCeti.DescentDatum.isIso_transportArrowSymmHom_hom e D.datum))
    fun {D E} f ↦ by
      apply hom_ext; apply Over.OverMorphism.ext
      rw [comp_hom, comp_hom, Over.comp_left, Over.comp_left, Functor.id_map, Functor.comp_map,
        transportArrow_map_hom_left, transportArrow_map_hom_left]
      erw [TauCeti.DescentDatum.transportArrowSymmHom_hom_left,
        TauCeti.DescentDatum.transportArrowSymmHom_hom_left, comp_id, id_comp]

/-- Equivalence `DescentCategory p ≌ DescentCategory p'` from `e : Arrow.mk p ≅ Arrow.mk p'`. -/
@[expose]
noncomputable def transportArrowEquiv {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : DescentCategory p ≌ DescentCategory p' :=
  _root_.CategoryTheory.Equivalence.mk (transportArrow e) (transportArrow e.symm)
    (transportArrowCompSymmIso e).symm (transportArrowCompSymmIso e.symm)

/-- The forward functor of `transportArrowEquiv e` is `transportArrow e`. -/
@[simp, grind =] lemma transportArrowEquiv_functor {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : (transportArrowEquiv e).functor = transportArrow e := rfl

/-- The inverse functor of `transportArrowEquiv e` is `transportArrow e.symm`. -/
@[simp, grind =] lemma transportArrowEquiv_inverse {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : (transportArrowEquiv e).inverse = transportArrow e.symm := rfl

/-- `DescentCategory.transportArrow e` is an equivalence of categories. -/
instance instIsEquivalenceTransportArrow {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : (transportArrow e).IsEquivalence :=
  (transportArrowEquiv e).isEquivalence_functor

/-- Natural isomorphism `Over.map e.hom.right ⋙ comparison p' ≅ comparison p ⋙ transportArrow e`. -/
noncomputable def comparisonTransportArrowIso {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') :
    Over.map e.hom.right ⋙ comparison p' ≅ comparison p ⋙ transportArrow e :=
  NatIso.ofComponents
    (fun Y₀ ↦ @isoOfHom _ _ _ _ _ _ ((Over.map e.hom.right ⋙ comparison p').obj Y₀)
      ((comparison p ⋙ transportArrow e).obj Y₀)
      (TauCeti.DescentDatum.baseChangeTransportArrowHom e Y₀)
      (TauCeti.DescentDatum.isIso_baseChangeTransportArrowHom_hom e Y₀))
    fun {X₀ Y₀} f ↦ by
      apply hom_ext; apply Over.OverMorphism.ext
      rw [comp_hom, comp_hom, Over.comp_left, Over.comp_left, Functor.comp_map, Functor.comp_map,
        comparison_map_hom_left, transportArrow_map_hom_left, comparison_map_hom_left]
      change ((Over.pullback p').map ((Over.map e.hom.right).map f)).left ≫
          (TauCeti.DescentDatum.baseChangeTransportArrowHom e Y₀).hom.left =
        (TauCeti.DescentDatum.baseChangeTransportArrowHom e X₀).hom.left ≫
          ((Over.pullback p).map f).left
      apply pullback.hom_ext <;> simp

/-- Explicit formula for the underlying morphism of `(comparisonTransportArrowIso e).hom.app Y₀`. -/
@[simp, grind =]
lemma comparisonTransportArrowIso_hom_app_hom_left {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') (Y₀ : Over S) :
    (((comparisonTransportArrowIso e).hom.app Y₀).hom).left =
      pullback.map (Y₀.hom ≫ e.hom.right) p' Y₀.hom p (𝟙 Y₀.left) e.inv.left e.inv.right
        (by simp) (Arrow.w_mk_right e.inv).symm :=
  TauCeti.DescentDatum.baseChangeTransportArrowHom_hom_left e Y₀

/-- `DescentCategory.HasEffectiveDescent` is invariant under isomorphisms in `Arrow C`. -/
theorem hasEffectiveDescent_iff_of_arrowIso {T T' : C} {p : S' ⟶ S} {p' : T' ⟶ T}
    (e : Arrow.mk p ≅ Arrow.mk p') : HasEffectiveDescent p ↔ HasEffectiveDescent p' := by
  have aux : ∀ {A A' B B' : C} {f : A' ⟶ A} {f' : B' ⟶ B},
      (Arrow.mk f ≅ Arrow.mk f') → HasEffectiveDescent f → HasEffectiveDescent f' :=
    fun {A A' B B' f f'} i hf ↦ by
    rw [hasEffectiveDescent_iff] at hf ⊢
    have : IsIso i.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.map i.hom))
    have : (comparison f ⋙ transportArrow i).IsEquivalence := inferInstance
    have : (Over.map i.hom.right ⋙ comparison f').IsEquivalence :=
      Functor.isEquivalence_of_iso (comparisonTransportArrowIso i).symm
    exact Functor.isEquivalence_of_comp_left (Over.map i.hom.right) (comparison f')
  exact ⟨aux e, aux e.symm⟩

/-- Cover-refinement functor `DescentCategory p ⥤ DescentCategory (q ≫ p)` along `q : T ⟶ S'`. -/
@[expose]
noncomputable def refine (p : S' ⟶ S) {T : C} (q : T ⟶ S') :
    DescentCategory p ⥤ DescentCategory (q ≫ p) where
  obj D := ⟨(Over.pullback q).obj D.obj, D.datum.refine q⟩; map f := f.refine q
  map_id D := TauCeti.DescentDatum.Hom.refine_id q D.datum
  map_comp := TauCeti.DescentDatum.Hom.refine_comp q

/-- The underlying slice object of `(refine p q).obj D` is `(Over.pullback q).obj D.obj`. -/
@[simp, grind =] lemma refine_obj_obj (p : S' ⟶ S) {T : C} (q : T ⟶ S') (D : DescentCategory p) :
    ((refine p q).obj D).obj = (Over.pullback q).obj D.obj := rfl

/-- The descent datum of `(refine p q).obj D` is `D.datum.refine q`. -/
@[simp, grind =] lemma refine_obj_datum (p : S' ⟶ S) {T : C} (q : T ⟶ S') (D : DescentCategory p) :
    ((refine p q).obj D).datum = D.datum.refine q := rfl

/-- The underlying slice morphism of `(refine p q).map f` is `(Over.pullback q).map f.hom`. -/
@[simp, grind =]
lemma refine_map_hom (p : S' ⟶ S) {T : C} (q : T ⟶ S') {D E : DescentCategory p} (f : D ⟶ E) :
    ((refine p q).map f).hom = (Over.pullback q).map f.hom :=
  TauCeti.DescentDatum.Hom.refine_hom q f

/-- Canonical natural isomorphism `comparison p ⋙ refine p q ≅ comparison (q ≫ p)`. -/
noncomputable def comparisonRefineIso (p : S' ⟶ S) {T : C} (q : T ⟶ S') :
    comparison p ⋙ refine p q ≅ comparison (q ≫ p) :=
  NatIso.ofComponents
    (fun X₀ ↦ @isoOfHom _ _ _ _ _ _ ((comparison p ⋙ refine p q).obj X₀)
      ((comparison (q ≫ p)).obj X₀)
      (TauCeti.DescentDatum.baseChangeRefineHom q X₀)
      (TauCeti.DescentDatum.isIso_baseChangeRefineHom_hom q X₀))
    fun {X₀ Y₀} f ↦ by
      apply hom_ext; apply Over.OverMorphism.ext
      rw [comp_hom, comp_hom, Over.comp_left, Over.comp_left, Functor.comp_map,
        congrArg Over.Hom.left (refine_map_hom p q _), comparison_map_hom, comparison_map_hom_left]
      change ((Over.pullback q).map ((Over.pullback p).map f)).left ≫
          (TauCeti.DescentDatum.baseChangeRefineHom (p := p) q Y₀).hom.left =
        (TauCeti.DescentDatum.baseChangeRefineHom (p := p) q X₀).hom.left ≫
          ((Over.pullback (q ≫ p)).map f).left
      apply pullback.hom_ext <;> simp

/-- Explicit formula for the underlying morphism of `(comparisonRefineIso p q).hom.app X₀`. -/
@[simp, grind =]
lemma comparisonRefineIso_hom_app_hom_left (p : S' ⟶ S) {T : C} (q : T ⟶ S') (X₀ : Over S) :
    (((comparisonRefineIso p q).hom.app X₀).hom).left =
      (pullbackLeftPullbackSndIso X₀.hom p q).hom :=
  TauCeti.DescentDatum.baseChangeRefineHom_hom_left q X₀

/-- When `[UniversalEffectiveEpi q]`, `DescentCategory.refine p q` is fully faithful. -/
@[expose]
noncomputable def fullyFaithfulRefine (p : S' ⟶ S) {T : C} (q : T ⟶ S') [UniversalEffectiveEpi q] :
    (refine p q).FullyFaithful where
  preimage φ := φ.unrefine q; map_preimage := TauCeti.DescentDatum.Hom.refine_unrefine q
  preimage_map := TauCeti.DescentDatum.Hom.unrefine_refine q

/-- The preimage map of `fullyFaithfulRefine p q` sends `φ` to `φ.unrefine q`. -/
@[simp, grind =] lemma fullyFaithfulRefine_preimage (p : S' ⟶ S) {T : C} (q : T ⟶ S')
    [UniversalEffectiveEpi q] {D E : DescentCategory p}
    (φ : (refine p q).obj D ⟶ (refine p q).obj E) :
    (fullyFaithfulRefine p q).preimage φ = φ.unrefine q := rfl

/-- `DescentCategory.refine p q` is full when `q` is a universally effective epimorphism. -/
instance instFullRefine (p : S' ⟶ S) {T : C} (q : T ⟶ S') [UniversalEffectiveEpi q] :
    (refine p q).Full := (fullyFaithfulRefine p q).full

/-- `DescentCategory.refine p q` is faithful when `q` is a universally effective epimorphism. -/
instance instFaithfulRefine (p : S' ⟶ S) {T : C} (q : T ⟶ S') [UniversalEffectiveEpi q] :
    (refine p q).Faithful := (fullyFaithfulRefine p q).faithful

/-- Cover refinement along `[UniversalEffectiveEpi q]` preserves and reflects effectivity. -/
@[grind =]
theorem isEffective_refine_iff (p : S' ⟶ S) {T : C} (q : T ⟶ S') [UniversalEffectiveEpi q]
    (D : DescentCategory p) : ((refine p q).obj D).IsEffective ↔ D.IsEffective := by
  rw [isEffective_iff_exists_baseChange_hom_isIso, isEffective_iff_exists_baseChange_hom_isIso]
  exact exists_congr fun X₀ ↦
    (TauCeti.DescentDatum.exists_baseChange_hom_isIso_iff_refine q D.datum X₀).symm

/-- **Refinement Cancellation**: if `HasEffectiveDescent (q ≫ p)` and `[UniversalEffectiveEpi q]`,
then `HasEffectiveDescent p`. -/
theorem hasEffectiveDescent_of_comp (p : S' ⟶ S) {T : C} (q : T ⟶ S') [UniversalEffectiveEpi q]
    (h : HasEffectiveDescent (q ≫ p)) : HasEffectiveDescent p := by
  rw [hasEffectiveDescent_iff] at h ⊢
  have : (comparison p ⋙ refine p q).IsEquivalence :=
    Functor.isEquivalence_of_iso (comparisonRefineIso p q).symm
  have : (refine p q).EssSurj := ⟨fun E ↦
    ⟨(comparison p).obj ((comparison p ⋙ refine p q).objPreimage E),
      ⟨(comparison p ⋙ refine p q).objObjPreimageIso E⟩⟩⟩
  have : (refine p q).IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right (comparison p) (refine p q)
end FullFaithfulnessAndRefinement
end DescentCategory
/-- If `IsEffectiveDescent (q ≫ p)` in a category with pullbacks and `[UniversalEffectiveEpi q]`,
then `IsEffectiveDescent p`. -/
theorem IsEffectiveDescent.of_comp_universalEffectiveEpi {S S' T : C} {p : S' ⟶ S} {q : T ⟶ S'}
    [UniversalEffectiveEpi q] (h : IsEffectiveDescent (q ≫ p)) : IsEffectiveDescent p :=
  (DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent p).mp <|
    DescentCategory.hasEffectiveDescent_of_comp p q
      ((DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent (q ≫ p)).mpr h)
end DescentCategoryCore
section BarrExactAndTypes
section BarrExact
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
/-- In a Barr-exact category `C`, `DescentCategory.HasEffectiveDescent p ↔ IsRegularEpi p`. -/
theorem IsBarrExact.hasEffectiveDescent_iff_isRegularEpi (hC : IsBarrExact C) {S S' : C}
    (p : S' ⟶ S) : DescentCategory.HasEffectiveDescent p ↔ IsRegularEpi p := by
  rw [DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent,
    hC.isEffectiveDescent_iff_isRegularEpi]

/-- In a Barr-exact category `C`, `DescentCategory.HasEffectiveDescent p ↔ EffectiveEpi p`. -/
theorem IsBarrExact.hasEffectiveDescent_iff_effectiveEpi (hC : IsBarrExact C) {S S' : C}
    (p : S' ⟶ S) : DescentCategory.HasEffectiveDescent p ↔ EffectiveEpi p := by
  have : Regular C := hC.regular
  rw [IsBarrExact.hasEffectiveDescent_iff_isRegularEpi hC, isRegularEpi_iff_effectiveEpi]

/-- In a Barr-exact category `C`, `HasEffectiveDescent p ↔ UniversalEffectiveEpi p`. -/
theorem IsBarrExact.hasEffectiveDescent_iff_universalEffectiveEpi (hC : IsBarrExact C) {S S' : C}
    (p : S' ⟶ S) : DescentCategory.HasEffectiveDescent p ↔ UniversalEffectiveEpi p := by
  have : Regular C := hC.regular
  rw [IsBarrExact.hasEffectiveDescent_iff_isRegularEpi hC,
    universalEffectiveEpi_iff_isRegularEpi_of_regular]
end BarrExact
namespace Types
/-- The category `Type u` of types is a regular category. -/
theorem instRegular : Regular (Type u) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {_ _ _ _ _ g _ g'} sq hg := by
        simp only [_root_.CategoryTheory.MorphismProperty.regularEpi_iff] at hg ⊢
        have : Epi g := hg.regularEpi.some.epi
        have : UniversalEffectiveEpi g :=
          (Types.universalEffectiveEpi_iff_surjective g).mpr ((epi_iff_surjective g).mp this)
        have : EffectiveEpi g' := IsPullback.effectiveEpi_snd sq
        have : IsSplitEpi g' := isSplitEpi_of_epi g'; infer_instance }
scoped[PaperLib.CategoryTheory] attribute [instance] Types.instRegular
/-- The category `Type u` of types is Barr-exact. -/
theorem isBarrExact : IsBarrExact (Type u) := by
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hinj {z₁ z₂ : R} (h₁ : r₁ z₁ = r₁ z₂) (h₂ : r₂ z₁ = r₂ z₂) : z₁ = z₂ :=
    ConcreteCategory.congr_hom (hr.hom_ext (W := PUnit.{u + 1}) (u := TypeCat.ofHom fun _ ↦ z₁)
      (v := TypeCat.ofHom fun _ ↦ z₂) (ConcreteCategory.hom_ext _ _ fun _ ↦ h₁)
      (ConcreteCategory.hom_ext _ _ fun _ ↦ h₂)) PUnit.unit
  let s : Setoid X :=
    { r := fun x₁ x₂ ↦ ∃ z : R, r₁ z = x₁ ∧ r₂ z = x₂
      iseqv :=
        { refl := fun x ↦ let ⟨δ, hδ₁, hδ₂⟩ := hr.refl
            ⟨δ x, ConcreteCategory.congr_hom hδ₁ x, ConcreteCategory.congr_hom hδ₂ x⟩
          symm := fun ⟨z, hx₁, hx₂⟩ ↦ let ⟨σ, hσ₁, hσ₂⟩ := hr.symm
            ⟨σ z, (ConcreteCategory.congr_hom hσ₁ z).trans hx₂,
              (ConcreteCategory.congr_hom hσ₂ z).trans hx₁⟩
          trans := fun ⟨z₁, hx₁, hx₂⟩ ⟨z₂, hy₁, hy₂⟩ ↦
            let ⟨c, hc₁, hc₂⟩ := hr.trans (W := PUnit.{u + 1}) (TypeCat.ofHom fun _ ↦ z₁)
              (TypeCat.ofHom fun _ ↦ z₂) (ConcreteCategory.hom_ext _ _ fun _ ↦ hx₂.trans hy₁.symm)
            ⟨c PUnit.unit, (ConcreteCategory.congr_hom hc₁ PUnit.unit).trans hx₁,
              (ConcreteCategory.congr_hom hc₂ PUnit.unit).trans hy₂⟩ } }
  let q : X ⟶ Quotient s := TypeCat.ofHom (Quotient.mk s)
  have hw : r₁ ≫ q = r₂ ≫ q := ConcreteCategory.hom_ext _ _ fun z ↦
    Quotient.sound (s := s) (show ∃ w : R, r₁ w = r₁ z ∧ r₂ w = r₂ z from ⟨z, rfl, rfl⟩)
  have hex (c : PullbackCone q q) (w : c.pt) : ∃ z : R, r₁ z = c.fst w ∧ r₂ z = c.snd w :=
    Quotient.exact (s := s) (ConcreteCategory.congr_hom c.condition w)
  exact ⟨Quotient s, q, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun c ↦ TypeCat.ofHom fun w ↦ (hex c w).choose)
    (fun c ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (hex c w).choose_spec.1)
    (fun c ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (hex c w).choose_spec.2)
    (fun c m hm₁ hm₂ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ hinj
      ((ConcreteCategory.congr_hom hm₁ w).trans (hex c w).choose_spec.1.symm)
      ((ConcreteCategory.congr_hom hm₂ w).trans (hex c w).choose_spec.2.symm))⟩⟩⟩

/-- In `Type u`, `DescentCategory.HasEffectiveDescent p ↔ Function.Surjective p`. -/
theorem hasEffectiveDescent_iff_surjective {S' S : Type u} (p : S' ⟶ S) :
    DescentCategory.HasEffectiveDescent p ↔ Function.Surjective p := by
  rw [IsBarrExact.hasEffectiveDescent_iff_universalEffectiveEpi Types.isBarrExact,
    Types.universalEffectiveEpi_iff_surjective]

/-- In `Type u`, `IsEffectiveDescent p ↔ Function.Surjective p`. -/
theorem isEffectiveDescent_iff_surjective {S' S : Type u} (p : S' ⟶ S) :
    IsEffectiveDescent p ↔ Function.Surjective p := by
  rw [← DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent,
    Types.hasEffectiveDescent_iff_surjective]
end Types
namespace DescentCategory
/-- Positive `[Nontrivial]` non-isomorphism witness for `HasEffectiveDescent` in `GrpCat.{0}`. -/
theorem exists_nontrivial_hasEffectiveDescent :
    ∃ (S' S : GrpCat.{0}) (_ : Nontrivial S') (_ : Nontrivial S) (p : S' ⟶ S) (_ : ¬ IsIso p),
      HasEffectiveDescent p := by
  obtain ⟨S', S, hS', hS, p, hni, hp⟩ := exists_nontrivial_isEffectiveDescent
  exact ⟨S', S, hS', hS, p, hni, (hasEffectiveDescent_iff_isEffectiveDescent p).mpr hp⟩

/-- Positive `[Nontrivial]` witness for `IsEffective` along `Fin 3 ⟶ Bool` in `Type`. -/
theorem exists_nontrivial_isEffective :
    ∃ (S' S : Type) (_ : Nontrivial S') (_ : Nontrivial S) (p : S' ⟶ S) (_ : ¬ IsIso p)
      (D : DescentCategory p), Nontrivial D.obj.left ∧ D.IsEffective := by
  obtain ⟨S', S, p, hS', hS, hni, _⟩ := exists_nontrivial_universalEffectiveEpi
  let D : DescentCategory p := (comparison p).obj (Over.mk (𝟙 S))
  have hD : Nontrivial D.obj.left := by
    obtain ⟨b₁, b₂, hb⟩ := hS
    obtain ⟨x₁, hx₁⟩ := (Types.universalEffectiveEpi_iff_surjective p).mp inferInstance b₁
    obtain ⟨x₂, hx₂⟩ := (Types.universalEffectiveEpi_iff_surjective p).mp inferInstance b₂
    obtain ⟨y₁, hy₁, _⟩ := _root_.CategoryTheory.Limits.Types.exists_of_isPullback
      (IsPullback.of_hasPullback (𝟙 S) p) b₁ x₁ hx₁.symm
    obtain ⟨y₂, hy₂, _⟩ := _root_.CategoryTheory.Limits.Types.exists_of_isPullback
      (IsPullback.of_hasPullback (𝟙 S) p) b₂ x₂ hx₂.symm
    exact ⟨y₁, y₂, fun h ↦ hb (hy₁.symm.trans ((congrArg (pullback.fst (𝟙 S) p) h).trans hy₂))⟩
  exact ⟨S', S, hS', hS, p, hni, D, hD, Functor.obj_mem_essImage (comparison p) (Over.mk (𝟙 S))⟩

/-- Negative witness: `0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ` fails `HasEffectiveDescent`. -/
theorem not_hasEffectiveDescent_zero_ab :
    ¬ HasEffectiveDescent (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ) := by
  rw [IsBarrExact.hasEffectiveDescent_iff_isRegularEpi (isBarrExact_of_abelian (ModuleCat.{0} ℤ))]
  intro h
  have : Epi (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ) := h.regularEpi.some.epi
  have h01 : (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 𝟙 (ModuleCat.of ℤ ℤ) :=
    (cancel_epi (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ)).mp (by simp)
  exact Int.zero_ne_one (congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ φ.hom 1) h01)

/-- Negative witness: the inclusion `PUnit ⟶ Bool` (`_ ↦ false`) fails `HasEffectiveDescent`. -/
theorem not_hasEffectiveDescent_inl_bool :
    ¬ HasEffectiveDescent (TypeCat.ofHom (fun _ : PUnit ↦ false) : PUnit ⟶ Bool) := by
  rw [Types.hasEffectiveDescent_iff_surjective]
  rintro h; obtain ⟨_, hb⟩ := h true; exact Bool.noConfusion hb

/-- Negative `[Nontrivial]` witness: `Bool ⟶ Fin 3` in `Type` fails `HasEffectiveDescent`. -/
theorem exists_nontrivial_not_hasEffectiveDescent :
    ∃ (S' S : Type) (_ : Nontrivial S') (_ : Nontrivial S) (p : S' ⟶ S),
      ¬ HasEffectiveDescent p := by
  obtain ⟨S', S, p, hS', hS, hnu⟩ := exists_not_universalEffectiveEpi
  exact ⟨S', S, hS', hS, p,
    mt (IsBarrExact.hasEffectiveDescent_iff_universalEffectiveEpi Types.isBarrExact p).mp hnu⟩
end DescentCategory
end BarrExactAndTypes
end CategoryTheory
end PaperLib
