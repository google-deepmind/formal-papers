module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.EffectiveEpi.Descent
import TauCeti.CategoryTheory.EffectiveEpi.Types

/-!
# Universally Effective Epimorphisms and Universally Effective Epimorphic Families

This module develops universally effective epimorphisms
(`PaperLib.CategoryTheory.UniversalEffectiveEpi`) and universally effective epimorphic families
(`PaperLib.CategoryTheory.UniversalEffectiveEpiFamily`) across arbitrary categories, categories with
pullbacks, regular categories, finitary pre-extensive categories, and the category of types:

- **Pullback-free single morphisms**: `PaperLib.CategoryTheory.UniversalEffectiveEpi` via
  `IsPullback`, automatic `EffectiveEpi` pullback instances discharging `TauCeti`
  descent/refinement hypotheses, split-epi and isomorphism instances, base-change stability, and
  `Regular` characterizations.
- **Composition, retracts, cancellation, and descent**:
  `PaperLib.CategoryTheory.UniversalEffectiveEpi.effectiveEpi_comp`, multiplicativity, retract
  stability, right cancellation, and `MorphismProperty.DescendsAlong` for isomorphisms,
  monomorphisms, epimorphisms, and universally effective epimorphisms.
- **Families and unrestricted transitivity**: `PaperLib.CategoryTheory.UniversalEffectiveEpiFamily`,
  base change, reindexing, pre-extensive coproduct covers, unrestricted transitivity over arbitrary
  index types, `Precoherent` sufficiency, `Type u` characterizations, and a 4-object separation.

## Main declarations

- `PaperLib.CategoryTheory.UniversalEffectiveEpi`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_iff`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_iff_forall_pullback_fst`,
  `PaperLib.CategoryTheory.MorphismProperty.universalEffectiveEpimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.universalEffectiveEpimorphisms_eq_universally`:
  pullback-free class and morphism property of universally effective epimorphisms.
- `PaperLib.CategoryTheory.IsPullback.effectiveEpi_fst`,
  `PaperLib.CategoryTheory.IsPullback.effectiveEpi_snd`,
  `PaperLib.CategoryTheory.IsPullback.universalEffectiveEpi_fst`,
  `PaperLib.CategoryTheory.IsPullback.universalEffectiveEpi_snd`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_iff_effectiveEpi_of_regular`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_iff_isRegularEpi_of_regular`,
  `PaperLib.CategoryTheory.preregular_of_forall_universalEffectiveEpi`: base-change stability and
  regular-category characterizations.
- `PaperLib.CategoryTheory.UniversalEffectiveEpi.effectiveEpi_comp`,
  `PaperLib.CategoryTheory.RetractArrow.universalEffectiveEpi`,
  `PaperLib.CategoryTheory.isIso_pullback_fst_iff_of_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.mono_pullback_fst_iff_of_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.epi_of_epi_pullback_fst_of_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.epi_pullback_fst_iff_of_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.MorphismProperty.instDescendsAlongUniversally`,
  `PaperLib.CategoryTheory.universally_epimorphisms_pullback_fst_iff_of_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_pullback_fst_iff`: composition, retracts, right
  cancellation, and descent equivalences along universally effective epimorphisms.
- `PaperLib.CategoryTheory.UniversalEffectiveEpiFamily`,
  `PaperLib.CategoryTheory.universalEffectiveEpiFamily_iff`,
  `PaperLib.CategoryTheory.universalEffectiveEpi_iff_universalEffectiveEpiFamily`,
  `PaperLib.CategoryTheory.universalEffectiveEpiFamily_iff_forall_pullback_fst`,
  `PaperLib.CategoryTheory.UniversalEffectiveEpiFamily.of_isPullback`,
  `PaperLib.CategoryTheory.UniversalEffectiveEpiFamily.reindex`,
  `PaperLib.CategoryTheory.UniversalEffectiveEpiFamily.transitive`,
  `PaperLib.CategoryTheory.precoherent_of_forall_finite_universalEffectiveEpiFamily`,
  `PaperLib.CategoryTheory.Types.universalEffectiveEpiFamily_iff`,
  `PaperLib.CategoryTheory.Types.universalEffectiveEpi_iff_surjective`: universally effective
  epimorphic families, unrestricted transitivity, precoherence, and characterizations in `Type u`.
- `PaperLib.CategoryTheory.exists_nontrivial_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.exists_not_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.exists_isRegularEpi_not_universalEffectiveEpi`: `[Nontrivial]`
  non-vacuity and sharp separation witnesses.

## References

* George Janelidze, Manuela Sobral, *Strict monadic topology II: descent for closure spaces*,
  arXiv:2310.16636 (2023) (source licensed under CC0 1.0).
-/

public section

universe w v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.MorphismProperty PaperLib.CategoryTheory.MorphismProperty

section CoreAPI

variable {C : Type u} [Category.{v} C]

/-- A morphism `f : X ⟶ Y` is a *universally effective epimorphism* (`UniversalEffectiveEpi f`)
if every pullback `fst : P ⟶ Z` of `f` along an arbitrary morphism `g : Z ⟶ Y` is an effective
epimorphism. Formulating this via `IsPullback` requires no ambient pullback assumptions on `C`. -/
class UniversalEffectiveEpi {X Y : C} (f : X ⟶ Y) : Prop where
  /-- Every pullback projection along `f` is an effective epimorphism. -/
  effectiveEpi_of_isPullback :
    ∀ {P Z : C} {fst : P ⟶ Z} {snd : P ⟶ X} {g : Z ⟶ Y},
      IsPullback fst snd g f → EffectiveEpi fst

/-- Explicit `iff` characterization of `UniversalEffectiveEpi` via pullback squares. -/
theorem universalEffectiveEpi_iff {X Y : C} (f : X ⟶ Y) :
    UniversalEffectiveEpi f ↔
      ∀ {P Z : C} {fst : P ⟶ Z} {snd : P ⟶ X} {g : Z ⟶ Y},
        IsPullback fst snd g f → EffectiveEpi fst :=
  ⟨fun h _ _ _ _ _ hp ↦ h.effectiveEpi_of_isPullback hp, fun h ↦ ⟨h⟩⟩

/-- In a pullback square `IsPullback fst snd g f` with `[UniversalEffectiveEpi f]`, the first
projection `fst` is an effective epimorphism. -/
theorem IsPullback.effectiveEpi_fst {P Z X Y : C} {fst : P ⟶ Z} {snd : P ⟶ X}
    {g : Z ⟶ Y} {f : X ⟶ Y} (h : IsPullback fst snd g f) [UniversalEffectiveEpi f] :
    EffectiveEpi fst :=
  UniversalEffectiveEpi.effectiveEpi_of_isPullback h

/-- In a pullback square `IsPullback fst snd f g` with `[UniversalEffectiveEpi f]`, the second
projection `snd` is an effective epimorphism. -/
theorem IsPullback.effectiveEpi_snd {P X Z Y : C} {fst : P ⟶ X} {snd : P ⟶ Z}
    {f : X ⟶ Y} {g : Z ⟶ Y} (h : IsPullback fst snd f g) [UniversalEffectiveEpi f] :
    EffectiveEpi snd :=
  IsPullback.effectiveEpi_fst h.flip

namespace UniversalEffectiveEpi

/-- Every universally effective epimorphism is unconditionally an effective epimorphism, witnessed
by the trivial vertical identity pullback square `IsPullback.id_vert f`. -/
theorem toEffectiveEpi {X Y : C} (f : X ⟶ Y)
    [UniversalEffectiveEpi f] : EffectiveEpi f :=
  IsPullback.effectiveEpi_fst (IsPullback.id_vert f)

scoped[PaperLib.CategoryTheory] attribute [instance 100] UniversalEffectiveEpi.toEffectiveEpi

end UniversalEffectiveEpi

/-- Chosen pullback projection `pullback.fst g f` along a universally effective epimorphism `f` is
an effective epimorphism, automatically discharging `TauCeti`'s universal pullback-effective-epi
typeclass hypotheses. -/
scoped instance instEffectiveEpiPullbackFstOfUniversalEffectiveEpi {Z X Y : C} (g : Z ⟶ Y)
    (f : X ⟶ Y) [UniversalEffectiveEpi f] [HasPullback g f] : EffectiveEpi (pullback.fst g f) :=
  IsPullback.effectiveEpi_fst (IsPullback.of_hasPullback g f)

/-- Chosen pullback projection `pullback.snd f g` of a universally effective epimorphism `f` is an
effective epimorphism. -/
scoped instance instEffectiveEpiPullbackSndOfUniversalEffectiveEpi {X Z Y : C} (f : X ⟶ Y)
    (g : Z ⟶ Y) [UniversalEffectiveEpi f] [HasPullback f g] : EffectiveEpi (pullback.snd f g) :=
  IsPullback.effectiveEpi_snd (IsPullback.of_hasPullback f g)

/-- When pullbacks along `f : X ⟶ Y` exist, `f` is a universally effective epimorphism if and only
if every chosen pullback projection `pullback.fst g f` is an effective epimorphism. -/
theorem universalEffectiveEpi_iff_forall_pullback_fst {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] :
    UniversalEffectiveEpi f ↔ ∀ {Z : C} (g : Z ⟶ Y), EffectiveEpi (pullback.fst g f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ⟨fun {P Z fst snd g} hp ↦ ?_⟩⟩
  have : EffectiveEpi (pullback.fst g f) := h g
  have : EffectiveEpi (hp.isoPullback.hom ≫ pullback.fst g f) := inferInstance
  simpa using this

/-- Every split epimorphism is unconditionally a universally effective epimorphism: any section
lifts across an arbitrary pullback square to split the pullback projection. -/
instance (priority := 100) instUniversalEffectiveEpiOfIsSplitEpi {X Y : C} (f : X ⟶ Y)
    [IsSplitEpi f] : UniversalEffectiveEpi f where
  effectiveEpi_of_isPullback {P Z fst snd g} hp := by
    have : IsSplitEpi fst :=
      ⟨⟨{ section_ := hp.lift (𝟙 Z) (g ≫ section_ f) (by simp), id := hp.lift_fst _ _ _ }⟩⟩
    infer_instance

/-- Every isomorphism is unconditionally a universally effective epimorphism. -/
instance (priority := 100) instUniversalEffectiveEpiOfIsIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    UniversalEffectiveEpi f :=
  inferInstance

/-- Universally effective epimorphisms are stable under pullback (`fst` projection) in any
category, proved unconditionally by vertical pasting of pullback squares. -/
theorem IsPullback.universalEffectiveEpi_fst {P Z X Y : C} {fst : P ⟶ Z} {snd : P ⟶ X}
    {g : Z ⟶ Y} {f : X ⟶ Y} (h : IsPullback fst snd g f) [UniversalEffectiveEpi f] :
    UniversalEffectiveEpi fst where
  effectiveEpi_of_isPullback hp := IsPullback.effectiveEpi_fst (hp.paste_vert h)

/-- Universally effective epimorphisms are stable under pullback (`snd` projection) in any
category, proved unconditionally by pullback pasting. -/
theorem IsPullback.universalEffectiveEpi_snd {P X Z Y : C} {fst : P ⟶ X} {snd : P ⟶ Z}
    {f : X ⟶ Y} {g : Z ⟶ Y} (h : IsPullback fst snd f g) [UniversalEffectiveEpi f] :
    UniversalEffectiveEpi snd :=
  IsPullback.universalEffectiveEpi_fst h.flip

/-- Chosen pullback projection `pullback.fst g f` along a universally effective epimorphism `f` is
again a universally effective epimorphism. -/
instance instUniversalEffectiveEpiPullbackFst {Z X Y : C} (g : Z ⟶ Y) (f : X ⟶ Y)
    [UniversalEffectiveEpi f] [HasPullback g f] :
    UniversalEffectiveEpi (pullback.fst g f) :=
  IsPullback.universalEffectiveEpi_fst (IsPullback.of_hasPullback g f)

/-- Chosen pullback projection `pullback.snd f g` of a universally effective epimorphism `f` is
again a universally effective epimorphism. -/
instance instUniversalEffectiveEpiPullbackSnd {X Z Y : C} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversalEffectiveEpi f] [HasPullback f g] :
    UniversalEffectiveEpi (pullback.snd f g) :=
  IsPullback.universalEffectiveEpi_snd (IsPullback.of_hasPullback f g)

end CoreAPI

namespace MorphismProperty

section Definitions

variable (C : Type u) [Category.{v} C]

/-- The `MorphismProperty C` satisfied by universally effective epimorphisms in `C`. -/
@[expose] def universalEffectiveEpimorphisms : MorphismProperty C :=
  fun _ _ f ↦ UniversalEffectiveEpi f

/-- Definitional unfolding lemma for `MorphismProperty.universalEffectiveEpimorphisms`. -/
lemma universalEffectiveEpimorphisms_def :
    universalEffectiveEpimorphisms C = fun _ _ f ↦ UniversalEffectiveEpi f :=
  rfl

end Definitions

section BasicProperties

variable {C : Type u} [Category.{v} C]

/-- Membership in `universalEffectiveEpimorphisms C` is equivalent to `UniversalEffectiveEpi f`. -/
@[simp, grind =]
theorem universalEffectiveEpimorphisms.iff {X Y : C} (f : X ⟶ Y) :
    universalEffectiveEpimorphisms C f ↔ UniversalEffectiveEpi f :=
  Iff.rfl

/-- Typeclass inference helper for membership in `universalEffectiveEpimorphisms C`. -/
theorem universalEffectiveEpimorphisms.infer_property {X Y : C} (f : X ⟶ Y)
    [hf : UniversalEffectiveEpi f] :
    universalEffectiveEpimorphisms C f :=
  hf

/-- `universalEffectiveEpimorphisms C` coincides with `(effectiveEpimorphisms C).universally`. -/
theorem universalEffectiveEpimorphisms_eq_universally (C : Type u) [Category.{v} C] :
    universalEffectiveEpimorphisms C = (effectiveEpimorphisms C).universally := by
  ext _ _ f
  exact ⟨fun (hf : UniversalEffectiveEpi f) _ _ _ _ _ hp ↦ IsPullback.effectiveEpi_fst hp,
    fun hf ↦ ⟨fun hp ↦ hf _ _ _ hp⟩⟩

/-- Every universally effective epimorphism is an effective epimorphism. -/
theorem universalEffectiveEpimorphisms_le_effectiveEpimorphisms :
    universalEffectiveEpimorphisms C ≤ effectiveEpimorphisms C :=
  fun _ _ f (_ : UniversalEffectiveEpi f) ↦ effectiveEpimorphisms.infer_property f

/-- Every isomorphism is a universally effective epimorphism. -/
theorem isomorphisms_le_universalEffectiveEpimorphisms :
    isomorphisms C ≤ universalEffectiveEpimorphisms C :=
  fun _ _ f (_ : IsIso f) ↦ universalEffectiveEpimorphisms.infer_property f

/-- `universalEffectiveEpimorphisms C` contains all identity morphisms. -/
instance instContainsIdentitiesUniversalEffectiveEpimorphisms :
    (universalEffectiveEpimorphisms C).ContainsIdentities where
  id_mem X := universalEffectiveEpimorphisms.infer_property (𝟙 X)

/-- `universalEffectiveEpimorphisms C` is unconditionally stable under base change. -/
instance instIsStableUnderBaseChangeUniversalEffectiveEpimorphisms :
    (universalEffectiveEpimorphisms C).IsStableUnderBaseChange where
  of_isPullback h (_ : UniversalEffectiveEpi _) := IsPullback.universalEffectiveEpi_snd h

/-- `universalEffectiveEpimorphisms C` unconditionally respects isomorphisms in `C`. -/
instance instRespectsIsoUniversalEffectiveEpimorphisms :
    (universalEffectiveEpimorphisms C).RespectsIso :=
  inferInstance

end BasicProperties

end MorphismProperty

section RegularCategory

variable {C : Type u} [Category.{v} C]

/-- In a regular category, a morphism is a universally effective epimorphism if and only if it is
an effective epimorphism. -/
theorem universalEffectiveEpi_iff_effectiveEpi_of_regular [Regular C] {X Y : C} (f : X ⟶ Y) :
    UniversalEffectiveEpi f ↔ EffectiveEpi f := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [universalEffectiveEpi_iff_forall_pullback_fst]
  intro Z g
  have : IsRegularEpi f := (isRegularEpi_iff_effectiveEpi f).mpr inferInstance
  infer_instance

/-- In a regular category, a morphism is a universally effective epimorphism if and only if it is
a regular epimorphism. -/
theorem universalEffectiveEpi_iff_isRegularEpi_of_regular [Regular C] {X Y : C} (f : X ⟶ Y) :
    UniversalEffectiveEpi f ↔ IsRegularEpi f := by
  rw [universalEffectiveEpi_iff_effectiveEpi_of_regular, isRegularEpi_iff_effectiveEpi]

/-- In a regular category, `universalEffectiveEpimorphisms C` coincides with
`effectiveEpimorphisms C`. -/
@[simp, grind =]
theorem MorphismProperty.universalEffectiveEpimorphisms_eq_effectiveEpimorphisms
    (C : Type u) [Category.{v} C] [Regular C] :
    universalEffectiveEpimorphisms C = effectiveEpimorphisms C := by
  ext _ _ f
  exact universalEffectiveEpi_iff_effectiveEpi_of_regular f

/-- If `C` has pullbacks and every effective epimorphism in `C` is universally effective, then `C`
is `Preregular`. -/
theorem preregular_of_forall_universalEffectiveEpi (C : Type u) [Category.{v} C] [HasPullbacks C]
    (h : ∀ {X Y : C} (f : X ⟶ Y) [EffectiveEpi f], UniversalEffectiveEpi f) :
    Preregular C where
  exists_fac f g _ :=
    have := h g
    ⟨pullback f g, pullback.fst f g, inferInstance, pullback.snd f g, pullback.condition.symm⟩

end RegularCategory

section CompositionAndDescent

variable {C : Type u} [Category.{v} C]

/-- If `p : X ⟶ Y` is a universally effective epimorphism with pullbacks along `p` and `q : Y ⟶ Z`
is an effective epimorphism, then `p ≫ q` is an effective epimorphism. -/
theorem UniversalEffectiveEpi.effectiveEpi_comp {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z)
    [UniversalEffectiveEpi p] [HasPullbacksAlong p] [EffectiveEpi q] :
    EffectiveEpi (p ≫ q) := by
  have he {W : C} (e : X ⟶ W)
      (h : ∀ {T : C} (g₁ g₂ : T ⟶ X), g₁ ≫ (p ≫ q) = g₂ ≫ (p ≫ q) → g₁ ≫ e = g₂ ≫ e) :
      ∀ {T : C} (g₁ g₂ : T ⟶ X), g₁ ≫ p = g₂ ≫ p → g₁ ≫ e = g₂ ≫ e :=
    fun g₁ g₂ hg ↦ h g₁ g₂ (by rw [← assoc, hg, assoc])
  let d {W : C} (e : X ⟶ W)
      (h : ∀ {T : C} (g₁ g₂ : T ⟶ X), g₁ ≫ (p ≫ q) = g₂ ≫ (p ≫ q) → g₁ ≫ e = g₂ ≫ e) :
      Y ⟶ W :=
    EffectiveEpi.desc p e (he e h)
  have hd {W : C} (e : X ⟶ W)
      (h : ∀ {T : C} (g₁ g₂ : T ⟶ X), g₁ ≫ (p ≫ q) = g₂ ≫ (p ≫ q) → g₁ ≫ e = g₂ ≫ e)
      {S : C} (u v : S ⟶ Y) (huv : u ≫ q = v ≫ q) :
      u ≫ d e h = v ≫ d e h := by
    let r₁ := pullback.fst u p
    let r₂ := pullback.fst (r₁ ≫ v) p
    rw [← cancel_epi r₁, ← cancel_epi r₂]
    have h1 : r₂ ≫ r₁ ≫ u = (r₂ ≫ pullback.snd u p) ≫ p := by simp [r₁, pullback.condition]
    have h2 : r₂ ≫ r₁ ≫ v = pullback.snd (r₁ ≫ v) p ≫ p := pullback.condition
    calc
      r₂ ≫ r₁ ≫ u ≫ d e h = (r₂ ≫ pullback.snd u p) ≫ p ≫ d e h := by
        simpa [assoc] using h1 =≫ d e h
      _ = (r₂ ≫ pullback.snd u p) ≫ e := by simp [d]
      _ = pullback.snd (r₁ ≫ v) p ≫ e := by
        apply h
        calc
          (r₂ ≫ pullback.snd u p) ≫ p ≫ q = r₂ ≫ r₁ ≫ u ≫ q := by
            simpa [assoc] using (h1 =≫ q).symm
          _ = r₂ ≫ r₁ ≫ v ≫ q := by rw [huv]
          _ = pullback.snd (r₁ ≫ v) p ≫ p ≫ q := by simpa [assoc] using h2 =≫ q
      _ = pullback.snd (r₁ ≫ v) p ≫ p ≫ d e h := by simp [d]
      _ = r₂ ≫ r₁ ≫ v ≫ d e h := by simpa [assoc] using (h2 =≫ d e h).symm
  refine ⟨⟨{
    desc := fun e h ↦ EffectiveEpi.desc q (d e h) (hd e h)
    fac := fun e h ↦ by simp [d]
    uniq := fun e h m hm ↦ by
      apply EffectiveEpi.uniq q (d e h) (hd e h) m
      apply EffectiveEpi.uniq p e (he e h) (q ≫ m)
      simpa [assoc] using hm }⟩⟩

/-- In a category with pullbacks, the composite of two universally effective epimorphisms is a
universally effective epimorphism. -/
instance instUniversalEffectiveEpiComp [HasPullbacks C] {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z)
    [UniversalEffectiveEpi p] [UniversalEffectiveEpi q] :
    UniversalEffectiveEpi (p ≫ q) where
  effectiveEpi_of_isPullback {P W fst snd g} hp := by
    let l : P ⟶ pullback g q := pullback.lift fst (snd ≫ p) (by rw [hp.w, assoc])
    have hl : l ≫ pullback.fst g q = fst := pullback.lift_fst _ _ _
    have hp_left : IsPullback l snd (pullback.snd g q) p :=
      IsPullback.of_right (by simpa only [hl] using hp) (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback g q)
    have : UniversalEffectiveEpi l := IsPullback.universalEffectiveEpi_fst hp_left
    rw [← hl]
    exact UniversalEffectiveEpi.effectiveEpi_comp l (pullback.fst g q)

namespace MorphismProperty

/-- In a category with pullbacks, `universalEffectiveEpimorphisms C` is multiplicative (contains
identities and is closed under composition). -/
instance instIsMultiplicativeUniversalEffectiveEpimorphisms [HasPullbacks C] :
    (universalEffectiveEpimorphisms C).IsMultiplicative where
  comp_mem f g (_ : UniversalEffectiveEpi f) (_ : UniversalEffectiveEpi g) :=
    universalEffectiveEpimorphisms.infer_property (f ≫ g)

/-- Right cancellation for universally effective epimorphisms in categories with pullbacks: if
`f` and `f ≫ g` are universally effective epimorphisms, then so is `g`. -/
instance instHasOfPrecompPropertyUniversalEffectiveEpimorphisms [HasPullbacks C] :
    (universalEffectiveEpimorphisms C).HasOfPrecompProperty
      (universalEffectiveEpimorphisms C) where
  of_precomp f g (_ : UniversalEffectiveEpi f) (_ : UniversalEffectiveEpi (f ≫ g)) := by
    refine ⟨fun {P Z fst snd h} hp ↦ ?_⟩
    have hp_paste : IsPullback (pullback.fst snd f ≫ fst) (pullback.snd snd f) h (f ≫ g) :=
      (IsPullback.of_hasPullback snd f).paste_horiz hp
    have : EffectiveEpi (pullback.fst snd f ≫ fst) := IsPullback.effectiveEpi_fst hp_paste
    exact effectiveEpi_of_effectiveEpi_epi_comp fst (pullback.fst snd f)

end MorphismProperty

/-- In a category with pullbacks, any arrow retract of a universally effective epimorphism is a
universally effective epimorphism. -/
theorem RetractArrow.universalEffectiveEpi [HasPullbacks C] {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : RetractArrow f g) [UniversalEffectiveEpi g] : UniversalEffectiveEpi f := by
  have hcomp : UniversalEffectiveEpi (g ≫ h.r.right) := inferInstance
  rw [← h.r_w] at hcomp
  exact (universalEffectiveEpimorphisms C).of_precomp
    (W' := universalEffectiveEpimorphisms C) h.r.left f
    (universalEffectiveEpimorphisms.infer_property h.r.left) hcomp

namespace MorphismProperty

/-- In a category with pullbacks, `universalEffectiveEpimorphisms C` is stable under retracts. -/
instance instIsStableUnderRetractsUniversalEffectiveEpimorphisms
    [HasPullbacks C] :
    (universalEffectiveEpimorphisms C).IsStableUnderRetracts where
  of_retract h (_ : UniversalEffectiveEpi _) := RetractArrow.universalEffectiveEpi h

/-- In a category with pullbacks, isomorphisms descend along universally effective epimorphisms
(via `TauCeti.reflectsIsomorphisms_pullback`). -/
instance instDescendsAlongIsomorphismsUniversalEffectiveEpimorphisms
    [HasPullbacks C] :
    (isomorphisms C).DescendsAlong (universalEffectiveEpimorphisms C) := by
  refine DescendsAlong.mk' fun {X Y Z f g} _ (hf : UniversalEffectiveEpi f) (hfst : IsIso _) ↦ ?_
  let u : Over.mk g ⟶ Over.mk (𝟙 Z) := Over.homMk g (comp_id g)
  have h_snd : IsIso (pullback.snd g f) := by
    have : pullback.snd g f = (pullbackSymmetry g f).hom ≫ pullback.fst f g := by simp
    rw [this]
    infer_instance
  have hw : ((Over.pullback f).map u).left ≫ pullback.snd (𝟙 Z) f = pullback.snd g f :=
    Over.w ((Over.pullback f).map u)
  have : IsIso (((Over.pullback f).map u).left) := by
    have : IsIso (((Over.pullback f).map u).left ≫ pullback.snd (𝟙 Z) f) := by
      rw [hw]
      infer_instance
    exact IsIso.of_isIso_comp_right (((Over.pullback f).map u).left) (pullback.snd (𝟙 Z) f)
  have : IsIso ((Over.pullback f).map u) :=
    (Over.isoMk (asIso (((Over.pullback f).map u).left)) (Over.w _)).isIso_hom
  have : IsIso u := isIso_of_reflects_iso u (Over.pullback f)
  exact inferInstanceAs (IsIso ((Over.forget Z).map u))

/-- In a category with pullbacks, monomorphisms descend along universally effective epimorphisms
(since `monomorphisms C = (isomorphisms C).diagonal`). -/
instance instDescendsAlongMonomorphismsUniversalEffectiveEpimorphisms
    [HasPullbacks C] :
    (monomorphisms C).DescendsAlong (universalEffectiveEpimorphisms C) := by
  rw [← diagonal_isomorphisms]
  infer_instance

/-- Epimorphisms descend along universally effective epimorphisms in any category. -/
instance instDescendsAlongEpimorphismsUniversalEffectiveEpimorphisms :
    (epimorphisms C).DescendsAlong (universalEffectiveEpimorphisms C) where
  of_isPullback {A X Y Z fst snd f g} hp (hf : UniversalEffectiveEpi f) (hfst : Epi fst) := by
    have : Epi (fst ≫ f) := epi_comp fst f
    rw [hp.w] at this
    exact epi_of_epi snd g

/-- In a category with pullbacks, if `P` descends along a pullback-stable morphism property `Q`,
then `P.universally` also descends along `Q` (in particular, `(epimorphisms C).universally` descends
along `universalEffectiveEpimorphisms C`). -/
theorem instDescendsAlongUniversally [HasPullbacks C]
    (P Q : MorphismProperty C) [P.DescendsAlong Q] [Q.IsStableUnderBaseChange] :
    P.universally.DescendsAlong Q := by
  refine DescendsAlong.mk' fun {X Y Z f g} _ hf hfst ↦ ?_
  intro W' W snd' h fst' hp'
  let fW := pullback.fst h f
  let q := pullback.snd h f
  let p₁ := pullback.fst fW fst'
  let p₂ := pullback.snd fW fst'
  have hout : IsPullback p₁ (p₂ ≫ snd') (q ≫ f) g := by
    have hpasted := (IsPullback.of_hasPullback fW fst').paste_vert hp'
    rwa [pullback.condition] at hpasted
  let k : pullback fW fst' ⟶ pullback f g :=
    pullback.lift (p₁ ≫ q) (p₂ ≫ snd') (by simpa only [assoc] using hout.w)
  have htop : IsPullback p₁ k q (pullback.fst f g) :=
    IsPullback.of_bot (by simpa [k] using hout) (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback f g)
  exact of_pullback_fst_of_descendsAlong (Q.pullback_fst h f hf) (hfst _ _ _ htop)

scoped[PaperLib.CategoryTheory] attribute [instance] MorphismProperty.instDescendsAlongUniversally

/-- In a category with pullbacks, universally effective epimorphisms descend along universally
effective epimorphisms. -/
instance instDescendsAlongUniversalEffectiveEpimorphisms [HasPullbacks C] :
    (universalEffectiveEpimorphisms C).DescendsAlong (universalEffectiveEpimorphisms C) :=
  inferInstance

end MorphismProperty

/-- Under pullback along a universally effective epimorphism `f`, `pullback.fst f g` is an
isomorphism if and only if `g` is an isomorphism. -/
theorem isIso_pullback_fst_iff_of_universalEffectiveEpi [HasPullbacks C] {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] :
    IsIso (pullback.fst f g) ↔ IsIso g :=
  MorphismProperty.pullback_fst_iff (P := isomorphisms C)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f)

/-- Under pullback along a universally effective epimorphism `f`, `pullback.fst f g` is a
monomorphism if and only if `g` is a monomorphism. -/
theorem mono_pullback_fst_iff_of_universalEffectiveEpi [HasPullbacks C] {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] :
    Mono (pullback.fst f g) ↔ Mono g :=
  MorphismProperty.pullback_fst_iff (P := monomorphisms C)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f)

/-- If the pullback `pullback.fst f g` along a universally effective epimorphism `f` is an
epimorphism, then `g` is an epimorphism. -/
theorem epi_of_epi_pullback_fst_of_universalEffectiveEpi {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] [HasPullback f g]
    [hfst : Epi (pullback.fst f g)] : Epi g :=
  MorphismProperty.of_pullback_fst_of_descendsAlong (P := epimorphisms C)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f) hfst

/-- When epimorphisms in `C` are stable under base change along `f`, `pullback.fst f g` along a
universally effective epimorphism `f` is an epimorphism if and only if `g` is an epimorphism. -/
theorem epi_pullback_fst_iff_of_universalEffectiveEpi {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] [HasPullback f g]
    [(epimorphisms C).IsStableUnderBaseChangeAlong f] :
    Epi (pullback.fst f g) ↔ Epi g :=
  ⟨fun _ ↦ epi_of_epi_pullback_fst_of_universalEffectiveEpi f g,
    fun hg ↦ (epimorphisms C).pullback_fst f g hg⟩

/-- In a category with pullbacks, if `pullback.fst f g` along a universally effective epimorphism
`f` is a universal epimorphism, then `g` is a universal epimorphism. -/
theorem universally_epimorphisms_of_pullback_fst_of_universalEffectiveEpi [HasPullbacks C]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f]
    (hfst : (epimorphisms C).universally (pullback.fst f g)) :
    (epimorphisms C).universally g :=
  MorphismProperty.of_pullback_fst_of_descendsAlong (P := (epimorphisms C).universally)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f) hfst

/-- Under pullback along a universally effective epimorphism `f`, `pullback.fst f g` is a universal
epimorphism if and only if `g` is a universal epimorphism. -/
theorem universally_epimorphisms_pullback_fst_iff_of_universalEffectiveEpi [HasPullbacks C]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] :
    (epimorphisms C).universally (pullback.fst f g) ↔ (epimorphisms C).universally g :=
  MorphismProperty.pullback_fst_iff (P := (epimorphisms C).universally)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f)

/-- Under pullback along a universally effective epimorphism `f`, `pullback.fst f g` is a
universally effective epimorphism if and only if `g` is a universally effective epimorphism. -/
theorem universalEffectiveEpi_pullback_fst_iff [HasPullbacks C] {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [UniversalEffectiveEpi f] :
    UniversalEffectiveEpi (pullback.fst f g) ↔ UniversalEffectiveEpi g :=
  MorphismProperty.pullback_fst_iff (P := universalEffectiveEpimorphisms C)
    (Q := universalEffectiveEpimorphisms C)
    (universalEffectiveEpimorphisms.infer_property f)

end CompositionAndDescent

section Families

variable {C : Type u} [Category.{v} C]

/-- A family of morphisms `π : (a : α) → X a ⟶ B` is a *universally effective epimorphic family*
(`UniversalEffectiveEpiFamily X π`) if for every morphism `g : B' ⟶ B` and every family of pullback
squares `IsPullback (fst a) (snd a) g (π a)`, the pulled-back family `fst : (a : α) → P a ⟶ B'` is
an `EffectiveEpiFamily`. -/
class UniversalEffectiveEpiFamily {B : C} {α : Type*} (X : α → C) (π : (a : α) → X a ⟶ B) :
    Prop where
  /-- Componentwise pullbacks of `π` along any `g : B' ⟶ B` form an effective epimorphic family. -/
  effectiveEpiFamily_of_isPullback :
    ∀ {B' : C} {g : B' ⟶ B} {P : α → C} {fst : (a : α) → P a ⟶ B'}
      {snd : (a : α) → P a ⟶ X a},
      (∀ a, IsPullback (fst a) (snd a) g (π a)) → EffectiveEpiFamily P fst

/-- Explicit `iff` characterization of `UniversalEffectiveEpiFamily` via componentwise pullback
squares. -/
theorem universalEffectiveEpiFamily_iff {B : C} {α : Type*} (X : α → C)
    (π : (a : α) → X a ⟶ B) :
    UniversalEffectiveEpiFamily X π ↔
      ∀ {B' : C} {g : B' ⟶ B} {P : α → C} {fst : (a : α) → P a ⟶ B'}
        {snd : (a : α) → P a ⟶ X a},
        (∀ a, IsPullback (fst a) (snd a) g (π a)) → EffectiveEpiFamily P fst :=
  ⟨fun h _ _ _ _ _ hp ↦ h.effectiveEpiFamily_of_isPullback hp, fun h ↦ ⟨h⟩⟩

namespace UniversalEffectiveEpiFamily

/-- Every universally effective epimorphic family is unconditionally an effective epimorphic family,
witnessed by componentwise vertical identity pullback squares. -/
theorem toEffectiveEpiFamily {B : C} {α : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) [UniversalEffectiveEpiFamily X π] :
    EffectiveEpiFamily X π :=
  UniversalEffectiveEpiFamily.effectiveEpiFamily_of_isPullback fun a ↦ IsPullback.id_vert (π a)

scoped[PaperLib.CategoryTheory] attribute [instance 100]
  UniversalEffectiveEpiFamily.toEffectiveEpiFamily

end UniversalEffectiveEpiFamily

/-- A singleton family consisting of a universally effective epimorphism is a universally effective
epimorphic family. -/
instance instUniversalEffectiveEpiFamilySingleton {B X : C} (f : X ⟶ B)
    [UniversalEffectiveEpi f] :
    UniversalEffectiveEpiFamily (fun () ↦ X) (fun () ↦ f) where
  effectiveEpiFamily_of_isPullback {B' g P fst snd} hp := by
    have : EffectiveEpi (fst ()) := IsPullback.effectiveEpi_fst (hp ())
    exact ⟨⟨{
      desc := fun e h ↦ EffectiveEpi.desc (fst ()) (e ()) (fun g₁ g₂ hg ↦ h () () g₁ g₂ hg)
      fac := fun e h _ ↦ EffectiveEpi.fac (fst ()) (e ()) (fun g₁ g₂ hg ↦ h () () g₁ g₂ hg)
      uniq := fun e h m hm ↦ EffectiveEpi.uniq (fst ()) (e ()) (h () ()) m (hm ()) }⟩⟩

/-- A morphism whose singleton family is universally effective epimorphic is a universally
effective epimorphism. -/
instance instUniversalEffectiveEpiOfSingletonFamily {B X : C} (f : X ⟶ B)
    [UniversalEffectiveEpiFamily (fun () ↦ X) (fun () ↦ f)] :
    UniversalEffectiveEpi f where
  effectiveEpi_of_isPullback {P Z fst snd g} hp := by
    have : EffectiveEpiFamily (fun () ↦ P) (fun () ↦ fst) :=
      UniversalEffectiveEpiFamily.effectiveEpiFamily_of_isPullback
        (X := fun () ↦ X) (π := fun () ↦ f) (P := fun () ↦ P)
        (fst := fun () ↦ fst) (snd := fun () ↦ snd) (fun () ↦ hp)
    infer_instance

/-- A morphism `f : X ⟶ B` is a universally effective epimorphism if and only if its `Unit`-indexed
singleton family is a universally effective epimorphic family. -/
theorem universalEffectiveEpi_iff_universalEffectiveEpiFamily {B X : C} (f : X ⟶ B) :
    UniversalEffectiveEpi f ↔ UniversalEffectiveEpiFamily (fun () ↦ X) (fun () ↦ f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- In a category with pullbacks, a family `π : (a : α) → X a ⟶ B` is universally effective
epimorphic if and only if every chosen pullback family `fun a ↦ pullback.fst g (π a)` is an
`EffectiveEpiFamily`. -/
theorem universalEffectiveEpiFamily_iff_forall_pullback_fst [HasPullbacks C] {B : C} {α : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) :
    UniversalEffectiveEpiFamily X π ↔
      ∀ {B' : C} (g : B' ⟶ B),
        EffectiveEpiFamily (fun a ↦ pullback g (π a)) (fun a ↦ pullback.fst g (π a)) := by
  refine ⟨fun h _ g ↦ h.effectiveEpiFamily_of_isPullback fun a ↦ IsPullback.of_hasPullback g (π a),
    fun h ↦ ⟨fun {B' g P fst snd} hp ↦ ?_⟩⟩
  have := h g
  have : ∀ a, IsIso (hp a).isoPullback.hom := fun _ ↦ inferInstance
  have : EffectiveEpiFamily P (fun a ↦ (hp a).isoPullback.hom ≫ pullback.fst g (π a)) :=
    inferInstance
  simpa using this

/-- Unconditional base-change stability of `UniversalEffectiveEpiFamily` along componentwise
pullback squares. -/
theorem UniversalEffectiveEpiFamily.of_isPullback {B B' : C} {g : B' ⟶ B} {α : Type*}
    {X P : α → C} {π : (a : α) → X a ⟶ B} {fst : (a : α) → P a ⟶ B'}
    {snd : (a : α) → P a ⟶ X a} (hp : ∀ a, IsPullback (fst a) (snd a) g (π a))
    [UniversalEffectiveEpiFamily X π] :
    UniversalEffectiveEpiFamily P fst where
  effectiveEpiFamily_of_isPullback hq :=
    UniversalEffectiveEpiFamily.effectiveEpiFamily_of_isPullback fun a ↦ (hq a).paste_vert (hp a)

/-- Chosen pullback of a universally effective epimorphic family along `g : B' ⟶ B` is again a
universally effective epimorphic family. -/
instance instUniversalEffectiveEpiFamilyPullbackFst [HasPullbacks C] {B B' : C} (g : B' ⟶ B)
    {α : Type*} (X : α → C) (π : (a : α) → X a ⟶ B) [UniversalEffectiveEpiFamily X π] :
    UniversalEffectiveEpiFamily (fun a ↦ pullback g (π a)) (fun a ↦ pullback.fst g (π a)) :=
  UniversalEffectiveEpiFamily.of_isPullback fun a ↦ IsPullback.of_hasPullback g (π a)

/-- Chosen pullback of a universally effective epimorphic family is an effective epimorphic
family. -/
scoped instance instEffectiveEpiFamilyPullbackFst [HasPullbacks C] {B B' : C} (g : B' ⟶ B)
    {α : Type*} (X : α → C) (π : (a : α) → X a ⟶ B) [UniversalEffectiveEpiFamily X π] :
    EffectiveEpiFamily (fun a ↦ pullback g (π a)) (fun a ↦ pullback.fst g (π a)) :=
  inferInstance

/-- Reindexing a `UniversalEffectiveEpiFamily` along an equivalence of index types `e : α' ≃ α`. -/
theorem UniversalEffectiveEpiFamily.reindex {B : C} {α α' : Type*} (X : α → C)
    (π : (a : α) → X a ⟶ B) (e : α' ≃ α)
    (h : UniversalEffectiveEpiFamily (fun a ↦ X (e a)) (fun a ↦ π (e a))) :
    UniversalEffectiveEpiFamily X π where
  effectiveEpiFamily_of_isPullback hp :=
    EffectiveEpiFamily.reindex _ _ e (h.effectiveEpiFamily_of_isPullback fun a ↦ hp (e a))

/-- In a finitary pre-extensive category, any finite family `π : (a : α) → X a ⟶ B` whose coproduct
comparison `Sigma.desc π` is an isomorphism is a universally effective epimorphic family. -/
instance instUniversalEffectiveEpiFamilyOfIsIsoSigmaDesc [FinitaryPreExtensive C] {B : C}
    {α : Type*} [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B) [hπ : IsIso (Sigma.desc π)] :
    UniversalEffectiveEpiFamily X π where
  effectiveEpiFamily_of_isPullback {B' g P fst snd} hp := by
    have hπ' : IsIso (Sigma.desc (Cofan.mk B π).inj) := by simpa using hπ
    have hc : IsColimit (Cofan.mk B π) :=
      ((Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk B π)).mpr hπ').some
    have hu : IsUniversalColimit (Cofan.mk B π) :=
      FinitaryPreExtensive.isUniversal_finiteCoproducts hc
    let α_nt : Discrete.functor P ⟶ Discrete.functor X := Discrete.natTrans fun ⟨a⟩ ↦ snd a
    have hα_eq : NatTrans.Equifibered α_nt := fun ⟨i⟩ ⟨j⟩ φ ↦ by
      obtain rfl : i = j := Discrete.eq_of_hom φ
      have hφ : φ = 𝟙 _ := Subsingleton.elim _ _
      rw [hφ, _root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    have hc' : Nonempty (IsColimit (Cofan.mk B' fst)) :=
      hu (Cofan.mk B' fst) α_nt g (by ext ⟨a⟩; simpa [α_nt] using (hp a).w.symm) hα_eq
        (fun ⟨a⟩ ↦ hp a)
    have hfst_iso : IsIso (Sigma.desc (Cofan.mk B' fst).inj) :=
      (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk B' fst)).mp hc'
    have : IsIso (Sigma.desc fst) := by simpa using hfst_iso
    infer_instance

/-- **Unrestricted Transitivity of Universally Effective Epimorphic Families.** In any category `C`
with pullbacks and for arbitrary (not necessarily finite) index types `α` and `β : α → Type*`, if
`π : (a : α) → Y a ⟶ B` is an `EffectiveEpiFamily` and each `ϖ a : (b : β a) → Z a b ⟶ Y a` is a
`UniversalEffectiveEpiFamily`, then the composite family `fun c : Σ a, β a ↦ ϖ c.1 c.2 ≫ π c.1` is
an `EffectiveEpiFamily`. -/
theorem UniversalEffectiveEpiFamily.transitive [HasPullbacks C] {B : C} {α : Type*} {Y : α → C}
    (π : (a : α) → Y a ⟶ B) [EffectiveEpiFamily Y π] {β : α → Type*} {Z : (a : α) → β a → C}
    (ϖ : (a : α) → (b : β a) → Z a b ⟶ Y a) [∀ a, UniversalEffectiveEpiFamily (Z a) (ϖ a)] :
    EffectiveEpiFamily (fun c : Σ a, β a ↦ Z c.1 c.2) (fun c ↦ ϖ c.1 c.2 ≫ π c.1) := by
  have he {W : C} (e : (c : Σ a, β a) → Z c.1 c.2 ⟶ W)
      (h : ∀ {T : C} (c₁ c₂ : Σ a, β a) (g₁ : T ⟶ Z c₁.1 c₁.2) (g₂ : T ⟶ Z c₂.1 c₂.2),
        g₁ ≫ (ϖ c₁.1 c₁.2 ≫ π c₁.1) = g₂ ≫ (ϖ c₂.1 c₂.2 ≫ π c₂.1) →
          g₁ ≫ e c₁ = g₂ ≫ e c₂)
      (a : α) {T : C} (b₁ b₂ : β a) (g₁ : T ⟶ Z a b₁) (g₂ : T ⟶ Z a b₂)
      (hg : g₁ ≫ ϖ a b₁ = g₂ ≫ ϖ a b₂) :
      g₁ ≫ e ⟨a, b₁⟩ = g₂ ≫ e ⟨a, b₂⟩ :=
    h ⟨a, b₁⟩ ⟨a, b₂⟩ g₁ g₂ (by rw [← assoc, hg, assoc])
  let d {W : C} (e : (c : Σ a, β a) → Z c.1 c.2 ⟶ W)
      (h : ∀ {T : C} (c₁ c₂ : Σ a, β a) (g₁ : T ⟶ Z c₁.1 c₁.2) (g₂ : T ⟶ Z c₂.1 c₂.2),
        g₁ ≫ (ϖ c₁.1 c₁.2 ≫ π c₁.1) = g₂ ≫ (ϖ c₂.1 c₂.2 ≫ π c₂.1) →
          g₁ ≫ e c₁ = g₂ ≫ e c₂)
      (a : α) : Y a ⟶ W :=
    EffectiveEpiFamily.desc (Z a) (ϖ a) (fun b ↦ e ⟨a, b⟩) (he e h a)
  have hd {W : C} (e : (c : Σ a, β a) → Z c.1 c.2 ⟶ W)
      (h : ∀ {T : C} (c₁ c₂ : Σ a, β a) (g₁ : T ⟶ Z c₁.1 c₁.2) (g₂ : T ⟶ Z c₂.1 c₂.2),
        g₁ ≫ (ϖ c₁.1 c₁.2 ≫ π c₁.1) = g₂ ≫ (ϖ c₂.1 c₂.2 ≫ π c₂.1) →
          g₁ ≫ e c₁ = g₂ ≫ e c₂)
      {R : C} (a₁ a₂ : α) (u₁ : R ⟶ Y a₁) (u₂ : R ⟶ Y a₂) (hu : u₁ ≫ π a₁ = u₂ ≫ π a₂) :
      u₁ ≫ d e h a₁ = u₂ ≫ d e h a₂ := by
    refine EffectiveEpiFamily.hom_ext
      (fun b₁ ↦ pullback u₁ (ϖ a₁ b₁)) (fun b₁ ↦ pullback.fst u₁ (ϖ a₁ b₁)) _ _ fun b₁ ↦ ?_
    let f₁ := pullback.fst u₁ (ϖ a₁ b₁)
    let s₁ := pullback.snd u₁ (ϖ a₁ b₁)
    refine EffectiveEpiFamily.hom_ext
      (fun b₂ ↦ pullback (f₁ ≫ u₂) (ϖ a₂ b₂))
      (fun b₂ ↦ pullback.fst (f₁ ≫ u₂) (ϖ a₂ b₂)) _ _ fun b₂ ↦ ?_
    let f₂ := pullback.fst (f₁ ≫ u₂) (ϖ a₂ b₂)
    let s₂ := pullback.snd (f₁ ≫ u₂) (ϖ a₂ b₂)
    have eq1 : f₂ ≫ f₁ ≫ u₁ = (f₂ ≫ s₁) ≫ ϖ a₁ b₁ := by simp [f₁, s₁, pullback.condition]
    have eq2 : f₂ ≫ f₁ ≫ u₂ = s₂ ≫ ϖ a₂ b₂ := pullback.condition
    calc
      f₂ ≫ f₁ ≫ u₁ ≫ d e h a₁ = (f₂ ≫ s₁) ≫ ϖ a₁ b₁ ≫ d e h a₁ := by
        simpa [assoc] using eq1 =≫ d e h a₁
      _ = (f₂ ≫ s₁) ≫ e ⟨a₁, b₁⟩ := by simp [d]
      _ = s₂ ≫ e ⟨a₂, b₂⟩ := by
        apply h ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        calc
          (f₂ ≫ s₁) ≫ ϖ a₁ b₁ ≫ π a₁ = f₂ ≫ f₁ ≫ u₁ ≫ π a₁ := by
            simpa [assoc] using (eq1 =≫ π a₁).symm
          _ = f₂ ≫ f₁ ≫ u₂ ≫ π a₂ := by rw [hu]
          _ = s₂ ≫ ϖ a₂ b₂ ≫ π a₂ := by simpa [assoc] using eq2 =≫ π a₂
      _ = s₂ ≫ ϖ a₂ b₂ ≫ d e h a₂ := by simp [d]
      _ = f₂ ≫ f₁ ≫ u₂ ≫ d e h a₂ := by simpa [assoc] using (eq2 =≫ d e h a₂).symm
  refine ⟨⟨{
    desc := fun e h ↦ EffectiveEpiFamily.desc Y π (d e h) (hd e h)
    fac := fun e h ⟨a, b⟩ ↦ by simp [d]
    uniq := fun e h m hm ↦ by
      apply EffectiveEpiFamily.uniq Y π (d e h) (hd e h) m
      intro a
      apply EffectiveEpiFamily.uniq (Z a) (ϖ a) (fun b ↦ e ⟨a, b⟩) (he e h a) (π a ≫ m)
      intro b
      simpa [assoc] using hm ⟨a, b⟩ }⟩⟩

/-- In a category with pullbacks, the composite of a universally effective epimorphic family
`π : (a : α) → Y a ⟶ B` with universally effective epimorphic families
`ϖ a : (b : β a) → Z a b ⟶ Y a` over arbitrary index types `α` and `β a` is again a universally
effective epimorphic family. -/
instance instUniversalEffectiveEpiFamilyTransitive [HasPullbacks C] {B : C} {α : Type*}
    {Y : α → C} (π : (a : α) → Y a ⟶ B) [UniversalEffectiveEpiFamily Y π] {β : α → Type*}
    {Z : (a : α) → β a → C} (ϖ : (a : α) → (b : β a) → Z a b ⟶ Y a)
    [∀ a, UniversalEffectiveEpiFamily (Z a) (ϖ a)] :
    UniversalEffectiveEpiFamily (fun c : Σ a, β a ↦ Z c.1 c.2) (fun c ↦ ϖ c.1 c.2 ≫ π c.1) where
  effectiveEpiFamily_of_isPullback {B' g P fst snd} hp := by
    let P' : (a : α) → β a → C := fun a b ↦ P ⟨a, b⟩
    let l : (a : α) → (b : β a) → P' a b ⟶ pullback g (π a) :=
      fun a b ↦ pullback.lift (fst ⟨a, b⟩) (snd ⟨a, b⟩ ≫ ϖ a b) (by rw [(hp ⟨a, b⟩).w, assoc])
    have hl : ∀ (a : α) (b : β a), l a b ≫ pullback.fst g (π a) = fst ⟨a, b⟩ :=
      fun a b ↦ pullback.lift_fst _ _ _
    have hp_left : ∀ (a : α) (b : β a),
        IsPullback (l a b) (snd ⟨a, b⟩) (pullback.snd g (π a)) (ϖ a b) :=
      fun a b ↦ IsPullback.of_right (by simpa only [hl a b] using hp ⟨a, b⟩)
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback g (π a))
    have : ∀ a : α, UniversalEffectiveEpiFamily (P' a) (l a) :=
      fun a ↦ UniversalEffectiveEpiFamily.of_isPullback (hp_left a)
    have hcomp : EffectiveEpiFamily (fun c : Σ a, β a ↦ P' c.1 c.2)
        (fun c ↦ l c.1 c.2 ≫ pullback.fst g (π c.1)) :=
      UniversalEffectiveEpiFamily.transitive (fun a ↦ pullback.fst g (π a)) l
    simpa only [P', hl] using hcomp

/-- If `C` has pullbacks and every finite effective epimorphic family in `C` is universally
effective, then `C` is `Precoherent`. -/
theorem precoherent_of_forall_finite_universalEffectiveEpiFamily (C : Type u) [Category.{v} C]
    [HasPullbacks C]
    (h : ∀ {B : C} (α : Type) [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B),
      EffectiveEpiFamily X π → UniversalEffectiveEpiFamily X π) :
    Precoherent C where
  pullback {B₁ B₂} f α _ X₁ π₁ hπ₁ := by
    have := h α X₁ π₁ hπ₁
    exact ⟨α, inferInstance, fun a ↦ pullback f (π₁ a), fun a ↦ pullback.fst f (π₁ a),
      inferInstance, id, fun a ↦ pullback.snd f (π₁ a), fun a ↦ pullback.condition.symm⟩

end Families

namespace Types

/-- In `Type u`, a family of morphisms `π : (a : α) → X a ⟶ B` is a universally effective
epimorphic family if and only if it is jointly surjective. -/
theorem universalEffectiveEpiFamily_iff {α : Type w} {B : Type u} (X : α → Type u)
    (π : (a : α) → X a ⟶ B) :
    UniversalEffectiveEpiFamily X π ↔ ∀ b, ∃ a x, π a x = b := by
  refine ⟨fun _ ↦ (Types.effectiveEpiFamily_iff X π).mp inferInstance, fun hπ ↦ ?_⟩
  rw [universalEffectiveEpiFamily_iff_forall_pullback_fst]
  intro B' g
  rw [Types.effectiveEpiFamily_iff]
  intro b'
  obtain ⟨a, x, hx⟩ := hπ (g b')
  obtain ⟨p, hp₁, _⟩ := _root_.CategoryTheory.Limits.Types.exists_of_isPullback
    (IsPullback.of_hasPullback g (π a)) b' x hx.symm
  exact ⟨a, p, hp₁⟩

/-- In `Type u`, a morphism `f : X ⟶ Y` is a universally effective epimorphism if and only if its
underlying function is surjective. -/
theorem universalEffectiveEpi_iff_surjective {X Y : Type u} (f : X ⟶ Y) :
    UniversalEffectiveEpi f ↔ Function.Surjective f := by
  rw [universalEffectiveEpi_iff_universalEffectiveEpiFamily,
    Types.universalEffectiveEpiFamily_iff]
  simp [Function.Surjective]

end Types

section SeparationWitness

private inductive SepObj : Type
  | o0 | o1 | o2 | o3

private instance instNontrivialSepObj : Nontrivial SepObj := ⟨⟨.o0, .o1, nofun⟩⟩

private inductive SepHom : SepObj → SepObj → Type
  | id (X : SepObj) : SepHom X X
  | z1 : SepHom .o0 .o1
  | z2 : SepHom .o0 .o2
  | z3 : SepHom .o0 .o3
  | g1 : SepHom .o1 .o3
  | g2 : SepHom .o1 .o3
  | sigma : SepHom .o2 .o2
  | f : SepHom .o2 .o3

private def SepHom.comp : {X Y Z : SepObj} → SepHom X Y → SepHom Y Z → SepHom X Z
  | _, _, _, .id _, h => h
  | _, _, _, h, .id _ => h
  | .o0, .o1, .o3, .z1, .g1 => .z3
  | .o0, .o1, .o3, .z1, .g2 => .z3
  | .o0, .o2, .o2, .z2, .sigma => .z2
  | .o0, .o2, .o3, .z2, .f => .z3
  | .o2, .o2, .o2, .sigma, .sigma => .id .o2
  | .o2, .o2, .o3, .sigma, .f => .f

private instance instSmallCategorySepObj : SmallCategory SepObj where
  Hom := SepHom
  id := SepHom.id
  comp := SepHom.comp
  id_comp {X Y} h := by cases h <;> rfl
  comp_id {X Y} h := by cases h <;> rfl
  assoc {W X Y Z} a b c := by cases a <;> cases b <;> cases c <;> rfl

private noncomputable def sepRegEpi :
    @RegularEpi SepObj _ SepObj.o2 SepObj.o3 SepHom.f where
  W := .o2
  left := .id .o2
  right := .sigma
  w := rfl
  isColimit := Cofork.IsColimit.mk _
    (fun s ↦ match s.pt, s.π, s.condition with
      | .o2, .id _, h => nomatch h
      | .o2, .sigma, h => nomatch h
      | .o3, .f, _ => .id .o3)
    (fun s ↦ match s.pt, s.π, s.condition with
      | .o2, .id _, h => nomatch h
      | .o2, .sigma, h => nomatch h
      | .o3, .f, _ => rfl)
    (fun s m _ ↦ match s.pt, s.π, s.condition, m with
      | .o2, .id _, h, _ => nomatch h
      | .o2, .sigma, h, _ => nomatch h
      | .o3, .f, _, .id _ => rfl)

private theorem sep_isPullback :
    @IsPullback SepObj _ SepObj.o0 SepObj.o1 SepObj.o2 SepObj.o3
      SepHom.z1 SepHom.z2 SepHom.g1 SepHom.f := by
  refine IsPullback.mk' rfl (fun {T} φ φ' _ _ ↦ ?_) (fun {T} a b _ ↦ ?_)
  · cases T
    · cases φ; cases φ'; rfl
    · cases φ
    · cases φ
    · cases φ
  · cases T with
    | o0 =>
      cases a; cases b
      exact ⟨𝟙 SepObj.o0, rfl, rfl⟩
    | o1 => cases b
    | o2 => cases a
    | o3 => cases a

private theorem sep_not_epi_fst : ¬ @Epi SepObj _ SepObj.o0 SepObj.o1 SepHom.z1 := by
  intro h
  have heq : (SepHom.g1 : (SepObj.o1 : SepObj) ⟶ .o3) = SepHom.g2 :=
    h.left_cancellation (SepHom.g1 : (SepObj.o1 : SepObj) ⟶ .o3) SepHom.g2 rfl
  cases heq

/-- **Sharp Separation Witness.** There exists a `[Nontrivial]` small category `C`, morphisms
`f : X ⟶ Y` and `g : Z ⟶ Y`, and a pullback square `IsPullback fst snd g f` such that `f` is a
regular epimorphism (hence an effective epimorphism), while `fst` is not even an epimorphism (so
`¬ EffectiveEpi fst` and `¬ UniversalEffectiveEpi f`). -/
theorem exists_isRegularEpi_not_universalEffectiveEpi :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (P Z X Y : C)
      (fst : P ⟶ Z) (snd : P ⟶ X) (g : Z ⟶ Y) (f : X ⟶ Y),
      IsRegularEpi f ∧ EffectiveEpi f ∧ IsPullback fst snd g f ∧
        ¬ Epi fst ∧ ¬ EffectiveEpi fst ∧ ¬ UniversalEffectiveEpi f := by
  let pMap : (SepObj.o2 : SepObj) ⟶ .o3 := SepHom.f
  let qMap : (SepObj.o1 : SepObj) ⟶ .o3 := SepHom.g1
  let fstMap : (SepObj.o0 : SepObj) ⟶ .o1 := SepHom.z1
  let sndMap : (SepObj.o0 : SepObj) ⟶ .o2 := SepHom.z2
  have hreg : IsRegularEpi pMap := ⟨⟨sepRegEpi⟩⟩
  refine ⟨SepObj, inferInstance, inferInstance, .o0, .o1, .o2, .o3, fstMap, sndMap, qMap, pMap,
    hreg, inferInstance, sep_isPullback, sep_not_epi_fst,
    fun _ ↦ sep_not_epi_fst inferInstance,
    fun _ ↦ sep_not_epi_fst
      (by have := IsPullback.effectiveEpi_fst sep_isPullback; infer_instance)⟩

/-- Positive `[Nontrivial]` non-isomorphism witness for `UniversalEffectiveEpi` in `Type`: the
2-to-1 surjection `Fin 3 ⟶ Bool` sending `0 ↦ true` and `1, 2 ↦ false` is a universally effective
epimorphism that is not an isomorphism. -/
theorem exists_nontrivial_universalEffectiveEpi :
    ∃ (X Y : Type) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso f ∧ UniversalEffectiveEpi f := by
  let f : Fin 3 ⟶ Bool := TypeCat.ofHom fun x ↦ x.val == 0
  refine ⟨Fin 3, Bool, f, inferInstance, inferInstance, ?_, ?_⟩
  · intro hf
    have hbij : Function.Bijective f := (isIso_iff_bijective f).mp hf
    have h12 : (1 : Fin 3) = 2 := hbij.1 rfl
    exact absurd (congrArg Fin.val h12) (by decide)
  · rw [Types.universalEffectiveEpi_iff_surjective]
    rintro (_ | _)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- Negative `[Nontrivial]` witness for `UniversalEffectiveEpi` in `Type`: the non-surjective map
`Bool ⟶ Fin 3` sending `true ↦ 0` and `false ↦ 1` is not a universally effective epimorphism. -/
theorem exists_not_universalEffectiveEpi :
    ∃ (X Y : Type) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ UniversalEffectiveEpi f := by
  let f : Bool ⟶ Fin 3 := TypeCat.ofHom fun b ↦ if b then 0 else 1
  refine ⟨Bool, Fin 3, f, inferInstance, inferInstance, ?_⟩
  rw [Types.universalEffectiveEpi_iff_surjective]
  intro hsurj
  obtain ⟨b, hb⟩ := hsurj 2
  cases b <;> exact absurd (congrArg Fin.val hb) (by decide)

end SeparationWitness

end CategoryTheory

end PaperLib
