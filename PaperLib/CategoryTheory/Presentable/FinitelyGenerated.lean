/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Subobject.Basic

import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Directed
import PaperLib.CategoryTheory.Presentable.Presheaf
import PaperLib.CategoryTheory.Presentable.WellCopowered

/-!
# Finitely Generated Objects and Filtered Colimits of Regular Monomorphisms

This module develops the theory of finitely generated objects and filtered colimits of regular
monomorphisms in locally finitely presentable categories following Adámek and Rosický, proved
unconditionally under standard Lean axioms:

1. **Finitely generated objects**: objects `X : C` whose covariant hom-functor
   `coyoneda.obj (op X)` preserves small filtered colimits of diagrams of monomorphisms. Every
   finitely presentable object is finitely generated, and finitely generated objects are closed
   under isomorphism.
2. **Extremal quotients and subobject colimits**: in any locally finitely presentable category
   `C`, filtered colimits of monomorphisms have monomorphic coprojections and monomorphic
   mediating morphisms into monomorphic cocones; finitely generated objects are closed under
   extremal quotients and coincide with extremal quotients of finitely presentable objects; and
   every object `X : C` is the filtered colimit of its directed poset of finitely generated
   subobjects.
3. **Filtered colimits of regular monomorphisms**: in any locally finitely presentable category
   `C`, filtered colimits of regular monomorphisms have regular monomorphic colimit coprojections,
   and mediating morphisms into cocones of regular monomorphisms are regular monomorphisms.
4. **Concrete witnesses in `Type u`**: `Type u` is locally finitely presentable, `X : Type u` is
   finitely generated if and only if `Finite X`, `ULift.{u} (Fin n)` is finitely generated, and
   `ULift.{u} ℕ` is not finitely generated.

## Main definitions

* `PaperLib.CategoryTheory.IsFinitelyGenerated`: objects whose covariant hom-functor preserves
  small filtered colimits of monomorphisms.
* `PaperLib.CategoryTheory.finitelyGeneratedSubobjectDiagram`,
  `PaperLib.CategoryTheory.finitelyGeneratedSubobjectCocone`,
  `PaperLib.CategoryTheory.isColimitFinitelyGeneratedSubobjectCocone`: canonical filtered diagram
  and colimit cocone of finitely generated subobjects of an object.

## Main results

* `PaperLib.CategoryTheory.IsFinitelyGenerated.ofJointlySurjectiveAndInjective`,
  `PaperLib.CategoryTheory.IsFinitelyGenerated.exists_hom_of_isColimit`,
  `PaperLib.CategoryTheory.IsFinitelyGenerated.exists_eq_of_isColimit`,
  `PaperLib.CategoryTheory.isFinitelyGenerated_of_iso`,
  `PaperLib.CategoryTheory.isFinitelyGenerated_iff_of_iso`,
  `PaperLib.CategoryTheory.instIsFinitelyGeneratedOfIsFinitelyPresentable`: factorization, local
  injectivity, isomorphism invariance, and inclusion of finitely presentable objects.
* `PaperLib.CategoryTheory.mono_iota_of_isFiltered_mono`,
  `PaperLib.CategoryTheory.mono_desc_of_isColimit`,
  `PaperLib.CategoryTheory.isFinitelyGenerated_of_extremalEpi`,
  `PaperLib.CategoryTheory.isFinitelyGenerated_iff_exists_extremalEpi`: monomorphic filtered
  colimit legs and mediating maps, closure under extremal epimorphisms, and characterization as
  extremal quotients of finitely presentable objects.
* `PaperLib.CategoryTheory.instIsFilteredFinitelyGeneratedSubobject`,
  `PaperLib.CategoryTheory.exists_isColimit_finitelyGenerated_subobjects`: directedness and colimit
  presentation of every object by its finitely generated subobjects.
* `PaperLib.CategoryTheory.isRegularMono_iota_of_isColimit`,
  `PaperLib.CategoryTheory.isRegularMono_desc_of_isColimit`: stability of regular monomorphisms
  under filtered colimits.
* `PaperLib.CategoryTheory.isLocallyFinitelyPresentable_type`,
  `PaperLib.CategoryTheory.finite_iff_isFinitelyGenerated_type`,
  `PaperLib.CategoryTheory.isFinitelyGenerated_ulift_fin`,
  `PaperLib.CategoryTheory.not_isFinitelyGenerated_ulift_nat`: concrete witnesses in `Type u`.

## References

* J. Adámek and J. Rosický, *Locally presentable and accessible categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press (1994),
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2, MR1294136.
* P. Gabriel and F. Ulmer, *Lokal präsentierbare Kategorien*, Lecture Notes in Mathematics 221,
  Springer-Verlag, Berlin (1971), doi:10.1007/bfb0059396.
* M. Makkai and A. M. Pitts, *Some Results on Locally Finitely Presentable Categories*,
  Transactions of the American Mathematical Society 299(2) (1987), 473–496,
  doi:10.1090/s0002-9947-1987-0869216-2.
* Luca Reggio, *On implicit operations and balanced categories*, arXiv:2609.15626 (2026) (source
  licensed under CC BY 4.0).

## Tags

locally finitely presentable, finitely generated object, extremal epimorphism, regular monomorphism,
filtered colimit
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace PaperLib.CategoryTheory

section FinitelyGenerated

/-- An object `X` of a category `C` is finitely generated (relative to universe `w`) if
`Hom_C(X, -)` preserves colimits of `w`-small filtered diagrams whose transition morphisms are
monomorphisms. -/
class IsFinitelyGenerated {C : Type u} [Category.{v} C] (X : C) : Prop where
  /-- `Hom_C(X, -)` preserves colimits of `w`-small filtered diagrams of monomorphisms. -/
  preservesColimit :
    ∀ {J : Type w} [SmallCategory J] [IsFiltered J] (D : J ⥤ C)
      [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)],
      PreservesColimit D (coyoneda.obj (op X))

/-- Sufficient criterion to establish `IsFinitelyGenerated.{w} X` from joint surjectivity and
local injectivity on `w`-small filtered diagrams of monomorphisms. -/
lemma IsFinitelyGenerated.ofJointlySurjectiveAndInjective {C : Type u} [Category.{v} C] {X : C}
    (hsurj :
      ∀ {J : Type w} [SmallCategory J] [IsFiltered J] (D : J ⥤ C)
        [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)] {c : Cocone D} (_ : IsColimit c)
        (f : X ⟶ c.pt),
        ∃ (j : J) (p : X ⟶ D.obj j), p ≫ c.ι.app j = f)
    (hinj :
      ∀ {J : Type w} [SmallCategory J] [IsFiltered J] (D : J ⥤ C)
        [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)] {c : Cocone D} (_ : IsColimit c)
        {j : J} (f g : X ⟶ D.obj j),
        f ≫ c.ι.app j = g ≫ c.ι.app j →
          ∃ (k : J) (u : j ⟶ k), f ≫ D.map u = g ≫ D.map u) :
    IsFinitelyGenerated.{w} X where
  preservesColimit D _ :=
    ⟨fun {c} hc ↦
      ⟨Types.FilteredColimit.isColimitOf' _ ((coyoneda.obj (op X)).mapCocone c)
        (fun f ↦ let ⟨j, p, hp⟩ := hsurj D hc f; ⟨j, p, hp.symm⟩)
        (fun _ f g h ↦ hinj D hc f g h)⟩⟩

/-- Any morphism from a finitely generated object `X` into a filtered colimit of monomorphisms
factors through some stage of the diagram. -/
lemma IsFinitelyGenerated.exists_hom_of_isColimit {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C}
    [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)] {c : Cocone D} (hc : IsColimit c)
    {X : C} [IsFinitelyGenerated.{w} X] (f : X ⟶ c.pt) :
    ∃ (j : J) (p : X ⟶ D.obj j), p ≫ c.ι.app j = f := by
  have : PreservesColimit D (coyoneda.obj (op X)) := IsFinitelyGenerated.preservesColimit D
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (coyoneda.obj (op X)) hc) f

/-- Two morphisms from a finitely generated object `X` into stages of a filtered diagram of
monomorphisms that become equal in the colimit are already equal at some later stage. -/
lemma IsFinitelyGenerated.exists_eq_of_isColimit {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C}
    [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)] {c : Cocone D} (hc : IsColimit c)
    {X : C} [IsFinitelyGenerated.{w} X] {i j : J} (f : X ⟶ D.obj i) (g : X ⟶ D.obj j)
    (h : f ≫ c.ι.app i = g ≫ c.ι.app j) :
    ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), f ≫ D.map u = g ≫ D.map v := by
  have : PreservesColimit D (coyoneda.obj (op X)) := IsFinitelyGenerated.preservesColimit D
  exact (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (coyoneda.obj (op X)) hc)).mp h

/-- Finitely generated objects are closed under isomorphism. -/
lemma isFinitelyGenerated_of_iso {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y)
    [IsFinitelyGenerated.{w} X] :
    IsFinitelyGenerated.{w} Y where
  preservesColimit D _ := by
    have : PreservesColimit D (coyoneda.obj (op X)) := IsFinitelyGenerated.preservesColimit D
    exact preservesColimit_of_natIso D (coyoneda.mapIso e.symm.op)

/-- Isomorphic objects are simultaneously finitely generated. -/
lemma isFinitelyGenerated_iff_of_iso {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y) :
    IsFinitelyGenerated.{w} X ↔ IsFinitelyGenerated.{w} Y :=
  ⟨fun _ ↦ isFinitelyGenerated_of_iso e, fun _ ↦ isFinitelyGenerated_of_iso e.symm⟩

/-- Every finitely presentable object is finitely generated. -/
instance instIsFinitelyGeneratedOfIsFinitelyPresentable {C : Type u} [Category.{v} C]
    (X : C) [IsFinitelyPresentable.{w} X] : IsFinitelyGenerated.{w} X where
  preservesColimit _ _ := inferInstance

private lemma exists_single_eq_of_isColimit {C : Type u} [Category.{v} C]
    {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C} {c : Cocone D}
    (hc : IsColimit c) {G : C} [IsFinitelyPresentable.{w} G] {i : J}
    (f g : G ⟶ D.obj i) (h : f ≫ c.ι.app i = g ≫ c.ι.app i) :
    ∃ (m : J) (w : i ⟶ m), f ≫ D.map w = g ≫ D.map w := by
  obtain ⟨k, w₁, w₂, hw⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc f g h
  refine ⟨IsFiltered.coeq w₁ w₂, w₁ ≫ IsFiltered.coeqHom w₁ w₂, ?_⟩
  calc
    f ≫ D.map (w₁ ≫ IsFiltered.coeqHom w₁ w₂)
      = (f ≫ D.map w₁) ≫ D.map (IsFiltered.coeqHom w₁ w₂) := by rw [D.map_comp, Category.assoc]
    _ = (g ≫ D.map w₂) ≫ D.map (IsFiltered.coeqHom w₁ w₂) := by rw [hw]
    _ = g ≫ D.map (w₂ ≫ IsFiltered.coeqHom w₁ w₂) := by rw [D.map_comp, Category.assoc]
    _ = g ≫ D.map (w₁ ≫ IsFiltered.coeqHom w₁ w₂) := by rw [IsFiltered.coeq_condition]

/-- In a locally finitely presentable category, the colimit coprojections of a filtered diagram
of monomorphisms are monomorphisms. -/
lemma mono_iota_of_isFiltered_mono {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ C) [∀ {i j : J} (f : i ⟶ j), Mono (D.map f)] {c : Cocone D} (hc : IsColimit c)
    (j₀ : J) :
    Mono (c.ι.app j₀) := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨P, _, hP_gen, hP_fp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
      inferInstance
  rw [hP_gen.isSeparating.mono_iff]
  intro G hG u v huv
  have : IsFinitelyPresentable.{v} G := hP_fp G hG
  obtain ⟨m, w, hcomp⟩ := exists_single_eq_of_isColimit hc u v huv
  exact (cancel_mono (D.map w)).1 hcomp

/-- In a locally finitely presentable category, the mediating morphism out of a filtered colimit
into a cocone whose legs are monomorphisms is itself a monomorphism. -/
theorem mono_desc_of_isColimit {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ C) {c : Cocone D} (hc : IsColimit c) (s : Cocone D) [∀ j : J, Mono (s.ι.app j)] :
    Mono (hc.desc s) := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨P, _, hP_gen, hP_fp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
      inferInstance
  let m : c.pt ⟶ s.pt := hc.desc s
  change Mono m
  rw [hP_gen.isSeparating.mono_iff]
  intro G hG u v huv
  have : IsFinitelyPresentable.{v} G := hP_fp G hG
  obtain ⟨j₁, u₁, hu₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc u
  obtain ⟨j₂, v₂, hv₂⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc v
  let k : J := IsFiltered.max j₁ j₂
  let u' : G ⟶ D.obj k := u₁ ≫ D.map (IsFiltered.leftToMax j₁ j₂)
  let v' : G ⟶ D.obj k := v₂ ≫ D.map (IsFiltered.rightToMax j₁ j₂)
  have hu_m : u ≫ m = u' ≫ s.ι.app k := by
    calc
      u ≫ m = (u₁ ≫ c.ι.app j₁) ≫ m := by rw [hu₁]
      _ = u₁ ≫ s.ι.app j₁ := by rw [Category.assoc, hc.fac]
      _ = u' ≫ s.ι.app k := by dsimp [u']; rw [Category.assoc, s.w]
  have hv_m : v ≫ m = v' ≫ s.ι.app k := by
    calc
      v ≫ m = (v₂ ≫ c.ι.app j₂) ≫ m := by rw [hv₂]
      _ = v₂ ≫ s.ι.app j₂ := by rw [Category.assoc, hc.fac]
      _ = v' ≫ s.ι.app k := by dsimp [v']; rw [Category.assoc, s.w]
  have hu'v' : u' = v' := (cancel_mono (s.ι.app k)).1 (by rw [← hu_m, ← hv_m, huv])
  calc
    u = u₁ ≫ c.ι.app j₁ := hu₁.symm
    _ = u' ≫ c.ι.app k := by dsimp [u']; rw [Category.assoc, c.w]
    _ = v' ≫ c.ι.app k := by rw [hu'v']
    _ = v₂ ≫ c.ι.app j₂ := by dsimp [v']; rw [Category.assoc, c.w]
    _ = v := hv₂

/-- In a locally finitely presentable category, finitely generated objects are closed under
extremal quotients. -/
theorem isFinitelyGenerated_of_extremalEpi {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {X Y : C} (e : X ⟶ Y) [ExtremalEpi e]
    [IsFinitelyGenerated.{v} X] :
    IsFinitelyGenerated.{v} Y := by
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  have : StrongEpi e := (extremalEpi_iff_strongEpi_of_hasPullbacks e).1 inferInstance
  refine IsFinitelyGenerated.ofJointlySurjectiveAndInjective
    (fun {J _ _} D _ {c} hc f ↦ ?_) (fun {J _ _} D _ {c} hc {j} f g h ↦ ?_)
  · obtain ⟨j, p, hp⟩ := IsFinitelyGenerated.exists_hom_of_isColimit hc (e ≫ f)
    have : Mono (c.ι.app j) := mono_iota_of_isFiltered_mono D hc j
    have hsq : CommSq p e (c.ι.app j) f := ⟨hp⟩
    exact ⟨j, hsq.lift, CommSq.fac_right hsq⟩
  · have : Mono (c.ι.app j) := mono_iota_of_isFiltered_mono D hc j
    exact ⟨j, 𝟙 j, by simpa using (cancel_mono (c.ι.app j)).1 h⟩

section ImageFactorization

private lemma wellPowered_of_lfp (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] : WellPowered.{v} C := by
  have : IsLocallyPresentable.{v} C :=
    ⟨⟨Cardinal.aleph0.{v}, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  exact wellPowered_of_isLocallyPresentable C

private noncomputable def imageSubobject {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) : Subobject X :=
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  Subobject.sInf.{v, v, u} { S : Subobject X | S.Factors f }

private lemma imageSubobject_factors {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) :
    (imageSubobject f).Factors f := by
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  let s : Set (Subobject X) := { S : Subobject X | S.Factors f }
  have hCone : ∀ j : equivShrink.{v} (Subobject X) '' s,
      ((equivShrink.{v} (Subobject X)).symm j).Factors f := by
    rintro ⟨_, Q, hQ, rfl⟩
    simpa [Equiv.symm_apply_apply, s] using hQ
  let cone : Cone (Subobject.wideCospan.{v, v, u} s) :=
    WidePullbackShape.mkCone f
      (fun j ↦ ((equivShrink.{v} (Subobject X)).symm j).factorThru f (hCone j))
      (fun j ↦ Subobject.factorThru_arrow _ _ (hCone j))
  dsimp [imageSubobject, Subobject.sInf]
  rw [Subobject.mk_factors_iff]
  refine ⟨limit.lift (Subobject.wideCospan.{v, v, u} s) cone, ?_⟩
  change limit.lift (Subobject.wideCospan.{v, v, u} s) cone ≫
    limit.π (Subobject.wideCospan.{v, v, u} s) none = f
  rw [limit.lift_π]
  rfl

private noncomputable def factorThruImageSubobject {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) :
    A ⟶ (imageSubobject f : C) :=
  (imageSubobject f).factorThru f (imageSubobject_factors f)

@[reassoc (attr := simp)]
private lemma factorThruImageSubobject_arrow {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) :
    factorThruImageSubobject f ≫ (imageSubobject f).arrow = f :=
  (imageSubobject f).factorThru_arrow f (imageSubobject_factors f)

private lemma imageSubobject_le_of_factors {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) {S : Subobject X}
    (hS : S.Factors f) :
    imageSubobject f ≤ S := by
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  exact Subobject.sInf_le.{v, v, u} { T : Subobject X | T.Factors f } S hS

private lemma extremalEpi_factorThruImageSubobject {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A X : C} (f : A ⟶ X) :
    ExtremalEpi (factorThruImageSubobject f) := by
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
  let P₀ : Subobject X := imageSubobject f
  refine ExtremalEpi.mk_of_hasEqualizers (factorThruImageSubobject f) fun {Z} p i hpi _ ↦ ?_
  have hT_factors : (Subobject.mk (i ≫ P₀.arrow)).Factors f := by
    rw [Subobject.mk_factors_iff]
    exact ⟨p, by simp [P₀, ← Category.assoc, hpi]⟩
  have hle₁ : P₀ ≤ Subobject.mk (i ≫ P₀.arrow) := imageSubobject_le_of_factors f hT_factors
  have hle₂ : Subobject.mk (i ≫ P₀.arrow) ≤ P₀ :=
    Subobject.le_of_comm ((Subobject.underlyingIso (i ≫ P₀.arrow)).hom ≫ i) (by simp)
  have heq : Subobject.mk (i ≫ P₀.arrow) = Subobject.mk P₀.arrow :=
    le_antisymm (by simpa [Subobject.mk_arrow] using hle₂)
      (by simpa [Subobject.mk_arrow] using hle₁)
  let iso : Z ≅ (P₀ : C) := Subobject.isoOfMkEqMk (i ≫ P₀.arrow) P₀.arrow heq
  have hi_eq : i = iso.hom := by
    rw [← cancel_mono P₀.arrow]
    exact (Subobject.ofMkLEMk_comp heq.le).symm
  rw [hi_eq]
  infer_instance

end ImageFactorization

/-- In a locally finitely presentable category, an object is finitely generated if and only if it
is an extremal quotient of a finitely presentable object. -/
theorem isFinitelyGenerated_iff_exists_extremalEpi {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] (X : C) :
    IsFinitelyGenerated.{v} X ↔
      ∃ (P : C) (e : P ⟶ X), IsFinitelyPresentable.{v} P ∧ ExtremalEpi e := by
  constructor
  · intro _
    -- Step 1: Express `X` as a directed colimit of finitely presentable objects `p.diag.obj j`.
    let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
    have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
    have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
    obtain ⟨P₀, _, hP_gen, hP_fp⟩ :=
      (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
        inferInstance
    obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable C
        Cardinal.aleph0.{v}).exists_colimitsOfShape X
    obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ Cardinal.aleph0.{v}
    let p : (isCardinalPresentable C Cardinal.aleph0.{v}).ColimitOfShape J X := p₀.reindex F
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{v}
    -- Step 2: Factor each coprojection through its image subobject `S j` and verify `X ≅ colim S`.
    let S (j : J) : Subobject X := imageSubobject (p.ι.app j)
    have hS_mono {j k : J} (u : j ⟶ k) : S j ≤ S k :=
      imageSubobject_le_of_factors (p.ι.app j)
        (p.w u ▸ Subobject.factors_of_factors_right (p.diag.map u)
          (imageSubobject_factors (p.ι.app k)))
    let D' : J ⥤ C :=
      { obj j := (S j : C)
        map u := Subobject.ofLE (S _) (S _) (hS_mono u)
        map_id j := Subobject.ofLE_refl _
        map_comp u w := (cancel_mono (S _).arrow).1 (by simp) }
    have hD'_mono {j k : J} (u : j ⟶ k) : Mono (D'.map u) := by
      dsimp [D']; infer_instance
    let c' : Cocone D' :=
      { pt := X
        ι :=
          { app j := (S j).arrow
            naturality {j k} u := by dsimp [D']; simp } }
    have hc' : IsColimit c' := by
      have : HasColimitsOfShape J C :=
        HasCardinalFilteredColimits.hasColimitsOfShape C Cardinal.aleph0.{v} J
      let φ : colimit D' ⟶ X := colimit.desc D' c'
      have hc'_mono (j : J) : Mono (c'.ι.app j) := by dsimp [c']; infer_instance
      have : Mono φ := mono_desc_of_isColimit D' (colimit.isColimit D') c'
      have hIso_φ : IsIso φ := by
        refine hP_gen.isIso_of_mono φ fun G hG h ↦ ?_
        have : IsFinitelyPresentable.{v} G := hP_fp G hG
        obtain ⟨j, h₁, hh₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit p.isColimit h
        let f₀ : G ⟶ D'.obj j := h₁ ≫ factorThruImageSubobject (p.ι.app j)
        refine ⟨f₀ ≫ colimit.ι D' j, ?_⟩
        change (f₀ ≫ colimit.ι D' j) ≫ colimit.desc D' c' = h
        rw [Category.assoc, colimit.ι_desc]
        dsimp [f₀, c']
        rw [Category.assoc, factorThruImageSubobject_arrow]
        exact hh₁
      exact IsColimit.ofIsoColimit (colimit.isColimit D')
        (Cocone.ext (asIso φ) fun j ↦ colimit.ι_desc c' j)
    -- Step 3: Factor `𝟙 X` through some `S j₀`, forcing `(S j₀).arrow` to be an isomorphism.
    obtain ⟨j₀, s, hs⟩ := IsFinitelyGenerated.exists_hom_of_isColimit hc' (𝟙 X)
    have : IsIso (S j₀).arrow := by
      have : IsSplitEpi (S j₀).arrow := ⟨⟨s, hs⟩⟩
      exact isIso_of_mono_of_isSplitEpi (S j₀).arrow
    have : IsFinitelyPresentable.{v} (p.diag.obj j₀) :=
      (isCardinalPresentable_iff _ _).1 (p.prop_diag_obj j₀)
    let e₀ := factorThruImageSubobject (p.ι.app j₀)
    have : ExtremalEpi e₀ := extremalEpi_factorThruImageSubobject (p.ι.app j₀)
    have : StrongEpi e₀ := (extremalEpi_iff_strongEpi_of_hasPullbacks e₀).1 inferInstance
    have : StrongEpi (S j₀).arrow := strongEpi_of_isIso (S j₀).arrow
    exact ⟨p.diag.obj j₀, e₀ ≫ (S j₀).arrow, inferInstance,
      (extremalEpi_iff_strongEpi_of_hasPullbacks (e₀ ≫ (S j₀).arrow)).2
        (strongEpi_comp e₀ (S j₀).arrow)⟩
  · rintro ⟨P, e, hP, he⟩
    have : IsFinitelyGenerated.{v} P := @instIsFinitelyGeneratedOfIsFinitelyPresentable C _ P hP
    exact isFinitelyGenerated_of_extremalEpi e

/-- The diagram of finitely generated subobjects of `X : C`, indexed by the subtype
`{ S : Subobject X // IsFinitelyGenerated.{v} (S : C) }`. -/
@[expose]
noncomputable def finitelyGeneratedSubobjectDiagram {C : Type u} [Category.{v} C] (X : C) :
    { S : Subobject X // IsFinitelyGenerated.{v} (S : C) } ⥤ C where
  obj S := (S.val : C)
  map h := Subobject.ofLE _ _ (leOfHom h)
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (cancel_mono (Subobject.arrow _)).1 (by simp)

/-- Object evaluation of `finitelyGeneratedSubobjectDiagram X`. -/
@[simp]
lemma finitelyGeneratedSubobjectDiagram_obj {C : Type u} [Category.{v} C] (X : C)
    (S : { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }) :
    (finitelyGeneratedSubobjectDiagram X).obj S = (S.val : C) :=
  rfl

/-- Morphism action of `finitelyGeneratedSubobjectDiagram X`. -/
@[simp]
lemma finitelyGeneratedSubobjectDiagram_map {C : Type u} [Category.{v} C] (X : C)
    {S₁ S₂ : { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }} (h : S₁ ⟶ S₂) :
    (finitelyGeneratedSubobjectDiagram X).map h = Subobject.ofLE _ _ (leOfHom h) :=
  rfl

/-- The canonical cocone on `finitelyGeneratedSubobjectDiagram X` with nadir `X`. -/
@[expose]
noncomputable def finitelyGeneratedSubobjectCocone {C : Type u} [Category.{v} C] (X : C) :
    Cocone (finitelyGeneratedSubobjectDiagram X) where
  pt := X
  ι :=
    { app S := S.val.arrow
      naturality _ _ _ := by simp }

/-- Nadir point of `finitelyGeneratedSubobjectCocone X`. -/
@[simp]
lemma finitelyGeneratedSubobjectCocone_pt {C : Type u} [Category.{v} C] (X : C) :
    (finitelyGeneratedSubobjectCocone X).pt = X :=
  rfl

/-- Coprojection leg of `finitelyGeneratedSubobjectCocone X` at `S`. -/
@[simp]
lemma finitelyGeneratedSubobjectCocone_iota_app {C : Type u} [Category.{v} C] (X : C)
    (S : { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }) :
    (finitelyGeneratedSubobjectCocone X).ι.app S = S.val.arrow :=
  rfl

/-- In a locally finitely presentable category, the poset of finitely generated subobjects of any
object `X` is filtered (directed). -/
instance instIsFilteredFinitelyGeneratedSubobject {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] (X : C) :
    IsFiltered { S : Subobject X // IsFinitelyGenerated.{v} (S : C) } where
  nonempty := by
    let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
    obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable C
        Cardinal.aleph0.{v}).exists_colimitsOfShape X
    have : IsFiltered J₀ := isFiltered_of_isCardinalFiltered J₀ Cardinal.aleph0.{v}
    let j₀ : J₀ := IsFiltered.nonempty.some
    have hfp : IsFinitelyPresentable.{v} (p₀.diag.obj j₀) :=
      (isCardinalPresentable_iff _ _).1 (p₀.prop_diag_obj j₀)
    have : IsFinitelyGenerated.{v} (p₀.diag.obj j₀) :=
      @instIsFinitelyGeneratedOfIsFinitelyPresentable C _ (p₀.diag.obj j₀) hfp
    have : ExtremalEpi (factorThruImageSubobject (p₀.ι.app j₀)) :=
      extremalEpi_factorThruImageSubobject (p₀.ι.app j₀)
    exact ⟨⟨imageSubobject (p₀.ι.app j₀),
      isFinitelyGenerated_of_extremalEpi (factorThruImageSubobject (p₀.ι.app j₀))⟩⟩
  toIsFilteredOrEmpty := by
    have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
    have : IsDirectedOrder { S : Subobject X // IsFinitelyGenerated.{v} (S : C) } :=
      ⟨fun S₁ S₂ ↦ by
        obtain ⟨P₁, e₁, hP₁, _⟩ :=
            (isFinitelyGenerated_iff_exists_extremalEpi (S₁.val : C)).1 S₁.property
        obtain ⟨P₂, e₂, hP₂, _⟩ :=
            (isFinitelyGenerated_iff_exists_extremalEpi (S₂.val : C)).1 S₂.property
        let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
        have hfp : IsFinitelyPresentable.{v} (P₁ ⨿ P₂) := by
          have _ (k : Discrete WalkingPair) :
              IsCardinalPresentable
                ((Discrete.functor fun j ↦
                    WalkingPair.casesOn (motive := fun _ ↦ C) j P₁ P₂).obj k)
                Cardinal.aleph0.{v} := by
            rcases k with ⟨_ | _⟩
            · exact (isCardinalPresentable_iff _ _).2 hP₁
            · exact (isCardinalPresentable_iff _ _).2 hP₂
          have hArr : HasCardinalLT (Arrow (Discrete WalkingPair)) Cardinal.aleph0.{v} :=
            hasCardinalLT_of_finite _ _ le_rfl
          exact (isCardinalPresentable_iff _ _).1
            (isCardinalPresentable_of_isColimit _ (coproductIsCoproduct _) Cardinal.aleph0.{v}
              hArr)
        have : IsFinitelyGenerated.{v} (P₁ ⨿ P₂) :=
          @instIsFinitelyGeneratedOfIsFinitelyPresentable C _ (P₁ ⨿ P₂) hfp
        let f : P₁ ⨿ P₂ ⟶ X := coprod.desc (e₁ ≫ S₁.val.arrow) (e₂ ≫ S₂.val.arrow)
        let S : Subobject X := imageSubobject f
        have : ExtremalEpi (factorThruImageSubobject f) :=
          extremalEpi_factorThruImageSubobject f
        have hS_fg : IsFinitelyGenerated.{v} (S : C) :=
          isFinitelyGenerated_of_extremalEpi (factorThruImageSubobject f)
        have hS₁_le : S₁.val ≤ S := by
          have : StrongEpi e₁ := (extremalEpi_iff_strongEpi_of_hasPullbacks e₁).1 inferInstance
          have hsq : CommSq (coprod.inl ≫ factorThruImageSubobject f) e₁ S.arrow S₁.val.arrow :=
            ⟨by simp [f, S]⟩
          exact Subobject.le_of_comm hsq.lift (CommSq.fac_right hsq)
        have hS₂_le : S₂.val ≤ S := by
          have : StrongEpi e₂ := (extremalEpi_iff_strongEpi_of_hasPullbacks e₂).1 inferInstance
          have hsq : CommSq (coprod.inr ≫ factorThruImageSubobject f) e₂ S.arrow S₂.val.arrow :=
            ⟨by simp [f, S]⟩
          exact Subobject.le_of_comm hsq.lift (CommSq.fac_right hsq)
        exact ⟨⟨S, hS_fg⟩, hS₁_le, hS₂_le⟩⟩
    exact instIsFilteredOrEmptyOfIsDirectedOrder _

/-- Every object of a locally finitely presentable category is the colimit of the filtered
diagram of its finitely generated subobjects. -/
theorem exists_isColimit_finitelyGenerated_subobjects {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] (X : C) :
    Nonempty (IsColimit (finitelyGeneratedSubobjectCocone X)) := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨P, _, hP_gen, hP_fp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
      inferInstance
  let I := { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : Small.{v} I := inferInstance
  let eI : Shrink.{v} I ≃ I := (equivShrink.{v} I).symm
  let _ : Preorder (Shrink.{v} I) := Preorder.lift eI
  let eIso : Shrink.{v} I ≃o I := { toEquiv := eI, map_rel_iff' := Iff.rfl }
  have : IsFiltered (Shrink.{v} I) := IsFiltered.of_equivalence eIso.equivalence.symm
  have : IsCardinalFiltered (Shrink.{v} I) Cardinal.aleph0.{v} :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  have : HasColimitsOfShape (Shrink.{v} I) C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C Cardinal.aleph0.{v} (Shrink.{v} I)
  have : HasColimit (finitelyGeneratedSubobjectDiagram X) :=
    hasColimit_of_equivalence_comp eIso.equivalence
  let D := finitelyGeneratedSubobjectDiagram X
  let c := finitelyGeneratedSubobjectCocone X
  let φ : colimit D ⟶ X := colimit.desc D c
  have : Mono φ := by
    let F := eIso.equivalence.functor
    have hcol_small : IsColimit (Cocone.whisker F (colimit.cocone D)) :=
      (Functor.Final.isColimitWhiskerEquiv F (colimit.cocone D)).invFun (colimit.isColimit D)
    let s_small : Cocone (F ⋙ D) := Cocone.whisker F c
    have _ (i : Shrink.{v} I) : Mono (s_small.ι.app i) := by
      change Mono (F.obj i).val.arrow; infer_instance
    have hdesc_eq : hcol_small.desc s_small = φ :=
      (hcol_small.uniq s_small φ fun i ↦ colimit.ι_desc c (F.obj i)).symm
    rw [← hdesc_eq]
    exact mono_desc_of_isColimit (F ⋙ D) hcol_small s_small
  have hIso_φ : IsIso φ := by
    refine hP_gen.isIso_of_mono φ fun G hG h ↦ ?_
    have : IsFinitelyPresentable.{v} G := hP_fp G hG
    have : ExtremalEpi (factorThruImageSubobject h) := extremalEpi_factorThruImageSubobject h
    let S : I :=
      ⟨imageSubobject h, isFinitelyGenerated_of_extremalEpi (factorThruImageSubobject h)⟩
    let f₀ : G ⟶ D.obj S := factorThruImageSubobject h
    refine ⟨f₀ ≫ colimit.ι D S, ?_⟩
    change (f₀ ≫ colimit.ι D S) ≫ colimit.desc D c = h
    rw [Category.assoc, colimit.ι_desc]
    exact factorThruImageSubobject_arrow h
  let eφ : colimit D ≅ X := asIso φ
  exact ⟨IsColimit.ofIsoColimit (colimit.isColimit D)
    (Cocone.ext eφ fun S ↦ colimit.ι_desc c S)⟩

/-- Chosen colimit witness for `finitelyGeneratedSubobjectCocone X`. -/
noncomputable def isColimitFinitelyGeneratedSubobjectCocone {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] (X : C) :
    IsColimit (finitelyGeneratedSubobjectCocone X) :=
  Classical.choice (exists_isColimit_finitelyGenerated_subobjects X)

end FinitelyGenerated

section RegularMonomorphisms

section AuxReg

private lemma isRegularMono_of_cokernelPair_lift {C : Type u} [Category.{v} C]
    [HasPushouts C] {A B : C} (m : A ⟶ B) [Mono m]
    (hlift :
      ∀ {T : C} (t : T ⟶ B),
        t ≫ pushout.inl m m = t ≫ pushout.inr m m → ∃ (u : T ⟶ A), u ≫ m = t) :
    IsRegularMono m := by
  refine ⟨⟨{
    Z := pushout m m
    left := pushout.inl m m
    right := pushout.inr m m
    w := pushout.condition
    isLimit := Fork.IsLimit.mk _
      (fun s ↦ (hlift s.ι s.condition).choose)
      (fun s ↦ (hlift s.ι s.condition).choose_spec)
      (fun s g hg ↦ (cancel_mono m).1 (hg.trans (hlift s.ι s.condition).choose_spec.symm)) }⟩⟩

private lemma cokernelPair_eq_of_isRegularMono {C : Type u} [Category.{v} C]
    [HasPushouts C] {A B T : C} (m : A ⟶ B) [IsRegularMono m] (t : T ⟶ B)
    (ht : t ≫ pushout.inl m m = t ≫ pushout.inr m m) :
    ∃ (u : T ⟶ A), u ≫ m = t := by
  let ψ : pushout m m ⟶ IsRegularMono.Z m :=
    pushout.desc (IsRegularMono.left m) (IsRegularMono.right m) (IsRegularMono.w m)
  have hfork : t ≫ IsRegularMono.left m = t ≫ IsRegularMono.right m := by
    calc
      t ≫ IsRegularMono.left m = t ≫ pushout.inl m m ≫ ψ := by simp [ψ]
      _ = t ≫ pushout.inr m m ≫ ψ := by rw [← Category.assoc, ht, Category.assoc]
      _ = t ≫ IsRegularMono.right m := by simp [ψ]
  exact ⟨IsRegularMono.lift m t hfork, IsRegularMono.fac m t hfork⟩

private lemma exists_hom_of_strongGenerator_pullback {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {A B T : C} (m : A ⟶ B) [Mono m] (t : T ⟶ B)
    (hgen :
      ∀ (G : C) [IsFinitelyPresentable.{v} G] (x : G ⟶ T),
        ∃ (y : G ⟶ A), y ≫ m = x ≫ t) :
    ∃ (u : T ⟶ A), u ≫ m = t := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  obtain ⟨P, _, hP_gen, hP_fp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
      inferInstance
  let π₁ : pullback t m ⟶ T := pullback.fst t m
  have : Mono π₁ := pullback.fst_of_mono
  have hIso_π₁ : IsIso π₁ := by
    refine hP_gen.isIso_of_mono π₁ fun G hG x ↦ ?_
    have : IsFinitelyPresentable.{v} G := hP_fp G hG
    obtain ⟨y, hy⟩ := hgen G x
    exact ⟨pullback.lift x y hy.symm, pullback.lift_fst _ _ _⟩
  exact ⟨inv π₁ ≫ pullback.snd t m, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

@[reducible]
private noncomputable def cokernelPairFunctor {C : Type u} [Category.{v} C] [HasPushouts C]
    {I : Type v} [SmallCategory I] (D₀ D₁ : I ⥤ C) (α : D₀ ⟶ D₁) : I ⥤ C where
  obj i := pushout (α.app i) (α.app i)
  map f :=
    pushout.desc (D₁.map f ≫ pushout.inl (α.app _) (α.app _))
      (D₁.map f ≫ pushout.inr (α.app _) (α.app _))
      (by
        rw [← Category.assoc, ← α.naturality f, Category.assoc, pushout.condition,
          ← Category.assoc, α.naturality f, Category.assoc])
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[reducible]
private noncomputable def cokernelPairCocone {C : Type u} [Category.{v} C] [HasPushouts C]
    {I : Type v} [SmallCategory I] {D₀ D₁ : I ⥤ C} (α : D₀ ⟶ D₁)
    (c₀ : Cocone D₀) (c₁ : Cocone D₁) (m : c₀.pt ⟶ c₁.pt)
    (hm : ∀ i : I, α.app i ≫ c₁.ι.app i = c₀.ι.app i ≫ m) :
    Cocone (cokernelPairFunctor D₀ D₁ α) where
  pt := pushout m m
  ι :=
    { app i := pushout.desc (c₁.ι.app i ≫ pushout.inl m m) (c₁.ι.app i ≫ pushout.inr m m)
        (by
          calc
            α.app i ≫ c₁.ι.app i ≫ pushout.inl m m
              = (α.app i ≫ c₁.ι.app i) ≫ pushout.inl m m := by rw [Category.assoc]
            _ = (c₀.ι.app i ≫ m) ≫ pushout.inl m m := by rw [hm i]
            _ = c₀.ι.app i ≫ m ≫ pushout.inl m m := by rw [Category.assoc]
            _ = c₀.ι.app i ≫ m ≫ pushout.inr m m := by rw [pushout.condition]
            _ = (c₀.ι.app i ≫ m) ≫ pushout.inr m m := by rw [Category.assoc]
            _ = (α.app i ≫ c₁.ι.app i) ≫ pushout.inr m m := by rw [hm i]
            _ = α.app i ≫ c₁.ι.app i ≫ pushout.inr m m := by rw [Category.assoc])
      naturality {i j} f :=
        pushout.hom_ext
          (by
            dsimp
            rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc_assoc,
              Category.comp_id, ← Category.assoc, c₁.w])
          (by
            dsimp
            rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc_assoc,
              Category.comp_id, ← Category.assoc, c₁.w]) }

private noncomputable def isColimitCokernelPairCocone {C : Type u} [Category.{v} C]
    [HasPushouts C] {I : Type v} [SmallCategory I] {D₀ D₁ : I ⥤ C} (α : D₀ ⟶ D₁)
    {c₀ : Cocone D₀} (hc₀ : IsColimit c₀) {c₁ : Cocone D₁} (hc₁ : IsColimit c₁)
    (m : c₀.pt ⟶ c₁.pt) (hm : ∀ i : I, α.app i ≫ c₁.ι.app i = c₀.ι.app i ≫ m) :
    IsColimit (cokernelPairCocone α c₀ c₁ m hm) :=
  let rι (r : Cocone (cokernelPairFunctor D₀ D₁ α)) (i : I) :
      pushout (α.app i) (α.app i) ⟶ r.pt :=
    r.ι.app i
  let g₁ (r : Cocone (cokernelPairFunctor D₀ D₁ α)) : c₁.pt ⟶ r.pt :=
    hc₁.desc
      { pt := r.pt
        ι :=
          { app i := pushout.inl (α.app i) (α.app i) ≫ rι r i
            naturality {i j} f := by
              have hw : (cokernelPairFunctor D₀ D₁ α).map f ≫ rι r j = rι r i := r.w f
              dsimp [cokernelPairFunctor] at hw ⊢
              rw [Category.comp_id, ← hw, pushout.inl_desc_assoc, Category.assoc] } }
  let g₂ (r : Cocone (cokernelPairFunctor D₀ D₁ α)) : c₁.pt ⟶ r.pt :=
    hc₁.desc
      { pt := r.pt
        ι :=
          { app i := pushout.inr (α.app i) (α.app i) ≫ rι r i
            naturality {i j} f := by
              have hw : (cokernelPairFunctor D₀ D₁ α).map f ≫ rι r j = rι r i := r.w f
              dsimp [cokernelPairFunctor] at hw ⊢
              rw [Category.comp_id, ← hw, pushout.inr_desc_assoc, Category.assoc] } }
  { desc r :=
      pushout.desc (g₁ r) (g₂ r) (hc₀.hom_ext fun i ↦ by
        have hfac₁ : c₁.ι.app i ≫ g₁ r = pushout.inl (α.app i) (α.app i) ≫ rι r i := hc₁.fac _ i
        have hfac₂ : c₁.ι.app i ≫ g₂ r = pushout.inr (α.app i) (α.app i) ≫ rι r i := hc₁.fac _ i
        calc
          c₀.ι.app i ≫ m ≫ g₁ r = (c₀.ι.app i ≫ m) ≫ g₁ r := by rw [Category.assoc]
          _ = (α.app i ≫ c₁.ι.app i) ≫ g₁ r := by rw [hm i]
          _ = α.app i ≫ c₁.ι.app i ≫ g₁ r := by rw [Category.assoc]
          _ = α.app i ≫ pushout.inl (α.app i) (α.app i) ≫ rι r i := by rw [hfac₁]
          _ = (α.app i ≫ pushout.inl (α.app i) (α.app i)) ≫ rι r i := by rw [Category.assoc]
          _ = (α.app i ≫ pushout.inr (α.app i) (α.app i)) ≫ rι r i := by rw [pushout.condition]
          _ = α.app i ≫ pushout.inr (α.app i) (α.app i) ≫ rι r i := by rw [Category.assoc]
          _ = α.app i ≫ c₁.ι.app i ≫ g₂ r := by rw [hfac₂]
          _ = (α.app i ≫ c₁.ι.app i) ≫ g₂ r := by rw [Category.assoc]
          _ = (c₀.ι.app i ≫ m) ≫ g₂ r := by rw [hm i]
          _ = c₀.ι.app i ≫ m ≫ g₂ r := by rw [Category.assoc])
    fac r i :=
      pushout.hom_ext
        (by
          dsimp
          rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
          exact hc₁.fac _ i)
        (by
          dsimp
          rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
          exact hc₁.fac _ i)
    uniq r m' hm' :=
      pushout.hom_ext
        (by
          rw [pushout.inl_desc]
          refine hc₁.hom_ext fun i ↦ ?_
          rw [hc₁.fac]
          dsimp [rι]
          rw [← hm' i]
          dsimp
          rw [pushout.inl_desc_assoc, Category.assoc])
        (by
          rw [pushout.inr_desc]
          refine hc₁.hom_ext fun i ↦ ?_
          rw [hc₁.fac]
          dsimp [rι]
          rw [← hm' i]
          dsimp
          rw [pushout.inr_desc_assoc, Category.assoc]) }

@[reducible]
private def constCocone {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] (X : C) :
    Cocone ((Functor.const I).obj X) where
  pt := X
  ι := { app _ := 𝟙 X, naturality _ _ _ := by simp }

private noncomputable def isColimitConstCocone {C : Type u} [Category.{v} C] {I : Type v}
    [SmallCategory I] [IsFiltered I] (X : C) (i₀ : I) : IsColimit (constCocone (I := I) X) := by
  have : IsIso ((constCocone (I := I) X).ι.app i₀) := by change IsIso (𝟙 X); infer_instance
  exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso (i₀ := i₀)
    (fun _ _ ↦ by change IsIso (𝟙 X); infer_instance) _

end AuxReg

/-- In a locally finitely presentable category, the colimit coprojections of a filtered diagram
of regular monomorphisms are regular monomorphisms. -/
theorem isRegularMono_iota_of_isColimit {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ C) [∀ {i j : J} (f : i ⟶ j), IsRegularMono (D.map f)]
    {c : Cocone D} (hc : IsColimit c) (j₀ : J) :
    IsRegularMono (c.ι.app j₀) := by
  -- Step 1: Reduce to lifting morphisms `t : T ⟶ c.pt` along `c.ι.app j₀` from a strong generator.
  have : ∀ {i j : J} (f : i ⟶ j), Mono (D.map f) := fun _ ↦ inferInstance
  have : Mono (c.ι.app j₀) := mono_iota_of_isFiltered_mono D hc j₀
  refine isRegularMono_of_cokernelPair_lift (c.ι.app j₀) fun {T} t ht ↦ ?_
  refine exists_hom_of_strongGenerator_pullback (c.ι.app j₀) t fun G _ x ↦ ?_
  obtain ⟨j₁, h₁, hh₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (x ≫ t)
  let k : J := IsFiltered.max j₀ j₁
  let f₀ : j₀ ⟶ k := IsFiltered.leftToMax j₀ j₁
  let hk : G ⟶ D.obj k := h₁ ≫ D.map (IsFiltered.rightToMax j₀ j₁)
  have hhk : hk ≫ c.ι.app k = x ≫ t := by
    dsimp [hk]; rw [Category.assoc, c.w, hh₁]
  -- Step 2: Realize the cokernel pair of `c.ι.app j₀` as a filtered colimit over `Under j₀`.
  let U := Under j₀
  let F₀ : U ⥤ C := (Functor.const U).obj (D.obj j₀)
  let F₁ : U ⥤ C := Under.forget j₀ ⋙ D
  let α : F₀ ⟶ F₁ :=
    { app u := D.map u.hom
      naturality {u w} g := by dsimp [F₀, F₁]; rw [Category.id_comp, ← D.map_comp, Under.w g] }
  have : (Under.forget j₀).Final := Under.final_forget j₀
  let c₀ : Cocone F₀ := constCocone (D.obj j₀)
  have hc₀ : IsColimit c₀ := isColimitConstCocone (D.obj j₀) (Under.mk (𝟙 j₀))
  let c₁ : Cocone F₁ := Cocone.whisker (Under.forget j₀) c
  have hc₁ : IsColimit c₁ := (Functor.Final.isColimitWhiskerEquiv (Under.forget j₀) c).invFun hc
  have hm (u : U) : α.app u ≫ c₁.ι.app u = c₀.ι.app u ≫ c.ι.app j₀ := by
    change D.map u.hom ≫ c.ι.app u.right = 𝟙 (D.obj j₀) ≫ c.ι.app j₀
    rw [Category.id_comp, c.w u.hom]
  let cQ := cokernelPairCocone α c₀ c₁ (c.ι.app j₀) hm
  let hcQ := isColimitCokernelPairCocone α hc₀ hc₁ (c.ι.app j₀) hm
  -- Step 3: Push the cokernel-pair equality to a stage `um` where `D.map um.hom` is regular mono.
  let uk : U := Under.mk f₀
  have heq_Q : (hk ≫ pushout.inl (α.app uk) (α.app uk)) ≫ cQ.ι.app uk =
      (hk ≫ pushout.inr (α.app uk) (α.app uk)) ≫ cQ.ι.app uk := by
    have hinl : pushout.inl (α.app uk) (α.app uk) ≫ cQ.ι.app uk =
        c.ι.app k ≫ pushout.inl (c.ι.app j₀) (c.ι.app j₀) :=
      pushout.inl_desc _ _ _
    have hinr : pushout.inr (α.app uk) (α.app uk) ≫ cQ.ι.app uk =
        c.ι.app k ≫ pushout.inr (c.ι.app j₀) (c.ι.app j₀) :=
      pushout.inr_desc _ _ _
    calc
      (hk ≫ pushout.inl (α.app uk) (α.app uk)) ≫ cQ.ι.app uk
        = (hk ≫ c.ι.app k) ≫ pushout.inl (c.ι.app j₀) (c.ι.app j₀) := by
            rw [Category.assoc, hinl, ← Category.assoc]
      _ = x ≫ t ≫ pushout.inl (c.ι.app j₀) (c.ι.app j₀) := by rw [hhk, Category.assoc]
      _ = x ≫ t ≫ pushout.inr (c.ι.app j₀) (c.ι.app j₀) := by rw [ht]
      _ = (hk ≫ c.ι.app k) ≫ pushout.inr (c.ι.app j₀) (c.ι.app j₀) := by
            rw [hhk, Category.assoc]
      _ = (hk ≫ pushout.inr (α.app uk) (α.app uk)) ≫ cQ.ι.app uk := by
            rw [Category.assoc, ← hinr, ← Category.assoc]
  obtain ⟨um, w, hw⟩ := exists_single_eq_of_isColimit hcQ
    (hk ≫ pushout.inl (α.app uk) (α.app uk)) (hk ≫ pushout.inr (α.app uk) (α.app uk)) heq_Q
  have hcoeq_m : (hk ≫ D.map w.right) ≫ pushout.inl (D.map um.hom) (D.map um.hom) =
      (hk ≫ D.map w.right) ≫ pushout.inr (D.map um.hom) (D.map um.hom) := by
    simpa [cokernelPairFunctor, α, F₁, Category.assoc] using hw
  obtain ⟨y, hy⟩ := cokernelPair_eq_of_isRegularMono (D.map um.hom) (hk ≫ D.map w.right) hcoeq_m
  refine ⟨y, ?_⟩
  calc
    y ≫ c.ι.app j₀ = y ≫ D.map um.hom ≫ c.ι.app um.right := by rw [c.w um.hom]
    _ = (hk ≫ D.map w.right) ≫ c.ι.app um.right := by rw [← Category.assoc, hy]
    _ = hk ≫ c.ι.app uk.right := by rw [Category.assoc, c.w w.right]
    _ = x ≫ t := hhk

/-- In a locally finitely presentable category, the mediating morphism out of a filtered colimit
into a cocone whose legs are regular monomorphisms is itself a regular monomorphism. -/
theorem isRegularMono_desc_of_isColimit {C : Type u} [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ C) {c : Cocone D} (hc : IsColimit c)
    (s : Cocone D) [∀ j : J, IsRegularMono (s.ι.app j)] :
    IsRegularMono (hc.desc s) := by
  -- Step 1: Reduce to lifting cokernel-pair equalizers along `m = hc.desc s` on a strong generator.
  have hs_mono (j : J) : Mono (s.ι.app j) := inferInstance
  let m : c.pt ⟶ s.pt := hc.desc s
  have : Mono m := mono_desc_of_isColimit D hc s
  refine isRegularMono_of_cokernelPair_lift m fun {T} t ht ↦ ?_
  refine exists_hom_of_strongGenerator_pullback m t fun G _ x ↦ ?_
  -- Step 2: Realize the cokernel pair of `m` as the colimit of the cokernel pairs of `s.ι.app j`.
  let F₁ : J ⥤ C := (Functor.const J).obj s.pt
  let α : D ⟶ F₁ := s.ι
  let j₀ : J := IsFiltered.nonempty.some
  let c₁ : Cocone F₁ := constCocone s.pt
  have hc₁ : IsColimit c₁ := isColimitConstCocone s.pt j₀
  have hm (j : J) : α.app j ≫ c₁.ι.app j = c.ι.app j ≫ m :=
    (Category.comp_id (s.ι.app j : D.obj j ⟶ s.pt)).trans (hc.fac s j).symm
  let cQ := cokernelPairCocone α c c₁ m hm
  let hcQ := isColimitCokernelPairCocone α hc hc₁ m hm
  have heq_Q : ((x ≫ t) ≫ pushout.inl (α.app j₀) (α.app j₀)) ≫ cQ.ι.app j₀ =
      ((x ≫ t) ≫ pushout.inr (α.app j₀) (α.app j₀)) ≫ cQ.ι.app j₀ := by
    have hinl : pushout.inl (α.app j₀) (α.app j₀) ≫ cQ.ι.app j₀ =
        𝟙 s.pt ≫ pushout.inl m m :=
      pushout.inl_desc _ _ _
    have hinr : pushout.inr (α.app j₀) (α.app j₀) ≫ cQ.ι.app j₀ =
        𝟙 s.pt ≫ pushout.inr m m :=
      pushout.inr_desc _ _ _
    calc
      ((x ≫ t) ≫ pushout.inl (α.app j₀) (α.app j₀)) ≫ cQ.ι.app j₀
        = x ≫ t ≫ pushout.inl m m := by
            rw [Category.assoc, hinl, Category.id_comp, Category.assoc]
      _ = x ≫ t ≫ pushout.inr m m := by rw [ht]
      _ = ((x ≫ t) ≫ pushout.inr (α.app j₀) (α.app j₀)) ≫ cQ.ι.app j₀ := by
            rw [Category.assoc, hinr, Category.id_comp, Category.assoc]
  obtain ⟨j, _, _, hu⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcQ
    ((x ≫ t) ≫ pushout.inl (α.app j₀) (α.app j₀))
    ((x ≫ t) ≫ pushout.inr (α.app j₀) (α.app j₀)) heq_Q
  have hcoeq_j : (x ≫ t) ≫ pushout.inl (s.ι.app j) (s.ι.app j) =
      (x ≫ t) ≫ pushout.inr (s.ι.app j) (s.ι.app j) := by
    simpa [cokernelPairFunctor, α, F₁, Category.assoc] using hu
  obtain ⟨y, hy⟩ := cokernelPair_eq_of_isRegularMono (s.ι.app j) (x ≫ t) hcoeq_j
  refine ⟨y ≫ c.ι.app j, ?_⟩
  rw [Category.assoc, hc.fac s j, hy]

end RegularMonomorphisms

section TypeWitnesses

/-- The category `Type u` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_type : IsLocallyFinitelyPresentable.{u} (Type u) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  infer_instance

/-- In `Type u`, a type `X` is finitely generated if and only if `Finite X`. -/
theorem finite_iff_isFinitelyGenerated_type (X : Type u) :
    Finite X ↔ IsFinitelyGenerated.{u} X := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  constructor
  · intro _
    have hX : IsFinitelyPresentable.{u} X :=
      (Types.isCardinalPresentable_iff Cardinal.aleph0.{u}).2
        (hasCardinalLT_of_finite X Cardinal.aleph0.{u} le_rfl)
    exact @instIsFinitelyGeneratedOfIsFinitelyPresentable (Type u) _ X hX
  · intro _
    have : ∀ {A B : HasCardinalLT.Set X Cardinal.aleph0.{u}} (f : A ⟶ B),
        Mono ((HasCardinalLT.Set.functor X Cardinal.aleph0.{u}).map f) := by
      intro A B f
      have : Mono ((HasCardinalLT.Set.cocone X Cardinal.aleph0.{u}).ι.app A) :=
        (mono_iff_injective _).2 Subtype.val_injective
      exact mono_of_mono_fac ((HasCardinalLT.Set.cocone X Cardinal.aleph0.{u}).w f)
    obtain ⟨⟨A, hA⟩, f, hf⟩ := IsFinitelyGenerated.exists_hom_of_isColimit
      (HasCardinalLT.Set.isColimitCocone X Cardinal.aleph0.{u} le_rfl) (𝟙 X)
    obtain rfl : A = Set.univ := by
      ext x
      have hx : (f x).val = x :=
        (ConcreteCategory.comp_apply f
          ((HasCardinalLT.Set.cocone X Cardinal.aleph0.{u}).ι.app ⟨A, hA⟩) x).symm.trans
          (congrArg (fun g : X ⟶ X ↦ g x) hf)
      exact ⟨fun _ ↦ trivial, fun _ ↦ hx ▸ (f x).property⟩
    have huniv : HasCardinalLT X Cardinal.aleph0.{u} :=
      (hasCardinalLT_iff_of_equiv (Equiv.Set.univ X) Cardinal.aleph0.{u}).1 hA
    have hlt : Cardinal.mk X < Cardinal.aleph0.{u} := by
      simpa [hasCardinalLT_iff_cardinal_mk_lt] using huniv
    exact Cardinal.mk_lt_aleph0_iff.1 hlt

/-- For every `n : ℕ`, `ULift.{u} (Fin n)` is a finitely generated object of `Type u`. -/
theorem isFinitelyGenerated_ulift_fin (n : ℕ) :
    IsFinitelyGenerated.{u} (ULift.{u} (Fin n)) :=
  (finite_iff_isFinitelyGenerated_type (ULift.{u} (Fin n))).1 inferInstance

/-- `ULift.{u} ℕ` is not a finitely generated object of `Type u`. -/
theorem not_isFinitelyGenerated_ulift_nat :
    ¬ IsFinitelyGenerated.{u} (ULift.{u} ℕ) := by
  rw [← finite_iff_isFinitelyGenerated_type]
  exact Infinite.not_finite

end TypeWitnesses

end PaperLib.CategoryTheory
