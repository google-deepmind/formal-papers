module

public import PaperLib.CategoryTheory.Logic.Hyperdoctrine
public import PaperLib.CategoryTheory.Logic.SetTripos
public import PaperLib.CategoryTheory.Logic.TriposToTopos

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Fintype.Order

/-!
# Canonical `SetTripos` Correspondence, Power-Set Model, and Localic Triposes

Establishes the canonical two-sided correspondence between `CategoryTheory.IsSetTripos`
functors `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` and the canonical `CategoryTheory.SetTripos.{u, u}`
structure (extending `CategoryTheory.Hyperdoctrine.{u} (Type u)`), factors the classical
power-set functor `SetTripos.powerSetFunctor` onto `CategoryTheory.SetTripos.powerSetTripos`,
and constructs complete Heyting algebra (`Order.Frame`) localic triposes and a concrete
non-classical three-element frame separation model, under standard Lean axioms.

## Main declarations

- **Canonical correspondence with `CategoryTheory.SetTripos` and `CategoryTheory.Hyperdoctrine`**:
  `SetTripos.toSetTripos`, `SetTripos.toSetTripos_toHyperdoctrine`,
  `SetTripos.toSetTripos_genericCarrier`, `SetTripos.toSetTripos_genericPred`,
  `SetTripos.toHyperdoctrine`, `SetTripos.toHyperdoctrine_fiber`,
  `SetTripos.toHyperdoctrine_reindex_apply`, `SetTripos.toHyperdoctrine_existsQuant_apply`,
  `SetTripos.toHyperdoctrine_forallQuant_apply`, `SetTripos.hasFrobenius_toHyperdoctrine`,
  `SetTripos.hasPullbackBeckChevalley_toHyperdoctrine`,
  `CategoryTheory.Hyperdoctrine.toHeytFunctor`, `CategoryTheory.Hyperdoctrine.toHeytFunctor_obj`,
  `CategoryTheory.Hyperdoctrine.reindex_toHeytFunctor`,
  `CategoryTheory.Hyperdoctrine.isSetTripos_toHeytFunctor_iff`,
  `CategoryTheory.Hyperdoctrine.existsMap_toHeytFunctor`,
  `CategoryTheory.Hyperdoctrine.forallMap_toHeytFunctor`,
  `CategoryTheory.SetTripos.toHeytFunctor`, `CategoryTheory.SetTripos.toHeytFunctor_obj`,
  `CategoryTheory.SetTripos.reindex_toHeytFunctor`,
  `CategoryTheory.SetTripos.instIsSetTriposToHeytFunctor`,
  `CategoryTheory.SetTripos.existsMap_toHeytFunctor`,
  `CategoryTheory.SetTripos.forallMap_toHeytFunctor`,
  `CategoryTheory.SetTripos.isClassicalSetTripos_toHeytFunctor_iff`,
  `SetTripos.toHeytFunctorToHyperdoctrineIso`,
  `CategoryTheory.SetTripos.toHyperdoctrineToSetTriposIso`.
- **Classical power-set tripos (factored onto `CategoryTheory.SetTripos.powerSetTripos`)**:
  `SetTripos.powerSetBoolFunctor`, `SetTripos.powerSetBoolFunctor_obj`,
  `SetTripos.powerSetBoolFunctor_map_apply`, `SetTripos.powerSetFunctor`,
  `SetTripos.powerSetFunctor_def`, `SetTripos.powerSetFunctor_obj`,
  `SetTripos.reindex_powerSetFunctor`, `SetTripos.powerSetTriposIso`,
  `SetTripos.instIsSetTriposPowerSetFunctor`,
  `SetTripos.instIsSetTriposPowerSetBoolFunctorCompForget`,
  `SetTripos.instIsClassicalSetTriposPowerSetFunctor`, `SetTripos.existsMap_powerSetFunctor`,
  `SetTripos.forallMap_powerSetFunctor`, `SetTripos.isGenericPredicate_powerSetFunctor`.
- **Complete Heyting algebra (`Order.Frame`) tripos and intuitionistic separation**:
  `SetTripos.frameReindexHom`, `SetTripos.frameReindexHom_apply`, `SetTripos.frameFunctor`,
  `SetTripos.frameFunctor_obj`, `SetTripos.reindex_frameFunctor`,
  `SetTripos.instIsSetTriposFrameFunctor`, `SetTripos.frameTripos`,
  `SetTripos.existsMap_frameFunctor`, `SetTripos.forallMap_frameFunctor`,
  `SetTripos.isGenericPredicate_frameFunctor`,
  `SetTripos.isClassicalSetTripos_frameFunctor_iff`, `SetTripos.instFrameULiftFinThree`,
  `SetTripos.finThreeFrameFunctor`, `SetTripos.finThreeFrameTripos`,
  `SetTripos.instIsSetTriposFinThreeFrameFunctor`,
  `SetTripos.not_isClassicalSetTripos_finThreeFrameFunctor`,
  `SetTripos.nontrivial_finThreeFrameFunctor_obj`.

## References

* Alexandre Miquel, *Implicative algebras II: completeness w.r.t. Set-based triposes*,
  arXiv:2011.09085 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory Opposite

/-! ### Canonical Correspondence with `CategoryTheory.SetTripos` and `Hyperdoctrine` -/

namespace SetTripos

section ToSetTripos

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]

/-- Canonical `CategoryTheory.SetTripos.{u, u}` bundle associated to a `Set`-based tripos
functor `P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` with `[IsSetTripos P]`. -/
@[expose]
noncomputable def toSetTripos : CategoryTheory.SetTripos.{u, u} where
  fiber X := P.obj (op X)
  reindex f := OrderHom.ofClass (reindex P f.hom)
  reindex_id X φ := reindex_id P X φ
  reindex_comp f g φ := reindex_comp P f.hom g.hom φ
  existsQuant f := existsMap P f.hom
  gc_exists f := galoisConnection_existsMap P f.hom
  forallQuant f := forallMap P f.hom
  gc_forall f := galoisConnection_forallMap P f.hom
  hasFrobenius _ _ f p q := existsMap_inf_reindex P f.hom p q
  hasPullbackBeckChevalley _ _ _ _ g' f' f g hpb :=
    ⟨fun φ ↦ (existsMap_reindex_of_isPullback P f'.hom g'.hom g.hom f.hom hpb.flip φ).symm⟩
  genericCarrier := genericObj P
  genericPred := genericPred P
  classifies {X} φ := isGenericPredicate_genericPred P X φ

/-- Generic carrier of `SetTripos.toSetTripos P`. -/
theorem toSetTripos_genericCarrier : (toSetTripos P).genericCarrier = genericObj P := rfl

/-- Generic predicate of `SetTripos.toSetTripos P`. -/
theorem toSetTripos_genericPred : (toSetTripos P).genericPred = genericPred P := rfl

/-- The Lawvere first-order hyperdoctrine over `Type u` underlying a `Set`-based tripos `P`,
factored through `SetTripos.toSetTripos P`. -/
@[expose]
noncomputable def toHyperdoctrine : CategoryTheory.Hyperdoctrine.{u} (Type u) :=
  (toSetTripos P).toHyperdoctrine

/-- Definitional identification of `(toSetTripos P).toHyperdoctrine` and `toHyperdoctrine P`. -/
theorem toSetTripos_toHyperdoctrine :
    (toSetTripos P).toHyperdoctrine = toHyperdoctrine P := rfl

/-- Fiber of `SetTripos.toHyperdoctrine P` over `X : Type u`. -/
theorem toHyperdoctrine_fiber (X : Type u) :
    (toHyperdoctrine P).fiber X = P.obj (op X) := rfl

@[simp, grind =]
theorem toHyperdoctrine_reindex_apply {X Y : Type u} (f : X ⟶ Y) (q : P.obj (op Y)) :
    ((toHyperdoctrine P).reindex f q : P.obj (op X)) = reindex P f.hom q := rfl

@[simp, grind =]
theorem toHyperdoctrine_existsQuant_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    ((toHyperdoctrine P).existsQuant f p : P.obj (op Y)) = existsMap P f.hom p := rfl

@[simp, grind =]
theorem toHyperdoctrine_forallQuant_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    ((toHyperdoctrine P).forallQuant f p : P.obj (op Y)) = forallMap P f.hom p := rfl

/-- The hyperdoctrine `SetTripos.toHyperdoctrine P` of any `Set`-based tripos satisfies Frobenius
reciprocity along every morphism in `Type u`. -/
theorem hasFrobenius_toHyperdoctrine : (toHyperdoctrine P).HasFrobenius :=
  (toSetTripos P).hasFrobenius

/-- The hyperdoctrine `SetTripos.toHyperdoctrine P` of any `Set`-based tripos satisfies pullback
Beck–Chevalley over `Type u`. -/
theorem hasPullbackBeckChevalley_toHyperdoctrine :
    (toHyperdoctrine P).HasPullbackBeckChevalley :=
  (toSetTripos P).hasPullbackBeckChevalley

end ToSetTripos

end SetTripos

namespace CategoryTheory.Hyperdoctrine

/-- Contravariant functor `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` induced by a Lawvere first-order
hyperdoctrine `H : Hyperdoctrine.{u} (Type u)` satisfying Frobenius reciprocity `hFrob`, sending
`X` to `HeytAlg.of (H.fiber (unop X))` and `f` to `(hFrob f.unop).reindexHeytingHom`. -/
@[expose]
def toHeytFunctor (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius) :
    (Type u)ᵒᵖ ⥤ HeytAlg.{u} where
  obj X := HeytAlg.of (H.fiber (unop X))
  map f := HeytAlg.ofHom (hFrob f.unop).reindexHeytingHom
  map_id X := by ext p; exact H.reindex_id (unop X) p
  map_comp f g := by ext r; exact H.reindex_comp g.unop f.unop r

/-- Object action of `CategoryTheory.Hyperdoctrine.toHeytFunctor` on `op X`. -/
theorem toHeytFunctor_obj (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius)
    (X : Type u) :
    (H.toHeytFunctor hFrob).obj (op X) = HeytAlg.of (H.fiber X) := rfl

@[simp, grind =]
theorem reindex_toHeytFunctor (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius)
    {X Y : Type u} (f : X → Y) (q : H.fiber Y) :
    SetTripos.reindex (H.toHeytFunctor hFrob) f q = H.reindex (TypeCat.ofHom f) q := rfl

/-- Given a Lawvere first-order hyperdoctrine `H : Hyperdoctrine.{u} (Type u)` satisfying
Frobenius reciprocity `hFrob` and pullback Beck–Chevalley `hBC`, the induced functor
`H.toHeytFunctor hFrob` is a `Set`-based tripos if and only if `H` admits a generic predicate. -/
theorem isSetTripos_toHeytFunctor_iff (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius)
    (hBC : H.HasPullbackBeckChevalley) :
    IsSetTripos (H.toHeytFunctor hFrob) ↔
      ∃ (Sigma : Type u) (tr : H.fiber Sigma),
        ∀ (X : Type u) (p : H.fiber X), ∃ σ : X → Sigma, H.reindex (TypeCat.ofHom σ) tr = p := by
  constructor
  · intro h
    exact h.hasGenericPredicate
  · rintro ⟨Sigma, tr, htr⟩
    refine IsSetTripos.ofExistsBeckChevalley (H.toHeytFunctor hFrob) ?_ ?_ ⟨Sigma, tr, htr⟩
    · intro X Y f
      exact ⟨⟨⟨H.existsQuant (TypeCat.ofHom f), H.monotone_existsQuant (TypeCat.ofHom f)⟩,
          H.gc_exists (TypeCat.ofHom f)⟩,
        ⟨⟨H.forallQuant (TypeCat.ofHom f), H.monotone_forallQuant (TypeCat.ofHom f)⟩,
          H.gc_forall (TypeCat.ofHom f)⟩⟩
    · intro W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb ex₁ ex₂ hex₁ hex₂ p
      have hex₁_eq : ex₁ (SetTripos.reindex (H.toHeytFunctor hFrob) f₂ p) =
          H.existsQuant (TypeCat.ofHom f₁) (H.reindex (TypeCat.ofHom f₂) p) :=
        hex₁.l_unique (H.gc_exists (TypeCat.ofHom f₁)) fun _ ↦ rfl
      have hex₂_eq : ex₂ p = H.existsQuant (TypeCat.ofHom g₂) p :=
        hex₂.l_unique (H.gc_exists (TypeCat.ofHom g₂)) fun _ ↦ rfl
      rw [hex₁_eq, hex₂_eq]
      exact ((hBC hpb.flip).reindex_existsQuant p).symm

/-- When `H.toHeytFunctor hFrob` is a `Set`-based tripos, its existential quantifier `existsMap`
coincides with `H.existsQuant`. -/
@[simp, grind =]
theorem existsMap_toHeytFunctor (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius)
    [IsSetTripos (H.toHeytFunctor hFrob)] {X Y : Type u} (f : X → Y) (p : H.fiber X) :
    SetTripos.existsMap (H.toHeytFunctor hFrob) f p = H.existsQuant (TypeCat.ofHom f) p := by
  have h := SetTripos.existsMap_eq_of_galoisConnection (H.toHeytFunctor hFrob) f
    ⟨H.existsQuant (TypeCat.ofHom f), H.monotone_existsQuant (TypeCat.ofHom f)⟩
    (H.gc_exists (TypeCat.ofHom f))
  exact DFunLike.congr_fun h p

/-- When `H.toHeytFunctor hFrob` is a `Set`-based tripos, its universal quantifier `forallMap`
coincides with `H.forallQuant`. -/
@[simp, grind =]
theorem forallMap_toHeytFunctor (H : Hyperdoctrine.{u} (Type u)) (hFrob : H.HasFrobenius)
    [IsSetTripos (H.toHeytFunctor hFrob)] {X Y : Type u} (f : X → Y) (p : H.fiber X) :
    SetTripos.forallMap (H.toHeytFunctor hFrob) f p = H.forallQuant (TypeCat.ofHom f) p := by
  have h := SetTripos.forallMap_eq_of_galoisConnection (H.toHeytFunctor hFrob) f
    ⟨H.forallQuant (TypeCat.ofHom f), H.monotone_forallQuant (TypeCat.ofHom f)⟩
    (H.gc_forall (TypeCat.ofHom f))
  exact DFunLike.congr_fun h p

end CategoryTheory.Hyperdoctrine

namespace CategoryTheory.SetTripos

/-- Contravariant functor `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` underlying a canonical
`T : CategoryTheory.SetTripos.{u, u}`. -/
@[expose]
def toHeytFunctor (T : CategoryTheory.SetTripos.{u, u}) : (Type u)ᵒᵖ ⥤ HeytAlg.{u} :=
  T.toHyperdoctrine.toHeytFunctor T.hasFrobenius

/-- Object action of `CategoryTheory.SetTripos.toHeytFunctor` on `op X`. -/
theorem toHeytFunctor_obj (T : CategoryTheory.SetTripos.{u, u}) (X : Type u) :
    T.toHeytFunctor.obj (op X) = HeytAlg.of (T.fiber X) := rfl

/-- Reindexing in `T.toHeytFunctor` coincides with `T.subst`. -/
@[simp, grind =]
theorem reindex_toHeytFunctor (T : CategoryTheory.SetTripos.{u, u}) {X Y : Type u}
    (f : X → Y) (q : T.fiber Y) :
    _root_.SetTripos.reindex T.toHeytFunctor f q = T.subst f q := rfl

/-- Every `T : CategoryTheory.SetTripos.{u, u}` induces an `IsSetTripos` functor
`T.toHeytFunctor`. -/
instance instIsSetTriposToHeytFunctor (T : CategoryTheory.SetTripos.{u, u}) :
    IsSetTripos T.toHeytFunctor :=
  (T.toHyperdoctrine.isSetTripos_toHeytFunctor_iff T.hasFrobenius
    T.hasPullbackBeckChevalley).mpr ⟨T.genericCarrier, T.genericPred, fun _ ↦ T.classifies⟩

/-- Existential quantification in `T.toHeytFunctor` coincides with `T.ex`. -/
@[simp, grind =]
theorem existsMap_toHeytFunctor (T : CategoryTheory.SetTripos.{u, u}) {X Y : Type u}
    (f : X → Y) (p : T.fiber X) :
    _root_.SetTripos.existsMap T.toHeytFunctor f p = T.ex f p :=
  @Hyperdoctrine.existsMap_toHeytFunctor T.toHyperdoctrine T.hasFrobenius
    T.instIsSetTriposToHeytFunctor X Y f p

/-- Universal quantification in `T.toHeytFunctor` coincides with `T.fa`. -/
@[simp, grind =]
theorem forallMap_toHeytFunctor (T : CategoryTheory.SetTripos.{u, u}) {X Y : Type u}
    (f : X → Y) (p : T.fiber X) :
    _root_.SetTripos.forallMap T.toHeytFunctor f p = T.fa f p :=
  @Hyperdoctrine.forallMap_toHeytFunctor T.toHyperdoctrine T.hasFrobenius
    T.instIsSetTriposToHeytFunctor X Y f p

/-- Classicality of `T.toHeytFunctor` is fiberwise excluded middle in `T`. -/
theorem isClassicalSetTripos_toHeytFunctor_iff (T : CategoryTheory.SetTripos.{u, u}) :
    IsClassicalSetTripos T.toHeytFunctor ↔ ∀ (X : Type u) (p : T.fiber X), p ⊔ pᶜ = ⊤ :=
  ⟨fun h X p ↦ h.sup_compl_eq_top X p, fun h ↦ ⟨h⟩⟩

end CategoryTheory.SetTripos

namespace SetTripos

/-- Canonical round-trip natural isomorphism `(toSetTripos P).toHeytFunctor ≅ P` (equivalently
`(toHyperdoctrine P).toHeytFunctor _ ≅ P`) for any `Set`-based tripos `P`. -/
@[expose]
noncomputable def toHeytFunctorToHyperdoctrineIso (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u})
    [IsSetTripos P] :
    (toHyperdoctrine P).toHeytFunctor (hasFrobenius_toHyperdoctrine P) ≅ P :=
  natIsoOfOrderIso (fun X ↦ OrderIso.refl (P.obj (op X))) fun _ _ ↦ rfl

end SetTripos

namespace CategoryTheory.SetTripos

/-- Canonical round-trip hyperdoctrine isomorphism between `T.toHyperdoctrine` and
`(_root_.SetTripos.toSetTripos T.toHeytFunctor).toHyperdoctrine`. -/
@[expose]
noncomputable def toHyperdoctrineToSetTriposIso (T : CategoryTheory.SetTripos.{u, u}) :
    TriposIso T.toHyperdoctrine (_root_.SetTripos.toSetTripos T.toHeytFunctor).toHyperdoctrine where
  fiberIso X := OrderIso.refl (T.fiber X)
  reindex_natural _ _ := rfl

end CategoryTheory.SetTripos

namespace SetTripos

/-! ### Classical Power-Set Tripos (Factored onto `CategoryTheory.SetTripos.powerSetTripos`) -/

section PowerSetTripos

/-- The contravariant power-set functor `(Type u)ᵒᵖ ⥤ BoolAlg.{u}` sending `X` to `Set X` and
`f : X → Y` to preimage `f ⁻¹' ·`. -/
@[expose]
def powerSetBoolFunctor : (Type u)ᵒᵖ ⥤ BoolAlg.{u} where
  obj X := BoolAlg.of (Set (unop X))
  map f := BoolAlg.ofHom
    { toFun := fun B ↦ f.unop.hom ⁻¹' B
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object action of `SetTripos.powerSetBoolFunctor` on `op X`. -/
theorem powerSetBoolFunctor_obj (X : Type u) :
    powerSetBoolFunctor.{u}.obj (op X) = BoolAlg.of (Set X) := rfl

@[simp, grind =]
theorem powerSetBoolFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (B : Set Y) :
    (powerSetBoolFunctor.{u}.map f.op B : Set X) = f.hom ⁻¹' B := rfl

/-- The power-set `Set`-based tripos functor `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` obtained from
`SetTripos.powerSetBoolFunctor` via `forget₂ BoolAlg HeytAlg`. -/
@[expose]
def powerSetFunctor : (Type u)ᵒᵖ ⥤ HeytAlg.{u} :=
  powerSetBoolFunctor.{u} ⋙ forget₂ BoolAlg HeytAlg

/-- Definitional factorization of `SetTripos.powerSetFunctor` through `BoolAlg`. -/
theorem powerSetFunctor_def :
    powerSetFunctor.{u} = powerSetBoolFunctor.{u} ⋙ forget₂ BoolAlg HeytAlg := rfl

/-- Object action of `SetTripos.powerSetFunctor` on `op X`. -/
theorem powerSetFunctor_obj (X : Type u) :
    powerSetFunctor.{u}.obj (op X) = HeytAlg.of (Set X) := rfl

@[simp, grind =]
theorem reindex_powerSetFunctor {X Y : Type u} (f : X → Y) (B : Set Y) :
    reindex powerSetFunctor.{u} f B = f ⁻¹' B := rfl

/-- Canonical natural isomorphism identifying
`CategoryTheory.SetTripos.powerSetTripos.toHeytFunctor` with `SetTripos.powerSetFunctor`. -/
@[expose]
def powerSetTriposIso :
    CategoryTheory.SetTripos.powerSetTripos.{u}.toHeytFunctor ≅ powerSetFunctor.{u} :=
  natIsoOfOrderIso (fun X ↦ OrderIso.refl (Set X)) fun _ _ ↦ rfl

/-- Explicit generic predicate `{ULift.up true} : Set (ULift.{u} Bool)` for `powerSetFunctor`. -/
theorem isGenericPredicate_powerSetFunctor :
    IsGenericPredicate powerSetFunctor.{u} ({ULift.up true} : Set (ULift.{u} Bool)) := by
  intro X A
  classical
  let A' : Set X := A
  refine ⟨fun x ↦ ULift.up (decide (x ∈ A')), ?_⟩
  change (fun x ↦ ULift.up (decide (x ∈ A'))) ⁻¹' {ULift.up true} = A'
  ext x
  simp

/-- The power-set functor `SetTripos.powerSetFunctor` is a `Set`-based tripos, factored directly
onto `CategoryTheory.SetTripos.powerSetTripos` via `SetTripos.powerSetTriposIso`. -/
instance instIsSetTriposPowerSetFunctor : IsSetTripos powerSetFunctor.{u} :=
  IsSetTripos.of_iso powerSetTriposIso.{u}

/-- The Boolean power-set functor post-composed with `forget₂ BoolAlg HeytAlg` is a
`Set`-based tripos. -/
instance instIsSetTriposPowerSetBoolFunctorCompForget :
    IsSetTripos (powerSetBoolFunctor.{u} ⋙ forget₂ BoolAlg HeytAlg) :=
  instIsSetTriposPowerSetFunctor

/-- The power-set tripos `SetTripos.powerSetFunctor` is classical. -/
instance instIsClassicalSetTriposPowerSetFunctor :
    IsClassicalSetTripos powerSetFunctor.{u} where
  sup_compl_eq_top X A := sup_compl_eq_top (α := Set X) (x := A)

/-- Explicit direct-image formula for existential quantification in `powerSetFunctor`, factored
through `CategoryTheory.SetTripos.powerSetTripos`. -/
@[simp, grind =]
theorem existsMap_powerSetFunctor {X Y : Type u} (f : X → Y) (A : Set X) :
    existsMap powerSetFunctor.{u} f A = f '' A := by
  have hnat := iso_hom_existsMap _ powerSetTriposIso.{u} f A
  have hex : existsMap CategoryTheory.SetTripos.powerSetTripos.{u}.toHeytFunctor f A = f '' A :=
    CategoryTheory.SetTripos.existsMap_toHeytFunctor
      CategoryTheory.SetTripos.powerSetTripos.{u} f A
  exact hnat.symm.trans (congrArg (powerSetTriposIso.{u}.hom.app (op Y)) hex)

/-- Explicit fiber-inclusion formula for universal quantification in `powerSetFunctor`, factored
through `CategoryTheory.SetTripos.powerSetTripos`. -/
@[simp, grind =]
theorem forallMap_powerSetFunctor {X Y : Type u} (f : X → Y) (A : Set X) :
    forallMap powerSetFunctor.{u} f A = {y : Y | f ⁻¹' {y} ⊆ A} := by
  have hnat := iso_hom_forallMap _ powerSetTriposIso.{u} f A
  have hfa : forallMap CategoryTheory.SetTripos.powerSetTripos.{u}.toHeytFunctor f A =
      {y : Y | f ⁻¹' {y} ⊆ A} :=
    CategoryTheory.SetTripos.forallMap_toHeytFunctor
      CategoryTheory.SetTripos.powerSetTripos.{u} f A
  exact hnat.symm.trans (congrArg (powerSetTriposIso.{u}.hom.app (op Y)) hfa)

end PowerSetTripos

/-! ### Complete Heyting Algebra (`Order.Frame`) Tripos and Intuitionistic Separation -/

section FrameTripos

variable (H : Type u) [Order.Frame H]

/-- Precomposition along `f : X → Y` as a Heyting algebra homomorphism `(Y → H) → (X → H)`. -/
@[expose]
def frameReindexHom {X Y : Type u} (f : X → Y) : HeytingHom (Y → H) (X → H) where
  toFun β := β ∘ f
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

@[simp, grind =]
theorem frameReindexHom_apply {X Y : Type u} (f : X → Y) (β : Y → H) :
    frameReindexHom H f β = β ∘ f := rfl

/-- The complete Heyting algebra (localic/frame) tripos functor `(Type u)ᵒᵖ ⥤ HeytAlg.{u}`
sending `X` to `X → H` with pointwise Heyting operations and precomposition reindexing. -/
@[expose]
def frameFunctor : (Type u)ᵒᵖ ⥤ HeytAlg.{u} where
  obj X := HeytAlg.of (unop X → H)
  map f := HeytAlg.ofHom (frameReindexHom H f.unop.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `SetTripos.frameFunctor H` on `op X`. -/
theorem frameFunctor_obj (X : Type u) :
    (frameFunctor H).obj (op X) = HeytAlg.of (X → H) := rfl

@[simp, grind =]
theorem reindex_frameFunctor {X Y : Type u} (f : X → Y) (β : Y → H) :
    reindex (frameFunctor H) f β = β ∘ f := rfl

private noncomputable def frameExistsOrderHom {X Y : Type u} (f : X → Y) :
    (X → H) →o (Y → H) where
  toFun α y := sSup (α '' (f ⁻¹' {y}))
  monotone' _ _ h _ := sSup_le fun _ ⟨x, hx, hEq⟩ ↦
    hEq ▸ le_trans (h x) (le_sSup ⟨x, hx, rfl⟩)

private noncomputable def frameForallOrderHom {X Y : Type u} (f : X → Y) :
    (X → H) →o (Y → H) where
  toFun α y := sInf (α '' (f ⁻¹' {y}))
  monotone' _ _ h _ := le_sInf fun _ ⟨x, hx, hEq⟩ ↦
    hEq ▸ le_trans (sInf_le ⟨x, hx, rfl⟩) (h x)

private theorem galoisConnection_frameExists {X Y : Type u} (f : X → Y) :
    GaloisConnection (frameExistsOrderHom H f) (reindex (frameFunctor H) f) := by
  intro α β
  refine ⟨fun h x ↦ ?_, fun h y ↦ sSup_le ?_⟩
  · exact le_trans
      (le_sSup (Set.mem_image_of_mem α (show x ∈ f ⁻¹' {f x} from rfl))) (h (f x))
  · rintro _ ⟨x, hx, rfl⟩
    have hfx : f x = y := hx
    exact hfx ▸ h x

private theorem galoisConnection_frameForall {X Y : Type u} (f : X → Y) :
    GaloisConnection (reindex (frameFunctor H) f) (frameForallOrderHom H f) := by
  intro β α
  refine ⟨fun h y ↦ le_sInf ?_, fun h x ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hfx : f x = y := hx
    exact hfx ▸ h x
  · exact le_trans (h (f x))
      (sInf_le (Set.mem_image_of_mem α (show x ∈ f ⁻¹' {f x} from rfl)))

/-- Explicit generic predicate `id : H → H` over `H` for `SetTripos.frameFunctor H`. -/
theorem isGenericPredicate_frameFunctor :
    IsGenericPredicate (frameFunctor H) (id : H → H) :=
  fun _ α ↦ ⟨α, rfl⟩

/-- For every frame `H : Type u`, `SetTripos.frameFunctor H` is a `Set`-based tripos with generic
predicate `id : H → H` over `H`. -/
instance instIsSetTriposFrameFunctor : IsSetTripos (frameFunctor H) := by
  refine IsSetTripos.ofExistsBeckChevalley (frameFunctor H) ?_ ?_
    ⟨H, (id : H → H), isGenericPredicate_frameFunctor H⟩
  · intro X Y f
    exact ⟨⟨frameExistsOrderHom H f, galoisConnection_frameExists H f⟩,
      ⟨frameForallOrderHom H f, galoisConnection_frameForall H f⟩⟩
  · intro W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb ex₁ ex₂ hex₁ hex₂ α
    have hsq : ∀ w : W, g₁ (f₁ w) = g₂ (f₂ w) := fun w ↦
      ConcreteCategory.congr_hom hpb.w w
    have hex₁_eq : ∀ γ : W → H, ex₁ γ = frameExistsOrderHom H f₁ γ := fun γ ↦
      le_antisymm
        ((hex₁ γ _).mpr ((galoisConnection_frameExists H f₁).le_u_l γ))
        ((galoisConnection_frameExists H f₁ γ _).mpr (hex₁.le_u_l γ))
    have hex₂_eq : ∀ γ : X₂ → H, ex₂ γ = frameExistsOrderHom H g₂ γ := fun γ ↦
      le_antisymm
        ((hex₂ γ _).mpr ((galoisConnection_frameExists H g₂).le_u_l γ))
        ((galoisConnection_frameExists H g₂ γ _).mpr (hex₂.le_u_l γ))
    rw [hex₁_eq (reindex (frameFunctor H) f₂ α), hex₂_eq α]
    funext x₁
    change sSup ((α ∘ f₂) '' (f₁ ⁻¹' {x₁})) = sSup (α '' (g₂ ⁻¹' {g₁ x₁}))
    congr 1
    ext h
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨f₂ w, hw ▸ (hsq w).symm, rfl⟩
    · rintro ⟨x₂, hx₂, rfl⟩
      obtain ⟨w, hw₁, hw₂⟩ :=
        CategoryTheory.Limits.Types.exists_of_isPullback hpb x₁ x₂ hx₂.symm
      exact ⟨w, hw₁, congrArg α hw₂⟩

/-- Canonical `CategoryTheory.SetTripos.{u, u}` localic tripos associated to a frame `H`. -/
@[expose]
noncomputable def frameTripos : CategoryTheory.SetTripos.{u, u} :=
  toSetTripos (frameFunctor H)

/-- Explicit fiber-supremum formula for existential quantification in `frameFunctor H`. -/
@[simp, grind =]
theorem existsMap_frameFunctor {X Y : Type u} (f : X → Y) (α : X → H) (y : Y) :
    existsMap (frameFunctor H) f α y = sSup (α '' (f ⁻¹' {y})) := by
  have h := existsMap_eq_of_galoisConnection (frameFunctor H) f
    (frameExistsOrderHom H f) (galoisConnection_frameExists H f)
  exact congrFun (DFunLike.congr_fun h α) y

/-- Explicit fiber-infimum formula for universal quantification in `frameFunctor H`. -/
@[simp, grind =]
theorem forallMap_frameFunctor {X Y : Type u} (f : X → Y) (α : X → H) (y : Y) :
    forallMap (frameFunctor H) f α y = sInf (α '' (f ⁻¹' {y})) := by
  have h := forallMap_eq_of_galoisConnection (frameFunctor H) f
    (frameForallOrderHom H f) (galoisConnection_frameForall H f)
  exact congrFun (DFunLike.congr_fun h α) y

/-- The frame tripos `frameFunctor H` is classical if and only if `H` satisfies excluded middle
`∀ a : H, a ⊔ aᶜ = ⊤` (equivalently, `H` is a complete Boolean algebra). -/
theorem isClassicalSetTripos_frameFunctor_iff :
    IsClassicalSetTripos (frameFunctor H) ↔ ∀ a : H, a ⊔ aᶜ = ⊤ := by
  refine ⟨fun hcl a ↦ ?_, fun hem ↦ ⟨fun X α ↦ funext fun x ↦ hem (α x)⟩⟩
  have h := IsClassicalSetTripos.sup_compl_eq_top
    (P := frameFunctor H) PUnit.{u + 1} (fun _ ↦ a)
  exact congrFun h PUnit.unit

end FrameTripos

/-- Universe-lifted `Order.Frame` structure on `ULift.{u} (Fin 3)` induced by the finite complete
linear order on `Fin 3`, registered as a local instance to avoid an orphan global instance on
upstream types. -/
@[expose, instance_reducible]
noncomputable def instFrameULiftFinThree : Order.Frame (ULift.{u} (Fin 3)) :=
  { ULift.instCompleteLattice with
    himp := fun x y ↦ ULift.up (x.down ⇨ y.down)
    le_himp_iff := fun a b c ↦ by
      change a.down ≤ b.down ⇨ c.down ↔ a.down ⊓ b.down ≤ c.down
      exact le_himp_iff
    compl := fun x ↦ ULift.up x.downᶜ
    himp_bot := fun a ↦ ULift.ext (by
      change a.down ⇨ ⊥ = a.downᶜ
      exact himp_bot a.down) }

attribute [local instance] instFrameULiftFinThree

/-- The three-element chain localic tripos `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` over `ULift.{u} (Fin 3)`. -/
noncomputable abbrev finThreeFrameFunctor : (Type u)ᵒᵖ ⥤ HeytAlg.{u} :=
  frameFunctor (ULift.{u} (Fin 3))

/-- The three-element chain localic functor `SetTripos.finThreeFrameFunctor` is a `Set`-based
tripos. -/
instance instIsSetTriposFinThreeFrameFunctor : IsSetTripos finThreeFrameFunctor.{u} :=
  inferInstance

/-- Canonical `CategoryTheory.SetTripos.{u, u}` localic tripos over `ULift.{u} (Fin 3)`. -/
@[expose]
noncomputable def finThreeFrameTripos : CategoryTheory.SetTripos.{u, u} :=
  toSetTripos finThreeFrameFunctor.{u}

/-- Intuitionistic separation witness: the three-element chain localic tripos
`SetTripos.finThreeFrameFunctor` is not classical. -/
theorem not_isClassicalSetTripos_finThreeFrameFunctor :
    ¬ IsClassicalSetTripos finThreeFrameFunctor.{u} := by
  rw [isClassicalSetTripos_frameFunctor_iff]
  intro hem
  have h1 : (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ = ⊤ :=
    congrArg ULift.down (hem (ULift.up (1 : Fin 3)))
  exact (by decide : ((1 : Fin 3) ⊔ (1 : Fin 3)ᶜ) ≠ ⊤) h1

/-- Non-degeneracy of the three-element chain localic tripos: over every nonempty type `X`, the
fiber `finThreeFrameFunctor.obj (op X)` is nontrivial. -/
theorem nontrivial_finThreeFrameFunctor_obj (X : Type u) [Nonempty X] :
    Nontrivial (finThreeFrameFunctor.{u}.obj (op X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun _ ↦ ULift.up (0 : Fin 3), fun _ ↦ ULift.up (2 : Fin 3), fun h ↦ ?_⟩
  have hx : (0 : Fin 3) = (2 : Fin 3) :=
    congrArg ULift.down (congrFun h x₀)
  exact (by decide : (0 : Fin 3) ≠ (2 : Fin 3)) hx

end SetTripos
