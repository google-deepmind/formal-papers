module

public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import Mathlib.Algebra.Category.MonCat.Limits

import PaperLib.CategoryTheory.RegularCategory.Coslice
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks

/-!
# Algebraically Coherent Categories and Jointly Strongly Epimorphic Pairs

This module develops jointly strongly epimorphic pairs of morphisms, finite limits and binary
coproducts in categories of points `PtCat B`, coequalizers and pushouts in semi-abelian categories,
and Cigoli--Gray--Van der Linden algebraically coherent categories, together with their key
coproduct preservation theorem along `B ⟶ 0` and nontrivial positive (`GrpCat`, `ModuleCat R`,
abelian categories) and negative (`MonCat`) witnesses.

## Main declarations
- `CategoryTheory.IsJointlyStronglyEpi`, `CategoryTheory.isJointlyStronglyEpi_iff`,
  `CategoryTheory.IsJointlyStronglyEpi.symm`, `CategoryTheory.IsJointlyStronglyEpi.of_iso_target`,
  `CategoryTheory.isJointlyStronglyEpi_coprod_inl_inr`,
  `CategoryTheory.isJointlyStronglyEpi_iff_strongEpi_coprod_desc`,
  `CategoryTheory.IsJointlyStronglyEpi.hom_ext`: jointly strongly epimorphic pairs.
- `CategoryTheory.PtCat.mono_iff_mono_hom`, `CategoryTheory.PtCat.hasFiniteLimits`,
  `CategoryTheory.PtCat.preservesFiniteLimits_pullback`,
  `CategoryTheory.PtCat.hasBinaryCoproducts`: monomorphisms, finite limits, pullback
  limit-preservation, and binary coproducts in `PtCat B`.
- `CategoryTheory.IsSemiAbelian.hasCoequalizers`, `CategoryTheory.IsSemiAbelian.hasPushouts`:
  existence of coequalizers and pushouts in every semi-abelian category.
- `CategoryTheory.IsAlgebraicallyCoherent`, `CategoryTheory.isAlgebraicallyCoherent_iff`,
  `CategoryTheory.isAlgebraicallyCoherent_iff_preserves_jointlyStronglyEpi`,
  `CategoryTheory.IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_zero`,
  `CategoryTheory.IsAlgebraicallyCoherent.isColimitBinaryCofanProd`: algebraically coherent
  categories and preservation of binary coproducts by change-of-base along `B ⟶ 0`.
- `CategoryTheory.isAlgebraicallyCoherent_of_abelian`, `ModuleCat.isAlgebraicallyCoherent`,
  `GrpCat.isAlgebraicallyCoherent`, `MonCat.not_isAlgebraicallyCoherent`,
  `CategoryTheory.exists_nontrivial_isAlgebraicallyCoherent`,
  `CategoryTheory.exists_nontrivial_not_isAlgebraicallyCoherent`: positive and negative
  `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open ZeroObject

namespace CategoryTheory

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section JointlyStronglyEpi
universe v u
variable {C : Type u} [Category.{v} C]

/-- Two morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` are jointly strongly epimorphic if any monomorphism
`m : M ⟶ Z` through which both `f` and `g` factor is an isomorphism. -/
def IsJointlyStronglyEpi {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∀ ⦃M : C⦄ (m : M ⟶ Z) [Mono m],
    (∃ u : X ⟶ M, u ≫ m = f) → (∃ v : Y ⟶ M, v ≫ m = g) → IsIso m

/-- Definitional characterization of `CategoryTheory.IsJointlyStronglyEpi`. -/
@[grind =]
lemma isJointlyStronglyEpi_iff {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsJointlyStronglyEpi f g ↔
      ∀ ⦃M : C⦄ (m : M ⟶ Z) [Mono m],
        (∃ u : X ⟶ M, u ≫ m = f) → (∃ v : Y ⟶ M, v ≫ m = g) → IsIso m :=
  Iff.rfl

/-- `IsJointlyStronglyEpi` is symmetric in its two arguments. -/
lemma IsJointlyStronglyEpi.symm {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsJointlyStronglyEpi f g) : IsJointlyStronglyEpi g f :=
  fun _ m _ hv hu ↦ h m hu hv

/-- Postcomposing a jointly strongly epimorphic pair with an isomorphism preserves the property. -/
lemma IsJointlyStronglyEpi.of_iso_target {X Y Z Z' : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsJointlyStronglyEpi f g) (e : Z ≅ Z') :
    IsJointlyStronglyEpi (f ≫ e.hom) (g ≫ e.hom) := by
  intro M m _ ⟨u, hu⟩ ⟨v, hv⟩
  have : IsIso (m ≫ e.inv) := h (m ≫ e.inv)
    ⟨u, by rw [← assoc, hu, assoc, e.hom_inv_id, comp_id]⟩
    ⟨v, by rw [← assoc, hv, assoc, e.hom_inv_id, comp_id]⟩
  have hm : m = (m ≫ e.inv) ≫ e.hom := by rw [assoc, e.inv_hom_id, comp_id]
  rw [hm]; infer_instance

/-- Precomposing with isomorphisms preserves `IsJointlyStronglyEpi`. -/
lemma IsJointlyStronglyEpi.of_iso_source {X X' Y Y' Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsJointlyStronglyEpi f g) (eX : X' ≅ X) (eY : Y' ≅ Y) :
    IsJointlyStronglyEpi (eX.hom ≫ f) (eY.hom ≫ g) := fun _ m _ ⟨u, hu⟩ ⟨v, hv⟩ ↦
  h m ⟨eX.inv ≫ u, by rw [assoc, hu, eX.inv_hom_id_assoc]⟩
    ⟨eY.inv ≫ v, by rw [assoc, hv, eY.inv_hom_id_assoc]⟩

/-- The canonical binary coproduct injections `coprod.inl` and `coprod.inr` are jointly strongly
epimorphic. -/
lemma isJointlyStronglyEpi_coprod_inl_inr (X Y : C) [HasBinaryCoproduct X Y] :
    IsJointlyStronglyEpi (coprod.inl : X ⟶ X ⨿ Y) (coprod.inr : Y ⟶ X ⨿ Y) := by
  intro M m _ ⟨u, hu⟩ ⟨v, hv⟩
  have hrm : coprod.desc u v ≫ m = 𝟙 (X ⨿ Y) :=
    coprod.hom_ext (by rw [coprod.inl_desc_assoc, hu, comp_id])
      (by rw [coprod.inr_desc_assoc, hv, comp_id])
  exact ⟨⟨coprod.desc u v, (cancel_mono m).mp (by rw [assoc, hrm, comp_id, id_comp]), hrm⟩⟩

/-- In a category with equalizers, a jointly strongly epimorphic pair `(f, g)` is jointly
epimorphic. -/
lemma IsJointlyStronglyEpi.hom_ext [HasEqualizers C] {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsJointlyStronglyEpi f g) {a b : Z ⟶ W} (hf : f ≫ a = f ≫ b) (hg : g ≫ a = g ≫ b) :
    a = b := by
  have : IsIso (equalizer.ι a b) :=
    h (equalizer.ι a b) ⟨equalizer.lift f hf, equalizer.lift_ι f hf⟩
      ⟨equalizer.lift g hg, equalizer.lift_ι g hg⟩
  exact (cancel_epi (equalizer.ι a b)).mp (equalizer.condition a b)

/-- In a category with equalizers and pullbacks, `(f, g)` is jointly strongly epimorphic if and
only if `coprod.desc f g : X ⨿ Y ⟶ Z` is a strong epimorphism. -/
theorem isJointlyStronglyEpi_iff_strongEpi_coprod_desc [HasEqualizers C] [HasPullbacks C]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [HasBinaryCoproduct X Y] :
    IsJointlyStronglyEpi f g ↔ StrongEpi (coprod.desc f g) := by
  constructor
  · intro h
    have : Epi (coprod.desc f g) := ⟨fun {W} a b hab ↦
      h.hom_ext (by simpa using coprod.inl ≫= hab) (by simpa using coprod.inr ≫= hab)⟩
    refine StrongEpi.mk' fun A B z hz u v sq ↦ ?_
    let m : pullback v z ⟶ Z := pullback.fst v z
    have : Mono m := pullback.fst_of_mono
    have : IsIso m := h m
      ⟨pullback.lift f (coprod.inl ≫ u) (by rw [← coprod.inl_desc f g, assoc, ← sq.w, assoc]),
        pullback.lift_fst _ _ _⟩
      ⟨pullback.lift g (coprod.inr ≫ u) (by rw [← coprod.inr_desc f g, assoc, ← sq.w, assoc]),
        pullback.lift_fst _ _ _⟩
    exact CommSq.HasLift.mk' ⟨inv m ≫ pullback.snd v z,
      (cancel_mono z).mp (by rw [assoc, assoc, ← pullback.condition, IsIso.inv_hom_id_assoc, sq.w]),
      by rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩
  · intro _ M m _ ⟨u, hu⟩ ⟨v, hv⟩
    have hsq : CommSq (coprod.desc u v) (coprod.desc f g) m (𝟙 Z) :=
      ⟨coprod.hom_ext (by rw [coprod.inl_desc_assoc, hu, coprod.inl_desc_assoc, comp_id])
        (by rw [coprod.inr_desc_assoc, hv, coprod.inr_desc_assoc, comp_id])⟩
    exact ⟨⟨hsq.lift, (cancel_mono m).mp (by rw [assoc, hsq.fac_right, comp_id, id_comp]),
      hsq.fac_right⟩⟩

/-- Transport `IsJointlyStronglyEpi` along an equivalence of categories. -/
lemma IsJointlyStronglyEpi.map_of_isEquivalence {D : Type*} [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsJointlyStronglyEpi f g) : IsJointlyStronglyEpi (F.map f) (F.map g) := by
  intro M m _ ⟨u, hu⟩ ⟨v, hv⟩
  let e : C ≌ D := F.asEquivalence
  let m' : e.inverse.obj M ⟶ Z := e.inverse.map m ≫ e.unitIso.inv.app Z
  have : Mono m' := mono_comp _ _
  have hfac {W : C} {k : W ⟶ Z} {w : F.obj W ⟶ M} (hw : w ≫ m = F.map k) :
      (e.unitIso.hom.app W ≫ e.inverse.map w) ≫ m' = k := by
    dsimp [m']
    rw [assoc, ← e.inverse.map_comp_assoc, hw]
    have hnat : k ≫ e.unitIso.hom.app Z = e.unitIso.hom.app W ≫ e.inverse.map (F.map k) :=
      e.unitIso.hom.naturality k
    rw [← assoc, ← hnat, assoc, Iso.hom_inv_id_app]
    exact comp_id k
  have : IsIso m' := h m' ⟨_, hfac hu⟩ ⟨_, hfac hv⟩
  have : IsIso (e.inverse.map m) := by
    have hm : e.inverse.map m = m' ≫ e.unitIso.hom.app Z := by
      dsimp [m']; rw [assoc, Iso.inv_hom_id_app]; exact (comp_id _).symm
    rw [hm]; infer_instance
  exact isIso_of_reflects_iso m e.inverse

end JointlyStronglyEpi

section PtCatLimitsAndCoproducts
universe v u
variable {C : Type u} [Category.{v} C]

namespace PtCat

/-- In a category with pullbacks, a morphism `u` in `PtCat B` is a monomorphism if and only if
`u.hom` is a monomorphism in `C`. -/
@[simp, grind =]
lemma mono_iff_mono_hom [HasPullbacks C] {B : C} {P Q : PtCat B} (u : P ⟶ Q) :
    Mono u ↔ Mono u.hom := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ (forget B).mono_of_mono_map (inferInstanceAs (Mono u.hom))⟩
  let R : PtCat B := ⟨Limits.pullback u.hom u.hom, pullback.fst u.hom u.hom ≫ P.p,
    pullback.lift P.s P.s rfl, by rw [pullback.lift_fst_assoc, P.sec]⟩
  let p₁ : R ⟶ P := ⟨pullback.fst u.hom u.hom, rfl, pullback.lift_fst P.s P.s rfl⟩
  let p₂ : R ⟶ P := ⟨pullback.snd u.hom u.hom,
    by dsimp [R]; rw [← u.w_p, ← assoc, ← pullback.condition, assoc, u.w_p],
    pullback.lift_snd P.s P.s rfl⟩
  have heq : p₁ = p₂ := (cancel_mono u).mp (hom_ext pullback.condition)
  exact (IsKernelPair.of_hasPullback u.hom).mono_of_eq_fst_snd (congrArg Hom.hom heq)

/-- For any category `C` with finite limits and any object `B : C`, `PtCat B` has finite limits. -/
instance hasFiniteLimits [HasFiniteLimits C] (B : C) : HasFiniteLimits (PtCat B) := by
  have : HasFiniteLimits (Over (Under.mk (𝟙 B))) := inferInstance
  exact hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits
    (Under.overInitialEquivPtCat B).inverse

private def toOver (B : C) : PtCat B ⥤ Over B where
  obj P := Over.mk P.p
  map u := Over.homMk u.hom u.w_p

private instance (B : C) : (toOver B).ReflectsIsomorphisms where
  reflects u hu := by
    have : IsIso ((Over.forget B).map ((toOver B).map u)) := inferInstance
    have : IsIso u.hom := this
    exact isIso_of_isIso_hom u

private noncomputable instance {J : Type*} [Category* J] (B : C) :
    CreatesLimitsOfShape J (toOver B) where
  CreatesLimit {K} := createsLimitOfReflectsIso fun c hc ↦
    let sCone : Cone (K ⋙ toOver B) :=
      { pt := Over.mk (𝟙 B)
        π := { app j := Over.homMk (K.obj j).s (K.obj j).sec
               naturality i j φ := Over.OverMorphism.ext
                 ((id_comp _).trans (K.map φ).w_s.symm) } }
    let sOver := hc.lift sCone
    let P : PtCat B := ⟨c.pt.left, c.pt.hom, sOver.left, Over.w sOver⟩
    let cPt : Cone K :=
      { pt := P
        π := { app j := ⟨(c.π.app j).left, Over.w (c.π.app j),
                 congrArg CommaMorphism.left (hc.fac sCone j)⟩
               naturality i j φ := hom_ext (congrArg CommaMorphism.left (c.π.naturality φ)) } }
    { liftedCone := cPt
      validLift := Cone.ext
        (Over.isoMk (Iso.refl _) (by
          change 𝟙 c.pt.left ≫ c.pt.hom = c.pt.hom
          exact id_comp _))
        fun j ↦ Over.OverMorphism.ext (by
          change (c.π.app j).left = 𝟙 c.pt.left ≫ (c.π.app j).left
          exact (id_comp _).symm)
      makesLimit :=
        { lift t :=
            let m := hc.lift ((toOver B).mapCone t)
            let mLeft : t.pt.obj ⟶ c.pt.left := m.left
            let stOver : sCone.pt ⟶ c.pt := Over.homMk (U := sCone.pt) (t.pt.s ≫ mLeft)
              ((assoc t.pt.s mLeft c.pt.hom).trans
                ((congrArg (t.pt.s ≫ ·) (Over.w m : mLeft ≫ c.pt.hom = t.pt.p)).trans t.pt.sec))
            ⟨mLeft, Over.w m, congrArg CommaMorphism.left
              (hc.hom_ext (f := stOver) (f' := sOver) fun j ↦
                Over.OverMorphism.ext <| by
                  have hfac1 : mLeft ≫ (c.π.app j).left = (t.π.app j).hom :=
                    congrArg CommaMorphism.left (hc.fac ((toOver B).mapCone t) j)
                  have hfac2 : sOver.left ≫ (c.π.app j).left = (K.obj j).s :=
                    congrArg CommaMorphism.left (hc.fac sCone j)
                  rw [Over.comp_left, Over.comp_left]
                  exact (assoc t.pt.s mLeft (c.π.app j).left).trans
                    (((congrArg (t.pt.s ≫ ·) hfac1).trans (t.π.app j).w_s).trans hfac2.symm))⟩
          fac t j := hom_ext (congrArg CommaMorphism.left (hc.fac ((toOver B).mapCone t) j))
          uniq t m hm := hom_ext <| congrArg CommaMorphism.left <|
            hc.uniq ((toOver B).mapCone t) (Over.homMk m.hom m.w_p) fun j ↦
              Over.OverMorphism.ext (congrArg Hom.hom (hm j)) } }

/-- For every morphism `f : E ⟶ B` in a finitely complete category `C`, the change-of-base functor
`PtCat.pullback f : PtCat B ⥤ PtCat E` preserves finite limits. -/
instance preservesFiniteLimits_pullback [HasFiniteLimits C] {E B : C} (f : E ⟶ B) :
    PreservesFiniteLimits (PtCat.pullback f) where
  preservesFiniteLimits J _ _ := by
    let e : PtCat.pullback f ⋙ toOver E ≅ toOver B ⋙ Over.pullback f :=
      NatIso.ofComponents
        (fun P ↦ Over.isoMk (Iso.refl _) (by
          change 𝟙 (Limits.pullback P.p f) ≫ pullback.snd P.p f = pullback.snd P.p f
          exact id_comp _))
        fun {P Q} u ↦ Over.OverMorphism.ext <| by
          have h1 : ((PtCat.pullback f).map u).hom ≫ 𝟙 (Limits.pullback Q.p f) =
              ((PtCat.pullback f).map u).hom := comp_id _
          have h2 : 𝟙 (Limits.pullback P.p f) ≫
              ((Over.pullback f).map ((toOver B).map u)).left =
              ((Over.pullback f).map ((toOver B).map u)).left := id_comp _
          have h3 : ((PtCat.pullback f).map u).hom =
              ((Over.pullback f).map ((toOver B).map u)).left :=
            (PtCat.pullback_map_hom f u).trans
              (Over.pullback_map_left f ((toOver B).obj P) (k := (toOver B).map u)).symm
          exact h1.trans (h3.trans h2.symm)
    have : PreservesLimitsOfShape J (PtCat.pullback f ⋙ toOver E) :=
      preservesLimitsOfShape_of_natIso e.symm
    exact preservesLimitsOfShape_of_reflects_of_preserves (PtCat.pullback f) (toOver E)

/-- In a category `C` with pushouts, `PtCat B` has binary coproducts, constructed via pushout of
the sections `P₁.s` and `P₂.s` over `B`. -/
instance hasBinaryCoproducts [HasPushouts C] (B : C) : HasBinaryCoproducts (PtCat B) := by
  have : ∀ {P₁ P₂ : PtCat B}, HasColimit (pair P₁ P₂) := fun {P₁ P₂} ↦ by
    let Q : PtCat B :=
      { obj := pushout P₁.s P₂.s
        p := pushout.desc P₁.p P₂.p (by rw [P₁.sec, P₂.sec])
        s := P₁.s ≫ pushout.inl P₁.s P₂.s
        sec := by rw [assoc, pushout.inl_desc, P₁.sec] }
    let i₁ : P₁ ⟶ Q := ⟨pushout.inl P₁.s P₂.s, pushout.inl_desc _ _ _, rfl⟩
    let i₂ : P₂ ⟶ Q := ⟨pushout.inr P₁.s P₂.s, pushout.inr_desc _ _ _, pushout.condition.symm⟩
    exact ⟨⟨⟨BinaryCofan.mk i₁ i₂, BinaryCofan.IsColimit.mk _
      (fun f g ↦ ⟨pushout.desc f.hom g.hom (f.w_s.trans g.w_s.symm),
        pushout.hom_ext
          (by rw [pushout.inl_desc_assoc, f.w_p]; exact (pushout.inl_desc P₁.p P₂.p _).symm)
          (by rw [pushout.inr_desc_assoc, g.w_p]; exact (pushout.inr_desc P₁.p P₂.p _).symm),
        by dsimp [Q]; rw [assoc, pushout.inl_desc, f.w_s]⟩)
      (fun f g ↦ hom_ext (pushout.inl_desc _ _ _))
      (fun f g ↦ hom_ext (pushout.inr_desc _ _ _))
      (fun f g m hm₁ hm₂ ↦ hom_ext (pushout.hom_ext
        ((congrArg Hom.hom hm₁).trans (pushout.inl_desc _ _ _).symm)
        ((congrArg Hom.hom hm₂).trans (pushout.inr_desc _ _ _).symm)))⟩⟩⟩
  exact hasBinaryCoproducts_of_hasColimit_pair (PtCat B)

end PtCat
end PtCatLimitsAndCoproducts

section SemiAbelianColimits
universe v u
variable {C : Type u} [Category.{v} C]

private lemma isInternalEqRel_of_reflexive_of_isProtomodular [HasZeroMorphisms C]
    [HasFiniteLimits C] (hP : IsProtomodular C) {R X : C} {r₀ r₁ : R ⟶ X}
    (hmono : Mono (Limits.prod.lift r₀ r₁)) {δ : X ⟶ R} (hδ₀ : δ ≫ r₀ = 𝟙 X)
    (hδ₁ : δ ≫ r₁ = 𝟙 X) : IsInternalEqRel r₀ r₁ := by
  have hB : IsBournProtomodular C := hP.isBournProtomodular
  have bourn_factor {E B : C} (f : E ⟶ B) (Q : PtCat B) (φ : Q.obj ⟶ Limits.prod X X)
      (sR : B ⟶ R) (hsR : Q.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁)
      (kR : pullback Q.p f ⟶ R) (hkR : pullback.fst Q.p f ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) :
      ∃ d : Q.obj ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
    let m := pullback.fst φ (Limits.prod.lift r₀ r₁)
    have : Mono m := pullback.fst_of_mono
    let P : PtCat B := ⟨pullback φ (Limits.prod.lift r₀ r₁), m ≫ Q.p,
      pullback.lift Q.s sR hsR, by rw [pullback.lift_fst_assoc, Q.sec]⟩
    let u : P ⟶ Q := ⟨m, rfl, pullback.lift_fst Q.s sR hsR⟩
    have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
    let k' : pullback Q.p f ⟶ P.obj := pullback.lift (pullback.fst Q.p f) kR hkR
    have hk' : k' ≫ P.p = pullback.snd Q.p f ≫ f := by
      change pullback.lift (pullback.fst Q.p f) kR hkR ≫ (m ≫ Q.p) = pullback.snd Q.p f ≫ f
      rw [pullback.lift_fst_assoc, pullback.condition]
    let invPb : pullback Q.p f ⟶ pullback P.p f := pullback.lift k' (pullback.snd Q.p f) hk'
    let mapPb : pullback P.p f ⟶ pullback Q.p f :=
      pullback.lift (pullback.fst P.p f ≫ m) (pullback.snd P.p f)
        (by rw [assoc, pullback.condition])
    have h1 : mapPb ≫ invPb = 𝟙 (pullback P.p f) := by
      refine pullback.hom_ext ?_ ?_
      · rw [id_comp, assoc, pullback.lift_fst, ← cancel_mono m]
        have hfst3 : k' ≫ m = pullback.fst Q.p f := pullback.lift_fst _ _ _
        rw [assoc, hfst3]
        exact pullback.lift_fst _ _ _
      · rw [id_comp, assoc, pullback.lift_snd]
        exact pullback.lift_snd _ _ _
    have h2 : invPb ≫ mapPb = 𝟙 (pullback Q.p f) := by
      refine pullback.hom_ext ?_ ?_
      · rw [id_comp, assoc]
        have hfst2 : mapPb ≫ pullback.fst Q.p f = pullback.fst P.p f ≫ m :=
          pullback.lift_fst _ _ _
        rw [hfst2, ← assoc, pullback.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [id_comp, assoc]
        have hsnd2 : mapPb ≫ pullback.snd Q.p f = pullback.snd P.p f :=
          pullback.lift_snd _ _ _
        rw [hsnd2, pullback.lift_snd]
    have hIsoMapPb : IsIso mapPb := ⟨⟨invPb, h1, h2⟩⟩
    have : IsIso ((PtCat.pullback f).map u).hom := by
      rw [PtCat.pullback_map_hom]; exact hIsoMapPb
    have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
    have : IsIso m :=
      (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))
    let d : Q.obj ⟶ R := inv m ≫ pullback.snd φ (Limits.prod.lift r₀ r₁)
    have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
      dsimp [d, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
      by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩
  let Qsym : PtCat R := ⟨pullback r₀ r₀, pullback.fst r₀ r₀,
    pullback.lift (𝟙 R) (𝟙 R) rfl, pullback.lift_fst _ _ _⟩
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := bourn_factor δ Qsym
    (Limits.prod.lift (pullback.fst r₀ r₀ ≫ r₁) (pullback.snd r₀ r₀ ≫ r₁)) (r₁ ≫ δ)
    (Limits.prod.hom_ext (by simp [Qsym, hδ₀]) (by simp [Qsym, hδ₁]))
    (pullback.fst Qsym.p δ ≫ pullback.snd r₀ r₀)
    (Limits.prod.hom_ext (by
      have hc1 : pullback.fst Qsym.p δ ≫ pullback.fst r₀ r₀ = pullback.snd Qsym.p δ ≫ δ :=
        pullback.condition
      dsimp [Qsym] at hc1 ⊢
      rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₁,
        comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₀, comp_id])
      (by simp [Qsym]))
  let Qtr : PtCat R := ⟨pullback r₁ r₀, pullback.fst r₁ r₀,
    pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]), pullback.lift_fst _ _ _⟩
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := bourn_factor δ Qtr
    (Limits.prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)) (𝟙 R)
    (Limits.prod.hom_ext (by simp [Qtr]) (by simp [Qtr, hδ₁]))
    (pullback.fst Qtr.p δ ≫ pullback.snd r₁ r₀)
    (Limits.prod.hom_ext (by
      have hc1 : pullback.fst Qtr.p δ ≫ pullback.fst r₁ r₀ = pullback.snd Qtr.p δ ≫ δ :=
        pullback.condition
      dsimp [Qtr] at hc1 ⊢
      rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₀,
        comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₁, comp_id])
      (by simp [Qtr]))
  refine (isInternalEqRel_iff r₀ r₁).mpr ⟨fun W u v hu₀ hu₁ ↦
    (cancel_mono (Limits.prod.lift r₀ r₁)).mp
      (Limits.prod.hom_ext (by simp [hu₀]) (by simp [hu₁])), ⟨δ, hδ₀, hδ₁⟩, ?_, ?_⟩
  · let uσ : R ⟶ Qsym.obj := pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id])
    exact ⟨uσ ≫ dsym, by simp [uσ, hdsym₀], by simp [uσ, hdsym₁, hδ₁]⟩
  · exact fun W a b hab ↦ ⟨pullback.lift a b hab ≫ dtr, by simp [hdtr₀], by simp [hdtr₁]⟩

/-- Every semi-abelian category has all coequalizers. -/
theorem IsSemiAbelian.hasCoequalizers [HasZeroMorphisms C] (hC : IsSemiAbelian C) :
    HasCoequalizers C := by
  have := hC.regular
  have := hC.hasBinaryCoproducts
  have : ∀ {X Y : C} {u v : X ⟶ Y}, HasColimit (parallelPair u v) := fun {X Y u v} ↦ by
    let φ : X ⨿ Y ⟶ Limits.prod Y Y :=
      coprod.desc (Limits.prod.lift u v) (Limits.prod.lift (𝟙 Y) (𝟙 Y))
    let fac := Regular.strongEpiMonoFactorisation φ
    let r₀ : fac.I ⟶ Y := fac.m ≫ Limits.prod.fst
    let r₁ : fac.I ⟶ Y := fac.m ≫ Limits.prod.snd
    have hmono : Mono (Limits.prod.lift r₀ r₁) := by
      have heq : Limits.prod.lift r₀ r₁ = fac.m := Limits.prod.hom_ext (by simp [r₀]) (by simp [r₁])
      rw [heq]; exact fac.m_mono
    have hδ₀ : (coprod.inr ≫ fac.e) ≫ r₀ = 𝟙 Y := by
      dsimp [r₀]; rw [assoc, ← assoc fac.e, fac.fac]; simp [φ]
    have hδ₁ : (coprod.inr ≫ fac.e) ≫ r₁ = 𝟙 Y := by
      dsimp [r₁]; rw [assoc, ← assoc fac.e, fac.fac]; simp [φ]
    obtain ⟨Q, f, hkp⟩ := hC.isBarrExact.exists_isKernelPair
      (isInternalEqRel_of_reflexive_of_isProtomodular hC.isProtomodular hmono hδ₀ hδ₁)
    have : HasCoequalizer r₀ r₁ := Regular.hasCoequalizer_of_isKernelPair hkp
    let π : Y ⟶ coequalizer r₀ r₁ := coequalizer.π r₀ r₁
    have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
    have hu_eq : (coprod.inl ≫ fac.e) ≫ r₀ = u := by
      dsimp [r₀]; rw [assoc, ← assoc fac.e, fac.fac]; simp [φ]
    have hv_eq : (coprod.inl ≫ fac.e) ≫ r₁ = v := by
      dsimp [r₁]; rw [assoc, ← assoc fac.e, fac.fac]; simp [φ]
    have hw : u ≫ π = v ≫ π := by
      let l : X ⟶ fac.I := coprod.inl ≫ fac.e
      calc u ≫ π = (l ≫ r₀) ≫ π := by rw [hu_eq]
        _ = l ≫ (r₀ ≫ π) := assoc l r₀ π
        _ = l ≫ (r₁ ≫ π) := congrArg (l ≫ ·) (coequalizer.condition r₀ r₁)
        _ = (l ≫ r₁) ≫ π := (assoc l r₁ π).symm
        _ = v ≫ π := by rw [hv_eq]
    have hcoeq (s : Cofork u v) : r₀ ≫ s.π = r₁ ≫ s.π := by
      rw [← cancel_epi fac.e]
      refine coprod.hom_ext ?_ ?_
      · rw [← assoc, ← assoc, hu_eq, ← assoc, ← assoc, hv_eq, s.condition]
      · rw [← assoc, ← assoc, hδ₀, ← assoc, ← assoc, hδ₁]
    exact ⟨⟨⟨Cofork.ofπ π hw, Cofork.IsColimit.mk _
      (fun s ↦ coequalizer.desc s.π (hcoeq s))
      (fun s ↦ coequalizer.π_desc s.π (hcoeq s))
      (fun s m hm ↦ (cancel_epi π).mp (hm.trans (coequalizer.π_desc s.π (hcoeq s)).symm))⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair C

/-- Every semi-abelian category has all pushouts. -/
theorem IsSemiAbelian.hasPushouts [HasZeroMorphisms C] (hC : IsSemiAbelian C) : HasPushouts C := by
  have := hC.hasBinaryCoproducts
  have := hC.hasCoequalizers
  exact hasPushouts_of_hasBinaryCoproducts_of_hasCoequalizers C

end SemiAbelianColimits

section AlgebraicallyCoherent
universe v u
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A finitely complete category `C` is algebraically coherent (Cigoli--Gray--Van der Linden 2015)
if for every morphism `f : X ⟶ Y` in `C`, the change-of-base functor `PtCat.pullback f` preserves
finite limits and jointly strongly epimorphic pairs of morphisms. -/
def IsAlgebraicallyCoherent [HasFiniteLimits C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    PreservesFiniteLimits (PtCat.pullback f) ∧
      ∀ ⦃A B Z : PtCat Y⦄ (u : A ⟶ Z) (v : B ⟶ Z),
        IsJointlyStronglyEpi u v →
          IsJointlyStronglyEpi ((PtCat.pullback f).map u) ((PtCat.pullback f).map v)

/-- Definitional characterization of `CategoryTheory.IsAlgebraicallyCoherent`. -/
@[grind =]
lemma isAlgebraicallyCoherent_iff [HasFiniteLimits C] :
    IsAlgebraicallyCoherent C ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
        PreservesFiniteLimits (PtCat.pullback f) ∧
          ∀ ⦃A B Z : PtCat Y⦄ (u : A ⟶ Z) (v : B ⟶ Z),
            IsJointlyStronglyEpi u v →
              IsJointlyStronglyEpi ((PtCat.pullback f).map u) ((PtCat.pullback f).map v) :=
  Iff.rfl

/-- Since `PtCat.pullback f` always preserves finite limits in any finitely complete category,
`IsAlgebraicallyCoherent C` is equivalent to `PtCat.pullback f` preserving jointly strongly
epimorphic pairs for every `f`. -/
theorem isAlgebraicallyCoherent_iff_preserves_jointlyStronglyEpi [HasFiniteLimits C] :
    IsAlgebraicallyCoherent C ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) ⦃A B Z : PtCat Y⦄ (u : A ⟶ Z) (v : B ⟶ Z),
        IsJointlyStronglyEpi u v →
          IsJointlyStronglyEpi ((PtCat.pullback f).map u) ((PtCat.pullback f).map v) :=
  ⟨fun h _ _ f _ _ _ u v huv ↦ (h f).2 u v huv,
    fun h _ _ f ↦ ⟨inferInstance, fun _ _ _ u v huv ↦ h f u v huv⟩⟩

section BinaryCoproductsAlongZero
variable [HasZeroMorphisms C] [HasZeroObject C] [HasFiniteLimits C]

/-- Natural isomorphism identifying `PtCat.pullback (0 : (0 : C) ⟶ B) ⋙ PtCat.forget 0` with
`PtCat.kerFunctor B`. -/
noncomputable def PtCat.pullbackZeroForgetIsoKerFunctor (B : C) :
    PtCat.pullback (0 : (0 : C) ⟶ B) ⋙ PtCat.forget (0 : C) ≅ PtCat.kerFunctor B :=
  NatIso.ofComponents
    (fun P ↦
      let e0 : Limits.pullback P.p (0 : (0 : C) ⟶ B) ≅ kernel P.p :=
        { hom := kernel.lift P.p (pullback.fst P.p (0 : (0 : C) ⟶ B))
            ((pullback.condition (f := P.p) (g := (0 : (0 : C) ⟶ B))).trans comp_zero)
          inv := pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm)
          hom_inv_id := pullback.hom_ext
            (by rw [assoc, pullback.lift_fst, kernel.lift_ι, id_comp])
            ((isZero_zero C).eq_of_tgt _ _)
          inv_hom_id := equalizer.hom_ext
            (by rw [assoc, kernel.lift_ι, pullback.lift_fst, id_comp]) }
      e0)
    (fun {P Q} u ↦ equalizer.hom_ext
      (show ((pullback.lift (pullback.fst P.p 0 ≫ u.hom) (pullback.snd P.p 0) _ ≫
          kernel.lift Q.p (pullback.fst Q.p 0) _) ≫ kernel.ι Q.p) =
          (kernel.lift P.p (pullback.fst P.p 0) _ ≫
            kernel.lift Q.p (kernel.ι P.p ≫ u.hom) _) ≫ kernel.ι Q.p by
        rw [assoc, kernel.lift_ι, assoc, kernel.lift_ι, pullback.lift_fst, kernel.lift_ι_assoc]))

/-- In an algebraically coherent category with a zero object and finite limits, `PtCat.kerFunctor B`
preserves jointly strongly epimorphic pairs. -/
lemma IsAlgebraicallyCoherent.kerFunctor_preserves_jointlyStronglyEpi
    (hC : IsAlgebraicallyCoherent C) (B : C) {P₁ P₂ Z : PtCat B} (u : P₁ ⟶ Z) (v : P₂ ⟶ Z)
    (huv : IsJointlyStronglyEpi u v) :
    IsJointlyStronglyEpi ((PtCat.kerFunctor B).map u) ((PtCat.kerFunctor B).map v) := by
  let F := PtCat.pullback (0 : (0 : C) ⟶ B) ⋙ PtCat.forget (0 : C)
  have : (PtCat.forget (0 : C)).IsEquivalence := PtCat.zeroEquiv.isEquivalence_functor
  have h2 : IsJointlyStronglyEpi (F.map u) (F.map v) :=
    ((hC (0 : (0 : C) ⟶ B)).2 u v huv).map_of_isEquivalence (PtCat.forget (0 : C))
  let e := PtCat.pullbackZeroForgetIsoKerFunctor B
  have h3 := (h2.of_iso_target (e.app Z)).of_iso_source (e.app P₁).symm (e.app P₂).symm
  have hnat {P : PtCat B} (w : P ⟶ Z) :
      (e.app P).symm.hom ≫ F.map w ≫ (e.app Z).hom = (PtCat.kerFunctor B).map w := by
    change e.inv.app P ≫ F.map w ≫ e.hom.app Z = (PtCat.kerFunctor B).map w
    rw [e.hom.naturality w, Iso.inv_hom_id_app_assoc]
  rwa [hnat u, hnat v] at h3

/-- The canonical trivial point `(A ⨯ B, prod.snd, prod.lift 0 (𝟙 B))` in `PtCat B`. -/
@[simps]
noncomputable def PtCat.prodPoint (A B : C) : PtCat B where
  obj := A ⨯ B
  p := Limits.prod.snd
  s := Limits.prod.lift 0 (𝟙 B)
  sec := Limits.prod.lift_snd _ _

/-- The canonical morphism `PtCat.prodPoint A B ⟶ PtCat.prodPoint A' B` induced by `f : A ⟶ A'`. -/
@[simps]
noncomputable def PtCat.prodPointMap {A A' : C} (B : C) (f : A ⟶ A') :
    PtCat.prodPoint A B ⟶ PtCat.prodPoint A' B where
  hom := Limits.prod.map f (𝟙 B)
  w_p := by change Limits.prod.map f (𝟙 B) ≫ (Limits.prod.snd : A' ⨯ B ⟶ B) = _; simp
  w_s := Limits.prod.hom_ext
    (by change ((Limits.prod.lift 0 (𝟙 B) : B ⟶ A ⨯ B) ≫ Limits.prod.map f (𝟙 B)) ≫
          Limits.prod.fst = _
        simp)
    (by change ((Limits.prod.lift 0 (𝟙 B) : B ⟶ A ⨯ B) ≫ Limits.prod.map f (𝟙 B)) ≫
          Limits.prod.snd = _
        simp)

/-- The canonical isomorphism `A ≅ (PtCat.kerFunctor B).obj (PtCat.prodPoint A B)`. -/
noncomputable def PtCat.kerProdPointIso (A B : C) :
    A ≅ (PtCat.kerFunctor B).obj (PtCat.prodPoint A B) :=
  let sndAB : Limits.prod A B ⟶ B := Limits.prod.snd
  let e0 : A ≅ kernel sndAB :=
    { hom := kernel.lift sndAB (Limits.prod.lift (𝟙 A) 0) (Limits.prod.lift_snd (𝟙 A) 0)
      inv := kernel.ι sndAB ≫ Limits.prod.fst
      hom_inv_id := by rw [kernel.lift_ι_assoc, Limits.prod.lift_fst]
      inv_hom_id := equalizer.hom_ext (Limits.prod.hom_ext
        (by rw [assoc, assoc, kernel.lift_ι_assoc, Limits.prod.lift_fst, comp_id, id_comp])
        (by rw [assoc, assoc, kernel.lift_ι_assoc, Limits.prod.lift_snd, comp_zero, id_comp]
            exact (kernel.condition sndAB).symm)) }
  e0

/-- In a semi-abelian algebraically coherent category `C`, for any objects `A, A', B : C`, the
canonical binary cofan in `PtCat B` with vertex `PtCat.prodPoint (A ⨿ A') B` and injections
`PtCat.prodPointMap B coprod.inl`, `PtCat.prodPointMap B coprod.inr` is a binary coproduct cocone
in `PtCat B`. -/
noncomputable def IsAlgebraicallyCoherent.isColimitBinaryCofanProd (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) (A A' B : C) :
    let _ := hSemi.hasBinaryCoproducts
    IsColimit (BinaryCofan.mk
      (PtCat.prodPointMap B (coprod.inl : A ⟶ A ⨿ A'))
      (PtCat.prodPointMap B (coprod.inr : A' ⟶ A ⨿ A'))) := by
  have := hSemi.hasBinaryCoproducts
  have := hSemi.hasPushouts
  let P₁ := PtCat.prodPoint A B; let P₂ := PtCat.prodPoint A' B
  let Q := PtCat.prodPoint (A ⨿ A') B
  let j₁ : P₁ ⟶ Q := PtCat.prodPointMap B coprod.inl
  let j₂ : P₂ ⟶ Q := PtCat.prodPointMap B coprod.inr
  let c : P₁ ⨿ P₂ ⟶ Q := coprod.desc j₁ j₂
  let e₁ := PtCat.kerProdPointIso A B; let e₂ := PtCat.kerProdPointIso A' B
  let eQ := PtCat.kerProdPointIso (A ⨿ A') B
  have hJSE' := (hCoh.kerFunctor_preserves_jointlyStronglyEpi B _ _
    (isJointlyStronglyEpi_coprod_inl_inr P₁ P₂)).of_iso_source e₁ e₂
  let r : A ⨿ A' ⟶ (PtCat.kerFunctor B).obj (P₁ ⨿ P₂) :=
    coprod.desc (e₁.hom ≫ (PtCat.kerFunctor B).map coprod.inl)
      (e₂.hom ≫ (PtCat.kerFunctor B).map coprod.inr)
  have hr_strong : StrongEpi r :=
    (isJointlyStronglyEpi_iff_strongEpi_coprod_desc _ _).mp hJSE'
  have hr_leg {X : C} (k : X ⟶ A ⨿ A') :
      (PtCat.kerProdPointIso X B).hom ≫ (PtCat.kerFunctor B).map (PtCat.prodPointMap B k) ≫
        eQ.inv = k := by
    let sndX : Limits.prod X B ⟶ B := Limits.prod.snd
    let sndQ : Limits.prod (A ⨿ A') B ⟶ B := Limits.prod.snd
    have hw : (kernel.ι sndX ≫ Limits.prod.map k (𝟙 B)) ≫ sndQ = 0 := by
      rw [assoc, Limits.prod.map_snd, comp_id, kernel.condition]
    change kernel.lift sndX (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift_snd (𝟙 X) 0) ≫
      kernel.lift sndQ (kernel.ι sndX ≫ Limits.prod.map k (𝟙 B)) hw ≫
      (kernel.ι sndQ ≫ Limits.prod.fst) = k
    rw [← assoc (kernel.lift sndQ _ hw), kernel.lift_ι, assoc, kernel.lift_ι_assoc,
      Limits.prod.lift_map_assoc, comp_id, id_comp, Limits.prod.lift_fst]
  have hr_comp : r ≫ (PtCat.kerFunctor B).map c ≫ eQ.inv = 𝟙 (A ⨿ A') :=
    coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, assoc, ← (PtCat.kerFunctor B).map_comp_assoc, coprod.inl_desc,
            comp_id]; exact hr_leg coprod.inl)
      (by rw [coprod.inr_desc_assoc, assoc, ← (PtCat.kerFunctor B).map_comp_assoc, coprod.inr_desc,
            comp_id]; exact hr_leg coprod.inr)
  have : Mono r := mono_of_mono_fac hr_comp
  have : IsIso r := isIso_of_mono_of_strongEpi r
  have : IsIso ((PtCat.kerFunctor B).map c ≫ eQ.inv) := by
    have heq : (PtCat.kerFunctor B).map c ≫ eQ.inv = inv r :=
      (cancel_epi r).mp (by rw [hr_comp, IsIso.hom_inv_id])
    rw [heq]; infer_instance
  have : IsIso ((PtCat.kerFunctor B).map c) := by
    have heq : (PtCat.kerFunctor B).map c = ((PtCat.kerFunctor B).map c ≫ eQ.inv) ≫ eQ.hom := by
      rw [assoc, eQ.inv_hom_id, comp_id]
    rw [heq]; infer_instance
  have : (PtCat.kerFunctor B).ReflectsIsomorphisms :=
    hSemi.isProtomodular.kerFunctor_reflectsIsomorphisms B
  have : IsIso c := isIso_of_reflects_iso c (PtCat.kerFunctor B)
  exact IsColimit.ofIsoColimit (coprodIsCoprod P₁ P₂)
    (Cocone.ext (asIso c) fun j ↦ by
      rcases j with ⟨_ | _⟩
      · exact coprod.inl_desc j₁ j₂
      · exact coprod.inr_desc j₁ j₂)

private noncomputable def PtCat.pullbackZeroObjIsoProdPoint (A B : C) :
    (PtCat.pullback (0 : B ⟶ (0 : C))).obj (PtCat.zeroInverse.obj A) ≅ PtCat.prodPoint A B :=
  let P₀ := PtCat.zeroInverse.obj A
  let zB : B ⟶ (0 : C) := 0
  let e0 : Limits.pullback (0 : A ⟶ (0 : C)) zB ≅ Limits.prod A B :=
    { hom := Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) zB)
        (pullback.snd (0 : A ⟶ (0 : C)) zB)
      inv := pullback.lift (Limits.prod.fst : Limits.prod A B ⟶ A)
        (Limits.prod.snd : Limits.prod A B ⟶ B) ((isZero_zero C).eq_of_tgt _ _)
      hom_inv_id := pullback.hom_ext
        (by rw [id_comp, assoc, pullback.lift_fst, Limits.prod.lift_fst])
        (by rw [id_comp, assoc, pullback.lift_snd, Limits.prod.lift_snd])
      inv_hom_id := Limits.prod.hom_ext
        (by rw [id_comp, assoc, Limits.prod.lift_fst, pullback.lift_fst])
        (by rw [id_comp, assoc, Limits.prod.lift_snd, pullback.lift_snd]) }
  PtCat.isoMk e0
    (by change Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) zB)
          (pullback.snd (0 : A ⟶ (0 : C)) zB) ≫ Limits.prod.snd = pullback.snd (0 : A ⟶ (0 : C)) zB
        exact Limits.prod.lift_snd _ _)
    (Limits.prod.hom_ext
      (by have hfst : pullback.lift (0 ≫ (0 : (0 : C) ⟶ A)) (𝟙 B)
              ((isZero_zero C).eq_of_tgt _ _) ≫
              pullback.fst (0 : A ⟶ (0 : C)) zB = 0 := by
            rw [pullback.lift_fst, comp_zero]
          change (pullback.lift (0 ≫ (0 : (0 : C) ⟶ A)) (𝟙 B) _ ≫
            Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) zB)
              (pullback.snd (0 : A ⟶ (0 : C)) zB)) ≫ Limits.prod.fst =
            Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.fst
          rw [assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, hfst])
      (by have hsnd : pullback.lift (0 ≫ (0 : (0 : C) ⟶ A)) (𝟙 B)
              ((isZero_zero C).eq_of_tgt _ _) ≫
              pullback.snd (0 : A ⟶ (0 : C)) zB = 𝟙 B := pullback.lift_snd _ _ _
          change (pullback.lift (0 ≫ (0 : (0 : C) ⟶ A)) (𝟙 B) _ ≫
            Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) zB)
              (pullback.snd (0 : A ⟶ (0 : C)) zB)) ≫ Limits.prod.snd =
            Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.snd
          rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, hsnd]))

/-- In a semi-abelian algebraically coherent category `C`, the change-of-base functor
`PtCat.pullback (0 : B ⟶ (0 : C)) : PtCat 0 ⥤ PtCat B` preserves binary coproducts. -/
theorem IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_zero (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) (B : C) :
    PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C))) := by
  have := hSemi.hasBinaryCoproducts
  have := hSemi.hasPushouts
  let F := PtCat.pullback (0 : B ⟶ (0 : C))
  let G : C ⥤ PtCat B :=
    { obj A := PtCat.prodPoint A B
      map f := PtCat.prodPointMap B f
      map_id A := PtCat.hom_ext (Limits.prod.hom_ext
        (by change Limits.prod.map (𝟙 A) (𝟙 B) ≫ Limits.prod.fst =
              𝟙 (Limits.prod A B) ≫ Limits.prod.fst
            rw [Limits.prod.map_fst, id_comp, comp_id])
        (by change Limits.prod.map (𝟙 A) (𝟙 B) ≫ Limits.prod.snd =
              𝟙 (Limits.prod A B) ≫ Limits.prod.snd
            rw [Limits.prod.map_snd, id_comp, comp_id]))
      map_comp f g := PtCat.hom_ext (Limits.prod.hom_ext
        (by change Limits.prod.map (f ≫ g) (𝟙 B) ≫ Limits.prod.fst =
              (Limits.prod.map f (𝟙 B) ≫ Limits.prod.map g (𝟙 B)) ≫ Limits.prod.fst
            rw [Limits.prod.map_fst, assoc, Limits.prod.map_fst, Limits.prod.map_fst_assoc])
        (by change Limits.prod.map (f ≫ g) (𝟙 B) ≫ Limits.prod.snd =
              (Limits.prod.map f (𝟙 B) ≫ Limits.prod.map g (𝟙 B)) ≫ Limits.prod.snd
            rw [Limits.prod.map_snd, assoc, Limits.prod.map_snd, Limits.prod.map_snd_assoc,
              id_comp])) }
  have hG : PreservesColimitsOfShape (Discrete WalkingPair) G := by
    refine ⟨fun {K} ↦ ?_⟩
    let X := K.obj ⟨WalkingPair.left⟩; let Y := K.obj ⟨WalkingPair.right⟩
    suffices PreservesColimit (pair X Y) G from
      preservesColimit_of_iso_diagram G (diagramIsoPair K).symm
    refine preservesColimit_of_preserves_colimit_cocone (coprodIsCoprod X Y) ?_
    refine (isColimitMapCoconeBinaryCofanEquiv G coprod.inl coprod.inr).symm ?_
    exact hCoh.isColimitBinaryCofanProd hSemi X Y B
  let eNat : PtCat.zeroInverse ⋙ F ≅ G :=
    NatIso.ofComponents (fun A ↦ PtCat.pullbackZeroObjIsoProdPoint A B)
      (fun {A A'} f ↦
        let mapZeroF : Limits.pullback (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C)) ⟶
            Limits.pullback (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)) :=
          (F.map (PtCat.zeroInverse.map f)).hom
        PtCat.hom_ext (Limits.prod.hom_ext
          (by have h1 : mapZeroF ≫ pullback.fst (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)) =
                  pullback.fst (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C)) ≫ f :=
                (congrArg (· ≫ pullback.fst (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (PtCat.pullback_map_hom _ _)).trans (pullback.lift_fst _ _ _)
              change (mapZeroF ≫
                Limits.prod.lift (pullback.fst (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (pullback.snd (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))) ≫ Limits.prod.fst =
                (Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (pullback.snd (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C))) ≫
                  Limits.prod.map f (𝟙 B)) ≫ Limits.prod.fst
              rw [assoc, Limits.prod.lift_fst, h1, assoc, Limits.prod.map_fst,
                Limits.prod.lift_fst_assoc])
          (by have h1 : mapZeroF ≫ pullback.snd (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)) =
                  pullback.snd (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C)) :=
                (congrArg (· ≫ pullback.snd (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (PtCat.pullback_map_hom _ _)).trans (pullback.lift_snd _ _ _)
              change (mapZeroF ≫
                Limits.prod.lift (pullback.fst (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (pullback.snd (0 : A' ⟶ (0 : C)) (0 : B ⟶ (0 : C)))) ≫ Limits.prod.snd =
                (Limits.prod.lift (pullback.fst (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C)))
                  (pullback.snd (0 : A ⟶ (0 : C)) (0 : B ⟶ (0 : C))) ≫
                  Limits.prod.map f (𝟙 B)) ≫ Limits.prod.snd
              rw [assoc, Limits.prod.lift_snd, h1, assoc, Limits.prod.map_snd, comp_id,
                Limits.prod.lift_snd])))
  have : PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.zeroEquiv.inverse ⋙ F) :=
    preservesColimitsOfShape_of_natIso eNat.symm
  have : PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.zeroEquiv.functor ⋙ PtCat.zeroEquiv.inverse ⋙ F) := inferInstance
  exact preservesColimitsOfShape_of_natIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight PtCat.zeroEquiv.unitIso.symm F ≪≫
      F.leftUnitor)

end BinaryCoproductsAlongZero
end AlgebraicallyCoherent

section Witnesses
universe u

section AbelianAlgebraicallyCoherent
variable (C : Type*) [Category* C] [Abelian C]

private noncomputable def kerPullbackIso {X Y : C} (f : X ⟶ Y) (P : PtCat Y) :
    (PtCat.kerFunctor Y).obj P ≅ (PtCat.kerFunctor X).obj ((PtCat.pullback f).obj P) :=
  let sndP : pullback P.p f ⟶ X := pullback.snd P.p f
  let e0 : kernel P.p ≅ kernel sndP :=
    { hom := kernel.lift sndP
        (pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm))
        (pullback.lift_snd _ _ _)
      inv := kernel.lift P.p (kernel.ι sndP ≫ pullback.fst P.p f)
        (by rw [assoc, pullback.condition, kernel.condition_assoc, zero_comp])
      hom_inv_id := equalizer.hom_ext
        (by rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, pullback.lift_fst, id_comp])
      inv_hom_id := equalizer.hom_ext (pullback.hom_ext
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_fst, kernel.lift_ι, id_comp])
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_snd, comp_zero, id_comp]
            exact (kernel.condition sndP).symm)) }
  e0

private lemma kerPullbackIso_naturality {X Y : C} (f : X ⟶ Y) {P Z : PtCat Y} (u : P ⟶ Z) :
    (kerPullbackIso C f P).hom ≫ (PtCat.kerFunctor X).map ((PtCat.pullback f).map u) =
      (PtCat.kerFunctor Y).map u ≫ (kerPullbackIso C f Z).hom := by
  let sndP : pullback P.p f ⟶ X := pullback.snd P.p f
  let sndZ : pullback Z.p f ⟶ X := pullback.snd Z.p f
  let homP : kernel P.p ⟶ kernel sndP :=
    kernel.lift sndP
      (pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm))
      (pullback.lift_snd _ _ _)
  let homZ : kernel Z.p ⟶ kernel sndZ :=
    kernel.lift sndZ
      (pullback.lift (kernel.ι Z.p) 0 ((kernel.condition Z.p).trans zero_comp.symm))
      (pullback.lift_snd _ _ _)
  let mapPbU : pullback P.p f ⟶ pullback Z.p f := ((PtCat.pullback f).map u).hom
  let kerMapPb : kernel sndP ⟶ kernel sndZ :=
    (PtCat.kerFunctor X).map ((PtCat.pullback f).map u)
  let kerMapU : kernel P.p ⟶ kernel Z.p := (PtCat.kerFunctor Y).map u
  have hKerPb : kerMapPb ≫ kernel.ι sndZ = kernel.ι sndP ≫ mapPbU :=
    (congrArg (· ≫ kernel.ι sndZ) (PtCat.kerFunctor_map _ _)).trans (kernel.lift_ι _ _ _)
  have hKerU : kerMapU ≫ kernel.ι Z.p = kernel.ι P.p ≫ u.hom :=
    (congrArg (· ≫ kernel.ι Z.p) (PtCat.kerFunctor_map _ _)).trans (kernel.lift_ι _ _ _)
  have hPbFst : mapPbU ≫ pullback.fst Z.p f = pullback.fst P.p f ≫ u.hom :=
    (congrArg (· ≫ pullback.fst Z.p f) (PtCat.pullback_map_hom _ _)).trans
      (pullback.lift_fst _ _ _)
  have hPbSnd : mapPbU ≫ pullback.snd Z.p f = sndP :=
    (congrArg (· ≫ pullback.snd Z.p f) (PtCat.pullback_map_hom _ _)).trans
      (pullback.lift_snd _ _ _)
  have hHomP : homP ≫ kernel.ι sndP =
      pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm) :=
    kernel.lift_ι _ _ _
  have hHomZ : homZ ≫ kernel.ι sndZ =
      pullback.lift (kernel.ι Z.p) 0 ((kernel.condition Z.p).trans zero_comp.symm) :=
    kernel.lift_ι _ _ _
  change homP ≫ kerMapPb = kerMapU ≫ homZ
  refine equalizer.hom_ext (pullback.hom_ext ?_ ?_)
  · change ((homP ≫ kerMapPb) ≫ kernel.ι sndZ) ≫ pullback.fst Z.p f =
      ((kerMapU ≫ homZ) ≫ kernel.ι sndZ) ≫ pullback.fst Z.p f
    rw [assoc homP kerMapPb, hKerPb, ← assoc homP, hHomP, assoc, hPbFst,
      pullback.lift_fst_assoc, assoc kerMapU homZ, hHomZ, assoc, pullback.lift_fst, hKerU]
  · change ((homP ≫ kerMapPb) ≫ kernel.ι sndZ) ≫ pullback.snd Z.p f =
      ((kerMapU ≫ homZ) ≫ kernel.ι sndZ) ≫ pullback.snd Z.p f
    rw [assoc homP kerMapPb, hKerPb, ← assoc homP, hHomP, assoc, hPbSnd,
      pullback.lift_snd, assoc kerMapU homZ, hHomZ, assoc, pullback.lift_snd, comp_zero]

/-- Every abelian category is algebraically coherent. -/
theorem isAlgebraicallyCoherent_of_abelian : IsAlgebraicallyCoherent C := by
  rw [isAlgebraicallyCoherent_iff_preserves_jointlyStronglyEpi]
  intro X Y f P₁ P₂ Z u v huv
  have hP := isProtomodular_of_abelian C
  let SZ := Z.toSplitShortExact
  let φu := PtCat.toSplitShortExactHom u; let φv := PtCat.toSplitShortExactHom v
  let dK : (PtCat.kerFunctor Y).obj P₁ ⨿ (PtCat.kerFunctor Y).obj P₂ ⟶
      (PtCat.kerFunctor Y).obj Z :=
    coprod.desc ((PtCat.kerFunctor Y).map u) ((PtCat.kerFunctor Y).map v)
  have hEpiKer : Epi dK := by
    refine Preadditive.epi_of_cancel_zero dK fun {W} h hh ↦ ?_
    let h' : SZ.K ⟶ W := h
    have huK : φu.τK ≫ h' = 0 := by
      have h1 := coprod.inl ≫= hh
      rwa [coprod.inl_desc_assoc, comp_zero] at h1
    have hvK : φv.τK ≫ h' = 0 := by
      have h1 := coprod.inr ≫= hh
      rwa [coprod.inr_desc_assoc, comp_zero] at h1
    let g : Z.obj ⟶ W := SZ.retraction ≫ h'
    have hug : u.hom ≫ g = 0 := by
      change φu.τA ≫ SZ.retraction ≫ h' = 0; rw [φu.comm_retraction_assoc, huK, comp_zero]
    have hvg : v.hom ≫ g = 0 := by
      change φv.τA ≫ SZ.retraction ≫ h' = 0; rw [φv.comm_retraction_assoc, hvK, comp_zero]
    have hsg : Z.s ≫ g = 0 := by rw [← u.w_s, assoc, hug, comp_zero]
    let K : PtCat Y := ⟨kernel g, kernel.ι g ≫ Z.p, kernel.lift g Z.s hsg,
      by rw [kernel.lift_ι_assoc, Z.sec]⟩
    let mk : K ⟶ Z := ⟨kernel.ι g, rfl, kernel.lift_ι g Z.s hsg⟩
    have : Mono mk := (PtCat.mono_iff_mono_hom mk).mpr inferInstance
    have : IsIso mk := huv mk
      ⟨⟨kernel.lift g u.hom hug, by dsimp [K]; rw [kernel.lift_ι_assoc, u.w_p],
        equalizer.hom_ext (by dsimp [K]; rw [assoc, kernel.lift_ι, kernel.lift_ι, u.w_s])⟩,
        PtCat.hom_ext (kernel.lift_ι g u.hom hug)⟩
      ⟨⟨kernel.lift g v.hom hvg, by dsimp [K]; rw [kernel.lift_ι_assoc, v.w_p],
        equalizer.hom_ext (by dsimp [K]; rw [assoc, kernel.lift_ι, kernel.lift_ι, v.w_s])⟩,
        PtCat.hom_ext (kernel.lift_ι g v.hom hvg)⟩
    have : IsIso (kernel.ι g) := (PtCat.isIso_iff_isIso_hom mk).mp inferInstance
    have hg0 : g = 0 := (cancel_epi (kernel.ι g)).mp (by rw [kernel.condition, comp_zero])
    have hk_ret : SZ.k ≫ SZ.retraction = 𝟙 SZ.K :=
      SZ.hom_ext_k (by rw [assoc, SZ.retraction_k, comp_sub, comp_id, SZ.w_assoc, zero_comp,
        sub_zero, id_comp])
    change h' = 0
    have hcalc : SZ.k ≫ (SZ.retraction ≫ h') = 0 := by
      change kernel.ι Z.p ≫ g = 0; rw [hg0, comp_zero]
    rw [← id_comp h', ← hk_ret, assoc, hcalc]
  intro M m _ ⟨u', hu'⟩ ⟨v', hv'⟩
  have : Mono m.hom := (PtCat.mono_iff_mono_hom m).mp inferInstance
  let mK := (PtCat.kerFunctor X).map m
  have : Mono mK := by
    have hm_eq : mK ≫ kernel.ι ((PtCat.pullback f).obj Z).p = kernel.ι M.p ≫ m.hom :=
      kernel.lift_ι _ _ _
    have hι : Mono (kernel.ι M.p) := equalizer.ι_mono
    have hcomp : Mono (kernel.ι M.p ≫ m.hom) := mono_comp (kernel.ι M.p) m.hom
    have : Mono (mK ≫ kernel.ι ((PtCat.pullback f).obj Z).p) := hm_eq ▸ hcomp
    exact mono_of_mono mK (kernel.ι ((PtCat.pullback f).obj Z).p)
  let eKZ := kerPullbackIso C f Z
  let eKP₁ := kerPullbackIso C f P₁; let eKP₂ := kerPullbackIso C f P₂
  let uK := (PtCat.kerFunctor X).map u'; let vK := (PtCat.kerFunctor X).map v'
  have hfac : coprod.desc (eKP₁.hom ≫ uK) (eKP₂.hom ≫ vK) ≫ mK = dK ≫ eKZ.hom :=
    coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, assoc, ← (PtCat.kerFunctor X).map_comp, hu',
            kerPullbackIso_naturality]; dsimp [dK, eKZ]; rw [coprod.inl_desc_assoc])
      (by rw [coprod.inr_desc_assoc, assoc, ← (PtCat.kerFunctor X).map_comp, hv',
            kerPullbackIso_naturality]; dsimp [dK, eKZ]; rw [coprod.inr_desc_assoc])
  have : Epi eKZ.hom := inferInstanceAs (Epi (kerPullbackIso C f Z).hom)
  have : Epi (dK ≫ eKZ.hom) := epi_comp dK eKZ.hom
  have : Epi mK := epi_of_epi_fac hfac
  have : IsIso ((PtCat.kerFunctor X).map m) := isIso_of_mono_of_epi mK
  have : (PtCat.kerFunctor X).ReflectsIsomorphisms := hP.kerFunctor_reflectsIsomorphisms X
  exact isIso_of_reflects_iso m (PtCat.kerFunctor X)

end AbelianAlgebraicallyCoherent

/-- For every ring `R`, `ModuleCat R` is algebraically coherent. -/
theorem _root_.ModuleCat.isAlgebraicallyCoherent (R : Type*) [Ring R] :
    IsAlgebraicallyCoherent (ModuleCat.{u} R) :=
  isAlgebraicallyCoherent_of_abelian (ModuleCat.{u} R)

section GrpCatAlgebraicallyCoherent

private lemma grpCat_eq_top_of_isJointlyStronglyEpi {B : GrpCat.{u}}
    {P₁ P₂ Z : PtCat B} (u : P₁ ⟶ Z) (v : P₂ ⟶ Z) (huv : IsJointlyStronglyEpi u v) :
    Subgroup.closure ((Set.range u.hom) ∪ (Set.range v.hom)) = ⊤ := by
  let H : Subgroup Z.obj := Subgroup.closure ((Set.range u.hom) ∪ (Set.range v.hom))
  have hsH : ∀ b : B, Z.s b ∈ H := fun b ↦
    Subgroup.subset_closure (Or.inl ⟨P₁.s b, ConcreteCategory.congr_hom u.w_s b⟩)
  let MH : PtCat B := ⟨GrpCat.of H, GrpCat.ofHom (Z.p.hom.comp H.subtype),
    GrpCat.ofHom (Z.s.hom.codRestrict H hsH),
    ConcreteCategory.hom_ext _ _ fun b ↦ ConcreteCategory.congr_hom Z.sec b⟩
  let mH : MH ⟶ Z := ⟨GrpCat.ofHom H.subtype, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have : Mono mH := (PtCat.mono_iff_mono_hom mH).mpr
    ((GrpCat.mono_iff_injective mH.hom).mpr Subtype.val_injective)
  let mkLift {P : PtCat B} (w : P ⟶ Z) (hw : ∀ a : P.obj, w.hom a ∈ H) : P ⟶ MH :=
    ⟨GrpCat.ofHom (w.hom.hom.codRestrict H hw),
      ConcreteCategory.hom_ext _ _ fun a ↦ ConcreteCategory.congr_hom w.w_p a,
      ConcreteCategory.hom_ext _ _ fun b ↦ Subtype.ext (ConcreteCategory.congr_hom w.w_s b)⟩
  have : IsIso mH := huv mH
    ⟨mkLift u fun a ↦ Subgroup.subset_closure (Or.inl ⟨a, rfl⟩),
      PtCat.hom_ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩
    ⟨mkLift v fun a ↦ Subgroup.subset_closure (Or.inr ⟨a, rfl⟩),
      PtCat.hom_ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩
  have hbij : Function.Bijective mH.hom := (ConcreteCategory.isIso_iff_bijective mH.hom).mp
    ((PtCat.isIso_iff_isIso_hom mH).mp inferInstance)
  rw [eq_top_iff]
  intro z _; obtain ⟨⟨y, hy⟩, rfl⟩ := hbij.2 z; exact hy

/-- For every universe `u`, the non-abelian semi-abelian category `GrpCat.{u}` is algebraically
coherent. -/
theorem _root_.GrpCat.isAlgebraicallyCoherent : IsAlgebraicallyCoherent GrpCat.{u} := by
  rw [isAlgebraicallyCoherent_iff_preserves_jointlyStronglyEpi]
  intro X Y f P₁ P₂ Z u v huv M m _ ⟨u', hu'⟩ ⟨v', hv'⟩
  have hgen := grpCat_eq_top_of_isJointlyStronglyEpi u v huv
  have hinj : Function.Injective m.hom :=
    (GrpCat.mono_iff_injective m.hom).mp ((PtCat.mono_iff_mono_hom m).mp inferInstance)
  suffices hsurj : Function.Surjective m.hom by
    have : IsIso m.hom := (ConcreteCategory.isIso_iff_bijective m.hom).mpr ⟨hinj, hsurj⟩
    exact PtCat.isIso_of_isIso_hom m
  let u₁ : GrpCat.of (ULift.{u} (Multiplicative ℤ)) := ULift.up (Multiplicative.ofAdd (1 : ℤ))
  let Ksub : Subgroup Z.obj := Subgroup.closure
    ({k : Z.obj | ∃ a : P₁.obj, P₁.p a = 1 ∧ u.hom a = k} ∪
     {k : Z.obj | ∃ a : P₂.obj, P₂.p a = 1 ∧ v.hom a = k})
  have hconj {P : PtCat Y} (w : P ⟶ Z) (a : P.obj) (b : Y) :
      P.p (P.s b * a * (P.s (b * P.p a))⁻¹) = 1 ∧
        w.hom (P.s b * a * (P.s (b * P.p a))⁻¹) =
          Z.s b * w.hom a * (Z.s (b * Z.p (w.hom a)))⁻¹ := by
    have hs1 : P.p (P.s b) = b := ConcreteCategory.congr_hom P.sec b
    have hs2 : P.p (P.s (b * P.p a)) = b * P.p a := ConcreteCategory.congr_hom P.sec (b * P.p a)
    have hw1 : w.hom (P.s b) = Z.s b := ConcreteCategory.congr_hom w.w_s b
    have hw2 : Z.p (w.hom a) = P.p a := ConcreteCategory.congr_hom w.w_p a
    have hw3 : w.hom (P.s (b * P.p a)) = Z.s (b * P.p a) :=
      ConcreteCategory.congr_hom w.w_s (b * P.p a)
    exact ⟨by rw [map_mul, map_mul, map_inv, hs1, hs2, mul_inv_cancel],
           by rw [map_mul, map_mul, map_inv, hw1, hw2, hw3]⟩
  have hmem : ∀ g ∈ Subgroup.closure ((Set.range u.hom) ∪ (Set.range v.hom)),
      ∀ b : Y, Z.s b * g * (Z.s (b * Z.p g))⁻¹ ∈ Ksub := by
    intro g hg
    refine Subgroup.closure_induction (fun x hx b ↦ ?_) (fun b ↦ ?_)
      (fun x y _ _ ihx ihy b ↦ ?_) (fun x _ ihx b ↦ ?_) hg
    · rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Subgroup.subset_closure (Or.inl ⟨_, (hconj u a b).1, (hconj u a b).2⟩)
      · exact Subgroup.subset_closure (Or.inr ⟨_, (hconj v a b).1, (hconj v a b).2⟩)
    · rw [mul_one, map_one, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
    · have hmul : Z.s b * (x * y) * (Z.s (b * Z.p (x * y)))⁻¹ =
          (Z.s b * x * (Z.s (b * Z.p x))⁻¹) *
            (Z.s (b * Z.p x) * y * (Z.s ((b * Z.p x) * Z.p y))⁻¹) := by
        rw [map_mul Z.p.hom x y, ← mul_assoc b (Z.p x) (Z.p y)]
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [hmul]; exact Subgroup.mul_mem _ (ihx b) (ihy (b * Z.p x))
    · have hinv : Z.s b * x⁻¹ * (Z.s (b * Z.p x⁻¹))⁻¹ =
          (Z.s (b * (Z.p x)⁻¹) * x * (Z.s ((b * (Z.p x)⁻¹) * Z.p x))⁻¹)⁻¹ := by
        rw [map_inv Z.p.hom x, inv_mul_cancel_right]
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [hinv]; exact Subgroup.inv_mem _ (ihx (b * (Z.p x)⁻¹))
  let fstZ : Limits.pullback Z.p f ⟶ Z.obj := pullback.fst Z.p f
  let sndZ : Limits.pullback Z.p f ⟶ X := pullback.snd Z.p f
  have hel0 : GrpCat.elHom (1 : Y) = GrpCat.elHom (1 : X) ≫ f := by
    rw [GrpCat.elHom_comp, map_one]
  let mkPb (k : Z.obj) (hk : Z.p k = 1) : (Limits.pullback Z.p f : GrpCat.{u}) :=
    pullback.lift (GrpCat.elHom k) (GrpCat.elHom (1 : X))
      (by rw [GrpCat.elHom_comp, hk]; exact hel0) u₁
  have hmkPb_fst (k : Z.obj) (hk : Z.p k = 1) : fstZ (mkPb k hk) = k :=
    (ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) u₁).trans (GrpCat.elHom_up_one k)
  have hmkPb_snd (k : Z.obj) (hk : Z.p k = 1) : sndZ (mkPb k hk) = 1 :=
    (ConcreteCategory.congr_hom (pullback.lift_snd _ _ _) u₁).trans (GrpCat.elHom_up_one 1)
  have hpb_ext (w₁ w₂ : (Limits.pullback Z.p f : GrpCat.{u}))
      (h1 : fstZ w₁ = fstZ w₂) (h2 : sndZ w₁ = sndZ w₂) : w₁ = w₂ :=
    GrpCat.elHom_inj (pullback.hom_ext
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, h1])
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, h2]))
  let mHom : M.obj ⟶ Limits.pullback Z.p f := m.hom
  have hgen_lift {P : PtCat Y} (w : P ⟶ Z) (w' : (PtCat.pullback f).obj P ⟶ M)
      (hw' : w' ≫ m = (PtCat.pullback f).map w) (a : P.obj) (ha : P.p a = 1) :
      ∃ hk : Z.p (w.hom a) = 1, mkPb (w.hom a) hk ∈ Set.range mHom := by
    have hxa : Z.p (w.hom a) = 1 := (ConcreteCategory.congr_hom w.w_p a).trans ha
    let pa : (Limits.pullback P.p f : GrpCat.{u}) :=
      pullback.lift (GrpCat.elHom a) (GrpCat.elHom (1 : X))
        (by rw [GrpCat.elHom_comp, ha]; exact hel0) u₁
    let mapW : Limits.pullback P.p f ⟶ Limits.pullback Z.p f :=
      pullback.lift (pullback.fst P.p f ≫ w.hom) (pullback.snd P.p f)
        (by rw [assoc, w.w_p, pullback.condition])
    have hc : mHom (w'.hom pa) = mapW pa :=
      ConcreteCategory.congr_hom (congrArg PtCat.Hom.hom hw') pa
    refine ⟨hxa, w'.hom pa, hpb_ext _ _ ?_ ?_⟩
    · rw [hc, hmkPb_fst _ hxa]
      have h1 : fstZ (mapW pa) = w.hom (pullback.fst P.p f pa) :=
        ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) pa
      have h2 : pullback.fst P.p f pa = a :=
        (ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) u₁).trans (GrpCat.elHom_up_one a)
      rw [h1, h2]
    · rw [hc, hmkPb_snd _ hxa]
      have h1 : sndZ (mapW pa) = pullback.snd P.p f pa :=
        ConcreteCategory.congr_hom (pullback.lift_snd _ _ _) pa
      have h2 : pullback.snd P.p f pa = 1 :=
        (ConcreteCategory.congr_hom (pullback.lift_snd _ _ _) u₁).trans (GrpCat.elHom_up_one 1)
      rw [h1, h2]
  have hsub : ∀ k ∈ Ksub, ∃ hk : Z.p k = 1, mkPb k hk ∈ Set.range mHom := by
    intro k hk
    refine Subgroup.closure_induction (fun x hx ↦ ?_) ?_
      (fun x y _ _ ⟨hx, rx, hrx⟩ ⟨hy, ry, hry⟩ ↦ ?_)
      (fun x _ ⟨hx, rx, hrx⟩ ↦ ?_) hk
    · rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact hgen_lift u u' hu' a ha
      · exact hgen_lift v v' hv' a ha
    · have h1 : Z.p 1 = 1 := map_one Z.p.hom
      exact ⟨h1, 1, hpb_ext _ _
        (by rw [map_one, map_one, hmkPb_fst 1 h1])
        (by rw [map_one, map_one, hmkPb_snd 1 h1])⟩
    · have hxy : Z.p (x * y) = 1 := by rw [map_mul, hx, hy, mul_one]
      exact ⟨hxy, rx * ry, hpb_ext _ _
        (by rw [map_mul, map_mul, hrx, hry, hmkPb_fst x hx, hmkPb_fst y hy,
              hmkPb_fst (x * y) hxy])
        (by rw [map_mul, map_mul, hrx, hry, hmkPb_snd x hx, hmkPb_snd y hy,
              hmkPb_snd (x * y) hxy, mul_one])⟩
    · have hx' : Z.p x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
      exact ⟨hx', rx⁻¹, hpb_ext _ _
        (by rw [map_inv, map_inv, hrx, hmkPb_fst x hx, hmkPb_fst x⁻¹ hx'])
        (by rw [map_inv, map_inv, hrx, hmkPb_snd x hx, hmkPb_snd x⁻¹ hx', inv_one])⟩
  intro w0
  let pbZ := (PtCat.pullback f).obj Z
  let w : (Limits.pullback Z.p f : GrpCat.{u}) := w0
  let b : X := sndZ w
  let sZ : X ⟶ Limits.pullback Z.p f := pbZ.s
  let k : (Limits.pullback Z.p f : GrpCat.{u}) := w * (sZ b)⁻¹
  have hsnd_s : sndZ (sZ b) = b := ConcreteCategory.congr_hom pbZ.sec b
  have hk_snd : sndZ k = 1 := by rw [map_mul, map_inv, hsnd_s, mul_inv_cancel]
  have hk_p : Z.p (fstZ k) = 1 := by
    have hc := ConcreteCategory.congr_hom (pullback.condition (f := Z.p) (g := f)) k
    change Z.p (fstZ k) = f (sndZ k) at hc
    rw [hc, hk_snd, map_one]
  have hz_in := hmem (fstZ k) (hgen.symm ▸ Subgroup.mem_top _) 1
  rw [map_one, one_mul, hk_p, mul_one, map_one, inv_one, mul_one] at hz_in
  obtain ⟨hz', r, hr⟩ := hsub (fstZ k) hz_in
  have hrk : mHom r = k :=
    hr.trans (hpb_ext _ _ (hmkPb_fst _ hz') ((hmkPb_snd _ hz').trans hk_snd.symm))
  refine ⟨r * M.s b, ?_⟩
  change mHom (r * M.s b) = w
  have hms : mHom (M.s b) = sZ b := ConcreteCategory.congr_hom m.w_s b
  rw [map_mul, hrk, hms]
  exact inv_mul_cancel_right w (sZ b)

end GrpCatAlgebraicallyCoherent

section NegativeWitness

private inductive FiveMonoid : Type
  | one | e | a | b | c
  deriving DecidableEq

private def FiveMonoid.mul : FiveMonoid → FiveMonoid → FiveMonoid
  | .one, x => x
  | x, .one => x
  | .a, .b => .c
  | _, _ => .e

private instance : Monoid FiveMonoid where
  mul := FiveMonoid.mul
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

private structure BoolAndMonoid : Type where
  val : Bool
  deriving DecidableEq

private instance : Monoid BoolAndMonoid where
  mul x y := ⟨x.val && y.val⟩
  one := ⟨true⟩
  mul_assoc := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by cases x <;> cases y <;> cases z <;> rfl
  one_mul := fun ⟨x⟩ ↦ by cases x <;> rfl
  mul_one := fun ⟨x⟩ ↦ by cases x <;> rfl

/-- Negative non-tautology witness: the finitely complete `[Nontrivial]` category `MonCat.{0}` of
monoids is not algebraically coherent. -/
theorem _root_.MonCat.not_isAlgebraicallyCoherent : ¬ IsAlgebraicallyCoherent MonCat.{0} := by
  intro hCoh
  let Y : MonCat.{0} := MonCat.of BoolAndMonoid
  let X : MonCat.{0} := MonCat.of (Multiplicative ℕ)
  let pHom : FiveMonoid →* BoolAndMonoid :=
    ⟨⟨fun x ↦ ⟨x == .one⟩, rfl⟩, fun x y ↦ by cases x <;> cases y <;> rfl⟩
  let sHom : BoolAndMonoid →* FiveMonoid :=
    ⟨⟨fun b ↦ if b.val then .one else .e, rfl⟩,
      fun ⟨x⟩ ⟨y⟩ ↦ by cases x <;> cases y <;> rfl⟩
  let Z : PtCat Y := ⟨MonCat.of FiveMonoid, MonCat.ofHom pHom, MonCat.ofHom sHom,
    ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ by cases b <;> rfl⟩
  let S₁ : Submonoid FiveMonoid :=
    ⟨⟨{x | x ≠ .b ∧ x ≠ .c}, fun {x y} hx hy ↦ by
      cases x <;> cases y <;> simp_all [HMul.hMul, Mul.mul, FiveMonoid.mul]⟩, by simp⟩
  let S₂ : Submonoid FiveMonoid :=
    ⟨⟨{x | x ≠ .a ∧ x ≠ .c}, fun {x y} hx hy ↦ by
      cases x <;> cases y <;> simp_all [HMul.hMul, Mul.mul, FiveMonoid.mul]⟩, by simp⟩
  let mkSubPt (S : Submonoid FiveMonoid) (hs : ∀ y, sHom y ∈ S) : PtCat Y :=
    ⟨MonCat.of S, MonCat.ofHom (pHom.comp S.subtype), MonCat.ofHom (sHom.codRestrict S hs),
      ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ by cases b <;> rfl⟩
  let P₁ := mkSubPt S₁ fun ⟨b⟩ ↦ by cases b <;> simp [S₁, sHom]
  let P₂ := mkSubPt S₂ fun ⟨b⟩ ↦ by cases b <;> simp [S₂, sHom]
  let u : P₁ ⟶ Z := ⟨MonCat.ofHom S₁.subtype, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  let v : P₂ ⟶ Z := ⟨MonCat.ofHom S₂.subtype, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have huv : IsJointlyStronglyEpi u v := by
    intro M m _ ⟨u', hu'⟩ ⟨v', hv'⟩
    have : Mono m.hom := (PtCat.mono_iff_mono_hom m).mp inferInstance
    have hinj : Function.Injective m.hom := fun x₁ x₂ hx ↦ by
      let f₁ : MonCat.of (FreeMonoid PUnit) ⟶ M.obj := MonCat.ofHom (FreeMonoid.lift fun _ ↦ x₁)
      let f₂ : MonCat.of (FreeMonoid PUnit) ⟶ M.obj := MonCat.ofHom (FreeMonoid.lift fun _ ↦ x₂)
      have heq : f₁ = f₂ := (cancel_mono m.hom).mp (MonCat.hom_ext (FreeMonoid.hom_eq fun _ ↦ hx))
      exact ConcreteCategory.congr_hom heq (FreeMonoid.of PUnit.unit)
    have hsurj : Function.Surjective m.hom := fun z ↦ by
      let ma := u'.hom ⟨.a, by simp [S₁]⟩
      let mb := v'.hom ⟨.b, by simp [S₂]⟩
      have hma : m.hom ma = .a := ConcreteCategory.congr_hom (congrArg PtCat.Hom.hom hu') _
      have hmb : m.hom mb = .b := ConcreteCategory.congr_hom (congrArg PtCat.Hom.hom hv') _
      cases z with
      | one => exact ⟨1, map_one m.hom.hom⟩
      | e => exact ⟨M.s ⟨false⟩, ConcreteCategory.congr_hom m.w_s ⟨false⟩⟩
      | a => exact ⟨ma, hma⟩
      | b => exact ⟨mb, hmb⟩
      | c => exact ⟨ma * mb, by rw [map_mul, hma, hmb]; rfl⟩
    have : IsIso m.hom := (ConcreteCategory.isIso_iff_bijective m.hom).mpr ⟨hinj, hsurj⟩
    exact PtCat.isIso_of_isIso_hom m
  let fHom : Multiplicative ℕ →* BoolAndMonoid :=
    ⟨⟨fun n ↦ ⟨Multiplicative.toAdd n == 0⟩, rfl⟩, fun x y ↦ by
      change (⟨(Multiplicative.toAdd x + Multiplicative.toAdd y) == 0⟩ : BoolAndMonoid) =
        ⟨(Multiplicative.toAdd x == 0) && (Multiplicative.toAdd y == 0)⟩
      cases Multiplicative.toAdd x <;> cases Multiplicative.toAdd y <;> rfl⟩
  let f : X ⟶ Y := MonCat.ofHom fHom
  have hJSE_pb := (hCoh f).2 u v huv
  let pbZ := (PtCat.pullback f).obj Z
  let fstZ : Limits.pullback Z.p f ⟶ Z.obj := pullback.fst Z.p f
  let sndZ : Limits.pullback Z.p f ⟶ X := pullback.snd Z.p f
  let deg (w : (Limits.pullback Z.p f : MonCat.{0})) : ℕ :=
    Multiplicative.toAdd (sndZ w : Multiplicative ℕ)
  have h_one_of_deg0 (w : (Limits.pullback Z.p f : MonCat.{0})) (h0 : deg w = 0) : fstZ w = 1 := by
    have hc : pHom (fstZ w) = fHom (sndZ w) :=
      ConcreteCategory.congr_hom (pullback.condition (f := Z.p) (g := f)) w
    have hf0 : fHom (sndZ w) = ⟨true⟩ := by
      change (⟨deg w == 0⟩ : BoolAndMonoid) = ⟨true⟩; rw [h0]; rfl
    have hp : pHom (fstZ w) = ⟨true⟩ := hc.trans hf0
    cases h : fstZ w with
    | one => rfl
    | e => rw [h] at hp; exact nomatch hp
    | a => rw [h] at hp; exact nomatch hp
    | b => rw [h] at hp; exact nomatch hp
    | c => rw [h] at hp; exact nomatch hp
  let H : Submonoid (Limits.pullback Z.p f : MonCat.{0}) :=
    { carrier := {w | ¬ (fstZ w = .c ∧ deg w = 1)}
      one_mem' := fun ⟨_, h2⟩ ↦ by
        have hs1 : sndZ (1 : (Limits.pullback Z.p f : MonCat.{0})) = 1 := map_one sndZ.hom
        have h1 : deg (1 : (Limits.pullback Z.p f : MonCat.{0})) = 0 :=
          congrArg (fun t : Multiplicative ℕ ↦ Multiplicative.toAdd t) hs1
        exact Nat.zero_ne_one (h1.symm.trans h2)
      mul_mem' := fun {w₁ w₂} hw₁ hw₂ ⟨h1, h2⟩ ↦ by
        have hsm : sndZ (w₁ * w₂) = sndZ w₁ * sndZ w₂ := map_mul sndZ.hom w₁ w₂
        have hadd : deg w₁ + deg w₂ = 1 :=
          (congrArg (fun t : Multiplicative ℕ ↦ Multiplicative.toAdd t) hsm).symm.trans h2
        rcases (by omega : (deg w₁ = 0 ∧ deg w₂ = 1) ∨ (deg w₁ = 1 ∧ deg w₂ = 0)) with
          ⟨h0, h1'⟩ | ⟨h1', h0⟩
        · exact hw₂ ⟨by rw [map_mul, h_one_of_deg0 w₁ h0, one_mul] at h1; exact h1, h1'⟩
        · exact hw₁ ⟨by rw [map_mul, h_one_of_deg0 w₂ h0, mul_one] at h1; exact h1, h1'⟩ }
  let sZ : X ⟶ Limits.pullback Z.p f := pbZ.s
  have hsH : ∀ x : X, sZ x ∈ H := fun x ⟨h1, _⟩ ↦ by
    have hfst : fstZ (sZ x) = sHom (fHom x) :=
      ConcreteCategory.congr_hom (pullback.lift_fst (f ≫ Z.s) (𝟙 X) _) x
    rw [hfst] at h1; cases hfx : (fHom x).val <;> simp [sHom, hfx] at h1
  let MH : PtCat X :=
    ⟨MonCat.of H, MonCat.ofHom (sndZ.hom.comp H.subtype), MonCat.ofHom (sZ.hom.codRestrict H hsH),
      ConcreteCategory.hom_ext _ _ fun x ↦ ConcreteCategory.congr_hom pbZ.sec x⟩
  let mH : MH ⟶ pbZ := ⟨MonCat.ofHom H.subtype, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have : Mono mH := (PtCat.mono_iff_mono_hom mH).mpr
    (ConcreteCategory.mono_of_injective mH.hom Subtype.val_injective)
  let mkLiftPb (S : Submonoid FiveMonoid) (hs : ∀ y, sHom y ∈ S) (hnc : FiveMonoid.c ∉ S) :
      let P := mkSubPt S hs
      let w : P ⟶ Z := ⟨MonCat.ofHom S.subtype, rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
      ∃ wH : (PtCat.pullback f).obj P ⟶ MH, wH ≫ mH = (PtCat.pullback f).map w := by
    intro P w
    let mapHom : Limits.pullback P.p f ⟶ Limits.pullback Z.p f := ((PtCat.pullback f).map w).hom
    have hwH : ∀ x : (Limits.pullback P.p f : MonCat.{0}), mapHom x ∈ H := by
      intro x ⟨h1, _⟩
      have hfst : fstZ (mapHom x) = (pullback.fst P.p f x).val :=
        ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) x
      rw [hfst] at h1; exact hnc (h1 ▸ (pullback.fst P.p f x).property)
    exact ⟨⟨MonCat.ofHom (mapHom.hom.codRestrict H hwH),
      ConcreteCategory.hom_ext _ _ fun x ↦
        ConcreteCategory.congr_hom ((PtCat.pullback f).map w).w_p x,
      ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom ((PtCat.pullback f).map w).w_s x)⟩,
      PtCat.hom_ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩
  have hIsoM : IsIso mH := hJSE_pb mH
    (mkLiftPb S₁ _ (by simp [S₁])) (mkLiftPb S₂ _ (by simp [S₂]))
  have hbij : Function.Bijective mH.hom :=
    (ConcreteCategory.isIso_iff_bijective mH.hom).mp ((PtCat.isIso_iff_isIso_hom mH).mp hIsoM)
  let g₁ : MonCat.of (FreeMonoid PUnit) ⟶ Z.obj := MonCat.ofHom (FreeMonoid.lift fun _ ↦ .c)
  let g₂ : MonCat.of (FreeMonoid PUnit) ⟶ X :=
    MonCat.ofHom (FreeMonoid.lift fun _ ↦ Multiplicative.ofAdd (1 : ℕ))
  have hg : g₁ ≫ Z.p = g₂ ≫ f := MonCat.hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)
  let w0 : (Limits.pullback Z.p f : MonCat.{0}) :=
    pullback.lift g₁ g₂ hg (FreeMonoid.of PUnit.unit)
  have hw0_fst : fstZ w0 = .c :=
    ConcreteCategory.congr_hom (pullback.lift_fst g₁ g₂ hg) (FreeMonoid.of PUnit.unit)
  have hw0_snd : deg w0 = 1 :=
    congrArg (fun t : Multiplicative ℕ ↦ Multiplicative.toAdd t)
      (ConcreteCategory.congr_hom (pullback.lift_snd g₁ g₂ hg) (FreeMonoid.of PUnit.unit))
  obtain ⟨⟨w', hw'⟩, hw'eq⟩ := hbij.2 w0
  exact hw' ⟨(congrArg fstZ hw'eq).trans hw0_fst, (congrArg deg hw'eq).trans hw0_snd⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `IsAlgebraicallyCoherent`: `GrpCat.{0}` is a
nontrivial finitely complete semi-abelian algebraically coherent category. -/
lemma exists_nontrivial_isAlgebraicallyCoherent :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : HasFiniteLimits C)
      (_ : Nontrivial C), IsSemiAbelian C ∧ IsAlgebraicallyCoherent C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, inferInstance,
    GrpCat.isSemiAbelian, GrpCat.isAlgebraicallyCoherent⟩

/-- Negative `[Nontrivial]` non-tautology witness for `IsAlgebraicallyCoherent`: `MonCat.{0}` is a
nontrivial finitely complete category failing `IsAlgebraicallyCoherent`. -/
lemma exists_nontrivial_not_isAlgebraicallyCoherent :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasFiniteLimits C) (_ : Nontrivial C),
      ¬ IsAlgebraicallyCoherent C := by
  have hnt : Nontrivial MonCat.{0} :=
    ⟨MonCat.of PUnit, MonCat.of BoolAndMonoid, fun h ↦ by
      let e : MonCat.of PUnit ≅ MonCat.of BoolAndMonoid := eqToIso h
      have htf : e.inv ⟨true⟩ = e.inv ⟨false⟩ := Subsingleton.elim _ _
      have heq : (⟨true⟩ : BoolAndMonoid) = ⟨false⟩ := by
        simpa using congrArg e.hom htf
      exact nomatch heq⟩
  exact ⟨MonCat.{0}, inferInstance, inferInstance, hnt, MonCat.not_isAlgebraicallyCoherent⟩

end NegativeWitness

end Witnesses

end CategoryTheory
