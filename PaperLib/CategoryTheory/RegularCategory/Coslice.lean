module

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Coslice Regularity, Bourn Protomodularity, Coproducts, and Monadic Descent

This module establishes the categorical exactness, colimit, and monadic descent properties of
coslice categories `Under X₀` ($X_0 / \mathcal{C}$), together with conservative pullback-preserving
reflection of Bourn protomodularity and Beck monadicity transfer principles:

1. Reflection of Bourn protomodularity along any conservative pullback-preserving functor
   `G : A ⥤ B` between categories with pullbacks.
2. Equivalence between binary coproducts in `Under X₀` and pushouts in `X` of spans with apex `X₀`,
   yielding finite coproducts in `Under X₀` whenever `X` admits pushouts.
3. Creation of finite limits in `Under X₀`, characterization of regular epimorphisms in `Under X₀`
   over a regular base category `X`, and inheritance of regularity and Bourn protomodularity by
   `Under X₀`.
4. Explicit equivalence `Over (Under.mk (𝟙 X₀)) ≌ PtCat X₀` identifying the slice over the
   canonical initial coslice object with Bourn's category of points over `X₀`.
5. Equivalence precomposition and conservative postcomposition cancellation for
   `MonadicRightAdjoint`, monadicity of `Under.forget X₀`, and monadicity of the pullback
   change-of-base functor `Over.pullback (terminal.from (⊥_ Under X₀))` over pointed finitely
   complete Bourn-protomodular categories with binary coproducts, instantiated on nontrivial
   carriers.

## Main declarations
- `CategoryTheory.IsBournProtomodular.of_reflectsIsomorphisms`: conservative pullback-preserving
  functors reflect Bourn protomodularity.
- `CategoryTheory.Under.hasBinaryCoproducts_iff_hasPushout`,
  `CategoryTheory.Under.hasFiniteCoproducts_of_hasPushouts`: binary and finite coproducts in
  `Under X₀` via pushouts under `X₀`.
- `CategoryTheory.Under.isRegularEpi_iff`,
  `CategoryTheory.Under.instRegular`, `CategoryTheory.Under.isBournProtomodular`: regular
  epimorphisms, regularity, and Bourn protomodularity of `Under X₀`.
- `CategoryTheory.Under.overInitialToPtCat`, `CategoryTheory.Under.ptCatToOverInitial`,
  `CategoryTheory.Under.overInitialEquivPtCat`: explicit equivalence
  `Over (Under.mk (𝟙 X₀)) ≌ PtCat X₀`.
- `CategoryTheory.monadicRightAdjointOfEquivCompReflectsIsomorphisms`,
  `CategoryTheory.monadicRightAdjointOfEquivComp`,
  `CategoryTheory.monadicRightAdjointOfCompReflectsIsomorphisms`: Beck monadicity transfer along
  equivalences and conservative postcompositions.
- `CategoryTheory.Under.monadicRightAdjointForget`,
  `CategoryTheory.Under.nonempty_monadicRightAdjoint_overPullback_terminal_from_initial`:
  monadicity of `Under.forget X₀` and of `Over.pullback (terminal.from (⊥_ Under X₀))`.
- `CategoryTheory.Under.exists_nontrivial_regular_isBournProtomodular_monadicOverPullback`,
  `CategoryTheory.Under.not_isBournProtomodular_under_bool`: positive and negative `[Nontrivial]`
  coslice witnesses.

## References

* Axel Osmond, *On Diers theory of Spectrum I : Stable functors and right multi-adjoints*,
  arXiv:2012.00853 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open ZeroObject

namespace CategoryTheory

section BournProtomodularReflection
universe v₁ v₂ u₁ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- Any conservative pullback-preserving functor from a category with pullbacks into a
Bourn-protomodular category reflects Bourn protomodularity to its domain. -/
lemma IsBournProtomodular.of_reflectsIsomorphisms {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] [HasPullbacks A] [HasPullbacks B]
    (G : A ⥤ B) [G.ReflectsIsomorphisms] [PreservesLimitsOfShape WalkingCospan G]
    (hB : IsBournProtomodular B) : IsBournProtomodular A := by
  rw [isBournProtomodular_iff]
  intro E Z f
  refine ⟨fun {P Q} u hu ↦ ?_⟩
  let P' : PtCat (G.obj Z) :=
    ⟨G.obj P.obj, G.map P.p, G.map P.s, by rw [← G.map_comp, P.sec, G.map_id]⟩
  let Q' : PtCat (G.obj Z) :=
    ⟨G.obj Q.obj, G.map Q.p, G.map Q.s, by rw [← G.map_comp, Q.sec, G.map_id]⟩
  let u' : P' ⟶ Q' :=
    ⟨G.map u.hom, by rw [← G.map_comp, u.w_p], by rw [← G.map_comp, u.w_s]⟩
  let uPB : Limits.pullback P.p f ⟶ Limits.pullback Q.p f :=
    Limits.pullback.lift (Limits.pullback.fst P.p f ≫ u.hom) (Limits.pullback.snd P.p f)
      (by rw [assoc, u.w_p, Limits.pullback.condition])
  have huPB_iso : IsIso uPB := by
    have hMapIso : IsIso (((PtCat.pullback f).map u).hom) := (PtCat.isIso_iff_isIso_hom _).mp hu
    rwa [PtCat.pullback_map_hom] at hMapIso
  have hGuPB_iso : IsIso (G.map uPB) := inferInstance
  let sqP : IsPullback (G.map (Limits.pullback.fst P.p f)) (G.map (Limits.pullback.snd P.p f))
      P'.p (G.map f) := (IsPullback.of_hasPullback P.p f).map G
  let sqQ : IsPullback (G.map (Limits.pullback.fst Q.p f)) (G.map (Limits.pullback.snd Q.p f))
      Q'.p (G.map f) := (IsPullback.of_hasPullback Q.p f).map G
  let sqP' : IsPullback (Limits.pullback.fst P'.p (G.map f)) (Limits.pullback.snd P'.p (G.map f))
      P'.p (G.map f) := IsPullback.of_hasPullback P'.p (G.map f)
  let sqQ' : IsPullback (Limits.pullback.fst Q'.p (G.map f)) (Limits.pullback.snd Q'.p (G.map f))
      Q'.p (G.map f) := IsPullback.of_hasPullback Q'.p (G.map f)
  let eP : G.obj (Limits.pullback P.p f) ≅ Limits.pullback P'.p (G.map f) :=
    { hom := sqP'.lift _ _ sqP.w
      inv := sqP.lift _ _ sqP'.w
      hom_inv_id := sqP.hom_ext (by simp) (by simp)
      inv_hom_id := sqP'.hom_ext (by simp) (by simp) }
  let eQ : G.obj (Limits.pullback Q.p f) ≅ Limits.pullback Q'.p (G.map f) :=
    { hom := sqQ'.lift _ _ sqQ.w
      inv := sqQ.lift _ _ sqQ'.w
      hom_inv_id := sqQ.hom_ext (by simp) (by simp)
      inv_hom_id := sqQ'.hom_ext (by simp) (by simp) }
  have heQ₁ : eQ.hom ≫ Limits.pullback.fst Q'.p (G.map f) =
      G.map (Limits.pullback.fst Q.p f) := sqQ'.lift_fst _ _ sqQ.w
  have heQ₂ : eQ.hom ≫ Limits.pullback.snd Q'.p (G.map f) =
      G.map (Limits.pullback.snd Q.p f) := sqQ'.lift_snd _ _ sqQ.w
  have heP₁ : eP.inv ≫ G.map (Limits.pullback.fst P.p f) =
      Limits.pullback.fst P'.p (G.map f) := sqP.lift_fst _ _ sqP'.w
  have heP₂ : eP.inv ≫ G.map (Limits.pullback.snd P.p f) =
      Limits.pullback.snd P'.p (G.map f) := sqP.lift_snd _ _ sqP'.w
  let uPB' : Limits.pullback P'.p (G.map f) ⟶ Limits.pullback Q'.p (G.map f) :=
    Limits.pullback.lift (Limits.pullback.fst P'.p (G.map f) ≫ u'.hom)
      (Limits.pullback.snd P'.p (G.map f))
      (by rw [assoc, u'.w_p, Limits.pullback.condition])
  have hcomp : (eP.inv ≫ G.map uPB) ≫ eQ.hom = uPB' := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [assoc, heQ₁, assoc, ← G.map_comp, pullback.lift_fst, G.map_comp, reassoc_of% heP₁,
        pullback.lift_fst]
    · rw [assoc, heQ₂, assoc, ← G.map_comp, pullback.lift_snd, heP₂, pullback.lift_snd]
  have huPB'_iso : IsIso uPB' := by
    rw [← hcomp]
    exact IsIso.comp_isIso' (IsIso.comp_isIso' eP.isIso_inv hGuPB_iso) eQ.isIso_hom
  have : IsIso (((PtCat.pullback (G.map f)).map u').hom) := by
    rw [PtCat.pullback_map_hom]
    exact huPB'_iso
  have : IsIso ((PtCat.pullback (G.map f)).map u') := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback (G.map f)).ReflectsIsomorphisms :=
    (isBournProtomodular_iff.mp hB) (G.map f)
  have hu' : IsIso u' := isIso_of_reflects_iso u' (PtCat.pullback (G.map f))
  have : IsIso (G.map u.hom) := (PtCat.isIso_iff_isIso_hom u').mp hu'
  have : IsIso u.hom := isIso_of_reflects_iso u.hom G
  exact PtCat.isIso_of_isIso_hom u

end BournProtomodularReflection

namespace Under

section CosliceCoproducts
universe v u
variable {X : Type u} [Category.{v} X]

/-- Binary coproducts exist in `Under X₀` if and only if `X` admits pushouts of all spans with
apex `X₀`. -/
theorem hasBinaryCoproducts_iff_hasPushout (X₀ : X) :
    HasBinaryCoproducts (Under X₀) ↔
      ∀ ⦃A B : X⦄ (α : X₀ ⟶ A) (β : X₀ ⟶ B), HasPushout α β := by
  constructor
  · intro _ A B α β
    let U₁ : Under X₀ := Under.mk α
    let U₂ : Under X₀ := Under.mk β
    let P : Under X₀ := U₁ ⨿ U₂
    let inlP : A ⟶ P.right := (coprod.inl : U₁ ⟶ P).right
    let inrP : B ⟶ P.right := (coprod.inr : U₂ ⟶ P).right
    have hw : α ≫ inlP = β ≫ inrP :=
      (Under.w (coprod.inl : U₁ ⟶ P)).trans (Under.w (coprod.inr : U₂ ⟶ P)).symm
    let descU (s : PushoutCocone α β) : P ⟶ Under.mk (α ≫ s.inl) :=
      coprod.desc (Under.homMk s.inl rfl : U₁ ⟶ Under.mk (α ≫ s.inl))
        (Under.homMk s.inr s.condition.symm : U₂ ⟶ Under.mk (α ≫ s.inl))
    refine ⟨⟨⟨PushoutCocone.mk inlP inrP hw, PushoutCocone.IsColimit.mk hw
      (fun s ↦ (descU s).right)
      (fun s ↦ congrArg Under.Hom.right
        (coprod.inl_desc (Under.homMk s.inl rfl : U₁ ⟶ Under.mk (α ≫ s.inl))
          (Under.homMk s.inr s.condition.symm : U₂ ⟶ Under.mk (α ≫ s.inl))))
      (fun s ↦ congrArg Under.Hom.right
        (coprod.inr_desc (Under.homMk s.inl rfl : U₁ ⟶ Under.mk (α ≫ s.inl))
          (Under.homMk s.inr s.condition.symm : U₂ ⟶ Under.mk (α ≫ s.inl))))
      (fun s m hm₁ hm₂ ↦ ?_)⟩⟩⟩
    let S : Under X₀ := Under.mk (α ≫ s.inl)
    let mU : P ⟶ S := Under.homMk m (by
      have h₁ : P.hom = α ≫ inlP := (Under.w (coprod.inl : U₁ ⟶ P)).symm
      rw [h₁, assoc, hm₁]
      rfl)
    have hmU_eq : mU = descU s := by
      refine coprod.hom_ext ?_ ?_
      · exact Under.UnderMorphism.ext (hm₁.trans (congrArg Under.Hom.right
          (coprod.inl_desc (Under.homMk s.inl rfl : U₁ ⟶ S)
            (Under.homMk s.inr s.condition.symm : U₂ ⟶ S))).symm)
      · exact Under.UnderMorphism.ext (hm₂.trans (congrArg Under.Hom.right
          (coprod.inr_desc (Under.homMk s.inl rfl : U₁ ⟶ S)
            (Under.homMk s.inr s.condition.symm : U₂ ⟶ S))).symm)
    exact congrArg Under.Hom.right hmU_eq
  · intro hpo
    have : ∀ {U₁ U₂ : Under X₀}, HasColimit (pair U₁ U₂) := fun {U₁ U₂} ↦ by
      have : HasPushout U₁.hom U₂.hom := hpo U₁.hom U₂.hom
      let P : Under X₀ := Under.mk (U₁.hom ≫ pushout.inl U₁.hom U₂.hom)
      let i₁ : U₁ ⟶ P := Under.homMk (pushout.inl U₁.hom U₂.hom) rfl
      let i₂ : U₂ ⟶ P := Under.homMk (pushout.inr U₁.hom U₂.hom) pushout.condition.symm
      exact ⟨⟨⟨BinaryCofan.mk i₁ i₂, BinaryCofan.IsColimit.mk _
        (fun a b ↦ Under.homMk
          (pushout.desc a.right b.right ((Under.w a).trans (Under.w b).symm))
          (by dsimp [P]; rw [assoc, pushout.inl_desc, Under.w a]))
        (fun a b ↦ Under.UnderMorphism.ext (pushout.inl_desc _ _ _))
        (fun a b ↦ Under.UnderMorphism.ext (pushout.inr_desc _ _ _))
        (fun a b m hm₁ hm₂ ↦ Under.UnderMorphism.ext <| pushout.hom_ext
          ((congrArg Under.Hom.right hm₁).trans (pushout.inl_desc _ _ _).symm)
          ((congrArg Under.Hom.right hm₂).trans (pushout.inr_desc _ _ _).symm))⟩⟩⟩
    exact hasBinaryCoproducts_of_hasColimit_pair (Under X₀)

/-- When `X` admits pushouts, every coslice category `Under X₀` admits finite coproducts. -/
theorem hasFiniteCoproducts_of_hasPushouts [HasPushouts X] (X₀ : X) :
    HasFiniteCoproducts (Under X₀) := by
  have : HasBinaryCoproducts (Under X₀) :=
    (hasBinaryCoproducts_iff_hasPushout X₀).mpr fun _ _ α β ↦ inferInstance
  exact hasFiniteCoproducts_of_has_binary_and_initial

end CosliceCoproducts

section CosliceLimitsAndRegularity
universe v u
variable {X : Type u} [Category.{v} X]

/-- Every coslice category `Under X₀` of a Bourn-protomodular category `X` with pullbacks is
Bourn-protomodular. -/
theorem isBournProtomodular [HasPullbacks X] (hX : IsBournProtomodular X) (X₀ : X) :
    IsBournProtomodular (Under X₀) :=
  IsBournProtomodular.of_reflectsIsomorphisms (Under.forget X₀) hX

private lemma exists_under_regularEpi_mono_factorisation [Regular X] {X₀ : X} {A B : Under X₀}
    (f : A ⟶ B) :
    ∃ (I₀ : Under X₀) (eU : A ⟶ I₀) (mU : I₀ ⟶ B),
      IsRegularEpi eU.right ∧ Mono mU ∧ eU ≫ mU = f := by
  let fac := Regular.strongEpiMonoFactorisation f.right
  let I₀ : Under X₀ := Under.mk (A.hom ≫ fac.e)
  let eU : A ⟶ I₀ := Under.homMk fac.e rfl
  let mU : I₀ ⟶ B := Under.homMk fac.m (by dsimp [I₀]; rw [assoc, fac.fac, Under.w f])
  exact ⟨I₀, eU, mU, inferInstanceAs (IsRegularEpi fac.e),
    (Under.forget X₀).mono_of_mono_map (inferInstanceAs (Mono fac.m)),
    Under.UnderMorphism.ext fac.fac⟩

/-- In `Under X₀` over a regular category `X`, a morphism is a regular epimorphism if and only if
its underlying morphism in `X` is a regular epimorphism. -/
@[simp, grind =]
theorem isRegularEpi_iff [Regular X] {X₀ : X} {A B : Under X₀} (f : A ⟶ B) :
    IsRegularEpi f ↔ IsRegularEpi f.right := by
  constructor
  · rintro ⟨⟨rf⟩⟩
    obtain ⟨I₀, eU, mU, heRight, hmU, hfac⟩ := exists_under_regularEpi_mono_factorisation f
    have hw : rf.left ≫ eU = rf.right ≫ eU :=
      (cancel_mono mU).mp (by rw [assoc, assoc, hfac, rf.w])
    let lU : B ⟶ I₀ := rf.isColimit.desc (Cofork.ofπ eU hw)
    have hfl : f ≫ lU = eU := Cofork.IsColimit.π_desc rf.isColimit
    have : Epi f := rf.epi
    have hlm : lU ≫ mU = 𝟙 B :=
      (cancel_epi f).mp (by rw [← assoc, hfl, hfac, comp_id])
    have hml : mU ≫ lU = 𝟙 I₀ :=
      (cancel_mono mU).mp (by rw [assoc, hlm, comp_id, id_comp])
    let isoM : I₀.right ≅ B.right :=
      { hom := mU.right
        inv := lU.right
        hom_inv_id := congrArg Under.Hom.right hml
        inv_hom_id := congrArg Under.Hom.right hlm }
    have hfacRight : eU.right ≫ mU.right = f.right := congrArg Under.Hom.right hfac
    exact ⟨⟨RegularEpi.ofArrowIso
      (Arrow.isoMk (Iso.refl A.right) isoM ((id_comp f.right).trans hfacRight.symm))
      heRight.getStruct⟩⟩
  · intro _
    have : Epi f.right := (IsRegularEpi.getStruct f.right).epi
    let k₁ : Limits.pullback f f ⟶ A := pullback.fst f f
    let k₂ : Limits.pullback f f ⟶ A := pullback.snd f f
    have hkX : IsPullback k₁.right k₂.right f.right f.right :=
      (IsPullback.of_hasPullback f f).map (Under.forget X₀)
    let hcX : IsColimit (Cofork.ofπ f.right hkX.w) :=
      (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct f.right)).isColimitCoforkOfIsPullback
        hkX
    have hcond (s : Cofork k₁ k₂) : k₁.right ≫ s.π.right = k₂.right ≫ s.π.right :=
      congrArg Under.Hom.right s.condition
    have hfac (s : Cofork k₁ k₂) :
        f.right ≫ hcX.desc (Cofork.ofπ s.π.right (hcond s)) = s.π.right :=
      Cofork.IsColimit.π_desc hcX
    exact ⟨⟨{
      W := Limits.pullback f f
      left := k₁
      right := k₂
      w := pullback.condition
      isColimit := Cofork.IsColimit.mk _
        (fun s ↦ Under.homMk (hcX.desc (Cofork.ofπ s.π.right (hcond s))) (by
          dsimp
          rw [← Under.w f, assoc, hfac s, Under.w s.π]))
        (fun s ↦ Under.UnderMorphism.ext (hfac s))
        (fun s m hm ↦ Under.UnderMorphism.ext <| (cancel_epi f.right).mp <|
          (congrArg Under.Hom.right hm).trans (hfac s).symm) }⟩⟩

/-- Every coslice category `Under X₀` of a regular category `X` is regular. -/
instance instRegular [Regular X] (X₀ : X) : Regular (Under X₀) where
  hasCoequalizer_of_isKernelPair {_ _ _ f g₁ g₂} hkp := by
    obtain ⟨_, eU, mU, heRight, _, hfac⟩ := exists_under_regularEpi_mono_factorisation f
    have : IsRegularEpi eU := (isRegularEpi_iff eU).mpr heRight
    have hke : IsKernelPair eU g₁ g₂ :=
      IsKernelPair.cancel_right_of_mono (by rwa [hfac] : IsKernelPair (eU ≫ mU) g₁ g₂)
    exact ⟨⟨⟨Cofork.ofπ eU hke.w, hke.toCoequalizer'⟩⟩⟩
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ f _ b} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff] at hreg ⊢
    exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (hpb.map (Under.forget X₀)) hreg⟩

end CosliceLimitsAndRegularity

section CosliceInitialSliceAndPoints
universe v u
variable {X : Type u} [Category.{v} X]

/-- The functor sending an object `Y` of `Over (Under.mk (𝟙 X₀))` to the point
`(Y.left.right, Y.hom.right, Y.left.hom)` in `PtCat X₀`. -/
@[simps]
def overInitialToPtCat (X₀ : X) : Over (Under.mk (𝟙 X₀)) ⥤ PtCat X₀ where
  obj Y :=
    { obj := Y.left.right
      p := Y.hom.right
      s := Y.left.hom
      sec := Under.w Y.hom }
  map u :=
    { hom := u.left.right
      w_p := congrArg Under.Hom.right (Over.w u)
      w_s := Under.w u.left }

/-- The functor sending a point `P : PtCat X₀` to the object `Over.mk (Under.homMk P.p P.sec)` in
`Over (Under.mk (𝟙 X₀))`. -/
@[simps]
def ptCatToOverInitial (X₀ : X) : PtCat X₀ ⥤ Over (Under.mk (𝟙 X₀)) where
  obj P := Over.mk (Under.homMk P.p P.sec : Under.mk P.s ⟶ Under.mk (𝟙 X₀))
  map u := Over.homMk (Under.homMk u.hom u.w_s) (Under.UnderMorphism.ext u.w_p)

/-- For every object `X₀ : X`, the slice category `Over (Under.mk (𝟙 X₀))` over the canonical
initial object of `Under X₀` is equivalent to the category of points `PtCat X₀`. -/
@[simps]
def overInitialEquivPtCat (X₀ : X) : Over (Under.mk (𝟙 X₀)) ≌ PtCat X₀ where
  functor := overInitialToPtCat X₀
  inverse := ptCatToOverInitial X₀
  unitIso :=
    { hom := { app Y := Over.homMk (Under.homMk (𝟙 Y.left.right) (comp_id _))
                 (Under.UnderMorphism.ext (id_comp _))
               naturality _ _ u := Over.OverMorphism.ext <| Under.UnderMorphism.ext <|
                 (comp_id u.left.right).trans (id_comp u.left.right).symm }
      inv := { app Y := Over.homMk (Under.homMk (𝟙 Y.left.right) (comp_id _))
                 (Under.UnderMorphism.ext (id_comp _))
               naturality _ _ u := Over.OverMorphism.ext <| Under.UnderMorphism.ext <|
                 (comp_id u.left.right).trans (id_comp u.left.right).symm }
      hom_inv_id := NatTrans.ext <| funext fun _ ↦
        Over.OverMorphism.ext <| Under.UnderMorphism.ext (comp_id _)
      inv_hom_id := NatTrans.ext <| funext fun _ ↦
        Over.OverMorphism.ext <| Under.UnderMorphism.ext (comp_id _) }
  counitIso :=
    { hom := { app P := ⟨𝟙 P.obj, id_comp P.p, comp_id P.s⟩
               naturality _ _ u := PtCat.hom_ext <|
                 (comp_id u.hom).trans (id_comp u.hom).symm }
      inv := { app P := ⟨𝟙 P.obj, id_comp P.p, comp_id P.s⟩
               naturality _ _ u := PtCat.hom_ext <|
                 (comp_id u.hom).trans (id_comp u.hom).symm }
      hom_inv_id := NatTrans.ext <| funext fun _ ↦ PtCat.hom_ext (comp_id _)
      inv_hom_id := NatTrans.ext <| funext fun _ ↦ PtCat.hom_ext (comp_id _) }
  functor_unitIso_comp _ := PtCat.hom_ext (comp_id _)

end CosliceInitialSliceAndPoints

end Under

section BeckMonadicityTransfer
universe v u₀ u₁ u₂ u₃

/-- **Simultaneous equivalence precomposition and conservative postcomposition cancellation for
monadic functors**: if `G : C₁ ⥤ C₂` has a left adjoint, `E : C₁ ⥤ C₀` is an equivalence,
`K : C₂ ⥤ C₃` reflects isomorphisms, `M : C₀ ⥤ C₃` is a monadic right adjoint, and `G ⋙ K` is
naturally isomorphic to `E ⋙ M`, then `G` is a monadic right adjoint. -/
@[instance_reducible]
noncomputable def monadicRightAdjointOfEquivCompReflectsIsomorphisms
    {C₀ : Type u₀} [Category.{v} C₀] {C₁ : Type u₁} [Category.{v} C₁]
    {C₂ : Type u₂} [Category.{v} C₂] {C₃ : Type u₃} [Category.{v} C₃]
    {F : C₂ ⥤ C₁} {G : C₁ ⥤ C₂} (adj : F ⊣ G)
    (E : C₁ ⥤ C₀) [E.IsEquivalence]
    (K : C₂ ⥤ C₃) [K.ReflectsIsomorphisms]
    (M : C₀ ⥤ C₃) [MonadicRightAdjoint M]
    (e : G ⋙ K ≅ E ⋙ M) : MonadicRightAdjoint G := by
  have : M.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (Monad.comparisonForget (monadicAdjunction M))
  have : (G ⋙ K).ReflectsIsomorphisms := reflectsIsomorphisms_of_iso e.symm
  have : G.ReflectsIsomorphisms := reflectsIsomorphisms_of_comp G K
  have : Monad.CreatesColimitOfIsSplitPair G := ⟨fun {A B} f g _ ↦ by
    have : (G ⋙ K).IsSplitPair f g :=
      inferInstanceAs (HasSplitCoequalizer (K.map (G.map f)) (K.map (G.map g)))
    have : M.IsSplitPair (E.map f) (E.map g) := by
      let sc := HasSplitCoequalizer.isSplitCoequalizer ((G ⋙ K).map f) ((G ⋙ K).map g)
      refine ⟨⟨_, e.inv.app B ≫ HasSplitCoequalizer.equalizerι ((G ⋙ K).map f) ((G ⋙ K).map g),
        ⟨{ rightSection := sc.rightSection ≫ e.hom.app B
           leftSection := e.inv.app B ≫ sc.leftSection ≫ e.hom.app A
           condition := by
             change (E ⋙ M).map f ≫ _ = (E ⋙ M).map g ≫ _
             rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, sc.condition]
           rightSection_π := by
             rw [assoc, Iso.hom_inv_id_app_assoc, sc.rightSection_π]
           leftSection_bottom := by
             change _ ≫ (E ⋙ M).map g = 𝟙 ((E ⋙ M).obj B)
             rw [assoc, assoc, ← e.hom.naturality g, ← assoc sc.leftSection,
               sc.leftSection_bottom, id_comp, Iso.inv_hom_id_app]
           leftSection_top := by
             change _ ≫ (E ⋙ M).map f = _
             rw [assoc, assoc, ← e.hom.naturality f, ← assoc sc.leftSection,
               sc.leftSection_top, assoc, assoc] }⟩⟩⟩
    let _ : CreatesColimit (parallelPair (E.map f) (E.map g)) M :=
      Monad.createsGSplitCoequalizersOfMonadic M (E.map f) (E.map g)
    have : HasColimit (parallelPair (E.map f) (E.map g) ⋙ M) := by
      rw [hasColimit_iff_of_iso (diagramIsoParallelPair.{v} _)]
      exact inferInstanceAs (HasCoequalizer (M.map (E.map f)) (M.map (E.map g)))
    have hHasE : HasColimit (parallelPair (E.map f) (E.map g)) :=
      hasColimit_of_created (parallelPair (E.map f) (E.map g)) M
    have : HasColimit (parallelPair f g ⋙ E) := by
      rw [hasColimit_iff_of_iso (diagramIsoParallelPair.{v} (parallelPair f g ⋙ E))]
      exact hHasE
    have : HasColimit (parallelPair f g) := hasColimit_of_created (parallelPair f g) E
    let _ : PreservesColimit (parallelPair f g ⋙ E) M := by
      refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ M
        (diagramIsoParallelPair.{v} (parallelPair f g ⋙ E)).symm ?_
      dsimp
      infer_instance
    let _ : PreservesColimit (parallelPair f g) (E ⋙ M) := inferInstance
    let _ : PreservesColimit (parallelPair f g) (G ⋙ K) :=
      preservesColimit_of_natIso (parallelPair f g) e.symm
    have : HasColimit (parallelPair f g ⋙ G) := by
      rw [hasColimit_iff_of_iso (diagramIsoParallelPair.{v} (parallelPair f g ⋙ G))]
      exact inferInstanceAs (HasCoequalizer (G.map f) (G.map g))
    let _ : PreservesColimit (parallelPair f g ⋙ G) K := by
      refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ K
        (diagramIsoParallelPair.{v} (parallelPair f g ⋙ G)).symm ?_
      dsimp
      infer_instance
    let _ : ReflectsColimit (parallelPair f g ⋙ G) K :=
      reflectsColimit_of_reflectsIsomorphisms (parallelPair f g ⋙ G) K
    let _ : PreservesColimit (parallelPair f g) G :=
      preservesColimit_of_reflects_of_preserves G K
    exact createsColimitOfReflectsIsomorphismsOfPreserves⟩
  exact Monad.monadicOfCreatesGSplitCoequalizers adj

/-- Any right adjoint `G : C₁ ⥤ C₂` naturally isomorphic to an equivalence `E : C₁ ⥤ C₀` followed
by a monadic right adjoint `M : C₀ ⥤ C₂` is itself a monadic right adjoint. -/
@[instance_reducible]
noncomputable def monadicRightAdjointOfEquivComp
    {C₀ : Type u₀} [Category.{v} C₀] {C₁ : Type u₁} [Category.{v} C₁]
    {C₂ : Type u₂} [Category.{v} C₂]
    {F : C₂ ⥤ C₁} {G : C₁ ⥤ C₂} (adj : F ⊣ G)
    (E : C₁ ⥤ C₀) [E.IsEquivalence] (M : C₀ ⥤ C₂) [MonadicRightAdjoint M]
    (e : G ≅ E ⋙ M) : MonadicRightAdjoint G :=
  monadicRightAdjointOfEquivCompReflectsIsomorphisms adj E (𝟭 C₂) M (G.rightUnitor ≪≫ e)

/-- **Monadicity cancellation along conservative functors**: if `G : C₁ ⥤ C₂` has a left adjoint,
`K : C₂ ⥤ C₃` reflects isomorphisms, and `G ⋙ K` is naturally isomorphic to a monadic right
adjoint `M : C₁ ⥤ C₃`, then `G` is a monadic right adjoint. -/
@[instance_reducible]
noncomputable def monadicRightAdjointOfCompReflectsIsomorphisms
    {C₁ : Type u₁} [Category.{v} C₁] {C₂ : Type u₂} [Category.{v} C₂]
    {C₃ : Type u₃} [Category.{v} C₃]
    {F : C₂ ⥤ C₁} {G : C₁ ⥤ C₂} (adj : F ⊣ G)
    (K : C₂ ⥤ C₃) [K.ReflectsIsomorphisms]
    (M : C₁ ⥤ C₃) [MonadicRightAdjoint M]
    (e : G ⋙ K ≅ M) : MonadicRightAdjoint G :=
  monadicRightAdjointOfEquivCompReflectsIsomorphisms adj (𝟭 C₁) K M (e ≪≫ M.leftUnitor.symm)

end BeckMonadicityTransfer

namespace Under

section CosliceMonadicDescent
universe v u
variable {X : Type u} [Category.{v} X]

/-- In a category `X` with binary coproducts, the coslice forgetful functor
`Under.forget X₀ : Under X₀ ⥤ X` is a monadic right adjoint for every `X₀ : X`. -/
@[instance_reducible]
noncomputable def monadicRightAdjointForget [HasBinaryCoproducts X] (X₀ : X) :
    MonadicRightAdjoint (Under.forget X₀) :=
  monadicRightAdjointOfEquivComp (Under.costarAdjForget X₀)
    (algebraEquivUnder X₀).inverse (coprodMonad X₀).forget
    { hom := { app _ := 𝟙 _
               naturality _ _ f := (comp_id f.right).trans (id_comp f.right).symm }
      inv := { app _ := 𝟙 _
               naturality _ _ f := (comp_id f.right).trans (id_comp f.right).symm }
      hom_inv_id := NatTrans.ext (funext fun _ ↦ comp_id _)
      inv_hom_id := NatTrans.ext (funext fun _ ↦ comp_id _) }

private noncomputable def kernelCompIsoLeftOfIsPullbackTerminal
    [HasZeroMorphisms X] [HasKernels X]
    {P A B T₀ X₀ : X} {fst : P ⟶ A} {snd : P ⟶ B} {fA : A ⟶ T₀} {fB : B ⟶ T₀}
    (hT : IsTerminal T₀) (sq : IsPullback fst snd fA fB) (j : B ⟶ X₀) [IsIso j] :
    kernel (snd ≫ j) ≅ A where
  hom := kernel.ι (snd ≫ j) ≫ fst
  inv := kernel.lift (snd ≫ j) (sq.lift (𝟙 A) 0 (hT.hom_ext _ _))
    (by rw [← assoc, sq.lift_snd, zero_comp])
  hom_inv_id := (cancel_mono (kernel.ι (snd ≫ j))).mp <| sq.hom_ext
    (by rw [assoc, assoc, kernel.lift_ι_assoc, sq.lift_fst, comp_id, id_comp])
    (by rw [← cancel_mono j, assoc, assoc, assoc, kernel.lift_ι_assoc, sq.lift_snd_assoc,
          zero_comp, comp_zero, id_comp, assoc, kernel.condition])
  inv_hom_id := by rw [kernel.lift_ι_assoc, sq.lift_fst]

private lemma kernelCompIsoLeftOfIsPullbackTerminal_naturality
    [HasZeroMorphisms X] [HasKernels X]
    {P₁ A₁ P₂ A₂ B T₀ X₀ : X}
    {fst₁ : P₁ ⟶ A₁} {snd₁ : P₁ ⟶ B} {fA₁ : A₁ ⟶ T₀}
    {fst₂ : P₂ ⟶ A₂} {snd₂ : P₂ ⟶ B} {fA₂ : A₂ ⟶ T₀} {fB : B ⟶ T₀}
    (hT : IsTerminal T₀) (sq₁ : IsPullback fst₁ snd₁ fA₁ fB) (sq₂ : IsPullback fst₂ snd₂ fA₂ fB)
    (j : B ⟶ X₀) [IsIso j]
    (mP : P₁ ⟶ P₂) (mA : A₁ ⟶ A₂)
    (hfst : mP ≫ fst₂ = fst₁ ≫ mA)
    (hsnd : mP ≫ (snd₂ ≫ j) = snd₁ ≫ j) :
    kernel.lift (snd₂ ≫ j) (kernel.ι (snd₁ ≫ j) ≫ mP)
        (by rw [assoc, hsnd, kernel.condition]) ≫
      (kernelCompIsoLeftOfIsPullbackTerminal hT sq₂ j).hom =
    (kernelCompIsoLeftOfIsPullbackTerminal hT sq₁ j).hom ≫ mA := by
  dsimp [kernelCompIsoLeftOfIsPullbackTerminal]
  rw [kernel.lift_ι_assoc, assoc, hfst, assoc]

/-- In a category `X` with a zero object, finite limits, and binary coproducts satisfying
`IsBournProtomodular X`, the pullback change-of-base functor
`Over.pullback (terminal.from (⊥_ Under X₀))` in `Under X₀` is a monadic right adjoint for every
`X₀ : X`. -/
theorem nonempty_monadicRightAdjoint_overPullback_terminal_from_initial
    [HasZeroObject X] [HasFiniteLimits X] [HasBinaryCoproducts X]
    (hX : IsBournProtomodular X) (X₀ : X) :
    Nonempty (MonadicRightAdjoint (Over.pullback (terminal.from (⊥_ Under X₀)))) := by
  let _ : HasZeroMorphisms X := HasZeroObject.zeroMorphismsOfZeroObject
  let _ : MonadicRightAdjoint (Under.forget X₀) := monadicRightAdjointForget X₀
  let I : Under X₀ := ⊥_ Under X₀
  let T : Under X₀ := ⊤_ Under X₀
  let p : I ⟶ T := terminal.from I
  let I₀ : Under X₀ := Under.mk (𝟙 X₀)
  let i₀ : I ≅ I₀ := initialIsInitial.uniqueUpToIso Under.mkIdInitial
  have : IsIso i₀.hom.right := inferInstanceAs (IsIso ((Under.forget X₀).map i₀.hom))
  have : (PtCat.kerFunctor X₀).ReflectsIsomorphisms :=
    hX.isProtomodular.kerFunctor_reflectsIsomorphisms X₀
  let K : Over I ⥤ X := Over.map i₀.hom ⋙ (overInitialEquivPtCat X₀).functor ⋙ PtCat.kerFunctor X₀
  let eqvT : Over T ≌ Under X₀ := Over.equivalenceOfIsTerminal terminalIsTerminal
  let _ : MonadicRightAdjoint (Over.forget T ⋙ Under.forget X₀) :=
    monadicRightAdjointOfEquivComp
      ((Under.costarAdjForget X₀).comp eqvT.symm.toAdjunction)
      eqvT.functor (Under.forget X₀) (Iso.refl _)
  have hTermT : IsTerminal T.right := terminalIsTerminal.isTerminalObj (Under.forget X₀)
  let sqY (Y : Over T) :
      IsPullback (pullback.fst Y.hom p).right (pullback.snd Y.hom p).right Y.hom.right p.right :=
    (IsPullback.of_hasPullback Y.hom p).map (Under.forget X₀)
  let e : Over.pullback p ⋙ K ≅ Over.forget T ⋙ Under.forget X₀ :=
    NatIso.ofComponents
      (fun Y ↦ kernelCompIsoLeftOfIsPullbackTerminal hTermT (sqY Y) i₀.hom.right)
      (fun {Y₁ Y₂} u ↦ by
        have hfst : ((Over.pullback p).map u).left ≫ pullback.fst Y₂.hom p =
            pullback.fst Y₁.hom p ≫ u.left := by
          simp [Over.pullback_map_left]
        have hsnd : ((Over.pullback p).map u).left ≫ pullback.snd Y₂.hom p =
            pullback.snd Y₁.hom p := Over.w ((Over.pullback p).map u)
        exact kernelCompIsoLeftOfIsPullbackTerminal_naturality hTermT (sqY Y₁) (sqY Y₂)
          i₀.hom.right (((Over.pullback p).map u).left.right) u.left.right
          (congrArg Under.Hom.right hfst)
          (by rw [← assoc, ← Under.comp_right, hsnd]))
  exact ⟨monadicRightAdjointOfCompReflectsIsomorphisms
    (Over.mapPullbackAdj p) K (Over.forget T ⋙ Under.forget X₀) e⟩

end CosliceMonadicDescent

section CosliceWitnesses

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

private lemma regular_of_abelian {C : Type*} [Category* C] [Abelian C] : Regular C where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ f g f' g'} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff] at hreg ⊢
    have : Epi g := hreg.getStruct.epi
    have : Epi g' := Abelian.epi_snd_of_isLimit g f hpb.isLimit
    have := normalEpiOfEpi g'
    infer_instance⟩

/-- Positive non-vacuity witness: the coslice category `Under (AddCommGrpCat.of ℤ)` over the
infinite cyclic group is a nontrivial regular Bourn-protomodular category with finite coproducts in
which `terminal.from (⊥_ Under (AddCommGrpCat.of ℤ))` has monadic pullback change of base. -/
lemma exists_nontrivial_regular_isBournProtomodular_monadicOverPullback :
    ∃ (X : Type 1) (_ : Category.{0} X) (_ : HasFiniteLimits X) (X₀ : X)
      (_ : Nontrivial (Under X₀)),
      Regular (Under X₀) ∧ IsBournProtomodular (Under X₀) ∧
        HasFiniteCoproducts (Under X₀) ∧
        Nonempty (MonadicRightAdjoint (Over.pullback (terminal.from (⊥_ Under X₀)))) := by
  let X₀ : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  have : Regular AddCommGrpCat.{0} := regular_of_abelian
  have hBournBase : IsBournProtomodular AddCommGrpCat.{0} :=
    (isProtomodular_of_abelian AddCommGrpCat.{0}).isBournProtomodular
  have hNt : Nontrivial (Under X₀) :=
    ⟨Under.mk (𝟙 X₀), Under.mk (0 : X₀ ⟶ AddCommGrpCat.of PUnit), fun h ↦ by
      let isoR : X₀ ≅ AddCommGrpCat.of PUnit := eqToIso (congrArg Comma.right h)
      have hEq : isoR.hom (0 : ℤ) = isoR.hom (1 : ℤ) := Subsingleton.elim _ _
      have h01 : (0 : ℤ) = (1 : ℤ) := by
        calc (0 : ℤ) = (isoR.hom ≫ isoR.inv) (0 : ℤ) := by simp
          _ = isoR.inv (isoR.hom (0 : ℤ)) := rfl
          _ = isoR.inv (isoR.hom (1 : ℤ)) := congrArg isoR.inv hEq
          _ = (isoR.hom ≫ isoR.inv) (1 : ℤ) := rfl
          _ = (1 : ℤ) := by simp
      exact Int.zero_ne_one h01⟩
  exact ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, X₀, hNt, inferInstance,
    isBournProtomodular hBournBase X₀, hasFiniteCoproducts_of_hasPushouts X₀,
    nonempty_monadicRightAdjoint_overPullback_terminal_from_initial hBournBase X₀⟩

/-- Negative non-tautology witness: the coslice category `Under Bool` in `Type 0` is nontrivial and
not Bourn-protomodular. -/
lemma not_isBournProtomodular_under_bool : ¬ IsBournProtomodular (Under Bool) := fun h ↦ by
  let Z : Under Bool := Under.mk (TypeCat.ofHom some : Bool ⟶ Option Bool)
  let E : Under Bool := Under.mk (𝟙 Bool)
  let f : E ⟶ Z := Under.homMk (TypeCat.ofHom some) rfl
  let pobj : Under Bool :=
    Under.mk (TypeCat.ofHom (fun b : Bool ↦ some (some b)) : Bool ⟶ Option (Option Bool))
  let pp : pobj ⟶ Z :=
    Under.homMk (TypeCat.ofHom fun x : Option (Option Bool) ↦ x.getD none) rfl
  let ps : Z ⟶ pobj :=
    Under.homMk (TypeCat.ofHom (some : Option Bool → Option (Option Bool))) rfl
  let P : PtCat Z := ⟨pobj, pp, ps, Under.UnderMorphism.ext rfl⟩
  let Q : PtCat Z := ⟨Z, 𝟙 Z, 𝟙 Z, comp_id _⟩
  let u : P ⟶ Q := ⟨P.p, comp_id P.p, P.sec⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := (isBournProtomodular_iff.mp h) f
  let uPB : Limits.pullback P.p f ⟶ Limits.pullback Q.p f :=
    pullback.lift (pullback.fst P.p f ≫ u.hom) (pullback.snd P.p f)
      (by rw [assoc, u.w_p, pullback.condition])
  let invPB : Limits.pullback Q.p f ⟶ Limits.pullback P.p f :=
    pullback.lift (pullback.fst Q.p f ≫ P.s) (pullback.snd Q.p f)
      (by rw [assoc, P.sec, ← pullback.condition (f := Q.p) (g := f)])
  have hInvHom : invPB ≫ uPB = 𝟙 _ :=
    pullback.hom_ext
      (by dsimp [invPB, uPB, u]
          rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, assoc, P.sec, comp_id, id_comp])
      (by dsimp [invPB, uPB]; rw [assoc, pullback.lift_snd, pullback.lift_snd, id_comp])
  have hHomInv : uPB ≫ invPB = 𝟙 _ := by
    have hcomp_eq : (uPB ≫ invPB) ≫ pullback.fst P.p f = pullback.fst P.p f ≫ u.hom ≫ P.s := by
      dsimp [uPB, invPB]
      rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, assoc]
    refine pullback.hom_ext (Under.UnderMorphism.ext <| ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      (by dsimp [uPB, invPB]; rw [assoc, pullback.lift_snd, pullback.lift_snd, id_comp])
    have hx : ((pullback.fst P.p f).right x).getD none = some ((pullback.snd P.p f).right x) :=
      ConcreteCategory.congr_hom (congrArg Under.Hom.right (pullback.condition (f := P.p) (g := f)))
        x
    have hfst : (pullback.fst P.p f).right x = some (some ((pullback.snd P.p f).right x)) := by
      rcases hopt : (pullback.fst P.p f).right x with _ | y
      · simp [hopt] at hx
      · exact congrArg some (by simpa [hopt] using hx)
    have hcomp := ConcreteCategory.congr_hom (congrArg Under.Hom.right hcomp_eq) x
    have hrhs : ((pullback.fst P.p f ≫ u.hom ≫ P.s).right) x = (pullback.fst P.p f).right x := by
      change some (((pullback.fst P.p f).right x).getD none) = (pullback.fst P.p f).right x
      rw [hfst]
      rfl
    exact hcomp.trans hrhs
  have huPB : IsIso uPB := ⟨⟨invPB, hHomInv, hInvHom⟩⟩
  have : IsIso ((PtCat.pullback f).map u).hom := by
    rw [PtCat.pullback_map_hom]
    exact huPB
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  have hu : IsIso u := isIso_of_reflects_iso u (PtCat.pullback f)
  have huHom : IsIso u.hom := (PtCat.isIso_iff_isIso_hom u).mp hu
  have huRight : IsIso pp.right := inferInstanceAs (IsIso ((Under.forget Bool).map u.hom))
  have hbij : Function.Bijective pp.right := (isIso_iff_bijective pp.right).mp huRight
  exact Option.some_ne_none none (hbij.1 (rfl : pp.right (some none) = pp.right none))

end CosliceWitnesses

end Under

end CategoryTheory
