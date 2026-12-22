module

public import PaperLib.CategoryTheory.Monad.Cartesian
public import PaperLib.CategoryTheory.RegularCategory.Homological
public import Mathlib.Algebra.Category.Grp.Zero

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Slice Base-Change Monads and Janelidze's Slice-Zero Comparison Functor

Monad-theoretic properties of `Over.map p ⊣ Over.pullback p` and `Over.forget X ⊣ Over.star X`,
together with G. Janelidze's slice-zero comparison adjunction `sliceZeroLeft ⊣ sliceZeroRight`
over pointed Bourn-protomodular categories:

1. **Monadic limits, initial objects, and pullbacks in `Over X`**:
   `hasFiniteLimits_of_monadicRightAdjoint`, `Adjunction.isInitialObjZero`, and
   `Over.isPullback_iff_left`.
2. **Comparison of `Over.forgetAdjStar X` and `Over.mapPullbackAdj (terminal.from X)`**: natural
   isomorphisms across `Over (⊤_ A) ≌ A`, monad isomorphism `Over.forgetAdjStarToMonadIso`, and
   `Over.nonempty_monadicRightAdjoint_star_iff`.
3. **Slice base-change monad theorem (`[IDE, Theorem 2.4]`)**: `(Over.mapPullbackAdj p).toMonad`
   is cartesian (`[HasPullbacks A]`), preserves kernel pairs and regular epis (`[Regular A]`),
   and is essentially nullary under `IsBournProtomodular A` — plus `*_forgetAdjStar` versions.
4. **Slice-zero comparison adjunction (`[IDE, Theorem 2.6]`)**: `U.sliceZeroRight` sends `(D, δ)`
   to `kernel (U.map δ)`, satisfies `Over.star (⊥_ A) ⋙ U.sliceZeroRight ≅ U`, reflects isomorphisms
   under protomodularity of `X`, yields `nonempty_overPullback_terminal_from_initial`, and
   satisfies `U.sliceZeroRight.IsEquivalence ↔ IsCartesianNatTrans adj.unit` (and three-way `TFAE`).
5. **Non-vacuity witnesses**: positive on `GrpCat.{0}`, sharpness on `Type 0` (cartesian yet not
   essentially nullary), negative on `AddCommGrpCat.{0}` (non-cartesian unit).

## Main declarations
- `hasFiniteLimits_of_monadicRightAdjoint`, `Adjunction.isInitialObjZero`,
  `Over.isPullback_of_left`, `Over.isPullback_iff_left`.
- `Over.prodIsoPullbackOverTerminal`, `Over.starIsoEquivTerminalPullback`,
  `Over.pullbackTerminalIsoEquivStar`, `Over.forgetAdjStarToMonadIso`,
  `Over.nonempty_monadicRightAdjoint_star_iff`.
- `Over.isCartesianMonad_mapPullbackAdj`, `Over.preservesIsRegularEpi_mapPullbackAdj`,
  `Over.preservesIsKernelPair_mapPullbackAdj`, `Over.isEssentiallyNullary_mapPullbackAdj`,
  and the corresponding `*_forgetAdjStar` specializations.
- `Functor.sliceZeroRight`, `Functor.sliceZeroRight_reflectsIsomorphisms_of_isProtomodular`,
  `Functor.sliceZeroRight_reflectsIsomorphisms`, `Adjunction.starSliceZeroRightIso`,
  `MonadicRightAdjoint.nonempty_overPullback_terminal_from_initial`,
  `Adjunction.objZeroIsoInitial`, `Adjunction.sliceZeroLeft`, `Adjunction.sliceZeroAdj`,
  `Adjunction.isCartesianNatTrans_unit_of_isEquivalence_sliceZeroRight`,
  `Adjunction.isEquivalence_sliceZeroRight_of_isPullback_zero`,
  `Adjunction.isEquivalence_sliceZeroRight_iff`, `Adjunction.isEquivalence_sliceZeroRight_tfae`.
- Witnesses: `Over.exists_nontrivial_slicePullbackMonad_grp`,
  `Over.isCartesianMonad_forgetAdjStar_bool`, `Over.not_isEssentiallyNullary_forgetAdjStar_bool`,
  `Over.not_isEssentiallyNullary_mapPullbackAdj_bool`, `isEquivalence_sliceZeroRight_id_grp`,
  `exists_not_isEquivalence_sliceZeroRight_not_isCartesian_unit`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open ZeroObject

namespace CategoryTheory

section MonadicLimitsAndOverPullbacks
universe v v₁ v₂ u u₁ u₂

/-- Any category admitting a monadic right adjoint `U : A ⥤ X` into a finitely complete category
`X` is finitely complete. -/
theorem hasFiniteLimits_of_monadicRightAdjoint
    {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]
    [HasFiniteLimits X] (U : A ⥤ X) [MonadicRightAdjoint U] : HasFiniteLimits A := by
  let T := (monadicAdjunction U).toMonad
  let _ : CreatesFiniteLimits T.forget := ⟨fun _ _ _ ↦ inferInstance⟩
  have : HasFiniteLimits T.Algebra :=
    hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits T.forget
  exact ⟨fun _ _ _ ↦
    Adjunction.hasLimitsOfShape_of_equivalence (Monad.comparison (monadicAdjunction U))⟩

/-- A left adjoint `F : X ⥤ A` sends a zero object `0 : X` to an initial object of `A`. -/
noncomputable def Adjunction.isInitialObjZero
    {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]
    {F : X ⥤ A} {U : A ⥤ X} (adj : F ⊣ U) [HasZeroObject X] : IsInitial (F.obj 0) :=
  @IsInitial.isInitialObj _ _ _ _ F 0
    (adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit)
    (isZero_zero X).isInitial

/-- Definitional unfolding of `CategoryTheory.Adjunction.isInitialObjZero`. -/
lemma Adjunction.isInitialObjZero_def
    {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]
    {F : X ⥤ A} {U : A ⥤ X} (adj : F ⊣ U) [HasZeroObject X] :
    adj.isInitialObjZero =
      @IsInitial.isInitialObj _ _ _ _ F 0
        (adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit)
        (isZero_zero X).isInitial := rfl

/-- A commutative square in `Over X` whose underlying square in `A` is a pullback is itself a
pullback in `Over X`. -/
lemma Over.isPullback_of_left {A : Type u} [Category.{v} A] {X : A}
    {P Y₁ Y₂ Z : Over X} {fst : P ⟶ Y₁} {snd : P ⟶ Y₂} {f : Y₁ ⟶ Z} {g : Y₂ ⟶ Z}
    (h : IsPullback fst.left snd.left f.left g.left) : IsPullback fst snd f g := by
  have hw : fst ≫ f = snd ≫ g := Over.OverMorphism.ext h.w
  have hsCond (s : PullbackCone f g) : s.fst.left ≫ f.left = s.snd.left ≫ g.left :=
    congrArg Over.Hom.left s.condition
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ Over.homMk (h.lift s.fst.left s.snd.left (hsCond s))
      (by rw [← Over.w fst, ← assoc, h.lift_fst, Over.w s.fst]))
    (fun s ↦ Over.OverMorphism.ext (h.lift_fst _ _ _))
    (fun s ↦ Over.OverMorphism.ext (h.lift_snd _ _ _))
    (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (h.hom_ext
      ((congrArg Over.Hom.left hm₁).trans (h.lift_fst _ _ _).symm)
      ((congrArg Over.Hom.left hm₂).trans (h.lift_snd _ _ _).symm)))⟩⟩

/-- A square in `Over X` is a pullback if and only if its underlying square in `A` is a pullback. -/
@[simp, grind =]
lemma Over.isPullback_iff_left {A : Type u} [Category.{v} A] {X : A}
    {P Y₁ Y₂ Z : Over X} {fst : P ⟶ Y₁} {snd : P ⟶ Y₂} {f : Y₁ ⟶ Z} {g : Y₂ ⟶ Z} :
    IsPullback fst snd f g ↔ IsPullback fst.left snd.left f.left g.left :=
  ⟨fun h ↦ h.map (Over.forget X), Over.isPullback_of_left⟩

end MonadicLimitsAndOverPullbacks

section StarVsPullbackComparison
universe v u
variable {A : Type u} [Category.{v} A] [HasBinaryProducts A] [HasTerminal A] [HasPullbacks A]

namespace Over

/-- Component isomorphism identifying `X ⨯ Y` with `pullback g (terminal.from X)` for any
`g : Y ⟶ ⊤_ A`. -/
noncomputable def prodIsoPullbackOverTerminal (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    X ⨯ Y ≅ Limits.pullback g (terminal.from X) where
  hom := pullback.lift (prod.snd : X ⨯ Y ⟶ Y) (prod.fst : X ⨯ Y ⟶ X)
    (terminalIsTerminal.hom_ext _ _)
  inv := prod.lift (pullback.snd g (terminal.from X)) (pullback.fst g (terminal.from X))
  hom_inv_id := prod.hom_ext
    (by rw [assoc, prod.lift_fst, pullback.lift_snd, id_comp])
    (by rw [assoc, prod.lift_snd, pullback.lift_fst, id_comp])
  inv_hom_id := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, prod.lift_snd, id_comp])
    (by rw [assoc, pullback.lift_snd, prod.lift_fst, id_comp])

/-- Definitional unfolding of `prodIsoPullbackOverTerminal.hom`. -/
lemma prodIsoPullbackOverTerminal_def (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    (prodIsoPullbackOverTerminal X g).hom =
      pullback.lift (prod.snd : X ⨯ Y ⟶ Y) (prod.fst : X ⨯ Y ⟶ X)
        (terminalIsTerminal.hom_ext _ _) := rfl

/-- First projection of `prodIsoPullbackOverTerminal.hom`. -/
@[reassoc (attr := simp, grind =)]
lemma prodIsoPullbackOverTerminal_hom_fst (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    (prodIsoPullbackOverTerminal X g).hom ≫ pullback.fst g (terminal.from X) = prod.snd :=
  pullback.lift_fst _ _ _

/-- Second projection of `prodIsoPullbackOverTerminal.hom`. -/
@[reassoc (attr := simp, grind =)]
lemma prodIsoPullbackOverTerminal_hom_snd (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    (prodIsoPullbackOverTerminal X g).hom ≫ pullback.snd g (terminal.from X) = prod.fst :=
  pullback.lift_snd _ _ _

/-- First projection of `prodIsoPullbackOverTerminal.inv`. -/
@[reassoc (attr := simp, grind =)]
lemma prodIsoPullbackOverTerminal_inv_fst (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    (prodIsoPullbackOverTerminal X g).inv ≫ prod.fst = pullback.snd g (terminal.from X) :=
  prod.lift_fst _ _

/-- Second projection of `prodIsoPullbackOverTerminal.inv`. -/
@[reassoc (attr := simp, grind =)]
lemma prodIsoPullbackOverTerminal_inv_snd (X : A) {Y : A} (g : Y ⟶ ⊤_ A) :
    (prodIsoPullbackOverTerminal X g).inv ≫ prod.snd = pullback.fst g (terminal.from X) :=
  prod.lift_snd _ _

/-- Naturality of `prodIsoPullbackOverTerminal.hom` in the second variable. -/
lemma prodIsoPullbackOverTerminal_naturality (X : A) {Y₁ Y₂ : A}
    (g₁ : Y₁ ⟶ ⊤_ A) (g₂ : Y₂ ⟶ ⊤_ A) (f : Y₁ ⟶ Y₂) :
    prod.map (𝟙 X) f ≫ (prodIsoPullbackOverTerminal X g₂).hom =
      (prodIsoPullbackOverTerminal X g₁).hom ≫
        pullback.lift (pullback.fst g₁ (terminal.from X) ≫ f)
          (pullback.snd g₁ (terminal.from X))
          (by rw [assoc, terminalIsTerminal.hom_ext (f ≫ g₂) g₁, pullback.condition]) :=
  pullback.hom_ext
    (by rw [assoc, prodIsoPullbackOverTerminal_hom_fst, prod.map_snd, assoc, pullback.lift_fst,
          prodIsoPullbackOverTerminal_hom_fst_assoc])
    (by rw [assoc, prodIsoPullbackOverTerminal_hom_snd, prod.map_fst, comp_id, assoc,
          pullback.lift_snd, prodIsoPullbackOverTerminal_hom_snd])

/-- Naturality of `prodIsoPullbackOverTerminal.inv` in the second variable. -/
lemma prodIsoPullbackOverTerminal_inv_naturality (X : A) {Y₁ Y₂ : A}
    (g₁ : Y₁ ⟶ ⊤_ A) (g₂ : Y₂ ⟶ ⊤_ A) (f : Y₁ ⟶ Y₂) :
    pullback.lift (pullback.fst g₁ (terminal.from X) ≫ f)
        (pullback.snd g₁ (terminal.from X))
        (by rw [assoc, terminalIsTerminal.hom_ext (f ≫ g₂) g₁, pullback.condition]) ≫
        (prodIsoPullbackOverTerminal X g₂).inv =
      (prodIsoPullbackOverTerminal X g₁).inv ≫ prod.map (𝟙 X) f :=
  prod.hom_ext
    (by rw [assoc, prodIsoPullbackOverTerminal_inv_fst, pullback.lift_snd, assoc, prod.map_fst,
          comp_id, prodIsoPullbackOverTerminal_inv_fst])
    (by rw [assoc, prodIsoPullbackOverTerminal_inv_snd, pullback.lift_fst, assoc, prod.map_snd,
          prodIsoPullbackOverTerminal_inv_snd_assoc])

/-- Canonical natural isomorphism identifying `Over.star X` with the composite of the
terminal-slice equivalence inverse and `Over.pullback (terminal.from X)`. -/
noncomputable def starIsoEquivTerminalPullback (X : A) :
    Over.star X ≅
      (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := A))).inverse ⋙
        Over.pullback (terminal.from X) :=
  NatIso.ofComponents
    (fun Y ↦ Over.isoMk (prodIsoPullbackOverTerminal X (terminalIsTerminal.from Y))
      ((prodIsoPullbackOverTerminal_hom_snd X (terminalIsTerminal.from Y)).trans
        (Over.star_obj_hom X Y).symm))
    (fun {Y₁ Y₂} f ↦ Over.OverMorphism.ext <|
      (congrArg (· ≫ (prodIsoPullbackOverTerminal X (terminalIsTerminal.from Y₂)).hom)
        (Over.star_map_left X f)).trans
        (prodIsoPullbackOverTerminal_naturality X (terminalIsTerminal.from Y₁)
          (terminalIsTerminal.from Y₂) f))

/-- Definitional characterization of `starIsoEquivTerminalPullback` on object components. -/
lemma starIsoEquivTerminalPullback_def (X Y : A) :
    ((starIsoEquivTerminalPullback X).hom.app Y).left =
      (prodIsoPullbackOverTerminal X (terminalIsTerminal.from Y)).hom := rfl

/-- First projection of `(starIsoEquivTerminalPullback X).hom.app Y`. -/
@[reassoc, simp, grind =]
lemma starIsoEquivTerminalPullback_hom_app_left_fst (X Y : A) :
    ((starIsoEquivTerminalPullback X).hom.app Y).left ≫
      pullback.fst (terminalIsTerminal.from Y) (terminal.from X) = prod.snd :=
  prodIsoPullbackOverTerminal_hom_fst X (terminalIsTerminal.from Y)

/-- Second projection of `(starIsoEquivTerminalPullback X).hom.app Y`. -/
@[reassoc, simp, grind =]
lemma starIsoEquivTerminalPullback_hom_app_left_snd (X Y : A) :
    ((starIsoEquivTerminalPullback X).hom.app Y).left ≫
      pullback.snd (terminalIsTerminal.from Y) (terminal.from X) = prod.fst :=
  prodIsoPullbackOverTerminal_hom_snd X (terminalIsTerminal.from Y)

/-- Canonical natural isomorphism identifying `Over.pullback (terminal.from X)` with the composite
of `Over.equivalenceOfIsTerminal.functor` and `Over.star X`. -/
noncomputable def pullbackTerminalIsoEquivStar (X : A) :
    Over.pullback (terminal.from X) ≅
      (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := A))).functor ⋙ Over.star X :=
  NatIso.ofComponents
    (fun Y ↦ Over.isoMk (prodIsoPullbackOverTerminal X Y.hom).symm
      ((congrArg ((prodIsoPullbackOverTerminal X Y.hom).inv ≫ ·)
        (Over.star_obj_hom X Y.left)).trans (prodIsoPullbackOverTerminal_inv_fst X Y.hom)))
    (fun {Y₁ Y₂} f ↦ Over.OverMorphism.ext <|
      (prodIsoPullbackOverTerminal_inv_naturality X Y₁.hom Y₂.hom f.left).trans
        (congrArg ((prodIsoPullbackOverTerminal X Y₁.hom).inv ≫ ·)
          (Over.star_map_left X f.left).symm))

/-- Definitional characterization of `pullbackTerminalIsoEquivStar` on object components. -/
lemma pullbackTerminalIsoEquivStar_def (X : A) (Y : Over (⊤_ A)) :
    ((pullbackTerminalIsoEquivStar X).hom.app Y).left =
      (prodIsoPullbackOverTerminal X Y.hom).inv := rfl

/-- First projection of `(pullbackTerminalIsoEquivStar X).hom.app Y`. -/
@[reassoc, simp, grind =]
lemma pullbackTerminalIsoEquivStar_hom_app_left_fst (X : A) (Y : Over (⊤_ A)) :
    ((pullbackTerminalIsoEquivStar X).hom.app Y).left ≫ prod.fst =
      pullback.snd Y.hom (terminal.from X) :=
  prodIsoPullbackOverTerminal_inv_fst X Y.hom

/-- Second projection of `(pullbackTerminalIsoEquivStar X).hom.app Y`. -/
@[reassoc, simp, grind =]
lemma pullbackTerminalIsoEquivStar_hom_app_left_snd (X : A) (Y : Over (⊤_ A)) :
    ((pullbackTerminalIsoEquivStar X).hom.app Y).left ≫ prod.snd =
      pullback.fst Y.hom (terminal.from X) :=
  prodIsoPullbackOverTerminal_inv_snd X Y.hom

/-- Canonical monad isomorphism `(Over.forgetAdjStar X).toMonad ≅
(Over.mapPullbackAdj (terminal.from X)).toMonad` on `Over X`. -/
noncomputable def forgetAdjStarToMonadIso (X : A) :
    (Over.forgetAdjStar X).toMonad ≅ (Over.mapPullbackAdj (terminal.from X)).toMonad := by
  let p := terminal.from X
  let fNat : ((Over.forgetAdjStar X).toMonad : Over X ⥤ Over X) ≅
      (Over.mapPullbackAdj p).toMonad :=
    NatIso.ofComponents
      (fun D ↦ Over.isoMk (prodIsoPullbackOverTerminal X (D.hom ≫ p))
        ((prodIsoPullbackOverTerminal_hom_snd X (D.hom ≫ p)).trans
          (Over.star_obj_hom X D.left).symm))
      (fun {D₁ D₂} g ↦ Over.OverMorphism.ext <|
        (congrArg (· ≫ (prodIsoPullbackOverTerminal X (D₂.hom ≫ p)).hom)
          (Over.star_map_left X g.left)).trans
          (prodIsoPullbackOverTerminal_naturality X (D₁.hom ≫ p) (D₂.hom ≫ p) g.left))
  refine MonadIso.mk fNat (fun D ↦ Over.OverMorphism.ext ?_) (fun D ↦ Over.OverMorphism.ext ?_)
  · have hη' : prod.lift D.hom (𝟙 D.left) ≫ (prodIsoPullbackOverTerminal X (D.hom ≫ p)).hom =
        pullback.lift (𝟙 D.left) D.hom (id_comp _) :=
      pullback.hom_ext
        (by rw [assoc, prodIsoPullbackOverTerminal_hom_fst, prod.lift_snd, pullback.lift_fst])
        (by rw [assoc, prodIsoPullbackOverTerminal_hom_snd, prod.lift_fst, pullback.lift_snd])
    exact (congrArg (· ≫ (prodIsoPullbackOverTerminal X (D.hom ≫ p)).hom)
      (Over.forgetAdjStar_unit_app_left X D)).trans hη'
  · have hμ₁ : ((Over.star X).map ((Over.forgetAdjStar X).counit.app D.left)).left =
        prod.map (𝟙 X) (prod.snd : X ⨯ D.left ⟶ D.left) := by
      rw [Over.forgetAdjStar_counit_app]; exact Over.star_map_left X prod.snd
    let g1 := (prodIsoPullbackOverTerminal X (D.hom ≫ p)).hom
    let g2 := (prodIsoPullbackOverTerminal X (pullback.snd (D.hom ≫ p) p ≫ p)).hom
    let μR : Limits.pullback (pullback.snd (D.hom ≫ p) p ≫ p) p ⟶
        Limits.pullback (D.hom ≫ p) p := ((Over.mapPullbackAdj p).toMonad.μ.app D).left
    have hcounit : ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj D)).left =
        pullback.fst (D.hom ≫ p) p := by rw [Over.mapPullbackAdj_counit_app]; rfl
    have hμR_fst : μR ≫ pullback.fst (D.hom ≫ p) p =
        pullback.fst (pullback.snd (D.hom ≫ p) p ≫ p) p ≫ pullback.fst (D.hom ≫ p) p :=
      (pullback.lift_fst _ _ _).trans (congrArg (pullback.fst _ p ≫ ·) hcounit)
    have hμR_snd : μR ≫ pullback.snd (D.hom ≫ p) p =
        pullback.snd (pullback.snd (D.hom ≫ p) p ≫ p) p := pullback.lift_snd _ _ _
    have hμMid : prod.map (𝟙 X) (prod.snd : X ⨯ D.left ⟶ D.left) ≫ g1 =
        (prod.map (𝟙 X) g1 ≫ g2) ≫ μR :=
      pullback.hom_ext
        (by dsimp only [g1, g2]
            rw [assoc, prodIsoPullbackOverTerminal_hom_fst, prod.map_snd, assoc, hμR_fst,
              assoc, prodIsoPullbackOverTerminal_hom_fst_assoc, prod.map_snd_assoc,
              prodIsoPullbackOverTerminal_hom_fst])
        (by dsimp only [g1, g2]
            rw [assoc, prodIsoPullbackOverTerminal_hom_snd, prod.map_fst, comp_id, assoc, hμR_snd,
              assoc, prodIsoPullbackOverTerminal_hom_snd, prod.map_fst, comp_id])
    exact (congrArg (· ≫ g1) hμ₁).trans (hμMid.trans
      (congrArg (fun k ↦ (k ≫ g2) ≫ μR) (Over.star_map_left X g1)).symm)

/-- Definitional characterization of `forgetAdjStarToMonadIso` on object components. -/
lemma forgetAdjStarToMonadIso_def (X : A) (D : Over X) :
    ((forgetAdjStarToMonadIso X).hom.app D).left =
      (prodIsoPullbackOverTerminal X (D.hom ≫ terminal.from X)).hom := rfl

/-- First projection of `(forgetAdjStarToMonadIso X).hom.app D`. -/
@[reassoc, simp, grind =]
lemma forgetAdjStarToMonadIso_hom_app_left_fst (X : A) (D : Over X) :
    ((forgetAdjStarToMonadIso X).hom.app D).left ≫
      pullback.fst (D.hom ≫ terminal.from X) (terminal.from X) = prod.snd :=
  prodIsoPullbackOverTerminal_hom_fst X (D.hom ≫ terminal.from X)

/-- Second projection of `(forgetAdjStarToMonadIso X).hom.app D`. -/
@[reassoc, simp, grind =]
lemma forgetAdjStarToMonadIso_hom_app_left_snd (X : A) (D : Over X) :
    ((forgetAdjStarToMonadIso X).hom.app D).left ≫
      pullback.snd (D.hom ≫ terminal.from X) (terminal.from X) = prod.fst :=
  prodIsoPullbackOverTerminal_hom_snd X (D.hom ≫ terminal.from X)

/-- First projection of `(forgetAdjStarToMonadIso X).inv.app D`. -/
@[reassoc, simp, grind =]
lemma forgetAdjStarToMonadIso_inv_app_left_fst (X : A) (D : Over X) :
    ((forgetAdjStarToMonadIso X).inv.app D).left ≫ (prod.fst : X ⨯ D.left ⟶ X) =
      pullback.snd (D.hom ≫ terminal.from X) (terminal.from X) :=
  prodIsoPullbackOverTerminal_inv_fst X (D.hom ≫ terminal.from X)

/-- Second projection of `(forgetAdjStarToMonadIso X).inv.app D`. -/
@[reassoc, simp, grind =]
lemma forgetAdjStarToMonadIso_inv_app_left_snd (X : A) (D : Over X) :
    ((forgetAdjStarToMonadIso X).inv.app D).left ≫ (prod.snd : X ⨯ D.left ⟶ D.left) =
      pullback.fst (D.hom ≫ terminal.from X) (terminal.from X) :=
  prodIsoPullbackOverTerminal_inv_snd X (D.hom ≫ terminal.from X)

/-- Across the terminal-slice equivalence `Over (⊤_ A) ≌ A`, `Over.star X` is monadic if and only
if `Over.pullback (terminal.from X)` is monadic. -/
theorem nonempty_monadicRightAdjoint_star_iff (X : A) :
    Nonempty (MonadicRightAdjoint (Over.star X)) ↔
      Nonempty (MonadicRightAdjoint (Over.pullback (terminal.from X))) := by
  let eqvT : Over (⊤_ A) ≌ A := Over.equivalenceOfIsTerminal terminalIsTerminal
  exact
    ⟨fun ⟨_⟩ ↦ ⟨monadicRightAdjointOfEquivComp (Over.mapPullbackAdj (terminal.from X))
        eqvT.functor (Over.star X) (pullbackTerminalIsoEquivStar X)⟩,
     fun ⟨_⟩ ↦ ⟨monadicRightAdjointOfEquivComp (Over.forgetAdjStar X)
        eqvT.inverse (Over.pullback (terminal.from X)) (starIsoEquivTerminalPullback X)⟩⟩

end Over
end StarVsPullbackComparison

section SliceBaseChangeMonad
universe v u
variable {A : Type u} [Category.{v} A]

namespace Over

private lemma preservesPullbacks_map {E B : A} (p : E ⟶ B) :
    PreservesLimitsOfShape WalkingCospan (Over.map p) := by
  have hiso : Over.map p ⋙ Over.forget B ≅ Over.forget E :=
    NatIso.ofComponents (fun D ↦ Iso.refl D.left) fun f ↦
      (comp_id f.left).trans (id_comp f.left).symm
  have : PreservesLimitsOfShape WalkingCospan (Over.map p ⋙ Over.forget B) :=
    preservesLimitsOfShape_of_natIso hiso.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map p) (Over.forget B)

private lemma isPullback_mapPullbackAdj_counit_left [HasPullbacks A] {E B : A} (p : E ⟶ B)
    {X Y : Over E} (f : X ⟶ Y) :
    IsPullback (pullback.fst (X.hom ≫ p) p)
      (((Over.pullback p).map ((Over.map p).map f)).left)
      f.left (pullback.fst (Y.hom ≫ p) p) := by
  have hSnd : ((Over.pullback p).map ((Over.map p).map f)).left ≫
      pullback.snd (Y.hom ≫ p) p = pullback.snd (X.hom ≫ p) p :=
    Over.w ((Over.pullback p).map ((Over.map p).map f))
  have hFst : ((Over.pullback p).map ((Over.map p).map f)).left ≫
      pullback.fst (Y.hom ≫ p) p = pullback.fst (X.hom ≫ p) p ≫ f.left := pullback.lift_fst _ _ _
  refine IsPullback.of_bot (by
    rw [hSnd]; have hw : f.left ≫ Y.hom ≫ p = X.hom ≫ p := by rw [← assoc, Over.w f]
    simpa only [hw] using IsPullback.of_hasPullback (X.hom ≫ p) p)
    hFst.symm (IsPullback.of_hasPullback (Y.hom ≫ p) p)

private lemma unit_comp_fst_mapPullbackAdj [HasPullbacks A] {E B : A} (p : E ⟶ B) (D : Over E) :
    ((Over.mapPullbackAdj p).toMonad.η.app D).left ≫ pullback.fst (D.hom ≫ p) p = 𝟙 D.left :=
  pullback.lift_fst _ _ _

/-- For any morphism `p : E ⟶ B` in a category `A` with pullbacks, the slice base-change monad
`(Over.mapPullbackAdj p).toMonad` on `Over E` is cartesian. -/
theorem isCartesianMonad_mapPullbackAdj [HasPullbacks A] {E B : A} (p : E ⟶ B) :
    IsCartesianMonad (Over.mapPullbackAdj p).toMonad := by
  have : PreservesLimitsOfShape WalkingCospan (Over.map p) := preservesPullbacks_map p
  have : PreservesLimitsOfShape WalkingCospan (Over.pullback p) :=
    (Over.mapPullbackAdj p).rightAdjoint_preservesLimits.preservesLimitsOfShape
  refine ⟨comp_preservesLimitsOfShape (Over.map p) (Over.pullback p), fun X Y f ↦ ?_,
    fun X Y f ↦ ?_⟩
  · rw [Over.isPullback_iff_left]
    have hLeftW : ((Over.mapPullbackAdj p).toMonad.η.app X).left ≫
        ((Over.mapPullbackAdj p).toMonad.map f).left =
        f.left ≫ ((Over.mapPullbackAdj p).toMonad.η.app Y).left :=
      congrArg Over.Hom.left ((Over.mapPullbackAdj p).toMonad.η.naturality f).symm
    have hOuter : IsPullback
        (((Over.mapPullbackAdj p).toMonad.η.app X).left ≫ pullback.fst (X.hom ≫ p) p) f.left
        f.left (((Over.mapPullbackAdj p).toMonad.η.app Y).left ≫ pullback.fst (Y.hom ≫ p) p) := by
      rw [unit_comp_fst_mapPullbackAdj p X, unit_comp_fst_mapPullbackAdj p Y]
      have : IsIso (𝟙 X.left) := inferInstance; have : IsIso (𝟙 Y.left) := inferInstance
      exact IsPullback.of_horiz_isIso ⟨(id_comp f.left).trans (comp_id f.left).symm⟩
    exact IsPullback.of_right hOuter hLeftW (isPullback_mapPullbackAdj_counit_left p f)
  · have sqB : IsPullback ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj X))
        ((Over.map p).map ((Over.pullback p).map ((Over.map p).map f))) ((Over.map p).map f)
        ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj Y)) :=
      Over.isPullback_of_left <| by
        rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app]
        exact isPullback_mapPullbackAdj_counit_left p f
    exact sqB.map (Over.pullback p)

/-- In a regular category `A`, the underlying endofunctor of `(Over.mapPullbackAdj p).toMonad`
preserves regular epimorphisms. -/
theorem preservesIsRegularEpi_mapPullbackAdj [Regular A] {E B : A} (p : E ⟶ B)
    {X Y : Over E} (f : X ⟶ Y) [IsRegularEpi f] :
    IsRegularEpi ((Over.mapPullbackAdj p).toMonad.map f) := by
  have : IsRegularEpi ((Over.map p).map f) :=
    (Over.isRegularEpi_iff_left ((Over.map p).map f)).mpr
      ((Over.isRegularEpi_iff_left f).mp inferInstance)
  exact Over.pullback_preserves_isRegularEpi p ((Over.map p).map f)

/-- In a category `A` with pullbacks, the underlying endofunctor of
`(Over.mapPullbackAdj p).toMonad` preserves kernel pairs. -/
theorem preservesIsKernelPair_mapPullbackAdj [HasPullbacks A] {E B : A} (p : E ⟶ B)
    {R X Y : Over E} {f : X ⟶ Y} {a b : R ⟶ X} (hkp : IsKernelPair f a b) :
    IsKernelPair ((Over.mapPullbackAdj p).toMonad.map f)
      ((Over.mapPullbackAdj p).toMonad.map a)
      ((Over.mapPullbackAdj p).toMonad.map b) :=
  (isCartesianMonad_mapPullbackAdj p).map_isPullback hkp

private lemma strongEpi_of_extremal {C : Type*} [Category* C] [HasPullbacks C] [HasEqualizers C]
    {X Y : C} (f : X ⟶ Y)
    (hext : ∀ ⦃M : C⦄ (u : X ⟶ M) (m : M ⟶ Y) [Mono m], u ≫ m = f → IsIso m) :
    StrongEpi f := by
  have : Epi f := ⟨fun {Z} g₁ g₂ h ↦ by
    have : IsIso (equalizer.ι g₁ g₂) :=
      hext (equalizer.lift f h) (equalizer.ι g₁ g₂) (equalizer.lift_ι f h)
    exact (cancel_epi (equalizer.ι g₁ g₂)).mp (equalizer.condition g₁ g₂)⟩
  refine StrongEpi.mk' fun {Z W} z _ u v sq ↦ ?_
  have : Mono (pullback.fst v z) := pullback.fst_of_mono
  have : IsIso (pullback.fst v z) :=
    hext (pullback.lift f u sq.w.symm) (pullback.fst v z) (pullback.lift_fst _ _ _)
  exact ⟨⟨{
    l := inv (pullback.fst v z) ≫ pullback.snd v z
    fac_left := by
      rw [← pullback.lift_fst f u sq.w.symm, assoc, IsIso.hom_inv_id_assoc, pullback.lift_snd]
    fac_right := by rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc] }⟩⟩

private lemma isIso_of_fac_coprodComparison [HasPullbacks A] [HasFiniteCoproducts A]
    (hA : IsBournProtomodular A) {E B : A} (p : E ⟶ B) (D : Over E)
    {M : Over E} (u : (Over.mapPullbackAdj p).toMonad.obj (⊥_ Over E) ⨿ D ⟶ M)
    (m : M ⟶ (Over.mapPullbackAdj p).toMonad.obj D) [Mono m]
    (hu : u ≫ m = (Over.mapPullbackAdj p).toMonad.coprodComparison D) : IsIso m := by
  let T := (Over.mapPullbackAdj p).toMonad
  let i : ⊥_ Over E ⟶ D := initial.to D
  let fstD : (T.obj D).left ⟶ D.left := pullback.fst (D.hom ≫ p) p
  let fstI : (T.obj (⊥_ Over E)).left ⟶ (⊥_ Over E).left := pullback.fst ((⊥_ Over E).hom ≫ p) p
  let u₁ : T.obj (⊥_ Over E) ⟶ M := coprod.inl ≫ u
  let u₂ : D ⟶ M := coprod.inr ≫ u
  have hu₁ : u₁.left ≫ m.left = (T.map i).left :=
    congrArg Over.Hom.left (show u₁ ≫ m = T.map i from by
      dsimp only [u₁]; rw [assoc, hu, Monad.inl_coprodComparison])
  have hu₂ : u₂.left ≫ m.left = (T.η.app D).left :=
    congrArg Over.Hom.left (show u₂ ≫ m = T.η.app D from by
      dsimp only [u₂]; rw [assoc, hu, Monad.inr_coprodComparison])
  have hη_sec : (T.η.app D).left ≫ fstD = 𝟙 D.left := unit_comp_fst_mapPullbackAdj p D
  have : Mono m.left := Over.mono_left_of_mono m
  let Q : PtCat D.left := ⟨(T.obj D).left, fstD, (T.η.app D).left, hη_sec⟩
  let P : PtCat D.left := ⟨M.left, m.left ≫ fstD, u₂.left, by rw [← assoc, hu₂, hη_sec]⟩
  let φ : P ⟶ Q := ⟨m.left, rfl, hu₂⟩
  have sq : IsPullback fstI (T.map i).left i.left fstD := isPullback_mapPullbackAdj_counit_left p i
  let fφ : Limits.pullback P.p i.left ⟶ Limits.pullback Q.p i.left :=
    pullback.lift (pullback.fst P.p i.left ≫ m.left) (pullback.snd P.p i.left)
      (by rw [assoc]; exact pullback.condition)
  have : Mono (((PtCat.pullback i.left).map φ).hom) := ⟨fun {W} a b hab ↦ by
    let a' : W ⟶ Limits.pullback P.p i.left := a
    let b' : W ⟶ Limits.pullback P.p i.left := b
    have hab' : a' ≫ fφ = b' ≫ fφ := hab
    exact pullback.hom_ext
      ((cancel_mono m.left).mp <| by
        have h1 := congrArg (· ≫ pullback.fst Q.p i.left) hab'
        dsimp only [fφ] at h1; rw [assoc, pullback.lift_fst, assoc, pullback.lift_fst] at h1
        exact (assoc _ _ _).trans (h1.trans (assoc _ _ _).symm))
      (by have h2 := congrArg (· ≫ pullback.snd Q.p i.left) hab'
          dsimp only [fφ] at h2; rwa [assoc, pullback.lift_snd, assoc, pullback.lift_snd] at h2)⟩
  let sqLift : Limits.pullback Q.p i.left ⟶ (T.obj (⊥_ Over E)).left :=
    sq.flip.lift (pullback.fst Q.p i.left) (pullback.snd Q.p i.left) pullback.condition
  have hsecCond : u₁.left ≫ P.p = fstI ≫ i.left := by dsimp [P]; rw [← assoc, hu₁, sq.w.symm]
  have hSplitId : (sqLift ≫ pullback.lift u₁.left fstI hsecCond) ≫ fφ =
      𝟙 (Limits.pullback Q.p i.left) :=
    pullback.hom_ext
      (by dsimp only [fφ, sqLift]
          rw [assoc, assoc, pullback.lift_fst, pullback.lift_fst_assoc, hu₁, id_comp]
          exact sq.flip.lift_fst _ _ _)
      (by dsimp only [fφ, sqLift]
          rw [assoc, assoc, pullback.lift_snd, pullback.lift_snd, id_comp]
          exact sq.flip.lift_snd _ _ _)
  have : IsSplitEpi (((PtCat.pullback i.left).map φ).hom) :=
    ⟨⟨{ section_ := sqLift ≫ pullback.lift u₁.left fstI hsecCond, id := hSplitId }⟩⟩
  have : IsIso (((PtCat.pullback i.left).map φ).hom) := isIso_of_mono_of_isSplitEpi _
  have : IsIso ((PtCat.pullback i.left).map φ) := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback i.left).ReflectsIsomorphisms := (isBournProtomodular_iff.mp hA) i.left
  have : IsIso m.left := (PtCat.isIso_iff_isIso_hom φ).mp
    (isIso_of_reflects_iso φ (PtCat.pullback i.left))
  exact (Over.isoMk (asIso m.left) (Over.w m)).isIso_hom

/-- In a Bourn-protomodular category `A` with pullbacks and finite coproducts, the slice
base-change monad `(Over.mapPullbackAdj p).toMonad` on `Over E` is essentially nullary for every
morphism `p : E ⟶ B`. -/
theorem isEssentiallyNullary_mapPullbackAdj [HasPullbacks A] [HasFiniteCoproducts A]
    (hA : IsBournProtomodular A) {E B : A} (p : E ⟶ B) :
    (Over.mapPullbackAdj p).toMonad.IsEssentiallyNullary := fun D ↦ by
  have : HasFiniteLimits (Over E) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  exact strongEpi_of_extremal _ fun M u m _ hu ↦ isIso_of_fac_coprodComparison hA p D u m hu

/-- Specialization of `isCartesianMonad_mapPullbackAdj`: the monad `(Over.forgetAdjStar X).toMonad`
is cartesian whenever `A` has binary products, a terminal object, and pullbacks. -/
theorem isCartesianMonad_forgetAdjStar [HasBinaryProducts A] [HasTerminal A] [HasPullbacks A]
    (X : A) : IsCartesianMonad (Over.forgetAdjStar X).toMonad :=
  (isCartesianMonad_mapPullbackAdj (terminal.from X)).of_iso (forgetAdjStarToMonadIso X).symm

/-- Specialization of `preservesIsRegularEpi_mapPullbackAdj`: in a regular category `A`, the monad
`(Over.forgetAdjStar X).toMonad` preserves regular epimorphisms. -/
theorem preservesIsRegularEpi_forgetAdjStar [Regular A] (X : A) {Y Z : Over X} (f : Y ⟶ Z)
    [IsRegularEpi f] : IsRegularEpi ((Over.forgetAdjStar X).toMonad.map f) := by
  have hf : IsRegularEpi ((Over.mapPullbackAdj (terminal.from X)).toMonad.map f) :=
    preservesIsRegularEpi_mapPullbackAdj (terminal.from X) f
  let e := MonadIso.toNatIso (forgetAdjStarToMonadIso X)
  exact ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (e.app Y).symm (e.app Z).symm (e.inv.naturality f).symm) hf.getStruct⟩⟩

/-- Specialization of `preservesIsKernelPair_mapPullbackAdj`: in a category `A` with binary
products, a terminal object, and pullbacks, `(Over.forgetAdjStar X).toMonad` preserves kernel
pairs. -/
theorem preservesIsKernelPair_forgetAdjStar [HasBinaryProducts A] [HasTerminal A] [HasPullbacks A]
    (X : A) {R Y Z : Over X} {f : Y ⟶ Z} {a b : R ⟶ Y} (hkp : IsKernelPair f a b) :
    IsKernelPair ((Over.forgetAdjStar X).toMonad.map f)
      ((Over.forgetAdjStar X).toMonad.map a)
      ((Over.forgetAdjStar X).toMonad.map b) :=
  (isCartesianMonad_forgetAdjStar X).map_isPullback hkp

/-- Specialization of `isEssentiallyNullary_mapPullbackAdj`: in a Bourn-protomodular category `A`
with binary products, a terminal object, pullbacks, and finite coproducts, the monad
`(Over.forgetAdjStar X).toMonad` is essentially nullary. -/
theorem isEssentiallyNullary_forgetAdjStar [HasBinaryProducts A] [HasTerminal A] [HasPullbacks A]
    [HasFiniteCoproducts A] (hA : IsBournProtomodular A) (X : A) :
    (Over.forgetAdjStar X).toMonad.IsEssentiallyNullary :=
  (isEssentiallyNullary_mapPullbackAdj hA (terminal.from X)).of_iso (forgetAdjStarToMonadIso X).symm

end Over
end SliceBaseChangeMonad

section SliceZeroComparison
universe v v₁ v₂ u₁ u₂

namespace Functor
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]

/-- Janelidze's slice-zero comparison functor `U.sliceZeroRight : Over (⊥_ A) ⥤ X` sending
`(D, δ : D ⟶ ⊥_ A)` to `Limits.kernel (U.map δ)`. -/
@[simps]
noncomputable def sliceZeroRight [HasInitial A] [HasZeroMorphisms X] [HasKernels X] (U : A ⥤ X) :
    Over (⊥_ A) ⥤ X where
  obj D := Limits.kernel (U.map D.hom)
  map {D₁ D₂} f :=
    Limits.kernel.lift (U.map D₂.hom) (Limits.kernel.ι (U.map D₁.hom) ≫ U.map f.left)
      (by rw [assoc, ← U.map_comp, Over.w f, Limits.kernel.condition])
  map_id _ := equalizer.hom_ext (by simp)
  map_comp _ _ := equalizer.hom_ext (by simp)

/-- Definitional characterization of `Functor.sliceZeroRight` on objects. -/
lemma sliceZeroRight_def [HasInitial A] [HasZeroMorphisms X] [HasKernels X] (U : A ⥤ X)
    (D : Over (⊥_ A)) : U.sliceZeroRight.obj D = Limits.kernel (U.map D.hom) := rfl

attribute [grind =] sliceZeroRight_obj sliceZeroRight_map

/-- Under pointed protomodularity of `X` and conservativity of `U : A ⥤ X`, Janelidze's
comparison functor `U.sliceZeroRight : Over (⊥_ A) ⥤ X` reflects isomorphisms. -/
theorem sliceZeroRight_reflectsIsomorphisms_of_isProtomodular
    [HasInitial A] [HasZeroMorphisms X] [HasKernels X]
    (hX : IsProtomodular X) (U : A ⥤ X) [U.ReflectsIsomorphisms] :
    U.sliceZeroRight.ReflectsIsomorphisms where
  reflects {D₁ D₂} f hf := by
    let mkPt (D : Over (⊥_ A)) : PtCat (U.obj (⊥_ A)) :=
      ⟨U.obj D.left, U.map D.hom, U.map (initial.to D.left),
        by rw [← U.map_comp, initial.hom_ext (initial.to D.left ≫ D.hom) (𝟙 (⊥_ A)), U.map_id]⟩
    let u : mkPt D₁ ⟶ mkPt D₂ :=
      ⟨U.map f.left, by dsimp [mkPt]; rw [← U.map_comp, Over.w f],
        by dsimp [mkPt]; rw [← U.map_comp, initial.hom_ext (initial.to D₁.left ≫ f.left) _]⟩
    have : IsIso ((PtCat.kerFunctor (U.obj (⊥_ A))).map u) := hf
    have : (PtCat.kerFunctor (U.obj (⊥_ A))).ReflectsIsomorphisms :=
      hX.kerFunctor_reflectsIsomorphisms (U.obj (⊥_ A))
    have : IsIso (U.map f.left) :=
      (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.kerFunctor (U.obj (⊥_ A))))
    have : IsIso f.left := isIso_of_reflects_iso f.left U
    exact (Over.isoMk (asIso f.left) (Over.w f)).isIso_hom

/-- Under Bourn protomodularity of a pointed category `X` with kernels and pullbacks,
`U.sliceZeroRight` reflects isomorphisms whenever `U` does. -/
theorem sliceZeroRight_reflectsIsomorphisms
    [HasInitial A] [HasZeroObject X] [HasZeroMorphisms X] [HasKernels X] [HasPullbacks X]
    (hX : IsBournProtomodular X) (U : A ⥤ X) [U.ReflectsIsomorphisms] :
    U.sliceZeroRight.ReflectsIsomorphisms :=
  sliceZeroRight_reflectsIsomorphisms_of_isProtomodular hX.isProtomodular U

end Functor

namespace Adjunction

section StarSliceIso
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]
variable {F : X ⥤ A} {U : A ⥤ X} (adj : F ⊣ U)
variable [HasInitial A] [HasBinaryProducts A] [HasZeroMorphisms X] [HasKernels X]

/-- For any right adjoint `U : A ⥤ X` (via `adj : F ⊣ U`), composing `Over.star (⊥_ A)` with
`U.sliceZeroRight` recovers `U` up to natural isomorphism. -/
noncomputable def starSliceZeroRightIso : Over.star (⊥_ A) ⋙ U.sliceZeroRight ≅ U :=
  let _ : PreservesLimitsOfShape (Discrete WalkingPair) U :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let compIso (Y : A) (fY : (⊥_ A) ⨯ Y ⟶ ⊥_ A) (hfY : fY = prod.fst) :
      Limits.kernel (U.map fY) ≅ U.obj Y :=
    let π₁ := U.map (prod.fst : (⊥_ A) ⨯ Y ⟶ ⊥_ A)
    let π₂ := U.map (prod.snd : (⊥_ A) ⨯ Y ⟶ Y)
    let isLim : IsLimit (BinaryFan.mk π₁ π₂) :=
      isLimitMapConeBinaryFanEquiv U _ _ (isLimitOfPreserves U (prodIsProd (⊥_ A) Y))
    let lift0 := BinaryFan.IsLimit.lift' isLim 0 (𝟙 (U.obj Y))
    let l : U.obj Y ⟶ U.obj ((⊥_ A) ⨯ Y) := lift0.val
    have hHom : U.map fY = π₁ := congrArg U.map hfY
    have hl1 : l ≫ π₁ = 0 := lift0.property.1
    have hl2 : l ≫ π₂ = 𝟙 (U.obj Y) := lift0.property.2
    have hlp : l ≫ U.map fY = 0 := by rw [hHom, hl1]
    { hom := Limits.kernel.ι (U.map fY) ≫ π₂
      inv := Limits.kernel.lift (U.map fY) l hlp
      hom_inv_id := equalizer.hom_ext <| BinaryFan.IsLimit.hom_ext isLim
        (by
          have hL : ((Limits.kernel.ι (U.map fY) ≫ π₂) ≫ Limits.kernel.lift (U.map fY) l hlp) ≫
              Limits.kernel.ι (U.map fY) ≫ π₁ = 0 := by
            rw [assoc, assoc, Limits.kernel.lift_ι_assoc, hl1, comp_zero, comp_zero]
          have hR : (𝟙 (Limits.kernel (U.map fY)) ≫ Limits.kernel.ι (U.map fY)) ≫ π₁ = 0 := by
            rw [id_comp, ← hHom, Limits.kernel.condition]
          exact (assoc _ _ _).trans (hL.trans hR.symm))
        (by
          have hL : ((Limits.kernel.ι (U.map fY) ≫ π₂) ≫ Limits.kernel.lift (U.map fY) l hlp) ≫
              Limits.kernel.ι (U.map fY) ≫ π₂ = Limits.kernel.ι (U.map fY) ≫ π₂ := by
            rw [assoc, assoc, Limits.kernel.lift_ι_assoc, hl2, comp_id]
          have hR : (𝟙 (Limits.kernel (U.map fY)) ≫ Limits.kernel.ι (U.map fY)) ≫ π₂ =
              Limits.kernel.ι (U.map fY) ≫ π₂ := by rw [id_comp]
          exact (assoc _ _ _).trans (hL.trans hR.symm))
      inv_hom_id := (Limits.kernel.lift_ι_assoc (U.map fY) l hlp π₂).trans hl2 }
  NatIso.ofComponents
    (fun Y ↦ compIso Y ((Over.star (⊥_ A)).obj Y).hom (Over.star_obj_hom (⊥_ A) Y))
    (fun {Y₁ Y₂} f ↦ by
      let f₁ : (⊥_ A) ⨯ Y₁ ⟶ ⊥_ A := ((Over.star (⊥_ A)).obj Y₁).hom
      let f₂ : (⊥_ A) ⨯ Y₂ ⟶ ⊥_ A := ((Over.star (⊥_ A)).obj Y₂).hom
      let mf : (⊥_ A) ⨯ Y₁ ⟶ (⊥_ A) ⨯ Y₂ := ((Over.star (⊥_ A)).map f).left
      have hw : mf ≫ f₂ = f₁ := Over.w ((Over.star (⊥_ A)).map f)
      have hcond : (Limits.kernel.ι (U.map f₁) ≫ U.map mf) ≫ U.map f₂ = 0 := by
        rw [assoc, ← U.map_comp, hw, Limits.kernel.condition]
      have hmap : mf ≫ (prod.snd : (⊥_ A) ⨯ Y₂ ⟶ Y₂) = (prod.snd : (⊥_ A) ⨯ Y₁ ⟶ Y₁) ≫ f :=
        (congrArg (· ≫ prod.snd) (Over.star_map_left (⊥_ A) f)).trans (prod.map_snd _ _)
      exact (by rw [Limits.kernel.lift_ι_assoc, assoc, ← U.map_comp, hmap, U.map_comp, assoc] :
        Limits.kernel.lift (U.map f₂) (Limits.kernel.ι (U.map f₁) ≫ U.map mf) hcond ≫
            Limits.kernel.ι (U.map f₂) ≫ U.map (prod.snd : (⊥_ A) ⨯ Y₂ ⟶ Y₂) =
          (Limits.kernel.ι (U.map f₁) ≫ U.map (prod.snd : (⊥_ A) ⨯ Y₁ ⟶ Y₁)) ≫ U.map f))

/-- Forward component of `starSliceZeroRightIso`. -/
@[simp, grind =]
lemma starSliceZeroRightIso_hom_app (Y : A) :
    adj.starSliceZeroRightIso.hom.app Y =
      Limits.kernel.ι (U.map ((Over.star (⊥_ A)).obj Y).hom) ≫
        U.map (prod.snd : (⊥_ A) ⨯ Y ⟶ Y) := rfl

/-- Definitional unfolding of `starSliceZeroRightIso` on object components. -/
lemma starSliceZeroRightIso_def (Y : A) :
    adj.starSliceZeroRightIso.hom.app Y =
      Limits.kernel.ι (U.map ((Over.star (⊥_ A)).obj Y).hom) ≫
        U.map (prod.snd : (⊥_ A) ⨯ Y ⟶ Y) := rfl

end StarSliceIso

section SliceZeroAdjunction
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X]
variable {F : X ⥤ A} {U : A ⥤ X} (adj : F ⊣ U)
variable [HasInitial A] [HasZeroObject X]

/-- Canonical isomorphism `F.obj 0 ≅ ⊥_ A` witnessing that `F` preserves the initial object. -/
noncomputable def objZeroIsoInitial : F.obj 0 ≅ ⊥_ A :=
  adj.isInitialObjZero.uniqueUpToIso initialIsInitial

/-- Definitional unfolding of `objZeroIsoInitial`. -/
lemma objZeroIsoInitial_def :
    adj.objZeroIsoInitial = adj.isInitialObjZero.uniqueUpToIso initialIsInitial := rfl

variable [HasZeroMorphisms X]

/-- The left adjoint `F⁰ : X ⥤ Over (⊥_ A)` to `U.sliceZeroRight`, sending `Y` to
`F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom`. -/
@[simps]
noncomputable def sliceZeroLeft : X ⥤ Over (⊥_ A) where
  obj Y := Over.mk (F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom)
  map {Y₁ Y₂} g := Over.homMk (F.map g) (by
    dsimp; rw [← assoc, ← F.map_comp, (isZero_zero X).eq_of_tgt (g ≫ (0 : Y₂ ⟶ 0)) (0 : Y₁ ⟶ 0)])
  map_id _ := Over.OverMorphism.ext (F.map_id _)
  map_comp _ _ := Over.OverMorphism.ext (F.map_comp _ _)

attribute [grind =] sliceZeroLeft_obj sliceZeroLeft_map

/-- Definitional characterization of `sliceZeroLeft` on objects. -/
lemma sliceZeroLeft_def (Y : X) :
    adj.sliceZeroLeft.obj Y = Over.mk (F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom) := rfl

private lemma unit_comp_map_zero (Y : X) :
    adj.unit.app Y ≫ U.map (F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom) = 0 := by
  have hnat : adj.unit.app Y ≫ U.map (F.map (0 : Y ⟶ 0)) = (0 : Y ⟶ 0) ≫ adj.unit.app 0 :=
    (adj.unit.naturality (0 : Y ⟶ 0)).symm
  rw [U.map_comp, ← assoc, hnat, zero_comp, zero_comp]

private lemma homEquiv_symm_zero (Y : X) :
    (adj.homEquiv Y (⊥_ A)).symm 0 = F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom := by
  apply (adj.homEquiv Y (⊥_ A)).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  exact (unit_comp_map_zero adj Y).symm

variable [HasKernels X]

/-- Janelidze's slice-zero comparison adjunction `adj.sliceZeroLeft ⊣ U.sliceZeroRight`. -/
noncomputable def sliceZeroAdj : adj.sliceZeroLeft ⊣ U.sliceZeroRight :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y D ↦
        { toFun := fun u ↦
            let ul : F.obj Y ⟶ D.left := u.left
            Limits.kernel.lift (U.map D.hom) (adj.homEquiv Y D.left ul) (by
              have hu : ul ≫ D.hom = F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom := Over.w u
              rw [Adjunction.homEquiv_unit, assoc, ← U.map_comp, hu]
              exact unit_comp_map_zero adj Y)
          invFun := fun w ↦
            let w' : Y ⟶ Limits.kernel (U.map D.hom) := w
            Over.homMk ((adj.homEquiv Y D.left).symm (w' ≫ Limits.kernel.ι (U.map D.hom))) (by
              change (adj.homEquiv Y D.left).symm (w' ≫ Limits.kernel.ι (U.map D.hom)) ≫ D.hom = _
              rw [← adj.homEquiv_naturality_right_symm, assoc, Limits.kernel.condition, comp_zero]
              exact homEquiv_symm_zero adj Y)
          left_inv := fun u ↦ Over.OverMorphism.ext (by
            let ul : F.obj Y ⟶ D.left := u.left
            change (adj.homEquiv Y D.left).symm
              (Limits.kernel.lift (U.map D.hom) (adj.homEquiv Y D.left ul) _ ≫
                Limits.kernel.ι (U.map D.hom)) = ul
            rw [Limits.kernel.lift_ι]; exact (adj.homEquiv Y D.left).symm_apply_apply ul)
          right_inv := fun w ↦ equalizer.hom_ext (by
            let w' : Y ⟶ Limits.kernel (U.map D.hom) := w
            have hw0 : adj.homEquiv Y D.left
                ((adj.homEquiv Y D.left).symm (w' ≫ Limits.kernel.ι (U.map D.hom))) ≫
                U.map D.hom = 0 := by
              rw [Equiv.apply_symm_apply, assoc, Limits.kernel.condition, comp_zero]
            exact (Limits.kernel.lift_ι (U.map D.hom) _ hw0).trans
              (Equiv.apply_symm_apply (adj.homEquiv Y D.left) _)) }
      homEquiv_naturality_left_symm := fun f g ↦ Over.OverMorphism.ext (by
        let g' : _ ⟶ Limits.kernel (U.map _) := g
        change (adj.homEquiv _ _).symm ((f ≫ g') ≫ _) = F.map f ≫ (adj.homEquiv _ _).symm (g' ≫ _)
        rw [← adj.homEquiv_naturality_left_symm, assoc])
      homEquiv_naturality_right := fun {Y D₁ D₂} f g ↦ equalizer.hom_ext (by
        let fl : F.obj Y ⟶ D₁.left := f.left
        have h1 : adj.homEquiv Y D₁.left fl ≫ U.map D₁.hom = 0 := by
          have hwf : fl ≫ D₁.hom = F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom := Over.w f
          rw [Adjunction.homEquiv_unit, assoc, ← U.map_comp, hwf]; exact unit_comp_map_zero adj Y
        have h2 : adj.homEquiv Y D₂.left (fl ≫ g.left) ≫ U.map D₂.hom = 0 := by
          rw [adj.homEquiv_naturality_right, assoc, ← U.map_comp, Over.w g, h1]
        have h3 : (Limits.kernel.ι (U.map D₁.hom) ≫ U.map g.left) ≫ U.map D₂.hom = 0 := by
          rw [assoc, ← U.map_comp, Over.w g, Limits.kernel.condition]
        exact (Limits.kernel.lift_ι (U.map D₂.hom) _ h2).trans <|
          (adj.homEquiv_naturality_right fl g.left).trans <|
          (by rw [assoc, Limits.kernel.lift_ι (U.map D₂.hom) _ h3,
                Limits.kernel.lift_ι_assoc (U.map D₁.hom) _ h1] :
            adj.homEquiv Y D₁.left fl ≫ U.map g.left =
              (Limits.kernel.lift (U.map D₁.hom) (adj.homEquiv Y D₁.left fl) h1 ≫
                Limits.kernel.lift (U.map D₂.hom)
                  (Limits.kernel.ι (U.map D₁.hom) ≫ U.map g.left) h3) ≫
                Limits.kernel.ι (U.map D₂.hom))) }

/-- Composing the unit of `adj.sliceZeroAdj` with the kernel inclusion recovers `adj.unit`. -/
@[reassoc, simp, grind =]
lemma sliceZeroAdj_unit_app_ι (Y : X) :
    (adj.sliceZeroAdj.unit.app Y : Y ⟶ Limits.kernel (U.map (adj.sliceZeroLeft.obj Y).hom)) ≫
        Limits.kernel.ι (U.map (adj.sliceZeroLeft.obj Y).hom) = adj.unit.app Y := by
  have hunit : adj.homEquiv Y (F.obj Y) (𝟙 (F.obj Y)) = adj.unit.app Y :=
    (adj.homEquiv_unit (f := 𝟙 (F.obj Y))).trans <|
      (congrArg (adj.unit.app Y ≫ ·) (U.map_id (F.obj Y))).trans (comp_id _)
  have h0 : adj.homEquiv Y (F.obj Y) (𝟙 (F.obj Y)) ≫
      U.map (F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom) = 0 := by
    rw [hunit]; exact unit_comp_map_zero adj Y
  exact (Limits.kernel.lift_ι (U.map (adj.sliceZeroLeft.obj Y).hom)
    (adj.homEquiv Y (F.obj Y) (𝟙 (F.obj Y))) h0).trans hunit

omit [HasZeroObject X] in
private lemma isPullback_kernel_of_comp {W₁ W₂ Z : X} {g : W₁ ⟶ W₂} {p₁ : W₁ ⟶ Z} {p₂ : W₂ ⟶ Z}
    (htri : g ≫ p₂ = p₁) :
    IsPullback (Limits.kernel.ι p₁)
      (Limits.kernel.lift p₂ (Limits.kernel.ι p₁ ≫ g)
        (by rw [assoc, htri, Limits.kernel.condition]))
      g (Limits.kernel.ι p₂) := by
  have hw := (Limits.kernel.lift_ι p₂ (Limits.kernel.ι p₁ ≫ g)
    (by rw [assoc, htri, Limits.kernel.condition])).symm
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ Limits.kernel.lift p₁ s.fst
      (by rw [← htri, ← assoc, s.condition, assoc, Limits.kernel.condition, comp_zero]))
    (fun s ↦ Limits.kernel.lift_ι _ _ _)
    (fun s ↦ equalizer.hom_ext
      (by rw [assoc, Limits.kernel.lift_ι, Limits.kernel.lift_ι_assoc, s.condition]))
    (fun s m hm₁ _ ↦ equalizer.hom_ext (by rw [hm₁, Limits.kernel.lift_ι]))⟩⟩

/-- Necessity direction of the slice-zero equivalence criterion: if `U.sliceZeroRight` is an
equivalence, then `adj.unit` is a cartesian natural transformation. -/
theorem isCartesianNatTrans_unit_of_isEquivalence_sliceZeroRight
    [U.sliceZeroRight.IsEquivalence] : IsCartesianNatTrans adj.unit := fun Y₁ Y₂ f ↦ by
  let p₁ : (F ⋙ U).obj Y₁ ⟶ U.obj (⊥_ A) :=
    U.map (F.map (0 : Y₁ ⟶ 0) ≫ adj.objZeroIsoInitial.hom)
  let p₂ : (F ⋙ U).obj Y₂ ⟶ U.obj (⊥_ A) :=
    U.map (F.map (0 : Y₂ ⟶ 0) ≫ adj.objZeroIsoInitial.hom)
  have htri : (F ⋙ U).map f ≫ p₂ = p₁ := by
    change U.map (F.map f) ≫ U.map (F.map (0 : Y₂ ⟶ 0) ≫ adj.objZeroIsoInitial.hom) = _
    rw [← U.map_comp, ← assoc, ← F.map_comp,
      (isZero_zero X).eq_of_tgt (f ≫ (0 : Y₂ ⟶ 0)) (0 : Y₁ ⟶ 0)]
  let u₁ : Y₁ ⟶ Limits.kernel p₁ := adj.sliceZeroAdj.unit.app Y₁
  let u₂ : Y₂ ⟶ Limits.kernel p₂ := adj.sliceZeroAdj.unit.app Y₂
  have : IsIso u₁ :=
    adj.sliceZeroAdj.isIso_unit_app_of_iso (U.sliceZeroRight.objObjPreimageIso Y₁).symm
  have : IsIso u₂ :=
    adj.sliceZeroAdj.isIso_unit_app_of_iso (U.sliceZeroRight.objObjPreimageIso Y₂).symm
  have hu₁ : u₁ ≫ Limits.kernel.ι p₁ = adj.unit.app Y₁ := adj.sliceZeroAdj_unit_app_ι Y₁
  have hu₂ : u₂ ≫ Limits.kernel.ι p₂ = adj.unit.app Y₂ := adj.sliceZeroAdj_unit_app_ι Y₂
  have hNat : f ≫ u₂ = u₁ ≫ Limits.kernel.lift p₂ (Limits.kernel.ι p₁ ≫ (F ⋙ U).map f) _ :=
    adj.sliceZeroAdj.unit.naturality f
  refine (isPullback_kernel_of_comp htri).of_iso (asIso u₁).symm (Iso.refl _)
    (asIso u₂).symm (Iso.refl _) ?_ ?_ (by simp) ?_
  · change Limits.kernel.ι p₁ ≫ 𝟙 _ = inv u₁ ≫ adj.unit.app Y₁
    rw [comp_id, ← hu₁, IsIso.inv_hom_id_assoc]
  · change Limits.kernel.lift p₂ (Limits.kernel.ι p₁ ≫ (F ⋙ U).map f) _ ≫ inv u₂ = inv u₁ ≫ f
    rw [IsIso.eq_inv_comp, ← assoc, hNat.symm, assoc, IsIso.hom_inv_id, comp_id]
  · change Limits.kernel.ι p₂ ≫ 𝟙 _ = inv u₂ ≫ adj.unit.app Y₂
    rw [comp_id, ← hu₂, IsIso.inv_hom_id_assoc]

/-- Sufficiency direction of the slice-zero equivalence criterion: if `X` is pointed
Bourn-protomodular, `U` reflects isomorphisms, and every naturality square of `adj.unit` at
`0 : Y ⟶ 0` is a pullback, then `U.sliceZeroRight` is an equivalence. -/
theorem isEquivalence_sliceZeroRight_of_isPullback_zero [HasPullbacks X]
    (hX : IsBournProtomodular X) [U.ReflectsIsomorphisms]
    (hpb : ∀ Y : X, IsPullback (adj.unit.app Y) (0 : Y ⟶ 0)
      ((F ⋙ U).map (0 : Y ⟶ 0)) (adj.unit.app 0)) :
    U.sliceZeroRight.IsEquivalence := by
  have : U.sliceZeroRight.ReflectsIsomorphisms := U.sliceZeroRight_reflectsIsomorphisms hX
  have hUnitIso : ∀ Y : X, IsIso (adj.sliceZeroAdj.unit.app Y) := fun Y ↦ by
    let pY : (F ⋙ U).obj Y ⟶ U.obj (⊥_ A) :=
      U.map (F.map (0 : Y ⟶ 0) ≫ adj.objZeroIsoInitial.hom)
    let isoZero : (F ⋙ U).obj 0 ≅ U.obj (⊥_ A) := U.mapIso adj.objZeroIsoInitial
    have hFac : (F ⋙ U).map (0 : Y ⟶ 0) ≫ isoZero.hom = pY := (U.map_comp _ _).symm
    have hw_ker : Limits.kernel.ι pY ≫ (F ⋙ U).map (0 : Y ⟶ 0) =
        (0 : Limits.kernel pY ⟶ (0 : X)) ≫ adj.unit.app 0 := by
      rw [zero_comp]
      exact (cancel_mono isoZero.hom).mp (by rw [assoc, hFac, zero_comp, Limits.kernel.condition])
    let invY : Limits.kernel pY ⟶ Y := (hpb Y).lift (Limits.kernel.ι pY) 0 hw_ker
    have hinv : invY ≫ adj.unit.app Y = Limits.kernel.ι pY := (hpb Y).lift_fst _ _ _
    let uY : Y ⟶ Limits.kernel pY := adj.sliceZeroAdj.unit.app Y
    have huY : uY ≫ Limits.kernel.ι pY = adj.unit.app Y := adj.sliceZeroAdj_unit_app_ι Y
    exact (⟨⟨invY,
      (hpb Y).hom_ext (by rw [assoc, hinv, huY, id_comp]) ((isZero_zero X).eq_of_tgt _ _),
      equalizer.hom_ext (by
        change (invY ≫ uY) ≫ Limits.kernel.ι pY = 𝟙 (Limits.kernel pY) ≫ Limits.kernel.ι pY
        rw [assoc, huY, hinv, id_comp])⟩⟩ : IsIso uY)
  have hCounitIso : ∀ D : Over (⊥_ A), IsIso (adj.sliceZeroAdj.counit.app D) := fun D ↦ by
    have htri : adj.sliceZeroAdj.unit.app (U.sliceZeroRight.obj D) ≫
        U.sliceZeroRight.map (adj.sliceZeroAdj.counit.app D) = 𝟙 _ :=
      adj.sliceZeroAdj.right_triangle_components D
    have : IsIso (adj.sliceZeroAdj.unit.app (U.sliceZeroRight.obj D)) := hUnitIso _
    have : IsIso (U.sliceZeroRight.map (adj.sliceZeroAdj.counit.app D)) := by
      have : IsIso (adj.sliceZeroAdj.unit.app (U.sliceZeroRight.obj D) ≫
          U.sliceZeroRight.map (adj.sliceZeroAdj.counit.app D)) := by rw [htri]; infer_instance
      exact IsIso.of_isIso_comp_left (adj.sliceZeroAdj.unit.app (U.sliceZeroRight.obj D)) _
    exact isIso_of_reflects_iso (adj.sliceZeroAdj.counit.app D) U.sliceZeroRight
  exact (@Adjunction.toEquivalence _ _ _ _ _ _ adj.sliceZeroAdj hUnitIso
    hCounitIso).isEquivalence_inverse

/-- **Janelidze's slice-zero equivalence theorem**: for an adjunction `adj : F ⊣ U` whose right
adjoint reflects isomorphisms into a pointed Bourn-protomodular category `X` with kernels and
pullbacks, the comparison functor `U.sliceZeroRight : Over (⊥_ A) ⥤ X` is an equivalence if and
only if the unit `adj.unit` is cartesian. -/
theorem isEquivalence_sliceZeroRight_iff [HasPullbacks X]
    (hX : IsBournProtomodular X) [U.ReflectsIsomorphisms] :
    U.sliceZeroRight.IsEquivalence ↔ IsCartesianNatTrans adj.unit :=
  ⟨fun _ ↦ adj.isCartesianNatTrans_unit_of_isEquivalence_sliceZeroRight,
    fun h ↦ adj.isEquivalence_sliceZeroRight_of_isPullback_zero hX fun Y ↦ h (0 : Y ⟶ 0)⟩

/-- Three-way equivalence (`List.TFAE`) for Janelidze's slice-zero comparison functor:
1. `U.sliceZeroRight` is an equivalence;
2. `adj.unit` is a cartesian natural transformation;
3. every naturality square of `adj.unit` at `0 : Y ⟶ 0` is a pullback. -/
theorem isEquivalence_sliceZeroRight_tfae [HasPullbacks X]
    (hX : IsBournProtomodular X) [U.ReflectsIsomorphisms] :
    [ U.sliceZeroRight.IsEquivalence,
      IsCartesianNatTrans adj.unit,
      ∀ Y : X, IsPullback (adj.unit.app Y) (0 : Y ⟶ 0)
        ((F ⋙ U).map (0 : Y ⟶ 0)) (adj.unit.app 0) ].TFAE := by
  tfae_have 1 → 2 := fun _ ↦ adj.isCartesianNatTrans_unit_of_isEquivalence_sliceZeroRight
  tfae_have 2 → 3 := fun h Y ↦ h (0 : Y ⟶ 0)
  tfae_have 3 → 1 := adj.isEquivalence_sliceZeroRight_of_isPullback_zero hX
  tfae_finish

end SliceZeroAdjunction

end Adjunction

/-- If `U : A ⥤ X` is a monadic right adjoint into a pointed Bourn-protomodular category `X` with
kernels and pullbacks, then the slice pullback functor `Over.pullback (terminal.from (⊥_ A))` is
monadic. -/
theorem MonadicRightAdjoint.nonempty_overPullback_terminal_from_initial
    {A : Type u₁} [Category.{v} A] {X : Type u₂} [Category.{v} X]
    [HasInitial A] [HasBinaryProducts A] [HasTerminal A] [HasPullbacks A]
    [HasZeroObject X] [HasZeroMorphisms X] [HasKernels X] [HasPullbacks X]
    (U : A ⥤ X) [MonadicRightAdjoint U] (hX : IsBournProtomodular X) :
    Nonempty (MonadicRightAdjoint (Over.pullback (terminal.from (⊥_ A)))) := by
  let adj := monadicAdjunction U
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_of_iso (Monad.comparisonForget adj)
  have : U.sliceZeroRight.ReflectsIsomorphisms := U.sliceZeroRight_reflectsIsomorphisms hX
  have hMStar : MonadicRightAdjoint (Over.star (⊥_ A)) :=
    monadicRightAdjointOfCompReflectsIsomorphisms
      (Over.forgetAdjStar (⊥_ A)) U.sliceZeroRight U adj.starSliceZeroRightIso
  exact (Over.nonempty_monadicRightAdjoint_star_iff (⊥_ A)).mp ⟨hMStar⟩

end SliceZeroComparison

section Witnesses

namespace Over

/-- Positive non-vacuity witness on `GrpCat.{0}`: the canonical monad
`(Over.forgetAdjStar (⊥_ GrpCat.{0})).toMonad` on the nontrivial slice category
`Over (⊥_ GrpCat.{0})` is isomorphic to `(Over.mapPullbackAdj (terminal.from _)).toMonad`,
cartesian, essentially nullary, preserves regular epimorphisms and kernel pairs, and
`Over.pullback (terminal.from (⊥_ GrpCat.{0}))` is monadic. -/
theorem exists_nontrivial_slicePullbackMonad_grp :
    ∃ (_ : HasFiniteCoproducts GrpCat.{0}),
      let I : GrpCat.{0} := ⊥_ GrpCat.{0}
      Nonempty ((Over.forgetAdjStar I).toMonad ≅
          (Over.mapPullbackAdj (terminal.from I)).toMonad) ∧
        IsCartesianMonad (Over.forgetAdjStar I).toMonad ∧
        (Over.forgetAdjStar I).toMonad.IsEssentiallyNullary ∧
        (∀ ⦃Y Z : Over I⦄ (f : Y ⟶ Z), IsRegularEpi f →
          IsRegularEpi ((Over.forgetAdjStar I).toMonad.map f)) ∧
        (∀ ⦃R Y Z : Over I⦄ {f : Y ⟶ Z} {a b : R ⟶ Y}, IsKernelPair f a b →
          IsKernelPair ((Over.forgetAdjStar I).toMonad.map f)
            ((Over.forgetAdjStar I).toMonad.map a)
            ((Over.forgetAdjStar I).toMonad.map b)) ∧
        Nonempty (MonadicRightAdjoint (Over.pullback (terminal.from I))) := by
  have hFC : HasFiniteCoproducts GrpCat.{0} := hasFiniteCoproducts_of_has_binary_and_initial
  refine ⟨hFC, ?_⟩
  let I : GrpCat.{0} := ⊥_ GrpCat.{0}
  have : Regular GrpCat.{0} := GrpCat.regular
  have : Reflective (𝟭 GrpCat.{0}) := { L := 𝟭 GrpCat.{0}, adj := Adjunction.id }
  exact ⟨⟨Over.forgetAdjStarToMonadIso I⟩, Over.isCartesianMonad_forgetAdjStar I,
    Over.isEssentiallyNullary_forgetAdjStar GrpCat.isBournProtomodular I,
    fun _ _ f hf ↦ by
      have : IsRegularEpi f := hf; exact Over.preservesIsRegularEpi_forgetAdjStar I f,
    fun _ _ _ _ _ _ hkp ↦ Over.preservesIsKernelPair_forgetAdjStar I hkp,
    MonadicRightAdjoint.nonempty_overPullback_terminal_from_initial (𝟭 GrpCat.{0})
      GrpCat.isBournProtomodular⟩

/-- Positive witness for cartesianness without Bourn protomodularity: on `Type 0`, the slice monad
`(Over.forgetAdjStar Bool).toMonad` is cartesian. -/
theorem isCartesianMonad_forgetAdjStar_bool :
    IsCartesianMonad (Over.forgetAdjStar Bool).toMonad := Over.isCartesianMonad_forgetAdjStar Bool

/-- Negative sharpness witness: on `Type 0` (which is not Bourn-protomodular), the cartesian monad
`(Over.forgetAdjStar Bool).toMonad` fails to be essentially nullary. -/
theorem not_isEssentiallyNullary_forgetAdjStar_bool :
    ¬ (Over.forgetAdjStar Bool).toMonad.IsEssentiallyNullary := by
  intro hEN
  let T := (Over.forgetAdjStar Bool).toMonad
  let D : Over Bool := Over.mk (↾fun _ : PUnit ↦ true : PUnit ⟶ Bool)
  have : Epi (T.coprodComparison D) := (hEN D).epi
  let target : Over Bool := Over.mk (prod.fst : Bool ⨯ Bool ⟶ Bool)
  let m₁ : Bool ⨯ PUnit ⟶ Bool ⨯ Bool := prod.lift prod.fst prod.fst
  let m₂ : Bool ⨯ PUnit ⟶ Bool ⨯ Bool := prod.lift prod.fst (↾fun _ : Bool ⨯ PUnit ↦ true)
  let g₁ : T.obj D ⟶ target := Over.homMk m₁
    ((prod.lift_fst _ _).trans (Over.star_obj_hom Bool PUnit).symm)
  let g₂ : T.obj D ⟶ target := Over.homMk m₂
    ((prod.lift_fst _ _).trans (Over.star_obj_hom Bool PUnit).symm)
  have heq : T.coprodComparison D ≫ g₁ = T.coprodComparison D ≫ g₂ := by
    refine coprod.hom_ext ?_ ?_
    · rw [Monad.inl_coprodComparison_assoc, Monad.inl_coprodComparison_assoc]
      refine Over.OverMorphism.ext ?_; ext x
      exact PEmpty.elim ((initial.to (Over.mk (↾PEmpty.elim : PEmpty ⟶ Bool))).left
        ((prod.snd : Bool ⨯ (⊥_ Over Bool).left ⟶ _) x))
    · rw [Monad.inr_coprodComparison_assoc, Monad.inr_coprodComparison_assoc]
      refine Over.OverMorphism.ext ?_
      have hunit := Over.forgetAdjStar_unit_app_left Bool D
      change ((Over.forgetAdjStar Bool).unit.app D).left ≫ m₁ =
        ((Over.forgetAdjStar Bool).unit.app D).left ≫ m₂
      have hm : prod.lift (↾fun _ : PUnit ↦ true : PUnit ⟶ Bool) (𝟙 PUnit) ≫ m₁ =
          prod.lift (↾fun _ : PUnit ↦ true : PUnit ⟶ Bool) (𝟙 PUnit) ≫ m₂ :=
        prod.hom_ext (by simp only [m₁, m₂, assoc, prod.lift_fst])
          (by rw [assoc, show m₁ ≫ prod.snd = prod.fst from prod.lift_snd _ _, prod.lift_fst,
                assoc, show m₂ ≫ prod.snd = ↾fun _ ↦ true from prod.lift_snd _ _]; rfl)
      exact (congrArg (· ≫ m₁) hunit).trans (hm.trans (congrArg (· ≫ m₂) hunit).symm)
  have hEqSnd : m₁ ≫ prod.snd = m₂ ≫ prod.snd :=
    congrArg (· ≫ prod.snd) (congrArg Over.Hom.left ((cancel_epi (T.coprodComparison D)).mp heq))
  let pt : PUnit ⟶ Bool ⨯ PUnit := prod.lift (↾fun _ : PUnit ↦ false) (𝟙 PUnit)
  have h1 : (pt ≫ m₁ ≫ prod.snd) PUnit.unit = false := by
    dsimp only [m₁]; rw [prod.lift_snd, prod.lift_fst]; rfl
  have h2 : (pt ≫ m₂ ≫ prod.snd) PUnit.unit = true := by dsimp only [m₂]; rw [prod.lift_snd]; rfl
  exact Bool.false_ne_true (h1.symm.trans (congrArg (fun φ : PUnit ⟶ Bool ↦ φ PUnit.unit)
    (congrArg (pt ≫ ·) hEqSnd) |>.trans h2))

/-- Negative sharpness witness: on `Type 0`, `(Over.mapPullbackAdj (terminal.from Bool)).toMonad`
is cartesian yet not essentially nullary. -/
theorem not_isEssentiallyNullary_mapPullbackAdj_bool :
    IsCartesianMonad (Over.mapPullbackAdj (terminal.from Bool)).toMonad ∧
      ¬ (Over.mapPullbackAdj (terminal.from Bool)).toMonad.IsEssentiallyNullary :=
  ⟨Over.isCartesianMonad_mapPullbackAdj (terminal.from Bool), fun h ↦
    not_isEssentiallyNullary_forgetAdjStar_bool (h.of_iso (Over.forgetAdjStarToMonadIso Bool).symm)⟩

end Over

/-- Positive witness for the slice-zero equivalence theorem on `GrpCat.{0}`: the identity
adjunction on the nontrivial non-abelian category `GrpCat.{0}` has cartesian unit and equivalence
`sliceZeroRight`. -/
theorem isEquivalence_sliceZeroRight_id_grp :
    IsCartesianNatTrans (Adjunction.id (C := GrpCat.{0})).unit ∧
      (𝟭 GrpCat.{0}).sliceZeroRight.IsEquivalence := by
  have hCart := IsCartesianNatTrans.of_isIso (Adjunction.id (C := GrpCat.{0})).unit
  exact ⟨hCart, ((Adjunction.id (C := GrpCat.{0})).isEquivalence_sliceZeroRight_iff
    GrpCat.isBournProtomodular).mpr hCart⟩

/-- Negative witness for the slice-zero equivalence theorem: an adjunction `F ⊣ U` from the
nontrivial homological category `AddCommGrpCat.{0}` with conservative right adjoint
`U : Discrete PUnit ⥤ AddCommGrpCat.{0}` whose unit is not cartesian and whose `sliceZeroRight`
is not an equivalence. -/
theorem exists_not_isEquivalence_sliceZeroRight_not_isCartesian_unit :
    ∃ (F : AddCommGrpCat.{0} ⥤ Discrete PUnit.{1}) (U : Discrete PUnit.{1} ⥤ AddCommGrpCat.{0})
      (adj : F ⊣ U) (_ : U.ReflectsIsomorphisms),
      ¬ U.sliceZeroRight.IsEquivalence ∧ ¬ IsCartesianNatTrans adj.unit := by
  let F : AddCommGrpCat.{0} ⥤ Discrete PUnit.{1} := (Functor.const _).obj ⟨PUnit.unit⟩
  let U : Discrete PUnit.{1} ⥤ AddCommGrpCat.{0} := (Functor.const _).obj (0 : AddCommGrpCat.{0})
  let adj : F ⊣ U := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ Discrete.eqToHom rfl,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ (isZero_zero AddCommGrpCat.{0}).eq_of_tgt _ _⟩ }
  have hRefl : U.ReflectsIsomorphisms := ⟨fun {X Y} _ _ ↦ by
    cases X; cases Y; exact ⟨⟨Discrete.eqToHom rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  have hNotCart : ¬ IsCartesianNatTrans adj.unit := fun hCart ↦ by
    let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
    have hZ : IsPullback (0 : Z ⟶ 0) (0 : Z ⟶ 0) (0 : (0 : AddCommGrpCat.{0}) ⟶ 0)
        (0 : (0 : AddCommGrpCat.{0}) ⟶ 0) := by simpa [adj, F, U] using hCart (0 : Z ⟶ 0)
    have hEq : (𝟙 Z : Z ⟶ Z) = 0 := hZ.hom_ext
      ((isZero_zero AddCommGrpCat.{0}).eq_of_tgt _ _)
      ((isZero_zero AddCommGrpCat.{0}).eq_of_tgt _ _)
    exact Int.zero_ne_one (congrArg (fun φ : Z ⟶ Z ↦ φ.hom (1 : ℤ)) hEq).symm
  exact ⟨F, U, adj, hRefl, fun _ ↦
    hNotCart adj.isCartesianNatTrans_unit_of_isEquivalence_sliceZeroRight, hNotCart⟩

end Witnesses

end CategoryTheory
