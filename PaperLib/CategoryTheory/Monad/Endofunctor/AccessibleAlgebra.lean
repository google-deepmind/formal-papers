module

public import PaperLib.CategoryTheory.Monad.FreeMonad
public import Mathlib.CategoryTheory.Monad.Monadicity

import PaperLib.CategoryTheory.Monad.Presentable

/-!
# Limits, Accessible Colimits, Adámek's Free-Algebra Theorem, and Local Presentability

We develop limit/colimit creation, Adámek's free-algebra theorem (Adámek 1974), Beck monadicity,
and local presentability (Adámek–Rosický, Remark 2.75) for `CategoryTheory.Endofunctor.Algebra F`
and `CategoryTheory.Endofunctor.Coalgebra F` on top of `PaperLib.CategoryTheory.Monad.FreeMonad`:

1. `Algebra.forget F` creates all limits unconditionally (complementing colimit creation for
   `Coalgebra.forget F` in `PaperLib.CategoryTheory.Monad.Coalgebra.Limits`).
2. `Algebra.forget F` creates colimits preserved by `F` alone, unconditionally creates
   `(Algebra.forget F)`-split coequalizers (making any left adjoint monadic), and inherits
   `κ`-filtered colimits and `κ`-accessibility when `F` is `κ`-accessible.
3. Colimits and coproducts in `C ⥤ D` of `κ`-accessible functors are `κ`-accessible.
4. Combining `FreeMonad`'s `freeAlgEndofunctor F X`, `freeAlgFunctor F`, `freeAlgAdjunction F`,
   `freeMonad F`, and `hasInitial_algebra_of_isCardinalAccessible` yields monadicity,
   `κ`-accessibility of `freeMonad F`, `{w, w}`-cocompleteness, and local presentability of
   `Algebra F`.

## Main declarations

- `PaperLib.CategoryTheory.Endofunctor.Algebra.createsLimitsOfShapeForget`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.instCreatesLimitsOfSizeForget`
- `PaperLib.CategoryTheory.Endofunctor.Algebra.createsColimitsOfShapeOfPreserves`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.instCreatesColimitOfIsSplitPairForget`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.monadicOfAdjunction`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.instHasCardinalFilteredColimits`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.instIsCardinalAccessibleForget`
- `PaperLib.CategoryTheory.Functor.isCardinalAccessible_of_isColimit`,
  `PaperLib.CategoryTheory.Functor.isCardinalAccessible_sigma`
- `PaperLib.CategoryTheory.Endofunctor.Algebra.monadicRightAdjointForget`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.isCardinalAccessible_freeMonad`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.instIsCardinalAccessibleFreeMonad`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.hasColimitsOfSize_of_isCardinalAccessible`
- `PaperLib.CategoryTheory.Endofunctor.Algebra.isCardinalLocallyPresentable`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.isCardinalLocallyPresentable_of_le`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.isLocallyPresentable`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.isLocallyPresentable_idType`

## References

* Chase Ford, Stefan Milius, Lutz Schröder, *Monads on Categories of Relational Structures*,
  arXiv:2107.03880 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open _root_.CategoryTheory Limits Opposite
open _root_.CategoryTheory.Endofunctor

namespace CategoryTheory

universe w w' v' u' v u v₂ u₂

/-! ### 1. Creation of Limits in `Endofunctor.Algebra` -/

namespace Endofunctor
namespace Algebra
open _root_.CategoryTheory.Endofunctor.Algebra
section Limits

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) {J : Type u'} [Category.{v'} J]

/-- `Algebra.forget F` creates the limit of any diagram `D : J ⥤ Algebra F`. -/
noncomputable instance createsLimitForget (D : J ⥤ Algebra F) : CreatesLimit D (forget F) :=
  createsLimitOfReflectsIso fun c hc ↦
    let πj (j : J) : c.pt ⟶ (D.obj j).a := c.π.app j
    let auxCone : Cone (D ⋙ forget F) :=
      { pt := F.obj c.pt, π.app j := F.map (πj j) ≫ (D.obj j).str
        π.naturality j k u := by
          have hw : πj j ≫ (D.map u).f = πj k := c.w u
          change 𝟙 (F.obj c.pt) ≫ F.map (πj k) ≫ (D.obj k).str =
            (F.map (πj j) ≫ (D.obj j).str) ≫ (D.map u).f
          rw [Category.id_comp, Category.assoc, ← (D.map u).h, ← Functor.map_comp_assoc, hw] }
    let strL : F.obj c.pt ⟶ c.pt := hc.lift auxCone
    have hfac (j : J) : strL ≫ πj j = F.map (πj j) ≫ (D.obj j).str := hc.fac auxCone j
    { liftedCone :=
        { pt := { a := c.pt, str := strL }, π.app j := { f := πj j, h := (hfac j).symm }
          π.naturality j k u := Hom.ext <| by
            have hw : πj j ≫ (D.map u).f = πj k := c.w u
            change 𝟙 c.pt ≫ πj k = πj j ≫ (D.map u).f; rw [Category.id_comp, hw] }
      validLift := Cone.ext (Iso.refl c.pt) fun _ ↦ (Category.id_comp _).symm
      makesLimit :=
        { lift s :=
            let m : s.pt.a ⟶ c.pt := hc.lift ((forget F).mapCone s)
            have hm (j : J) : m ≫ πj j = (s.π.app j).f := hc.fac ((forget F).mapCone s) j
            { f := m, h := hc.hom_ext fun j ↦ by
                change (F.map m ≫ strL) ≫ πj j = (s.pt.str ≫ m) ≫ πj j
                rw [Category.assoc, hfac j, ← Functor.map_comp_assoc, hm j, Category.assoc, hm j]
                exact (s.π.app j).h }
          fac s j := Hom.ext (hc.fac ((forget F).mapCone s) j)
          uniq s _ hm := Hom.ext <| hc.hom_ext fun j ↦
            (congrArg Hom.f (hm j)).trans (hc.fac ((forget F).mapCone s) j).symm } }

/-- `Algebra.forget F` creates limits of shape `J` for every `F : C ⥤ C` and category `J`. -/
noncomputable instance createsLimitsOfShapeForget (J : Type u') [Category.{v'} J] :
    CreatesLimitsOfShape J (forget F) where

/-- `Algebra.forget F` creates all limits of size `{v', u'}` for every `F : C ⥤ C`. -/
noncomputable instance instCreatesLimitsOfSizeForget : CreatesLimitsOfSize.{v', u'} (forget F) where

/-- `Endofunctor.Algebra F` inherits limits of shape `J` from `C`. -/
instance instHasLimitsOfShapeAlgebra (J : Type u') [Category.{v'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (Algebra F) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget F)

/-- `Endofunctor.Algebra F` inherits all limits of size `{v', u'}` from `C`. -/
instance instHasLimitsOfSizeAlgebra [HasLimitsOfSize.{v', u'} C] :
    HasLimitsOfSize.{v', u'} (Algebra F) := hasLimits_of_hasLimits_createsLimits (forget F)

/-- `Algebra.forget F` preserves limits of shape `J` whenever `C` has limits of shape `J`. -/
instance instPreservesLimitsOfShapeForget (J : Type u') [Category.{v'} J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (forget F) :=
  preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (forget F)

/-- `Algebra.forget F` preserves all limits of size `{v', u'}` whenever `C` has them. -/
instance instPreservesLimitsOfSizeForget [HasLimitsOfSize.{v', u'} C] :
    PreservesLimitsOfSize.{v', u'} (forget F) :=
  preservesLimits_of_createsLimits_and_hasLimits (forget F)

end Limits
end Algebra

/-! ### 2. Preserved Colimits, Split Coequalizers, Beck Monadicity, and Accessible Colimits -/

namespace Algebra
open _root_.CategoryTheory.Endofunctor.Algebra
section PreservedAndSplitColimits
variable {C : Type u} [Category.{v} C] (F : C ⥤ C) {J : Type u'} [Category.{v'} J]

/-- `Algebra.forget F` creates any colimit whose underlying diagram in `C` is preserved by `F`. -/
noncomputable instance createsColimitOfPreserves (D : J ⥤ Algebra F)
    [PreservesColimit (D ⋙ forget F) F] : CreatesColimit D (forget F) :=
  createsColimitOfReflectsIso fun c hc ↦
    let ιj (j : J) : (D.obj j).a ⟶ c.pt := c.ι.app j
    let hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
    let auxCocone : Cocone ((D ⋙ forget F) ⋙ F) :=
      { pt := c.pt, ι.app j := (D.obj j).str ≫ ιj j
        ι.naturality j k u := by
          have hw : (D.map u).f ≫ ιj k = ιj j := c.w u
          change F.map (D.map u).f ≫ (D.obj k).str ≫ ιj k = ((D.obj j).str ≫ ιj j) ≫ 𝟙 c.pt
          rw [Category.comp_id, ← Category.assoc, (D.map u).h, Category.assoc, hw] }
    let strQ : F.obj c.pt ⟶ c.pt := hcF.desc auxCocone
    have hfac (j : J) : F.map (ιj j) ≫ strQ = (D.obj j).str ≫ ιj j := hcF.fac auxCocone j
    { liftedCocone :=
        { pt := { a := c.pt, str := strQ }, ι.app j := { f := ιj j, h := hfac j }
          ι.naturality j k u := Hom.ext <| by
            have hw : (D.map u).f ≫ ιj k = ιj j := c.w u
            change (D.map u).f ≫ ιj k = ιj j ≫ 𝟙 c.pt; rw [Category.comp_id, hw] }
      validLift := Cocone.ext (Iso.refl c.pt) fun _ ↦ Category.comp_id _
      makesColimit :=
        { desc s :=
            let m : c.pt ⟶ s.pt.a := hc.desc ((forget F).mapCocone s)
            have hm (j : J) : ιj j ≫ m = (s.ι.app j).f := hc.fac ((forget F).mapCocone s) j
            { f := m, h := hcF.hom_ext fun j ↦ by
                change F.map (ιj j) ≫ F.map m ≫ s.pt.str = F.map (ιj j) ≫ strQ ≫ m
                rw [← Functor.map_comp_assoc, hm j, ← Category.assoc, hfac j, Category.assoc, hm j]
                exact (s.ι.app j).h }
          fac s j := Hom.ext (hc.fac ((forget F).mapCocone s) j)
          uniq s _ hm := Hom.ext <| hc.hom_ext fun j ↦
            (congrArg Hom.f (hm j)).trans (hc.fac ((forget F).mapCocone s) j).symm } }

/-- For any diagram shape `J` preserved by `F`, `Algebra.forget F` creates colimits of shape `J`. -/
noncomputable instance createsColimitsOfShapeOfPreserves (J : Type u') [Category.{v'} J]
    [PreservesColimitsOfShape J F] : CreatesColimitsOfShape J (forget F) where

/-- If `C` has colimits of shape `J` and `F` preserves them, `Algebra F` has them. -/
theorem hasColimitsOfShape_of_preserves (J : Type u') [Category.{v'} J]
    [HasColimitsOfShape J C] [PreservesColimitsOfShape J F] : HasColimitsOfShape J (Algebra F) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget F)

/-- If `C` has colimits of shape `J` and `F` preserves them, `Algebra.forget F` preserves them. -/
theorem preservesColimitsOfShape_forget_of_preserves (J : Type u') [Category.{v'} J]
    [HasColimitsOfShape J C] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J (forget F) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (forget F)

/-- `Algebra.forget F` unconditionally creates coequalizers of `(Algebra.forget F)`-split pairs. -/
noncomputable instance createsColimitSplitPair {A B : Algebra F} (f g : A ⟶ B)
    [(forget F).IsSplitPair f g] : CreatesColimit (parallelPair f g) (forget F) := by
  have _ : HasSplitCoequalizer ((parallelPair f g ⋙ forget F).map .left)
      ((parallelPair f g ⋙ forget F).map .right) := ‹(forget F).IsSplitPair f g›
  have _ : PreservesColimit (parallelPair f g ⋙ forget F) F :=
    preservesColimit_of_iso_diagram F (diagramIsoParallelPair (parallelPair f g ⋙ forget F)).symm
  exact createsColimitOfPreserves F (parallelPair f g)

/-- `Algebra.forget F` creates all `(Algebra.forget F)`-split coequalizers unconditionally. -/
noncomputable instance instCreatesColimitOfIsSplitPairForget :
    Monad.CreatesColimitOfIsSplitPair (forget F) := ⟨fun f g _ ↦ createsColimitSplitPair F f g⟩

/-- Any adjunction `L ⊣ Algebra.forget F` makes `Algebra.forget F` monadic by Beck's theorem. -/
@[expose, instance_reducible]
noncomputable def monadicOfAdjunction {F : C ⥤ C} {L : C ⥤ Algebra F} (adj : L ⊣ forget F) :
    MonadicRightAdjoint (forget F) := Monad.monadicOfCreatesGSplitCoequalizers adj

@[simp]
lemma monadicOfAdjunction_L {F : C ⥤ C} {L : C ⥤ Algebra F} (adj : L ⊣ forget F) :
    (monadicOfAdjunction adj).L = L := rfl

@[simp]
lemma monadicOfAdjunction_adj {F : C ⥤ C} {L : C ⥤ Algebra F} (adj : L ⊣ forget F) :
    (monadicOfAdjunction adj).adj = adj := rfl

/-- Whenever `Algebra.forget F` admits a left adjoint, `Algebra.forget F` is monadic. -/
@[expose, instance_reducible]
noncomputable def monadicOfIsRightAdjoint [(forget F).IsRightAdjoint] :
    MonadicRightAdjoint (forget F) := monadicOfAdjunction (Adjunction.ofIsRightAdjoint (forget F))

@[simp]
lemma monadicOfIsRightAdjoint_L [(forget F).IsRightAdjoint] :
    (monadicOfIsRightAdjoint F).L = (forget F).leftAdjoint := rfl

/-- When `F` is `κ`-accessible and `C` has `κ`-filtered colimits, `Algebra F` has them. -/
instance instHasCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits.{w} (Algebra F) κ where
  hasColimitsOfShape' K _ _ := by
    have _ := F.preservesColimitsOfShape_of_isCardinalAccessible κ K
    have _ := HasCardinalFilteredColimits.hasColimitsOfShape C κ K
    exact hasColimitsOfShape_of_preserves F K

/-- When `F` is `κ`-accessible and `C` has `κ`-filtered colimits, `Algebra.forget F` is
`κ`-accessible. -/
instance instIsCardinalAccessibleForget (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ] [F.IsCardinalAccessible κ] :
    (forget F).IsCardinalAccessible κ where
  preservesColimitOfShape K _ _ := by
    have _ := F.preservesColimitsOfShape_of_isCardinalAccessible κ K
    have _ := HasCardinalFilteredColimits.hasColimitsOfShape C κ K
    exact preservesColimitsOfShape_forget_of_preserves F K

end PreservedAndSplitColimits
end Algebra
end Endofunctor

/-! ### 3. Colimit and Coproduct Closure of `IsCardinalAccessible` -/

namespace Functor
open _root_.CategoryTheory.Functor (IsCardinalAccessible)
section ColimitClosure
variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]
  {K : Type u'} [Category.{v'} K]

/-- Any colimit in `C ⥤ D` of shape `K` (when `D` has colimits of shape `K`) of `κ`-accessible
functors `C ⥤ D` is `κ`-accessible. -/
theorem isCardinalAccessible_of_isColimit {H : K ⥤ C ⥤ D} (c : Cocone H) (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K D]
    [∀ k : K, (H.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    { preservesColimit {G} :=
        { preserves {d} hd := ⟨by
            let hcPt := isColimitOfPreserves ((evaluation C D).obj d.pt) hc
            let hdK (k : K) : IsColimit ((H.obj k).mapCocone d) :=
              have _ := (H.obj k).preservesColimitsOfShape_of_isCardinalAccessible κ J
              isColimitOfPreserves (H.obj k) hd
            let θ (k : K) : H.obj k ⟶ c.pt := c.ι.app k
            let dj (j : J) : G.obj j ⟶ d.pt := d.ι.app j
            let slice (s : Cocone (G ⋙ c.pt)) (k : K) : Cocone (G ⋙ H.obj k) :=
              { pt := s.pt
                ι.app j := (θ k).app (G.obj j) ≫ (s.ι.app j : c.pt.obj (G.obj j) ⟶ s.pt)
                ι.naturality j j' φ := by
                  have hsw : c.pt.map (G.map φ) ≫ (s.ι.app j' : c.pt.obj (G.obj j') ⟶ s.pt) =
                      (s.ι.app j : c.pt.obj (G.obj j) ⟶ s.pt) := s.w φ
                  have hnat := (θ k).naturality_assoc (G.map φ)
                    (s.ι.app j' : c.pt.obj (G.obj j') ⟶ s.pt)
                  dsimp; rw [Category.comp_id, hnat, hsw] }
            let qk (s : Cocone (G ⋙ c.pt)) (k : K) := (hdK k).desc (slice s k)
            have hqk (s : Cocone (G ⋙ c.pt)) (k : K) (j : J) : (H.obj k).map (dj j) ≫ qk s k =
                (θ k).app (G.obj j) ≫ (s.ι.app j : c.pt.obj (G.obj j) ⟶ s.pt) :=
              (hdK k).fac (slice s k) j
            let outer (s : Cocone (G ⋙ c.pt)) : Cocone (H ⋙ (evaluation C D).obj d.pt) :=
              { pt := s.pt, ι.app k := qk s k
                ι.naturality k k' ψ := (hdK k).hom_ext fun j ↦ by
                  let η : H.obj k ⟶ H.obj k' := H.map ψ
                  have hcw : η.app (G.obj j) ≫ (θ k').app (G.obj j) = (θ k).app (G.obj j) :=
                    congr_app (c.w ψ) (G.obj j)
                  have hnat := η.naturality_assoc (dj j) (qk s k')
                  change (H.obj k).map (dj j) ≫ η.app d.pt ≫ qk s k' =
                    (H.obj k).map (dj j) ≫ qk s k ≫ 𝟙 s.pt
                  rw [Category.comp_id, hnat, hqk s k' j, hqk s k j, reassoc_of% hcw] }
            exact
              { desc s := hcPt.desc (outer s)
                fac s j :=
                  (isColimitOfPreserves ((evaluation C D).obj (G.obj j)) hc).hom_ext fun k ↦ by
                    have hfac : (θ k).app d.pt ≫ hcPt.desc (outer s) = qk s k :=
                      hcPt.fac (outer s) k
                    have hnat := (θ k).naturality_assoc (dj j) (hcPt.desc (outer s))
                    change (θ k).app (G.obj j) ≫ c.pt.map (dj j) ≫ hcPt.desc (outer s) =
                      (θ k).app (G.obj j) ≫ (s.ι.app j : c.pt.obj (G.obj j) ⟶ s.pt)
                    rw [← hnat, hfac, hqk s k j]
                uniq s m hm := hcPt.hom_ext fun k ↦ (hdK k).hom_ext fun j ↦ by
                  have hfac : (θ k).app d.pt ≫ hcPt.desc (outer s) = qk s k := hcPt.fac (outer s) k
                  have hm_j : c.pt.map (dj j) ≫ m = (s.ι.app j : c.pt.obj (G.obj j) ⟶ s.pt) := hm j
                  have hnat := (θ k).naturality_assoc (dj j) m
                  change (H.obj k).map (dj j) ≫ (θ k).app d.pt ≫ m =
                    (H.obj k).map (dj j) ≫ (θ k).app d.pt ≫ hcPt.desc (outer s)
                  rw [hfac, hnat, hm_j, hqk s k j] }⟩ } }

/-- The colimit `colimit H : C ⥤ D` of `κ`-accessible functors is `κ`-accessible. -/
instance instIsCardinalAccessibleColimit (H : K ⥤ C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K D] [∀ k : K, (H.obj k).IsCardinalAccessible κ] :
    (colimit H).IsCardinalAccessible κ :=
  isCardinalAccessible_of_isColimit (colimit.cocone H) (colimit.isColimit H) κ

/-- Any indexed coproduct `∐ F` in `C ⥤ D` (when `[HasCoproductsOfShape ι D]`) of `κ`-accessible
functors `F i : C ⥤ D` is `κ`-accessible. -/
theorem isCardinalAccessible_sigma {ι : Type w'} (F : ι → C ⥤ D) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [HasCoproductsOfShape ι D] [∀ i : ι, (F i).IsCardinalAccessible κ] :
    (∐ F).IsCardinalAccessible κ := by
  have _ (k : Discrete ι) : ((Discrete.functor F).obj k).IsCardinalAccessible κ := by
    rcases k with ⟨_⟩; dsimp; infer_instance
  exact instIsCardinalAccessibleColimit (Discrete.functor F) κ

/-- Any binary coproduct `F₁ ⨿ F₂` in `C ⥤ D` (when `[HasBinaryCoproducts D]`) of `κ`-accessible
functors is `κ`-accessible. -/
instance instIsCardinalAccessibleCoprod (F₁ F₂ : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasBinaryCoproducts D] [IsCardinalAccessible F₁ κ] [IsCardinalAccessible F₂ κ] :
    (F₁ ⨿ F₂).IsCardinalAccessible κ := by
  have _ (k : Discrete WalkingPair) : ((pair F₁ F₂).obj k).IsCardinalAccessible κ := by
    rcases k with ⟨_ | _⟩ <;> dsimp <;> infer_instance
  exact instIsCardinalAccessibleColimit (pair F₁ F₂) κ

end ColimitClosure
end Functor

/-! ### 4. Monadicity, Accessibility of Free Monads, and Cocompleteness via `FreeMonad` -/

namespace Endofunctor
namespace Algebra
open _root_.CategoryTheory.Endofunctor.Algebra
section FreeAndMonadic

variable {C : Type u} [Category.{v} C] (F : C ⥤ C)

private lemma hasInitial_freeAlgEndofunctor_all (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} C] [F.IsCardinalAccessible κ] (X : C) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    HasInitial (Algebra (freeAlgEndofunctor F X)) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  exact hasInitial_algebra_of_isCardinalAccessible (freeAlgEndofunctor F X) κ

/-- Under Adámek's hypotheses (`{w, w}`-cocomplete `C` and `κ`-accessible `F`), `Algebra.forget F`
is a monadic right adjoint via `freeAlgAdjunction F`. -/
@[expose, instance_reducible]
noncomputable def monadicRightAdjointForget (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} C] [F.IsCardinalAccessible κ] :
    MonadicRightAdjoint (forget F) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  let _ (X : C) : HasInitial (Algebra (freeAlgEndofunctor F X)) :=
    hasInitial_algebra_of_isCardinalAccessible (freeAlgEndofunctor F X) κ
  monadicOfAdjunction (freeAlgAdjunction F)

@[simp]
lemma monadicRightAdjointForget_L (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} C] [F.IsCardinalAccessible κ] :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    let _ (X : C) : HasInitial (Algebra (freeAlgEndofunctor F X)) :=
      hasInitial_algebra_of_isCardinalAccessible (freeAlgEndofunctor F X) κ
    (monadicRightAdjointForget F κ).L = freeAlgFunctor F := rfl

/-- Kelly's algebraically free monad `Endofunctor.freeMonad F` is `κ`-accessible whenever
`C` has `{w, w}`-colimits and `F` is `κ`-accessible (or more generally whenever `C` has
`κ`-filtered colimits and binary coproducts, and each `freeAlgEndofunctor F X` has an initial
algebra). -/
theorem isCardinalAccessible_freeMonad (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasBinaryCoproducts C] [HasCardinalFilteredColimits.{w} C κ] [F.IsCardinalAccessible κ]
    [∀ X : C, HasInitial (Algebra (freeAlgEndofunctor F X))] :
    (Endofunctor.freeMonad F : C ⥤ C).IsCardinalAccessible κ := by
  let _ : PreservesColimitsOfSize.{w, w} (freeAlgFunctor F) :=
    (freeAlgAdjunction F).leftAdjoint_preservesColimits
  have _ : (freeAlgFunctor F).IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ inferInstance⟩
  change (freeAlgFunctor F ⋙ forget F).IsCardinalAccessible κ
  infer_instance

/-- `IsCardinalAccessible` instance for the algebraically free monad `Endofunctor.freeMonad F`. -/
instance instIsCardinalAccessibleFreeMonad (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasBinaryCoproducts C] [HasCardinalFilteredColimits.{w} C κ] [F.IsCardinalAccessible κ]
    [∀ X : C, HasInitial (Algebra (freeAlgEndofunctor F X))] :
    (Endofunctor.freeMonad F : C ⥤ C).IsCardinalAccessible κ :=
  isCardinalAccessible_freeMonad F κ

/-- When `C` admits `{w, w}`-colimits and `F : C ⥤ C` is `κ`-accessible (`κ : Cardinal.{w}`
regular), `Endofunctor.Algebra F` admits all `{w, w}`-colimits. -/
theorem hasColimitsOfSize_of_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfSize.{w, w} C] [F.IsCardinalAccessible κ] :
    HasColimitsOfSize.{w, w} (Algebra F) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  let _ (X : C) : HasInitial (Algebra (freeAlgEndofunctor F X)) :=
    hasInitial_freeAlgEndofunctor_all F κ X
  let _ : MonadicRightAdjoint (forget F) := monadicRightAdjointForget F κ
  have _ : HasColimitsOfSize.{w, w} (Endofunctor.freeMonad F).Algebra :=
    Monad.hasColimitsOfSize_algebra (Endofunctor.freeMonad F) κ
  have e : (Endofunctor.freeMonad F).Algebra ≌ Algebra F :=
    (Monad.comparison (monadicAdjunction (forget F))).asEquivalence.symm
  let _ : Reflective e.inverse := { L := e.functor, adj := e.toAdjunction }
  exact hasColimits_of_reflective e.inverse

end FreeAndMonadic

/-! ### 5. Local Presentability of `Endofunctor.Algebra F` (Adámek–Rosický Remark 2.75) -/

section LocallyPresentable
variable {C : Type u} [Category.{v} C]

/-- If `C` is locally `κ`-presentable (`κ : Cardinal.{w}` regular) and `F : C ⥤ C` is
`κ`-accessible, then `Endofunctor.Algebra F` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable (F : C ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [F.IsCardinalAccessible κ] :
    IsCardinalLocallyPresentable (Algebra F) κ := by
  let _ : MonadicRightAdjoint (forget F) := monadicRightAdjointForget F κ
  exact isCardinalLocallyPresentable_of_monadicRightAdjoint (forget F) κ

/-- **Adámek–Rosický Remark 2.75**: if `κ ≤ μ` are regular cardinals in `Cardinal.{w}`, `C` is
locally `μ`-presentable, and `F : C ⥤ C` is `κ`-accessible, then `Endofunctor.Algebra F` is
locally `μ`-presentable. -/
theorem isCardinalLocallyPresentable_of_le (F : C ⥤ C) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [Fact μ.IsRegular] (h : κ ≤ μ) [IsCardinalLocallyPresentable C μ]
    [F.IsCardinalAccessible κ] : IsCardinalLocallyPresentable (Algebra F) μ := by
  have _ : F.IsCardinalAccessible μ := Functor.isCardinalAccessible_of_le F h
  exact isCardinalLocallyPresentable F μ

/-- If `C` is locally `w`-presentable and `F : C ⥤ C` is `w`-accessible, then
`Endofunctor.Algebra F` is locally `w`-presentable. -/
theorem isLocallyPresentable (F : C ⥤ C) [IsLocallyPresentable.{w} C] [F.IsAccessible.{w}] :
    IsLocallyPresentable.{w} (Algebra F) := by
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := F)
  have _ : Fact (κ₁ ⊔ κ₂).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  have _ : IsCardinalLocallyPresentable C (κ₁ ⊔ κ₂) :=
    IsCardinalLocallyPresentable.of_le C (le_sup_left : κ₁ ≤ κ₁ ⊔ κ₂)
  exact ⟨κ₁ ⊔ κ₂, inferInstance,
    isCardinalLocallyPresentable_of_le F (le_sup_right : κ₂ ≤ κ₁ ⊔ κ₂)⟩

end LocallyPresentable
end Algebra

/-! ### 6. Concrete `[Nontrivial]` and Intended-Domain Benchmarks on `Type u` -/

/-- `Endofunctor.Algebra (𝟭 (Type u))` is nontrivial (witnessed by `PEmpty` and `PUnit`). -/
instance Algebra.instNontrivialIdType : Nontrivial (Algebra (𝟭 (Type u))) :=
  ⟨{ a := PEmpty, str := 𝟙 PEmpty }, { a := PUnit, str := 𝟙 PUnit }, fun h ↦ by
    have ha : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg Algebra.a h
    exact PEmpty.elim (ha.symm ▸ PUnit.unit)⟩

/-- `Endofunctor.Coalgebra (𝟭 (Type u))` is nontrivial (witnessed by `PEmpty` and `PUnit`). -/
instance Coalgebra.instNontrivialIdType : Nontrivial (Coalgebra (𝟭 (Type u))) :=
  ⟨{ V := PEmpty, str := 𝟙 PEmpty }, { V := PUnit, str := 𝟙 PUnit }, fun h ↦ by
    have hV : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg Coalgebra.V h
    exact PEmpty.elim (hV.symm ▸ PUnit.unit)⟩

/-- `Endofunctor.Algebra (𝟭 (Type u))` is locally finitely presentable. -/
theorem Algebra.isLocallyFinitelyPresentable_idType :
    IsLocallyFinitelyPresentable.{u} (Algebra (𝟭 (Type u))) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact Algebra.isCardinalLocallyPresentable (𝟭 (Type u)) Cardinal.aleph0.{u}

/-- `Endofunctor.Algebra (𝟭 (Type u))` is locally `u`-presentable. -/
theorem Algebra.isLocallyPresentable_idType :
    IsLocallyPresentable.{u} (Algebra (𝟭 (Type u))) := Algebra.isLocallyPresentable (𝟭 (Type u))

/-- The unary Peano algebra category `Algebra (freeAlgEndofunctor (𝟭 (Type u)) PUnit)` is
locally finitely presentable. -/
theorem Algebra.isLocallyFinitelyPresentable_shiftedIdType :
    IsLocallyFinitelyPresentable.{u}
      (Algebra (freeAlgEndofunctor (𝟭 (Type u)) PUnit.{u + 1})) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact Algebra.isCardinalLocallyPresentable
    (freeAlgEndofunctor (𝟭 (Type u)) PUnit.{u + 1}) Cardinal.aleph0.{u}

/-- Intended-domain non-vacuity benchmark: the underlying carrier of Adámek's `ℵ₀`-initial algebra
for `Y ↦ PUnit ⨿ Y` on `Type u` is `Nontrivial` (separated via `ULift ℕ`). -/
theorem Algebra.nontrivial_adamekInitialAlgebra_shiftedIdType :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    let _ := Functor.preservesColimitsOfShape_of_isCardinalAccessible
      (freeAlgEndofunctor (𝟭 (Type u)) PUnit.{u + 1})
      Cardinal.aleph0.{u} Cardinal.aleph0.{u}.ord.ToType
    Nontrivial
      (adamekInitialAlgebra (freeAlgEndofunctor (𝟭 (Type u)) PUnit.{u + 1})
        Cardinal.aleph0.{u}).a := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let S : Type u ⥤ Type u := freeAlgEndofunctor (𝟭 (Type u)) PUnit.{u + 1}
  let _ := S.preservesColimitsOfShape_of_isCardinalAccessible Cardinal.aleph0.{u}
    Cardinal.aleph0.{u}.ord.ToType
  let I₀ : Algebra S := adamekInitialAlgebra S Cardinal.aleph0.{u}
  let zMap : PUnit.{u + 1} ⟶ ULift.{u} ℕ := ↾fun _ ↦ ULift.up 0
  let sMap : ULift.{u} ℕ ⟶ ULift.{u} ℕ := ↾fun n ↦ ULift.up (n.down + 1)
  let natAlg : Algebra S := { a := ULift.{u} ℕ, str := (coprod.desc zMap sMap : S.obj _ ⟶ _) }
  let φ : I₀ ⟶ natAlg := (isInitialAdamekInitialAlgebra S Cardinal.aleph0.{u}).to natAlg
  let z₀ : I₀.a := (coprod.inl ≫ I₀.str) PUnit.unit
  refine ⟨z₀, (coprod.inr ≫ I₀.str) z₀, fun h ↦ ?_⟩
  have hinl_eq : (coprod.inl : PUnit.{u + 1} ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫ I₀.str ≫ φ.f = zMap := by
    have w : (coprod.inl : PUnit.{u + 1} ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫
        S.map φ.f ≫ natAlg.str = coprod.inl ≫ I₀.str ≫ φ.f :=
      (coprod.inl : PUnit.{u + 1} ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫= φ.h
    change coprod.inl ≫ coprod.map (𝟙 PUnit.{u + 1}) ((𝟭 (Type u)).map φ.f) ≫
        coprod.desc zMap sMap = coprod.inl ≫ I₀.str ≫ φ.f at w
    rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc] at w
    exact w.symm
  have hinr_eq : (coprod.inr : I₀.a ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫ I₀.str ≫ φ.f = φ.f ≫ sMap := by
    have w : (coprod.inr : I₀.a ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫
        S.map φ.f ≫ natAlg.str = coprod.inr ≫ I₀.str ≫ φ.f :=
      (coprod.inr : I₀.a ⟶ PUnit.{u + 1} ⨿ I₀.a) ≫= φ.h
    change coprod.inr ≫ coprod.map (𝟙 PUnit.{u + 1}) ((𝟭 (Type u)).map φ.f) ≫
        coprod.desc zMap sMap = coprod.inr ≫ I₀.str ≫ φ.f at w
    rw [coprod.inr_map_assoc, coprod.inr_desc] at w
    exact w.symm
  have h0 : φ.f z₀ = ULift.up 0 := by
    change (I₀.str ≫ φ.f) ((coprod.inl : PUnit.{u + 1} ⟶ PUnit.{u + 1} ⨿ I₀.a) PUnit.unit) =
      ULift.up 0
    exact ConcreteCategory.congr_hom hinl_eq PUnit.unit
  have h1 : φ.f ((coprod.inr ≫ I₀.str) z₀) = ULift.up 1 := by
    have hstep := ConcreteCategory.congr_hom hinr_eq z₀
    change (I₀.str ≫ φ.f) ((coprod.inr : I₀.a ⟶ PUnit.{u + 1} ⨿ I₀.a) z₀) = sMap (φ.f z₀) at hstep
    rw [h0] at hstep
    exact hstep
  exact Nat.zero_ne_one (ULift.up.inj (h0.symm.trans ((congrArg φ.f h).trans h1)))

end Endofunctor
end CategoryTheory
end PaperLib
