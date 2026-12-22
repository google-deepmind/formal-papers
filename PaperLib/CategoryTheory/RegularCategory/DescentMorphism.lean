module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Pi.Basic

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Descent Morphisms, Pullback-Stable Regular Epimorphisms, Equivalence Transfer, and Products

This module complements `PaperLib.CategoryTheory.RegularCategory.EffectiveDescent` with
general categorical API for Janelidze--Tholen descent morphisms and pullback-stable regular
epimorphisms across arbitrary categories with pullbacks, equivalences of categories, and indexed
product categories:

1. **Descent morphisms and stable regular epimorphisms**:
   - `CategoryTheory.IsDescent`: `p : E ⟶ B` is a descent morphism when the Eilenberg--Moore
     comparison functor `Monad.comparison (Over.mapPullbackAdj p)` is full and faithful.
   - `CategoryTheory.IsStableRegularEpi`: `p : E ⟶ B` is a pullback-stable regular epimorphism
     when every pullback projection along `p` is a regular epimorphism.
   - `isEffectiveDescent_iff_isEquivalence_comparison`, `IsEffectiveDescent.isDescent`,
     isomorphism instances, and kernel-pair characterization
     `isRegularEpi_iff_isColimit_kernelPair`.
2. **Equivalence invariance**: along any equivalence `e : C ≌ D` between categories with
   pullbacks, `e.functor.map p` satisfies `IsRegularEpi`, `IsStableRegularEpi`, `IsDescent`,
   or `IsEffectiveDescent` if and only if `p` does.
3. **Indexed product categories**: for an indexed family of categories `C : I → Type u` with
   componentwise pullbacks, `Pi.hasPullbacksOfComponentwise` constructs pullbacks in `∀ i, C i`,
   and `IsRegularEpi`, `IsStableRegularEpi`, `IsDescent`, and `IsEffectiveDescent` hold in
   `∀ i, C i` if and only if they hold at every index `i : I`.
4. **Examples**: positive (`Bool → PUnit`) and negative (`PEmpty → PUnit`) examples in `Type 0`.

## Main declarations
- `CategoryTheory.IsDescent`, `CategoryTheory.isDescent_iff`,
  `CategoryTheory.isEffectiveDescent_iff_isEquivalence_comparison`,
  `CategoryTheory.IsEffectiveDescent.isDescent`, `CategoryTheory.IsDescent.of_isIso`
- `CategoryTheory.IsStableRegularEpi`, `CategoryTheory.isStableRegularEpi_iff`,
  `CategoryTheory.IsStableRegularEpi.isRegularEpi`, `CategoryTheory.IsStableRegularEpi.of_isIso`,
  `CategoryTheory.isStableRegularEpi_iff_forall_pullback_fst`
- `CategoryTheory.isRegularEpi_iff_isColimit_kernelPair`
- `CategoryTheory.isRegularEpi_map_iff_of_equivalence`,
  `CategoryTheory.isStableRegularEpi_map_iff_of_equivalence`,
  `CategoryTheory.isDescent_map_iff_of_equivalence`,
  `CategoryTheory.isEffectiveDescent_map_iff_of_equivalence`
- `CategoryTheory.Pi.hasPullbacksOfComponentwise`, `CategoryTheory.Pi.isPullback_iff`,
  `CategoryTheory.Pi.isRegularEpi_iff`, `CategoryTheory.Pi.isStableRegularEpi_iff`,
  `CategoryTheory.Pi.isDescent_iff`, `CategoryTheory.Pi.isEffectiveDescent_iff`
- `CategoryTheory.isDescent_bool_to_punit`, `CategoryTheory.not_isDescent_pempty_to_punit`

## References

* Maria Manuel Clementino, Rui Prezado, *Effective descent morphisms of ordered families*,
  arXiv:2407.08573 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

section CoreDefinitions

universe v u
variable {C : Type u} [Category.{v} C]

/-- A morphism `p : E ⟶ B` with pullbacks along `p` is a *descent morphism* in `C` if the
Eilenberg--Moore comparison functor `Monad.comparison (Over.mapPullbackAdj p)` is full and
faithful. -/
def IsDescent {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] : Prop :=
  (Monad.comparison (Over.mapPullbackAdj p)).Full ∧
    (Monad.comparison (Over.mapPullbackAdj p)).Faithful

/-- Definitional characterization of `CategoryTheory.IsDescent`. -/
lemma isDescent_iff {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] :
    IsDescent p ↔
      (Monad.comparison (Over.mapPullbackAdj p)).Full ∧
        (Monad.comparison (Over.mapPullbackAdj p)).Faithful :=
  Iff.rfl

private theorem isEquivalence_comparison_of_monadicRightAdjoint
    {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [MonadicRightAdjoint R] :
    (Monad.comparison adj).IsEquivalence := by
  let adj₂ : monadicLeftAdjoint R ⊣ R := monadicAdjunction R
  let eL : L ≅ monadicLeftAdjoint R := adj.leftAdjointUniq adj₂
  let eM : adj.toMonad ≅ adj₂.toMonad :=
    { hom :=
        { app := fun X ↦ R.map (eL.hom.app X)
          naturality := fun _ _ f ↦ by
            dsimp [Adjunction.toMonad]
            rw [← R.map_comp, ← R.map_comp, eL.hom.naturality]
          app_η := fun X ↦ by
            dsimp [Adjunction.toMonad]
            exact Adjunction.unit_leftAdjointUniq_hom_app adj adj₂ X
          app_μ := fun X ↦ by
            dsimp [Adjunction.toMonad]
            rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
            congr 1
            have h1 := eL.hom.naturality (R.map (eL.hom.app X))
            have h2 := Adjunction.leftAdjointUniq_hom_app_counit adj adj₂ (L.obj X)
            have hnat := adj₂.counit.naturality (eL.hom.app X)
            dsimp at h1 h2 hnat
            rw [h1, assoc, hnat, ← assoc, h2] }
      inv :=
        { app := fun X ↦ R.map (eL.inv.app X)
          naturality := fun _ _ f ↦ by
            dsimp [Adjunction.toMonad]
            rw [← R.map_comp, ← R.map_comp, eL.inv.naturality]
          app_η := fun X ↦ by
            dsimp [Adjunction.toMonad]
            simp [eL, Adjunction.leftAdjointUniq_inv_app]
          app_μ := fun X ↦ by
            dsimp [Adjunction.toMonad]
            rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
            congr 1
            have h1 := eL.inv.naturality (R.map (eL.inv.app X))
            have h2 := Adjunction.leftAdjointUniq_hom_app_counit adj₂ adj
              ((monadicLeftAdjoint R).obj X)
            have hnat := adj.counit.naturality ((adj.leftAdjointUniq adj₂).inv.app X)
            dsimp [eL] at h1 h2 hnat ⊢
            rw [h1, assoc, hnat, ← assoc]
            simp only [Adjunction.leftAdjointUniq_inv_app, h2] }
      hom_inv_id := by
        ext X; dsimp [Adjunction.toMonad]; rw [← R.map_comp, eL.hom_inv_id_app, R.map_id]
      inv_hom_id := by
        ext X; dsimp [Adjunction.toMonad]; rw [← R.map_comp, eL.inv_hom_id_app, R.map_id] }
  let algEquiv := Monad.algebraEquivOfIsoMonads eM.symm
  have hCompIso : Monad.comparison adj ≅ Monad.comparison adj₂ ⋙ algEquiv.functor :=
    NatIso.ofComponents
      (fun X ↦ Monad.Algebra.isoMk (Iso.refl (R.obj X)) (by
        change R.map (L.map (𝟙 (R.obj X))) ≫
            (R.map (eL.hom.app (R.obj X)) ≫ R.map (adj₂.counit.app X)) =
          R.map (adj.counit.app X) ≫ 𝟙 (R.obj X)
        rw [L.map_id, R.map_id, id_comp, ← R.map_comp,
          Adjunction.leftAdjointUniq_hom_app_counit adj adj₂ X]
        exact (comp_id _).symm))
      (fun f ↦ by
        apply Monad.Algebra.Hom.ext
        exact (comp_id (R.map f)).trans (id_comp (R.map f)).symm)
  have : (Monad.comparison adj₂).IsEquivalence := MonadicRightAdjoint.eqv
  have : algEquiv.functor.IsEquivalence := algEquiv.isEquivalence_functor
  have : (Monad.comparison adj₂ ⋙ algEquiv.functor).IsEquivalence :=
    Functor.isEquivalence_trans _ _
  exact Functor.isEquivalence_of_iso hCompIso.symm

/-- `p : E ⟶ B` is an effective descent morphism if and only if the canonical Eilenberg--Moore
comparison functor `Monad.comparison (Over.mapPullbackAdj p)` is an equivalence. -/
theorem isEffectiveDescent_iff_isEquivalence_comparison {E B : C} (p : E ⟶ B)
    [HasPullbacksAlong p] :
    IsEffectiveDescent p ↔ (Monad.comparison (Over.mapPullbackAdj p)).IsEquivalence :=
  ⟨fun ⟨_⟩ ↦ isEquivalence_comparison_of_monadicRightAdjoint (Over.mapPullbackAdj p),
    fun h ↦ ⟨⟨Over.map p, Over.mapPullbackAdj p, h⟩⟩⟩

/-- Every effective descent morphism is a descent morphism. -/
theorem IsEffectiveDescent.isDescent {E B : C} {p : E ⟶ B} [HasPullbacksAlong p]
    (hp : IsEffectiveDescent p) : IsDescent p := by
  have : (Monad.comparison (Over.mapPullbackAdj p)).IsEquivalence :=
    (isEffectiveDescent_iff_isEquivalence_comparison p).mp hp
  exact ⟨inferInstance, inferInstance⟩

private theorem isDescent_of_isSplitEpi {E B : C} (p : E ⟶ B) [HasPullbacksAlong p]
    [IsSplitEpi p] : IsDescent p := by
  let s : B ⟶ E := section_ p
  have hs : s ≫ p = 𝟙 B := IsSplitEpi.id p
  let sX (X : Over B) : X.left ⟶ pullback X.hom p :=
    pullback.lift (𝟙 X.left) (X.hom ≫ s) (by rw [id_comp, assoc, hs, comp_id])
  have hsX_fst (X : Over B) : sX X ≫ pullback.fst X.hom p = 𝟙 X.left := pullback.lift_fst _ _ _
  have hsX_snd (X : Over B) : sX X ≫ pullback.snd X.hom p = X.hom ≫ s := pullback.lift_snd _ _ _
  refine ⟨⟨fun {X Y} g ↦ ?_⟩, ⟨fun {X Y} u₁ u₂ h ↦ ?_⟩⟩
  · let gf : (Over.pullback p).obj X ⟶ (Over.pullback p).obj Y := g.f
    let uL : X.left ⟶ Y.left := sX X ≫ gf.left ≫ pullback.fst Y.hom p
    have hgf_w : gf.left ≫ pullback.snd Y.hom p = pullback.snd X.hom p := Over.w gf
    have hu : uL ≫ Y.hom = X.hom := by
      dsimp [uL]
      rw [assoc, assoc, pullback.condition, ← assoc gf.left, hgf_w,
        ← assoc, hsX_snd, assoc, hs, comp_id]
    refine ⟨Over.homMk uL hu, ?_⟩
    apply Monad.Algebra.Hom.ext
    apply Over.OverMorphism.ext
    refine pullback.hom_ext ?_ ?_
    · have hfst_u : ((Over.pullback p).map (Over.homMk uL hu)).left ≫ pullback.fst Y.hom p =
          pullback.fst X.hom p ≫ uL := pullback.lift_fst _ _ _
      change ((Over.pullback p).map (Over.homMk uL hu)).left ≫ pullback.fst Y.hom p =
          gf.left ≫ pullback.fst Y.hom p
      rw [hfst_u]
      let τ : pullback X.hom p ⟶
          pullback (((Over.map p).obj ((Over.pullback p).obj X)).hom) p :=
        pullback.lift (pullback.fst X.hom p ≫ sX X) (pullback.snd X.hom p) (by
          change (pullback.fst X.hom p ≫ sX X) ≫ (pullback.snd X.hom p ≫ p) = _
          rw [assoc, ← assoc (sX X), hsX_snd, assoc, hs, comp_id, pullback.condition])
      have hτ_fst : τ ≫ pullback.fst (((Over.map p).obj ((Over.pullback p).obj X)).hom) p =
          pullback.fst X.hom p ≫ sX X := pullback.lift_fst _ _ _
      have hτ_snd : τ ≫ pullback.snd (((Over.map p).obj ((Over.pullback p).obj X)).hom) p =
          pullback.snd X.hom p := pullback.lift_snd _ _ _
      have haX_fst : ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X)).left ≫
          pullback.fst X.hom p =
          pullback.fst ((Over.map p).obj ((Over.pullback p).obj X)).hom p ≫
            pullback.fst X.hom p :=
        (pullback.lift_fst _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·)
          (congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p X)))
      have haX_snd : ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X)).left ≫
          pullback.snd X.hom p =
          pullback.snd ((Over.map p).obj ((Over.pullback p).obj X)).hom p :=
        pullback.lift_snd _ _ _
      have haX : τ ≫ ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X)).left =
          𝟙 (pullback X.hom p) := by
        refine pullback.hom_ext ?_ ?_
        · dsimp only [Functor.id_obj]
          rw [assoc, haX_fst, ← assoc, hτ_fst, assoc, hsX_fst, comp_id, id_comp]
        · dsimp only [Functor.id_obj]
          rw [assoc, haX_snd, hτ_snd, id_comp]
      have hgh := congrArg (fun φ : (Over.pullback p).obj ((Over.map p).obj
          ((Over.pullback p).obj X)) ⟶ (Over.pullback p).obj Y ↦
          τ ≫ φ.left ≫ pullback.fst Y.hom p) g.h
      change τ ≫ (((Over.pullback p).map ((Over.map p).map gf)).left ≫
          ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app Y)).left) ≫
          pullback.fst Y.hom p =
        τ ≫ (((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X)).left ≫ gf.left) ≫
          pullback.fst Y.hom p at hgh
      have haY_fst : ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app Y)).left ≫
          pullback.fst Y.hom p =
          pullback.fst ((Over.map p).obj ((Over.pullback p).obj Y)).hom p ≫
            pullback.fst Y.hom p :=
        (pullback.lift_fst _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·)
          (congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p Y)))
      have hmap_fst : ((Over.pullback p).map ((Over.map p).map gf)).left ≫
          pullback.fst ((Over.map p).obj ((Over.pullback p).obj Y)).hom p =
          pullback.fst ((Over.map p).obj ((Over.pullback p).obj X)).hom p ≫ gf.left :=
        pullback.lift_fst _ _ _
      have hLHS : τ ≫ (((Over.pullback p).map ((Over.map p).map gf)).left ≫
            ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app Y)).left) ≫
            pullback.fst Y.hom p = pullback.fst X.hom p ≫ uL := by
        rw [assoc, haY_fst, ← assoc (((Over.pullback p).map _).left), hmap_fst, assoc,
          ← assoc τ, hτ_fst, assoc]
      have hRHS : τ ≫ (((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X)).left ≫
            gf.left) ≫ pullback.fst Y.hom p = gf.left ≫ pullback.fst Y.hom p := by
        rw [← assoc, ← assoc τ, haX, id_comp]
      exact hLHS.symm.trans (hgh.trans hRHS)
    · have hsnd_u : ((Over.pullback p).map (Over.homMk uL hu)).left ≫ pullback.snd Y.hom p =
          pullback.snd X.hom p := pullback.lift_snd _ _ _
      change ((Over.pullback p).map (Over.homMk uL hu)).left ≫ pullback.snd Y.hom p =
          gf.left ≫ pullback.snd Y.hom p
      rw [hsnd_u, hgf_w]
  · apply Over.OverMorphism.ext
    have hL := congrArg (fun φ : (Over.pullback p).obj X ⟶ (Over.pullback p).obj Y ↦
        sX X ≫ φ.left ≫ pullback.fst Y.hom p) (congrArg Monad.Algebra.Hom.f h)
    dsimp [Monad.comparison] at hL
    simpa only [Over.pullback_map_left, pullback.lift_fst, ← assoc, hsX_fst, id_comp] using hL

/-- Every isomorphism `p : E ⟶ B` with pullbacks along `p` is a descent morphism. -/
theorem IsDescent.of_isIso {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] [IsIso p] :
    IsDescent p :=
  (IsEffectiveDescent.of_isIso p).isDescent

/-- A morphism `p : E ⟶ B` in `C` is a *pullback-stable regular epimorphism* if for every
pullback square along `p`, the base-change projection `fst : P ⟶ Z` is a regular epimorphism. -/
def IsStableRegularEpi {E B : C} (p : E ⟶ B) : Prop :=
  ∀ ⦃P Z : C⦄ ⦃fst : P ⟶ Z⦄ ⦃snd : P ⟶ E⦄ ⦃g : Z ⟶ B⦄,
    IsPullback fst snd g p → IsRegularEpi fst

/-- Definitional characterization of `CategoryTheory.IsStableRegularEpi`. -/
lemma isStableRegularEpi_iff {E B : C} (p : E ⟶ B) :
    IsStableRegularEpi p ↔
      ∀ ⦃P Z : C⦄ ⦃fst : P ⟶ Z⦄ ⦃snd : P ⟶ E⦄ ⦃g : Z ⟶ B⦄,
        IsPullback fst snd g p → IsRegularEpi fst :=
  Iff.rfl

/-- Every pullback-stable regular epimorphism is a regular epimorphism. -/
theorem IsStableRegularEpi.isRegularEpi {E B : C} {p : E ⟶ B} (hp : IsStableRegularEpi p) :
    IsRegularEpi p :=
  hp (IsPullback.of_id_snd (f := p))

/-- Every isomorphism is a pullback-stable regular epimorphism. -/
theorem IsStableRegularEpi.of_isIso {E B : C} (p : E ⟶ B) [IsIso p] :
    IsStableRegularEpi p := by
  intro P Z fst snd g hsq
  have : IsIso fst := hsq.isIso_fst_of_isIso
  exact ⟨⟨RegularEpi.ofIso (asIso fst)⟩⟩

/-- When pullbacks along `p` exist, `IsStableRegularEpi p` holds if and only if every chosen
pullback projection `pullback.fst g p` is a regular epimorphism. -/
theorem isStableRegularEpi_iff_forall_pullback_fst {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] :
    IsStableRegularEpi p ↔ ∀ ⦃Z : C⦄ (g : Z ⟶ B), IsRegularEpi (pullback.fst g p) := by
  refine ⟨fun hp Z g ↦ hp (IsPullback.of_hasPullback g p), fun h P Z fst snd g hsq ↦ ?_⟩
  have hfst : IsRegularEpi (pullback.fst g p) := h g
  let e : P ≅ pullback g p := hsq.isoPullback
  let eArr : Arrow.mk (pullback.fst g p) ≅ Arrow.mk fst :=
    Arrow.isoMk e.symm (Iso.refl Z) (by simp [e])
  exact ⟨⟨RegularEpi.ofArrowIso eArr (IsRegularEpi.getStruct (pullback.fst g p))⟩⟩

/-- In a category where the kernel pair of `p` exists, `p` is a regular epimorphism if and only if
`p` is the coequalizer of its kernel pair `(pullback.fst p p, pullback.snd p p)`. -/
theorem isRegularEpi_iff_isColimit_kernelPair {E B : C} (p : E ⟶ B) [HasPullback p p] :
    IsRegularEpi p ↔
      Nonempty (IsColimit (Cofork.ofπ p (pullback.condition (f := p) (g := p)))) := by
  refine ⟨fun hp ↦ ?_, fun ⟨hc⟩ ↦ ⟨⟨regularEpiOfKernelPair p hc⟩⟩⟩
  let r := IsRegularEpi.getStruct p
  let u : r.W ⟶ pullback p p := pullback.lift r.left r.right r.w
  have hu₁ : u ≫ pullback.fst p p = r.left := pullback.lift_fst _ _ _
  have hu₂ : u ≫ pullback.snd p p = r.right := pullback.lift_snd _ _ _
  refine ⟨Cofork.IsColimit.mk _
    (fun s ↦ Cofork.IsColimit.desc r.isColimit s.π (by
      rw [← hu₁, ← hu₂, assoc, assoc, s.condition]))
    (fun s ↦ Cofork.IsColimit.π_desc r.isColimit)
    (fun s m hm ↦ Cofork.IsColimit.hom_ext r.isColimit (by
      have hfac : p ≫ Cofork.IsColimit.desc r.isColimit s.π
          (by rw [← hu₁, ← hu₂, assoc, assoc, s.condition]) = s.π :=
        Cofork.IsColimit.π_desc r.isColimit
      exact hm.trans hfac.symm))⟩

end CoreDefinitions

section EquivalenceInvariance

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A regular epimorphism is preserved and reflected by any equivalence of categories. -/
theorem isRegularEpi_map_iff_of_equivalence (e : C ≌ D) {E B : C} (p : E ⟶ B) :
    IsRegularEpi (e.functor.map p) ↔ IsRegularEpi p := by
  constructor
  · intro _
    have hRegInv : RegularEpi (e.inverse.map (e.functor.map p)) :=
      Cofork.IsColimit.regularEpi
        (isColimitCoforkMapOfIsColimit e.inverse (IsRegularEpi.w (e.functor.map p))
          (IsRegularEpi.isColimit (e.functor.map p)))
    let eArr : Arrow.mk (e.inverse.map (e.functor.map p)) ≅ Arrow.mk p :=
      Arrow.isoMk (e.unitIso.app E).symm (e.unitIso.app B).symm (by simp)
    exact isRegularEpi_of_regularEpi (RegularEpi.ofArrowIso eArr hRegInv)
  · intro _
    exact isRegularEpi_of_regularEpi (Cofork.IsColimit.regularEpi
      (isColimitCoforkMapOfIsColimit e.functor (IsRegularEpi.w p) (IsRegularEpi.isColimit p)))

/-- Pullback-stable regular epimorphisms are preserved and reflected by equivalences. -/
theorem isStableRegularEpi_map_iff_of_equivalence (e : C ≌ D) {E B : C} (p : E ⟶ B) :
    IsStableRegularEpi (e.functor.map p) ↔ IsStableRegularEpi p := by
  refine ⟨fun h P Z fst snd g hsq ↦ ?_, fun h P Z fst snd g hsq ↦ ?_⟩
  · exact (isRegularEpi_map_iff_of_equivalence e fst).mp (h (hsq.map e.functor))
  · have hsq' := hsq.map e.inverse
    let hsqC : IsPullback (e.inverse.map fst)
        (e.inverse.map snd ≫ (e.unitIso.app E).inv)
        (e.inverse.map g ≫ (e.unitIso.app B).inv) p := by
      refine hsq'.of_iso (Iso.refl _) (Iso.refl _) (e.unitIso.app E).symm (e.unitIso.app B).symm
        (by simp) (by simp) (by simp) (by simp)
    have hReg : IsRegularEpi (e.inverse.map fst) := h hsqC
    exact (isRegularEpi_map_iff_of_equivalence e.symm fst).mp hReg

private noncomputable def overPullbackEquivIso (e : C ≌ D) [HasPullbacks C] [HasPullbacks D]
    {E B : C} (p : E ⟶ B) :
    Over.pullback p ⋙ Over.post e.functor ≅
      Over.post e.functor ⋙ Over.pullback (e.functor.map p) := by
  have sq₁ (X : Over B) :
      IsPullback (e.functor.map (pullback.fst X.hom p)) (e.functor.map (pullback.snd X.hom p))
        (e.functor.map X.hom) (e.functor.map p) :=
    (IsPullback.of_hasPullback X.hom p).map e.functor
  have sq₂ (X : Over B) :
      IsPullback (pullback.fst (e.functor.map X.hom) (e.functor.map p))
        (pullback.snd (e.functor.map X.hom) (e.functor.map p))
        (e.functor.map X.hom) (e.functor.map p) :=
    IsPullback.of_hasPullback (e.functor.map X.hom) (e.functor.map p)
  let eLeft (X : Over B) :
      ((Over.pullback p ⋙ Over.post e.functor).obj X).left ≅
        ((Over.post e.functor ⋙ Over.pullback (e.functor.map p)).obj X).left :=
    (sq₁ X).isoPullback
  refine NatIso.ofComponents
    (fun X ↦ Over.isoMk (eLeft X) (IsPullback.isoPullback_hom_snd (sq₁ X)))
    (fun {X Y} u ↦ Over.OverMorphism.ext ((sq₂ Y).hom_ext ?_ ?_))
  · have h₁ : (eLeft Y).hom ≫ pullback.fst (e.functor.map Y.hom) (e.functor.map p) =
        e.functor.map (pullback.fst Y.hom p) := IsPullback.isoPullback_hom_fst (sq₁ Y)
    have h₂ : (eLeft X).hom ≫ pullback.fst (e.functor.map X.hom) (e.functor.map p) =
        e.functor.map (pullback.fst X.hom p) := IsPullback.isoPullback_hom_fst (sq₁ X)
    have hu : (((Over.post e.functor ⋙ Over.pullback (e.functor.map p)).map u).left) ≫
        pullback.fst (e.functor.map Y.hom) (e.functor.map p) =
        pullback.fst (e.functor.map X.hom) (e.functor.map p) ≫ e.functor.map u.left :=
      pullback.lift_fst _ _ _
    change (e.functor.map (((Over.pullback p).map u).left) ≫ (eLeft Y).hom) ≫ _ =
      ((eLeft X).hom ≫ ((Over.post e.functor ⋙ Over.pullback (e.functor.map p)).map u).left) ≫ _
    rw [assoc, h₁, ← e.functor.map_comp,
      show ((Over.pullback p).map u).left ≫ _ = _ from pullback.lift_fst _ _ _,
      e.functor.map_comp, assoc, hu, ← assoc, h₂]
  · have h₁ : (eLeft Y).hom ≫ pullback.snd (e.functor.map Y.hom) (e.functor.map p) =
        e.functor.map (pullback.snd Y.hom p) := IsPullback.isoPullback_hom_snd (sq₁ Y)
    have h₂ : (eLeft X).hom ≫ pullback.snd (e.functor.map X.hom) (e.functor.map p) =
        e.functor.map (pullback.snd X.hom p) := IsPullback.isoPullback_hom_snd (sq₁ X)
    have hu : (((Over.post e.functor ⋙ Over.pullback (e.functor.map p)).map u).left) ≫
        pullback.snd (e.functor.map Y.hom) (e.functor.map p) =
        pullback.snd (e.functor.map X.hom) (e.functor.map p) :=
      pullback.lift_snd _ _ _
    change (e.functor.map (((Over.pullback p).map u).left) ≫ (eLeft Y).hom) ≫ _ =
      ((eLeft X).hom ≫ ((Over.post e.functor ⋙ Over.pullback (e.functor.map p)).map u).left) ≫ _
    rw [assoc, h₁, ← e.functor.map_comp,
      show ((Over.pullback p).map u).left ≫ _ = _ from pullback.lift_snd _ _ _,
      assoc, hu, h₂]

/-- General transport of monadic comparison along equivalences of categories: given adjunctions
`adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`, equivalences `eA : A₁ ≌ A₂` and `eB : B₁ ≌ B₂`, and a
natural isomorphism `α : R₁ ⋙ eA.functor ≅ eB.functor ⋙ R₂`, there is an equivalence of
Eilenberg--Moore categories commuting with `Monad.comparison` up to natural isomorphism. -/
private noncomputable def comparisonTransportEquiv
    {A₁ : Type u₁} [Category.{v₁} A₁] {B₁ : Type u₁} [Category.{v₁} B₁]
    {A₂ : Type u₂} [Category.{v₂} A₂] {B₂ : Type u₂} [Category.{v₂} B₂]
    {L₁ : A₁ ⥤ B₁} {R₁ : B₁ ⥤ A₁} (adj₁ : L₁ ⊣ R₁)
    {L₂ : A₂ ⥤ B₂} {R₂ : B₂ ⥤ A₂} (adj₂ : L₂ ⊣ R₂)
    (eA : A₁ ≌ A₂) (eB : B₁ ≌ B₂)
    (α : R₁ ⋙ eA.functor ≅ eB.functor ⋙ R₂) :
    Σ' (eAlg : adj₁.toMonad.Algebra ≌ adj₂.toMonad.Algebra),
      (Monad.comparison adj₁ ⋙ eAlg.functor ≅ eB.functor ⋙ Monad.comparison adj₂) := by
  let βInv (X : A₁) : L₂.obj (eA.functor.obj X) ⟶ eB.functor.obj (L₁.obj X) :=
    (adj₂.homEquiv (eA.functor.obj X) (eB.functor.obj (L₁.obj X))).symm
      (eA.functor.map (adj₁.unit.app X) ≫ α.hom.app (L₁.obj X))
  have hβInv_unit (X : A₁) :
      adj₂.unit.app (eA.functor.obj X) ≫ R₂.map (βInv X) =
        eA.functor.map (adj₁.unit.app X) ≫ α.hom.app (L₁.obj X) := by
    have h := (adj₂.homEquiv (eA.functor.obj X) (eB.functor.obj (L₁.obj X))).apply_symm_apply
      (eA.functor.map (adj₁.unit.app X) ≫ α.hom.app (L₁.obj X))
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have hβInv_nat {X Y : A₁} (f : X ⟶ Y) :
      L₂.map (eA.functor.map f) ≫ βInv Y = βInv X ≫ eB.functor.map (L₁.map f) := by
    apply (adj₂.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [βInv, Equiv.apply_symm_apply]
    have hα := α.hom.naturality (L₁.map f)
    have hu := adj₁.unit.naturality f
    dsimp at hα hu
    rw [assoc, ← hα, ← assoc, ← eA.functor.map_comp, hu, eA.functor.map_comp, assoc]
  have hβInv_counit (Y : B₁) :
      βInv (R₁.obj Y) ≫ eB.functor.map (adj₁.counit.app Y) =
        L₂.map (α.hom.app Y) ≫ adj₂.counit.app (eB.functor.obj Y) := by
    apply (adj₂.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hβInv_unit (R₁.obj Y)]
    dsimp only [Functor.comp_obj]
    rw [adj₂.right_triangle_components (eB.functor.obj Y), comp_id]
    have hα := α.hom.naturality (adj₁.counit.app Y)
    dsimp at hα
    rw [assoc, ← hα, ← assoc, ← eA.functor.map_comp, adj₁.right_triangle_components Y]
    change eA.functor.map (𝟙 (R₁.obj Y)) ≫ α.hom.app Y = α.hom.app Y
    rw [eA.functor.map_id, id_comp]
  let αInv (Z : B₂) : eA.inverse.obj (R₂.obj Z) ⟶ R₁.obj (eB.inverse.obj Z) :=
    eA.inverse.map (R₂.map (eB.counitIso.inv.app Z) ≫ α.inv.app (eB.inverse.obj Z)) ≫
      eA.unitIso.inv.app (R₁.obj (eB.inverse.obj Z))
  have hαInv_nat {Z₁ Z₂ : B₂} (g : Z₁ ⟶ Z₂) :
      eA.inverse.map (R₂.map g) ≫ αInv Z₂ = αInv Z₁ ≫ R₁.map (eB.inverse.map g) := by
    dsimp [αInv]
    have hc := eB.counitIso.inv.naturality g
    have hα := α.inv.naturality (eB.inverse.map g)
    have hu := eA.unitIso.inv.naturality (R₁.map (eB.inverse.map g))
    dsimp at hc hα hu
    rw [← assoc, ← eA.inverse.map_comp, ← assoc, ← R₂.map_comp, hc, R₂.map_comp, assoc, hα,
      ← assoc, eA.inverse.map_comp, assoc, hu, assoc]
  let γ (Y : A₂) : L₁.obj (eA.inverse.obj Y) ⟶ eB.inverse.obj (L₂.obj Y) :=
    (adj₁.homEquiv (eA.inverse.obj Y) (eB.inverse.obj (L₂.obj Y))).symm
      (eA.inverse.map (adj₂.unit.app Y) ≫ αInv (L₂.obj Y))
  have hγ_unit (Y : A₂) :
      adj₁.unit.app (eA.inverse.obj Y) ≫ R₁.map (γ Y) =
        eA.inverse.map (adj₂.unit.app Y) ≫ αInv (L₂.obj Y) := by
    have h := (adj₁.homEquiv (eA.inverse.obj Y) (eB.inverse.obj (L₂.obj Y))).apply_symm_apply
      (eA.inverse.map (adj₂.unit.app Y) ≫ αInv (L₂.obj Y))
    rw [Adjunction.homEquiv_unit] at h
    exact h
  let βHom (X : A₁) : eB.functor.obj (L₁.obj X) ⟶ L₂.obj (eA.functor.obj X) :=
    eB.functor.map (L₁.map (eA.unitIso.hom.app X) ≫ γ (eA.functor.obj X)) ≫
      eB.counitIso.hom.app (L₂.obj (eA.functor.obj X))
  have hA_unit_eq (U : A₁) :
      eA.functor.map (eA.unitIso.hom.app U) = eA.counitIso.inv.app (eA.functor.obj U) := by
    have htri : eA.functor.map (eA.unitIso.hom.app U) ≫ eA.counitIso.hom.app (eA.functor.obj U) =
        𝟙 (eA.functor.obj U) := eA.functor_unit_comp U
    rw [← cancel_mono (eA.counitIso.hom.app (eA.functor.obj U)), htri, Iso.inv_hom_id_app]
    rfl
  have hA_tri (U : A₁) :
      eA.counitIso.inv.app (eA.functor.obj U) ≫ eA.functor.map (eA.unitIso.inv.app U) =
        𝟙 (eA.functor.obj U) := by
    rw [← hA_unit_eq U, ← eA.functor.map_comp, Iso.hom_inv_id_app, eA.functor.map_id]
    rfl
  have hB_counit_inv (W : B₁) :
      eB.counitIso.inv.app (eB.functor.obj W) = eB.functor.map (eB.unitIso.hom.app W) := by
    have htri : eB.functor.map (eB.unitIso.hom.app W) ≫ eB.counitIso.hom.app (eB.functor.obj W) =
        𝟙 (eB.functor.obj W) := eB.functor_unit_comp W
    rw [← cancel_mono (eB.counitIso.hom.app (eB.functor.obj W)), Iso.inv_hom_id_app, htri]
    rfl
  have hβ_inv_hom (X : A₁) : βInv X ≫ βHom X = 𝟙 (L₂.obj (eA.functor.obj X)) := by
    apply (adj₂.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      R₂.map_id, hβInv_unit X]
    change (eA.functor.map (adj₁.unit.app X) ≫ α.hom.app (L₁.obj X)) ≫ R₂.map (βHom X) =
      adj₂.unit.app (eA.functor.obj X) ≫ 𝟙 _
    rw [comp_id]
    have hα₁ := α.hom.naturality (L₁.map (eA.unitIso.hom.app X) ≫ γ (eA.functor.obj X))
    have hu₁ := adj₁.unit.naturality (eA.unitIso.hom.app X)
    have hc₁ := eA.counitIso.inv.naturality (adj₂.unit.app (eA.functor.obj X))
    dsimp [βHom] at hα₁ hu₁ hc₁ ⊢
    rw [R₂.map_comp, assoc, ← assoc (α.hom.app _), ← hα₁, assoc, ← assoc (eA.functor.map _),
      ← eA.functor.map_comp, R₁.map_comp, ← assoc (adj₁.unit.app X), ← hu₁, assoc,
      hγ_unit (eA.functor.obj X), eA.functor.map_comp, eA.functor.map_comp, assoc, hA_unit_eq X,
      assoc, ← assoc (eA.counitIso.inv.app (eA.functor.obj X)), ← hc₁, assoc]
    have hCancel (Z : B₂) :
        eA.counitIso.inv.app (R₂.obj Z) ≫ eA.functor.map (αInv Z) ≫
          α.hom.app (eB.inverse.obj Z) ≫ R₂.map (eB.counitIso.hom.app Z) = 𝟙 (R₂.obj Z) := by
      dsimp [αInv]
      have hcn := eA.counitIso.inv.naturality
        (R₂.map (eB.counitIso.inv.app Z) ≫ α.inv.app (eB.inverse.obj Z))
      dsimp at hcn
      rw [eA.functor.map_comp, assoc, ← assoc (eA.counitIso.inv.app (R₂.obj Z)), ← hcn, assoc,
        ← assoc (eA.counitIso.inv.app _), hA_tri,
        show 𝟙 (eA.functor.obj (R₁.obj (eB.inverse.obj Z))) ≫
            (α.hom.app (eB.inverse.obj Z) ≫ R₂.map (eB.counitIso.hom.app Z)) =
            α.hom.app (eB.inverse.obj Z) ≫ R₂.map (eB.counitIso.hom.app Z) from id_comp _,
        assoc, ← assoc (α.inv.app _), Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj]
      rw [id_comp, ← R₂.map_comp, Iso.inv_hom_id_app]
      exact R₂.map_id Z
    rw [hCancel, comp_id]
  have hβ_hom_inv (X : A₁) : βHom X ≫ βInv X = 𝟙 (eB.functor.obj (L₁.obj X)) := by
    apply eB.inverse.map_injective
    rw [eB.inverse.map_id, ← cancel_epi (eB.unitIso.hom.app (L₁.obj X))]
    change eB.unitIso.hom.app (L₁.obj X) ≫ eB.inverse.map (βHom X ≫ βInv X) =
      eB.unitIso.hom.app (L₁.obj X) ≫ 𝟙 _
    rw [comp_id]
    have hLeft : eB.unitIso.hom.app (L₁.obj X) ≫ eB.inverse.map (βHom X) =
        L₁.map (eA.unitIso.hom.app X) ≫ γ (eA.functor.obj X) := by
      dsimp [βHom]
      have hbu := eB.unit.naturality (L₁.map (eA.unitIso.hom.app X) ≫ γ (eA.functor.obj X))
      have hbt : eB.unitIso.hom.app (eB.inverse.obj (L₂.obj (eA.functor.obj X))) ≫
          eB.inverse.map (eB.counitIso.hom.app (L₂.obj (eA.functor.obj X))) = 𝟙 _ :=
        eB.unit_inverse_comp (L₂.obj (eA.functor.obj X))
      dsimp at hbu hbt
      rw [eB.inverse.map_comp, ← assoc, ← hbu, assoc, hbt, comp_id]
    rw [eB.inverse.map_comp, ← assoc, hLeft]
    apply (adj₁.homEquiv _ _).injective
    rw [assoc, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hau := eA.unitIso.hom.naturality (adj₁.unit.app X)
    dsimp at hau
    dsimp only [Functor.comp_obj]
    rw [assoc, ← assoc (adj₁.unit.app (eA.inverse.obj (eA.functor.obj X))),
      hγ_unit (eA.functor.obj X), assoc, ← hαInv_nat (βInv X),
      ← assoc (eA.inverse.map (adj₂.unit.app (eA.functor.obj X))),
      ← eA.inverse.map_comp, hβInv_unit X, eA.inverse.map_comp, assoc,
      ← assoc (eA.unitIso.hom.app X), ← hau, assoc]
    have hCancelB (W : B₁) :
        eA.unitIso.hom.app (R₁.obj W) ≫ eA.inverse.map (α.hom.app W) ≫ αInv (eB.functor.obj W) =
          R₁.map (eB.unitIso.hom.app W) := by
      dsimp [αInv]
      have hαb := α.hom.naturality (eB.unitIso.hom.app W)
      have haub := eA.unitIso.hom.naturality (R₁.map (eB.unitIso.hom.app W))
      dsimp at hαb haub
      rw [hB_counit_inv W, ← assoc (eA.inverse.map (α.hom.app W)), ← eA.inverse.map_comp,
        ← assoc (α.hom.app W), ← hαb, assoc, Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      rw [comp_id, ← assoc, ← haub, assoc, Iso.hom_inv_id_app]
      exact comp_id _
    rw [hCancelB (L₁.obj X)]
  let β : L₁ ⋙ eB.functor ≅ eA.functor ⋙ L₂ :=
    NatIso.ofComponents
      (fun X ↦ ⟨βHom X, βInv X, hβ_hom_inv X, hβ_inv_hom X⟩)
      (fun {X Y} f ↦ by
        change eB.functor.map (L₁.map f) ≫ βHom Y = βHom X ≫ L₂.map (eA.functor.map f)
        calc eB.functor.map (L₁.map f) ≫ βHom Y
            = (βHom X ≫ βInv X) ≫ eB.functor.map (L₁.map f) ≫ βHom Y := by
              rw [hβ_hom_inv, id_comp]
          _ = βHom X ≫ (βInv X ≫ eB.functor.map (L₁.map f)) ≫ βHom Y := by simp only [assoc]
          _ = βHom X ≫ (L₂.map (eA.functor.map f) ≫ βInv Y) ≫ βHom Y := by rw [hβInv_nat]
          _ = βHom X ≫ L₂.map (eA.functor.map f) := by
            rw [assoc (L₂.map (eA.functor.map f)), hβ_inv_hom Y, comp_id])
  let eM : (adj₁.toMonad.toFunctor) ⋙ eA.functor ≅ eA.functor ⋙ adj₂.toMonad.toFunctor :=
    NatIso.ofComponents
      (fun X ↦ α.app (L₁.obj X) ≪≫ R₂.mapIso (β.app X))
      (fun {X Y} f ↦ by
        dsimp [Adjunction.toMonad]
        have hα := α.hom.naturality (L₁.map f)
        have hβ := β.hom.naturality f
        dsimp at hα hβ
        rw [← assoc, hα, assoc, ← R₂.map_comp, hβ, R₂.map_comp, ← assoc])
  have hβ_counit (Y : B₁) :
      β.hom.app (R₁.obj Y) ≫ L₂.map (α.hom.app Y) ≫ adj₂.counit.app (eB.functor.obj Y) =
        eB.functor.map (adj₁.counit.app Y) := by
    dsimp [β]
    rw [← hβInv_counit Y, ← assoc, hβ_hom_inv (R₁.obj Y), id_comp]
  have hM_η (X : A₁) :
      eA.functor.map (adj₁.toMonad.η.app X) ≫ eM.hom.app X =
        adj₂.toMonad.η.app (eA.functor.obj X) := by
    change eA.functor.map (adj₁.unit.app X) ≫ (α.hom.app (L₁.obj X) ≫ R₂.map (βHom X)) =
      adj₂.unit.app (eA.functor.obj X)
    rw [← assoc, ← hβInv_unit X, assoc, ← R₂.map_comp, hβ_inv_hom X, R₂.map_id]
    exact comp_id _
  have hM_μ (X : A₁) :
      eM.hom.app (adj₁.toMonad.obj X) ≫ adj₂.toMonad.map (eM.hom.app X) ≫
        adj₂.toMonad.μ.app (eA.functor.obj X) =
        eA.functor.map (adj₁.toMonad.μ.app X) ≫ eM.hom.app X := by
    change (α.hom.app (L₁.obj (R₁.obj (L₁.obj X))) ≫ R₂.map (β.hom.app (R₁.obj (L₁.obj X)))) ≫
        R₂.map (L₂.map (α.hom.app (L₁.obj X) ≫ R₂.map (β.hom.app X))) ≫
        R₂.map (adj₂.counit.app (L₂.obj (eA.functor.obj X))) =
      eA.functor.map (R₁.map (adj₁.counit.app (L₁.obj X))) ≫
        α.hom.app (L₁.obj X) ≫ R₂.map (β.hom.app X)
    have h1 := α.hom.naturality (adj₁.counit.app (L₁.obj X))
    have hc := adj₂.counit.naturality (β.hom.app X)
    dsimp at h1 hc
    rw [assoc, L₂.map_comp, R₂.map_comp, assoc, ← R₂.map_comp, ← R₂.map_comp, ← R₂.map_comp,
      hc, ← assoc (L₂.map _), ← assoc (β.hom.app _), hβ_counit (L₁.obj X), R₂.map_comp,
      ← assoc, ← h1, assoc]
  let F_alg : adj₁.toMonad.Algebra ⥤ adj₂.toMonad.Algebra :=
    { obj := fun A ↦
        { A := eA.functor.obj A.A
          a := eM.inv.app A.A ≫ eA.functor.map A.a
          unit := by
            rw [← hM_η A.A, assoc, ← assoc (eM.hom.app A.A), eM.hom_inv_id_app, id_comp,
              ← eA.functor.map_comp, A.unit]
            exact eA.functor.map_id A.A
          assoc := by
            have hinv :
                eM.inv.app (adj₁.toMonad.obj A.A) ≫ eA.functor.map (adj₁.toMonad.μ.app A.A) =
                adj₂.toMonad.map (eM.hom.app A.A) ≫ adj₂.toMonad.μ.app (eA.functor.obj A.A) ≫
                  eM.inv.app A.A := by
              rw [← cancel_epi (eM.hom.app (adj₁.toMonad.obj A.A)), ← assoc, eM.hom_inv_id_app,
                id_comp, ← assoc (adj₂.toMonad.map (eM.hom.app A.A)),
                ← assoc (eM.hom.app (adj₁.toMonad.obj A.A)), hM_μ A.A, assoc,
                eM.hom_inv_id_app]
              exact (comp_id _).symm
            have hnat : adj₂.toMonad.map (eM.inv.app A.A) ≫ adj₂.toMonad.map (eM.hom.app A.A) =
                𝟙 _ := by
              rw [← adj₂.toMonad.map_comp, eM.inv_hom_id_app, adj₂.toMonad.map_id]
            have hMnat := eM.inv.naturality A.a
            dsimp at hMnat
            symm
            calc adj₂.toMonad.map (eM.inv.app A.A ≫ eA.functor.map A.a) ≫
                    (eM.inv.app A.A ≫ eA.functor.map A.a)
                = adj₂.toMonad.map (eM.inv.app A.A) ≫
                    (adj₂.toMonad.map (eA.functor.map A.a) ≫ eM.inv.app A.A) ≫
                    eA.functor.map A.a := by
                  rw [adj₂.toMonad.map_comp, assoc, assoc]
              _ = adj₂.toMonad.map (eM.inv.app A.A) ≫
                    (eM.inv.app (adj₁.toMonad.obj A.A) ≫ eA.functor.map (adj₁.toMonad.map A.a)) ≫
                    eA.functor.map A.a := by rw [hMnat]
              _ = adj₂.toMonad.map (eM.inv.app A.A) ≫
                    (eM.inv.app (adj₁.toMonad.obj A.A) ≫ eA.functor.map (adj₁.toMonad.μ.app A.A)) ≫
                    eA.functor.map A.a := by
                  rw [assoc, assoc, ← eA.functor.map_comp, ← A.assoc, eA.functor.map_comp]
              _ = adj₂.toMonad.map (eM.inv.app A.A) ≫
                    (adj₂.toMonad.map (eM.hom.app A.A) ≫ adj₂.toMonad.μ.app (eA.functor.obj A.A) ≫
                      eM.inv.app A.A) ≫ eA.functor.map A.a := by rw [hinv]
              _ = adj₂.toMonad.μ.app (eA.functor.obj A.A) ≫ eM.inv.app A.A ≫
                    eA.functor.map A.a := by rw [← assoc, ← assoc, hnat, id_comp, assoc] }
      map := fun u ↦
        { f := eA.functor.map u.f
          h := by
            dsimp
            have hnat := eM.inv.naturality u.f
            dsimp at hnat
            rw [← assoc, hnat, assoc, assoc, ← eA.functor.map_comp, u.h, eA.functor.map_comp] } }
  have hFull : F_alg.Full :=
    { map_surjective := fun {A₁ A₂} g ↦ by
        refine ⟨⟨eA.functor.preimage g.f, eA.functor.map_injective ?_⟩, ?_⟩
        · have hg := g.h
          dsimp [F_alg] at hg
          rw [eA.functor.map_comp, eA.functor.map_comp, eA.functor.map_preimage]
          have hnat := eM.inv.naturality (eA.functor.preimage g.f)
          dsimp at hnat
          rw [eA.functor.map_preimage] at hnat
          rw [← cancel_epi (eM.inv.app A₁.A), ← assoc, ← hnat, assoc, hg, assoc]
        · ext; exact eA.functor.map_preimage g.f }
  have hFaith : F_alg.Faithful :=
    { map_injective := fun h ↦ by
        ext; exact eA.functor.map_injective (congrArg Monad.Algebra.Hom.f h) }
  have hEss : F_alg.EssSurj :=
    { mem_essImage := fun B_alg ↦ by
        let X₀ := eA.inverse.obj B_alg.A
        let iX : eA.functor.obj X₀ ≅ B_alg.A := eA.counitIso.app B_alg.A
        let a₀ : adj₁.toMonad.obj X₀ ⟶ X₀ :=
          eA.functor.preimage (eM.hom.app X₀ ≫ adj₂.toMonad.map iX.hom ≫ B_alg.a ≫ iX.inv)
        have ha₀ : eA.functor.map a₀ =
            eM.hom.app X₀ ≫ adj₂.toMonad.map iX.hom ≫ B_alg.a ≫ iX.inv :=
          eA.functor.map_preimage _
        let A₀ : adj₁.toMonad.Algebra :=
          { A := X₀
            a := a₀
            unit := eA.functor.map_injective (by
              rw [eA.functor.map_comp, ha₀, ← assoc, hM_η X₀,
                ← assoc, ← adj₂.toMonad.η.naturality iX.hom, assoc,
                ← assoc (adj₂.toMonad.η.app B_alg.A), B_alg.unit]
              simp [iX.hom_inv_id])
            assoc := eA.functor.map_injective (by
              have hMnat := eM.hom.naturality a₀
              have hμnat := adj₂.toMonad.μ.naturality iX.hom
              dsimp at hMnat hμnat
              symm
              calc eA.functor.map (adj₁.toMonad.map a₀ ≫ a₀)
                  = (eA.functor.map (adj₁.toMonad.map a₀) ≫ eM.hom.app X₀) ≫
                      adj₂.toMonad.map iX.hom ≫ B_alg.a ≫ iX.inv := by
                    rw [eA.functor.map_comp, ha₀, assoc]
                _ = eM.hom.app (adj₁.toMonad.obj X₀) ≫
                      adj₂.toMonad.map (eM.hom.app X₀ ≫ adj₂.toMonad.map iX.hom ≫
                        B_alg.a ≫ iX.inv) ≫ adj₂.toMonad.map iX.hom ≫ B_alg.a ≫ iX.inv := by
                    rw [hMnat, ha₀, assoc]
                _ = eM.hom.app (adj₁.toMonad.obj X₀) ≫ adj₂.toMonad.map (eM.hom.app X₀) ≫
                      adj₂.toMonad.map (adj₂.toMonad.map iX.hom) ≫
                      adj₂.toMonad.map B_alg.a ≫ B_alg.a ≫ iX.inv := by
                    rw [adj₂.toMonad.map_comp, adj₂.toMonad.map_comp, adj₂.toMonad.map_comp,
                      assoc, assoc, assoc, ← assoc (adj₂.toMonad.map iX.inv),
                      ← adj₂.toMonad.map_comp, iX.inv_hom_id, adj₂.toMonad.map_id, id_comp]
                _ = eM.hom.app (adj₁.toMonad.obj X₀) ≫ adj₂.toMonad.map (eM.hom.app X₀) ≫
                      (adj₂.toMonad.map (adj₂.toMonad.map iX.hom) ≫ adj₂.toMonad.μ.app B_alg.A) ≫
                      B_alg.a ≫ iX.inv := by
                    rw [← assoc (adj₂.toMonad.map B_alg.a), ← B_alg.assoc, assoc, assoc]
                _ = (eM.hom.app (adj₁.toMonad.obj X₀) ≫ adj₂.toMonad.map (eM.hom.app X₀) ≫
                      adj₂.toMonad.μ.app (eA.functor.obj X₀)) ≫
                      adj₂.toMonad.map iX.hom ≫ B_alg.a ≫ iX.inv := by
                    rw [hμnat, assoc, assoc, assoc]
                _ = eA.functor.map (adj₁.toMonad.μ.app X₀ ≫ a₀) := by
                    rw [hM_μ X₀, assoc, ← ha₀, eA.functor.map_comp]) }
        refine ⟨A₀, ⟨Monad.Algebra.isoMk iX ?_⟩⟩
        dsimp [F_alg, A₀]
        rw [ha₀, ← assoc, ← assoc, eM.inv_hom_id_app]
        dsimp only [Functor.comp_obj]
        rw [id_comp, assoc, assoc, iX.inv_hom_id, comp_id] }
  have : F_alg.IsEquivalence := ⟨hFaith, hFull, hEss⟩
  let eAlg := F_alg.asEquivalence
  refine ⟨eAlg, NatIso.ofComponents
    (fun Y ↦ Monad.Algebra.isoMk (α.app Y) (by
      change adj₂.toMonad.map (α.hom.app Y) ≫ R₂.map (adj₂.counit.app (eB.functor.obj Y)) =
        (eM.inv.app (R₁.obj Y) ≫ eA.functor.map (R₁.map (adj₁.counit.app Y))) ≫ α.hom.app Y
      rw [← cancel_epi (eM.hom.app (R₁.obj Y)), ← assoc, ← assoc, eM.hom_inv_id_app, id_comp]
      change (α.hom.app (L₁.obj (R₁.obj Y)) ≫ R₂.map (β.hom.app (R₁.obj Y))) ≫
          R₂.map (L₂.map (α.hom.app Y)) ≫ R₂.map (adj₂.counit.app (eB.functor.obj Y)) =
        eA.functor.map (R₁.map (adj₁.counit.app Y)) ≫ α.hom.app Y
      have hα := α.hom.naturality (adj₁.counit.app Y)
      dsimp at hα
      rw [assoc, ← R₂.map_comp, ← R₂.map_comp, hβ_counit Y, ← hα]))
    (fun u ↦ by
      ext
      dsimp [eAlg, F_alg, Monad.comparison]
      exact α.hom.naturality u)⟩

/-- Descent morphisms are preserved and reflected by any equivalence between categories with
pullbacks. -/
theorem isDescent_map_iff_of_equivalence (e : C ≌ D) [HasPullbacks C] [HasPullbacks D]
    {E B : C} (p : E ⟶ B) :
    IsDescent (e.functor.map p) ↔ IsDescent p := by
  let eE := Over.postEquiv E e
  let eB := Over.postEquiv B e
  obtain ⟨eAlg, hComm⟩ := comparisonTransportEquiv
    (Over.mapPullbackAdj p) (Over.mapPullbackAdj (e.functor.map p))
    eE eB (overPullbackEquivIso e p)
  constructor
  · rintro ⟨hFull, hFaith⟩
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).Full :=
      inferInstance
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).Faithful :=
      inferInstance
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Full :=
      Functor.Full.of_iso hComm.symm
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Faithful :=
      Functor.Faithful.of_iso hComm.symm
    exact ⟨Functor.Full.of_comp_faithful (Monad.comparison (Over.mapPullbackAdj p)) eAlg.functor,
      Functor.Faithful.of_comp _ eAlg.functor⟩
  · rintro ⟨hFull, hFaith⟩
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Full := inferInstance
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Faithful := inferInstance
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).Full :=
      Functor.Full.of_iso hComm
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).Faithful :=
      Functor.Faithful.of_iso hComm
    let hIdIso :
        eB.inverse ⋙ eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p)) ≅
          Monad.comparison (Over.mapPullbackAdj (e.functor.map p)) :=
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight eB.counitIso _ ≪≫ Functor.leftUnitor _
    exact ⟨Functor.Full.of_iso hIdIso, Functor.Faithful.of_iso hIdIso⟩

/-- Effective descent morphisms are preserved and reflected by any equivalence between categories
with pullbacks. -/
theorem isEffectiveDescent_map_iff_of_equivalence (e : C ≌ D) [HasPullbacks C] [HasPullbacks D]
    {E B : C} (p : E ⟶ B) :
    IsEffectiveDescent (e.functor.map p) ↔ IsEffectiveDescent p := by
  let eE := Over.postEquiv E e
  let eB := Over.postEquiv B e
  obtain ⟨eAlg, hComm⟩ := comparisonTransportEquiv
    (Over.mapPullbackAdj p) (Over.mapPullbackAdj (e.functor.map p))
    eE eB (overPullbackEquivIso e p)
  rw [isEffectiveDescent_iff_isEquivalence_comparison,
    isEffectiveDescent_iff_isEquivalence_comparison]
  constructor
  · intro hD
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).IsEquivalence :=
      Functor.isEquivalence_of_iso hComm.symm
    exact Functor.isEquivalence_of_comp_right (Monad.comparison (Over.mapPullbackAdj p))
      eAlg.functor
  · intro hC
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    have : (eB.functor ⋙ Monad.comparison (Over.mapPullbackAdj (e.functor.map p))).IsEquivalence :=
      Functor.isEquivalence_of_iso hComm
    exact Functor.isEquivalence_of_comp_left eB.functor
      (Monad.comparison (Over.mapPullbackAdj (e.functor.map p)))

end EquivalenceInvariance

section ProductCategories

universe w v u
variable {I : Type w} {C : I → Type u}

private def piUpdateObj [DecidableEq I] (X : ∀ j, C j) (i : I) (Z : C i) : ∀ j, C j :=
  fun j ↦ if h : j = i then h ▸ Z else X j

private lemma piUpdateObj_self [DecidableEq I] (X : ∀ j, C j) (i : I) (Z : C i) :
    piUpdateObj X i Z i = Z := by
  simp [piUpdateObj]

private lemma piUpdateObj_ne [DecidableEq I] (X : ∀ j, C j) {i j : I} (Z : C i) (h : j ≠ i) :
    piUpdateObj X i Z j = X j := by
  simp [piUpdateObj, h]

variable [∀ i, Category.{v} (C i)]

private def piUpdateLeft [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {Z : C i} (g : Z ⟶ Y i) : piUpdateObj X i Z ⟶ Y := fun j ↦ by
  by_cases h : j = i
  · subst h
    exact eqToHom (piUpdateObj_self X j Z) ≫ g
  · exact eqToHom (piUpdateObj_ne X Z h) ≫ f j

private lemma piUpdateLeft_self [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {Z : C i} (g : Z ⟶ Y i) :
    piUpdateLeft f i g i = eqToHom (piUpdateObj_self X i Z) ≫ g := by
  simp [piUpdateLeft]

private lemma piUpdateLeft_ne [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) {i j : I}
    {Z : C i} (g : Z ⟶ Y i) (h : j ≠ i) :
    piUpdateLeft f i g j = eqToHom (piUpdateObj_ne X Z h) ≫ f j := by
  simp [piUpdateLeft, h]

private def piUpdateRight [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {W : C i} (g : X i ⟶ W) : X ⟶ piUpdateObj Y i W := fun j ↦ by
  by_cases h : j = i
  · subst h
    exact g ≫ eqToHom (piUpdateObj_self Y j W).symm
  · exact f j ≫ eqToHom (piUpdateObj_ne Y W h).symm

private lemma piUpdateRight_self [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {W : C i} (g : X i ⟶ W) :
    piUpdateRight f i g i = g ≫ eqToHom (piUpdateObj_self Y i W).symm := by
  simp [piUpdateRight]

private lemma piUpdateRight_ne [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) {i j : I}
    {W : C i} (g : X i ⟶ W) (h : j ≠ i) :
    piUpdateRight f i g j = f j ≫ eqToHom (piUpdateObj_ne Y W h).symm := by
  simp [piUpdateRight, h]

private def piUpdateBoth [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {Z W : C i} (g : Z ⟶ W) : piUpdateObj X i Z ⟶ piUpdateObj Y i W := fun j ↦ by
  by_cases h : j = i
  · subst h
    exact eqToHom (piUpdateObj_self X j Z) ≫ g ≫ eqToHom (piUpdateObj_self Y j W).symm
  · exact eqToHom (piUpdateObj_ne X Z h) ≫ f j ≫ eqToHom (piUpdateObj_ne Y W h).symm

private lemma piUpdateBoth_self [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {Z W : C i} (g : Z ⟶ W) :
    piUpdateBoth f i g i =
      eqToHom (piUpdateObj_self X i Z) ≫ g ≫ eqToHom (piUpdateObj_self Y i W).symm := by
  simp [piUpdateBoth]

private lemma piUpdateBoth_ne [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) {i j : I}
    {Z W : C i} (g : Z ⟶ W) (h : j ≠ i) :
    piUpdateBoth f i g j =
      eqToHom (piUpdateObj_ne X Z h) ≫ f j ≫ eqToHom (piUpdateObj_ne Y W h).symm := by
  simp [piUpdateBoth, h]

/-- Componentwise construction of pullbacks in an indexed product category `∀ i, C i`. -/
theorem Pi.hasPullbacksOfComponentwise [∀ i, HasPullbacks (C i)] :
    HasPullbacks (∀ i, C i) := by
  have : ∀ {X Y Z : ∀ i, C i} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    let cone : PullbackCone f g :=
      PullbackCone.mk
        (W := fun i ↦ pullback (f i) (g i))
        (fun i ↦ pullback.fst (f i) (g i))
        (fun i ↦ pullback.snd (f i) (g i))
        (funext fun i ↦ pullback.condition)
    exact ⟨⟨cone, PullbackCone.IsLimit.mk cone.condition
      (fun s i ↦ pullback.lift (s.fst i) (s.snd i) (congrFun s.condition i))
      (fun s ↦ funext fun i ↦ pullback.lift_fst _ _ _)
      (fun s ↦ funext fun i ↦ pullback.lift_snd _ _ _)
      (fun s m h₁ h₂ ↦ funext fun i ↦ pullback.hom_ext
        ((congrFun h₁ i).trans (pullback.lift_fst _ _ _).symm)
        ((congrFun h₂ i).trans (pullback.lift_snd _ _ _).symm))⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

/-- A square in `∀ i, C i` is a pullback if and only if every component square is a pullback. -/
theorem Pi.isPullback_iff {P X Y Z : ∀ i, C i} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} :
    IsPullback fst snd f g ↔ ∀ i, IsPullback (fst i) (snd i) (f i) (g i) := by
  classical
  constructor
  · intro h i
    have mkCond (s : PullbackCone (f i) (g i)) :
        piUpdateLeft fst i s.fst ≫ f = piUpdateLeft snd i s.snd ≫ g := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj
        change piUpdateLeft fst j s.fst j ≫ f j = piUpdateLeft snd j s.snd j ≫ g j
        rw [piUpdateLeft_self, piUpdateLeft_self, assoc, assoc, s.condition]
      · have hwj : fst j ≫ f j = snd j ≫ g j := congrFun h.w j
        change piUpdateLeft fst i s.fst j ≫ f j = piUpdateLeft snd i s.snd j ≫ g j
        rw [piUpdateLeft_ne _ _ hj, piUpdateLeft_ne _ _ hj, assoc, assoc, hwj]
    refine ⟨⟨congrFun h.w i⟩, ⟨PullbackCone.IsLimit.mk (congrFun h.w i)
      (fun s ↦ eqToHom (piUpdateObj_self P i s.pt).symm ≫
        h.lift (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s) i)
      (fun s ↦ by
        have h1 : h.lift (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s) i ≫
            fst i = piUpdateLeft fst i s.fst i :=
          congrFun (h.lift_fst (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s)) i
        change (eqToHom (piUpdateObj_self P i s.pt).symm ≫ _) ≫ fst i = s.fst
        rw [assoc, h1, piUpdateLeft_self, ← assoc, eqToHom_trans, eqToHom_refl, id_comp])
      (fun s ↦ by
        have h2 : h.lift (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s) i ≫
            snd i = piUpdateLeft snd i s.snd i :=
          congrFun (h.lift_snd (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s)) i
        change (eqToHom (piUpdateObj_self P i s.pt).symm ≫ _) ≫ snd i = s.snd
        rw [assoc, h2, piUpdateLeft_self, ← assoc, eqToHom_trans, eqToHom_refl, id_comp])
      (fun s m hm₁ hm₂ ↦ by
        let m' : piUpdateObj P i s.pt ⟶ P := piUpdateLeft (𝟙 P) i m
        have hm' : m' = h.lift (piUpdateLeft fst i s.fst) (piUpdateLeft snd i s.snd) (mkCond s) :=
          h.hom_ext
            (by
              rw [h.lift_fst]
              exact funext fun j ↦ by
                by_cases hj : j = i
                · subst hj
                  change piUpdateLeft (𝟙 P) j m j ≫ fst j = piUpdateLeft fst j s.fst j
                  rw [piUpdateLeft_self, piUpdateLeft_self, assoc, hm₁]
                · change piUpdateLeft (𝟙 P) i m j ≫ fst j = piUpdateLeft fst i s.fst j
                  rw [piUpdateLeft_ne _ _ hj, piUpdateLeft_ne _ _ hj, assoc]
                  exact congrArg (eqToHom _ ≫ ·) (id_comp (fst j)))
            (by
              rw [h.lift_snd]
              exact funext fun j ↦ by
                by_cases hj : j = i
                · subst hj
                  change piUpdateLeft (𝟙 P) j m j ≫ snd j = piUpdateLeft snd j s.snd j
                  rw [piUpdateLeft_self, piUpdateLeft_self, assoc, hm₂]
                · change piUpdateLeft (𝟙 P) i m j ≫ snd j = piUpdateLeft snd i s.snd j
                  rw [piUpdateLeft_ne _ _ hj, piUpdateLeft_ne _ _ hj, assoc]
                  exact congrArg (eqToHom _ ≫ ·) (id_comp (snd j)))
        have hi := congrFun hm' i
        dsimp [m'] at hi
        rw [piUpdateLeft_self] at hi
        rw [← hi, ← assoc, eqToHom_trans, eqToHom_refl, id_comp])⟩⟩
  · intro h
    have hw : fst ≫ f = snd ≫ g := funext fun i ↦ (h i).w
    exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s i ↦ (h i).lift (s.fst i) (s.snd i) (congrFun s.condition i))
      (fun s ↦ funext fun i ↦ (h i).lift_fst _ _ _)
      (fun s ↦ funext fun i ↦ (h i).lift_snd _ _ _)
      (fun s m h₁ h₂ ↦ funext fun i ↦ (h i).hom_ext
        ((congrFun h₁ i).trans ((h i).lift_fst _ _ _).symm)
        ((congrFun h₂ i).trans ((h i).lift_snd _ _ _).symm))⟩⟩

/-- A morphism in an indexed product category `∀ i, C i` is a regular epimorphism if and only if
every component morphism `p i` is a regular epimorphism. -/
theorem Pi.isRegularEpi_iff {E B : ∀ i, C i} (p : E ⟶ B) :
    IsRegularEpi p ↔ ∀ i, IsRegularEpi (p i) := by
  classical
  constructor
  · intro hp i
    let r := IsRegularEpi.getStruct p
    have mkCond (s : Cofork (r.left i) (r.right i)) :
        r.left ≫ piUpdateRight p i s.π = r.right ≫ piUpdateRight p i s.π := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have hs : r.left j ≫ s.π = r.right j ≫ s.π := s.condition
        change r.left j ≫ piUpdateRight p j s.π j = r.right j ≫ piUpdateRight p j s.π j
        rw [piUpdateRight_self, ← assoc, ← assoc, hs]
      · have hrj : r.left j ≫ p j = r.right j ≫ p j := congrFun r.w j
        change r.left j ≫ piUpdateRight p i s.π j = r.right j ≫ piUpdateRight p i s.π j
        rw [piUpdateRight_ne _ _ hj, ← assoc, ← assoc, hrj]
    refine ⟨⟨{
      W := r.W i
      left := r.left i
      right := r.right i
      w := congrFun r.w i
      isColimit := Cofork.IsColimit.mk _
        (fun s ↦ Cofork.IsColimit.desc r.isColimit (piUpdateRight p i s.π) (mkCond s) i ≫
          eqToHom (piUpdateObj_self B i s.pt))
        (fun s ↦ by
          have hfac : p ≫ Cofork.IsColimit.desc r.isColimit (piUpdateRight p i s.π) (mkCond s) =
              piUpdateRight p i s.π := Cofork.IsColimit.π_desc r.isColimit
          have hi : p i ≫ Cofork.IsColimit.desc r.isColimit (piUpdateRight p i s.π) (mkCond s) i =
              piUpdateRight p i s.π i := congrFun hfac i
          change p i ≫ _ ≫ eqToHom (piUpdateObj_self B i s.pt) = s.π
          rw [← assoc, hi, piUpdateRight_self, assoc, eqToHom_trans, eqToHom_refl, comp_id])
        (fun s m hm ↦ by
          let m' : B ⟶ piUpdateObj B i s.pt := piUpdateRight (𝟙 B) i m
          have hm' : m' = Cofork.IsColimit.desc r.isColimit (piUpdateRight p i s.π) (mkCond s) :=
            Cofork.IsColimit.hom_ext r.isColimit (by
              have hfac : (Cofork.ofπ p r.w).π ≫
                  Cofork.IsColimit.desc r.isColimit (piUpdateRight p i s.π) (mkCond s) =
                  piUpdateRight p i s.π := Cofork.IsColimit.π_desc r.isColimit
              rw [hfac]
              exact funext fun j ↦ by
                by_cases hj : j = i
                · subst hj
                  change p j ≫ piUpdateRight (𝟙 B) j m j = piUpdateRight p j s.π j
                  rw [piUpdateRight_self, piUpdateRight_self, ← assoc]
                  exact congrArg (· ≫ _) hm
                · change p j ≫ piUpdateRight (𝟙 B) i m j = piUpdateRight p i s.π j
                  rw [piUpdateRight_ne _ _ hj, piUpdateRight_ne _ _ hj, ← assoc]
                  exact congrArg (· ≫ eqToHom _) (comp_id (p j)))
          have hi := congrFun hm' i
          dsimp [m'] at hi
          rw [piUpdateRight_self] at hi
          rw [← hi, assoc, eqToHom_trans, eqToHom_refl, comp_id]) }⟩⟩
  · intro h
    let r (i : I) := IsRegularEpi.getStruct (p i)
    refine ⟨⟨{
      W := fun i ↦ (r i).W
      left := fun i ↦ (r i).left
      right := fun i ↦ (r i).right
      w := funext fun i ↦ (r i).w
      isColimit := Cofork.IsColimit.mk _
        (fun s i ↦ Cofork.IsColimit.desc (r i).isColimit (s.π i) (congrFun s.condition i))
        (fun s ↦ funext fun i ↦ Cofork.IsColimit.π_desc (r i).isColimit)
        (fun s m hm ↦ funext fun i ↦ Cofork.IsColimit.hom_ext (r i).isColimit (by
          have hfac : p i ≫ Cofork.IsColimit.desc (r i).isColimit (s.π i)
              (congrFun s.condition i) = s.π i := Cofork.IsColimit.π_desc (r i).isColimit
          exact (congrFun hm i).trans hfac.symm)) }⟩⟩

/-- A morphism in an indexed product category `∀ i, C i` is a pullback-stable regular epimorphism
if and only if every component `p i` is a pullback-stable regular epimorphism. -/
theorem Pi.isStableRegularEpi_iff {E B : ∀ i, C i} (p : E ⟶ B) :
    IsStableRegularEpi p ↔ ∀ i, IsStableRegularEpi (p i) := by
  classical
  constructor
  · intro hp i P Z fst snd g hsq
    let P' := piUpdateObj E i P
    let Z' := piUpdateObj B i Z
    let fst' : P' ⟶ Z' := piUpdateBoth p i fst
    let snd' : P' ⟶ E := piUpdateLeft (𝟙 E) i snd
    let g' : Z' ⟶ B := piUpdateLeft (𝟙 B) i g
    have hsq' : IsPullback fst' snd' g' p := (Pi.isPullback_iff).mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj
        dsimp [fst', snd', g']
        rw [piUpdateBoth_self, piUpdateLeft_self, piUpdateLeft_self]
        exact hsq.of_iso (eqToIso (piUpdateObj_self E j P)).symm
          (eqToIso (piUpdateObj_self B j Z)).symm (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) (by simp) (by simp)
      · dsimp [fst', snd', g']
        rw [piUpdateBoth_ne _ _ hj, piUpdateLeft_ne _ _ hj, piUpdateLeft_ne _ _ hj]
        exact (IsPullback.of_id_snd (f := p j)).of_iso
          (eqToIso (piUpdateObj_ne E P hj)).symm (eqToIso (piUpdateObj_ne B Z hj)).symm
          (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have hReg : IsRegularEpi (fst' i) := (Pi.isRegularEpi_iff fst').mp (hp hsq') i
    let eArr : Arrow.mk (fst' i) ≅ Arrow.mk fst :=
      Arrow.isoMk (eqToIso (piUpdateObj_self E i P)) (eqToIso (piUpdateObj_self B i Z)) (by
        change eqToHom (piUpdateObj_self E i P) ≫ fst = fst' i ≫ eqToHom (piUpdateObj_self B i Z)
        dsimp [fst']
        rw [piUpdateBoth_self, assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id])
    exact ⟨⟨RegularEpi.ofArrowIso eArr (IsRegularEpi.getStruct (fst' i))⟩⟩
  · intro hp P Z fst snd g hsq
    exact (Pi.isRegularEpi_iff fst).mpr fun i ↦ hp i ((Pi.isPullback_iff).mp hsq i)

private def piOverEquiv (B : ∀ i, C i) : Over B ≌ ∀ i, Over (B i) where
  functor :=
    { obj := fun X i ↦ Over.mk (X.hom i)
      map := fun u i ↦ Over.homMk (u.left i) (congrFun (Over.w u) i) }
  inverse :=
    { obj := fun X ↦ Over.mk (fun i ↦ (X i).hom)
      map := fun u ↦ Over.homMk (fun i ↦ (u i).left) (funext fun i ↦ Over.w (u i)) }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X)
    (fun f ↦ by
      apply Over.OverMorphism.ext
      exact funext fun i ↦ (comp_id (f.left i)).trans (id_comp (f.left i)).symm)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X)
    (fun f ↦ funext fun i ↦ by
      apply Over.OverMorphism.ext
      exact (comp_id ((f i).left)).trans (id_comp ((f i).left)).symm)

private noncomputable def piAdjunction [∀ i, HasPullbacks (C i)] {E B : ∀ i, C i} (p : E ⟶ B) :
    Functor.pi (fun i ↦ Over.map (p i)) ⊣ Functor.pi (fun i ↦ Over.pullback (p i)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun u i ↦ ((Over.mapPullbackAdj (p i)).homEquiv (X i) (Y i)) (u i)
          invFun := fun v i ↦ ((Over.mapPullbackAdj (p i)).homEquiv (X i) (Y i)).symm (v i)
          left_inv := fun u ↦ funext fun i ↦ Equiv.symm_apply_apply _ (u i)
          right_inv := fun v ↦ funext fun i ↦ Equiv.apply_symm_apply _ (v i) }
      homEquiv_naturality_left_symm := fun f g ↦ funext fun i ↦
        (Over.mapPullbackAdj (p i)).homEquiv_naturality_left_symm (f i) (g i)
      homEquiv_naturality_right := fun f g ↦ funext fun i ↦
        (Over.mapPullbackAdj (p i)).homEquiv_naturality_right (f i) (g i) }

private lemma piAdjunction_unit_app [∀ i, HasPullbacks (C i)] {E B : ∀ i, C i} (p : E ⟶ B)
    (X : ∀ i, Over (E i)) (i : I) :
    ((piAdjunction p).unit.app X) i = (Over.mapPullbackAdj (p i)).unit.app (X i) := by
  change ((Over.mapPullbackAdj (p i)).homEquiv _ _) (𝟙 _) = _
  rw [Adjunction.homEquiv_unit, Functor.map_id]
  exact comp_id _

private lemma piAdjunction_counit_app [∀ i, HasPullbacks (C i)] {E B : ∀ i, C i} (p : E ⟶ B)
    (Y : ∀ i, Over (B i)) (i : I) :
    ((piAdjunction p).counit.app Y) i = (Over.mapPullbackAdj (p i)).counit.app (Y i) := by
  change ((Over.mapPullbackAdj (p i)).homEquiv _ _).symm (𝟙 _) = _
  rw [Adjunction.homEquiv_counit, Functor.map_id]
  exact id_comp _

private noncomputable def piPullbackIso [∀ i, HasPullbacks (C i)] [HasPullbacks (∀ i, C i)]
    {E B : ∀ i, C i} (p : E ⟶ B) :
    Over.pullback p ⋙ (piOverEquiv E).functor ≅
      (piOverEquiv B).functor ⋙ Functor.pi (fun i ↦ Over.pullback (p i)) :=
  NatIso.ofComponents
    (fun X ↦ Pi.isoMk fun i ↦
      let sq := (Pi.isPullback_iff).mp (IsPullback.of_hasPullback X.hom p) i
      Over.isoMk sq.isoPullback sq.isoPullback_hom_snd)
    (fun {X Y} u ↦ funext fun i ↦ by
      apply Over.OverMorphism.ext
      let sqX := (Pi.isPullback_iff).mp (IsPullback.of_hasPullback X.hom p) i
      let sqY := (Pi.isPullback_iff).mp (IsPullback.of_hasPullback Y.hom p) i
      let ui : Over.mk (X.hom i) ⟶ Over.mk (Y.hom i) :=
        Over.homMk (u.left i) (congrFun (Over.w u) i)
      apply pullback.hom_ext
      · change (((Over.pullback p).map u).left i ≫ sqY.isoPullback.hom) ≫
            pullback.fst (Y.hom i) (p i) =
          (sqX.isoPullback.hom ≫ ((Over.pullback (p i)).map ui).left) ≫
            pullback.fst (Y.hom i) (p i)
        have hY : sqY.isoPullback.hom ≫ pullback.fst (Y.hom i) (p i) =
            pullback.fst Y.hom p i := IsPullback.isoPullback_hom_fst sqY
        have hX : sqX.isoPullback.hom ≫ pullback.fst (X.hom i) (p i) =
            pullback.fst X.hom p i := IsPullback.isoPullback_hom_fst sqX
        have hu : ((Over.pullback (p i)).map ui).left ≫ pullback.fst (Y.hom i) (p i) =
            pullback.fst (X.hom i) (p i) ≫ u.left i := pullback.lift_fst _ _ _
        have hGlobal : ((Over.pullback p).map u).left ≫ pullback.fst Y.hom p =
            pullback.fst X.hom p ≫ u.left := pullback.lift_fst _ _ _
        rw [assoc, hY, assoc, hu, ← assoc, hX]
        exact congrFun hGlobal i
      · change (((Over.pullback p).map u).left i ≫ sqY.isoPullback.hom) ≫
            pullback.snd (Y.hom i) (p i) =
          (sqX.isoPullback.hom ≫ ((Over.pullback (p i)).map ui).left) ≫
            pullback.snd (Y.hom i) (p i)
        have hY : sqY.isoPullback.hom ≫ pullback.snd (Y.hom i) (p i) =
            pullback.snd Y.hom p i := IsPullback.isoPullback_hom_snd sqY
        have hX : sqX.isoPullback.hom ≫ pullback.snd (X.hom i) (p i) =
            pullback.snd X.hom p i := IsPullback.isoPullback_hom_snd sqX
        have hu : ((Over.pullback (p i)).map ui).left ≫ pullback.snd (Y.hom i) (p i) =
            pullback.snd (X.hom i) (p i) := pullback.lift_snd _ _ _
        have hGlobal : ((Over.pullback p).map u).left ≫ pullback.snd Y.hom p =
            pullback.snd X.hom p := pullback.lift_snd _ _ _
        rw [assoc, hY, assoc, hu, hX]
        exact congrFun hGlobal i)

private noncomputable def piMonadAlgebraEquiv [∀ i, HasPullbacks (C i)] {E B : ∀ i, C i}
    (p : E ⟶ B) :
    (piAdjunction p).toMonad.Algebra ≌
      ∀ i, (Over.mapPullbackAdj (p i)).toMonad.Algebra where
  functor :=
    { obj := fun A i ↦
        { A := A.A i
          a := A.a i
          unit := by
            have h : ((piAdjunction p).unit.app A.A) i ≫ A.a i = 𝟙 (A.A i) := congrFun A.unit i
            rw [piAdjunction_unit_app] at h
            exact h
          assoc := by
            have h : (Over.pullback (p i)).map
                (((piAdjunction p).counit.app ((Functor.pi fun j ↦ Over.map (p j)).obj A.A)) i) ≫
                A.a i = (Over.pullback (p i)).map ((Over.map (p i)).map (A.a i)) ≫ A.a i :=
              congrFun A.assoc i
            rw [piAdjunction_counit_app] at h
            exact h }
      map := fun u i ↦ { f := u.f i, h := congrFun u.h i } }
  inverse :=
    { obj := fun A ↦
        { A := fun i ↦ (A i).A
          a := fun i ↦ (A i).a
          unit := funext fun i ↦ by
            change ((piAdjunction p).unit.app fun j ↦ (A j).A) i ≫ (A i).a = 𝟙 (A i).A
            rw [piAdjunction_unit_app]
            exact (A i).unit
          assoc := funext fun i ↦ by
            change (Over.pullback (p i)).map
                (((piAdjunction p).counit.app
                  ((Functor.pi fun j ↦ Over.map (p j)).obj fun j ↦ (A j).A)) i) ≫ (A i).a =
              (Over.pullback (p i)).map ((Over.map (p i)).map (A i).a) ≫ (A i).a
            rw [piAdjunction_counit_app]
            exact (A i).assoc }
      map := fun u ↦ { f := fun i ↦ (u i).f, h := funext fun i ↦ (u i).h } }
  unitIso := NatIso.ofComponents (fun A ↦ Iso.refl A)
    (fun u ↦ by
      apply Monad.Algebra.Hom.ext
      exact funext fun i ↦ (comp_id (u.f i)).trans (id_comp (u.f i)).symm)
  counitIso := NatIso.ofComponents (fun A ↦ Iso.refl A)
    (fun u ↦ funext fun i ↦ by
      apply Monad.Algebra.Hom.ext
      exact (comp_id ((u i).f)).trans (id_comp ((u i).f)).symm)

private noncomputable def piComparisonBundle [∀ i, HasPullbacks (C i)] [HasPullbacks (∀ i, C i)]
    {E B : ∀ i, C i} (p : E ⟶ B) :
    Σ' (eAlg : (Over.mapPullbackAdj p).toMonad.Algebra ≌
        ∀ i, (Over.mapPullbackAdj (p i)).toMonad.Algebra),
      (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor ≅
        (piOverEquiv B).functor ⋙
          Functor.pi (fun i ↦ Monad.comparison (Over.mapPullbackAdj (p i)))) := by
  let bundle₁ := comparisonTransportEquiv
    (Over.mapPullbackAdj p) (piAdjunction p) (piOverEquiv E) (piOverEquiv B) (piPullbackIso p)
  let eAlg₁ := bundle₁.1
  let hComm₁ := bundle₁.2
  let eAlg₂ := piMonadAlgebraEquiv p
  have hComm₂ : Monad.comparison (piAdjunction p) ⋙ eAlg₂.functor ≅
      Functor.pi (fun i ↦ Monad.comparison (Over.mapPullbackAdj (p i))) :=
    NatIso.ofComponents
      (fun X ↦ Pi.isoMk fun i ↦ Monad.Algebra.isoMk (Iso.refl _) (by
        change (Over.pullback (p i)).map ((Over.map (p i)).map (𝟙 _)) ≫
            (Over.pullback (p i)).map ((Over.mapPullbackAdj (p i)).counit.app (X i)) =
          (Over.pullback (p i)).map (((piAdjunction p).counit.app X) i) ≫ 𝟙 _
        rw [(Over.map (p i)).map_id, (Over.pullback (p i)).map_id, id_comp, comp_id,
          piAdjunction_counit_app]))
      (fun f ↦ funext fun i ↦ by
        apply Monad.Algebra.Hom.ext
        exact (comp_id ((Over.pullback (p i)).map (f i))).trans
          (id_comp ((Over.pullback (p i)).map (f i))).symm)
  refine ⟨eAlg₁.trans eAlg₂, ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight hComm₁ eAlg₂.functor ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (piOverEquiv B).functor hComm₂

/-- A morphism in an indexed product category `∀ i, C i` with pullbacks is a descent morphism
if and only if every component `p i` is a descent morphism. -/
theorem Pi.isDescent_iff [∀ i, HasPullbacks (C i)] [HasPullbacks (∀ i, C i)]
    {E B : ∀ i, C i} (p : E ⟶ B) :
    IsDescent p ↔ ∀ i, IsDescent (p i) := by
  classical
  let eB := piOverEquiv B
  obtain ⟨eAlg, hIso⟩ := piComparisonBundle p
  let K (i : I) := Monad.comparison (Over.mapPullbackAdj (p i))
  let base : ∀ j, Over (B j) := fun j ↦ Over.mk (𝟙 (B j))
  have hPi_iff : (Functor.pi K).Full ∧ (Functor.pi K).Faithful ↔
      ∀ i, (K i).Full ∧ (K i).Faithful := by
    constructor
    · rintro ⟨hFull, hFaith⟩ i
      refine ⟨⟨fun {X Y} g ↦ ?_⟩, ⟨fun {X Y} u₁ u₂ h ↦ ?_⟩⟩
      · let X' := piUpdateObj (C := fun j ↦ Over (B j)) base i X
        let Y' := piUpdateObj (C := fun j ↦ Over (B j)) base i Y
        let g' : (Functor.pi K).obj X' ⟶ (Functor.pi K).obj Y' := fun j ↦ by
          by_cases hj : j = i
          · subst hj
            exact (K j).map (eqToHom (piUpdateObj_self (C := fun k ↦ Over (B k)) base j X)) ≫ g ≫
              (K j).map (eqToHom (piUpdateObj_self (C := fun k ↦ Over (B k)) base j Y).symm)
          · exact (K j).map (eqToHom (piUpdateObj_ne (C := fun k ↦ Over (B k)) base X hj)) ≫
              (K j).map (eqToHom (piUpdateObj_ne (C := fun k ↦ Over (B k)) base Y hj).symm)
        let u' := (Functor.pi K).preimage g'
        have hu' : (K i).map (u' i) = g' i := congrFun ((Functor.pi K).map_preimage g') i
        have hg'i : g' i =
            (K i).map (eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i X)) ≫ g ≫
              (K i).map (eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i Y).symm) := by
          simp only [g', ↓reduceDIte]
        refine ⟨eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i X).symm ≫ u' i ≫
          eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i Y), ?_⟩
        rw [(K i).map_comp, (K i).map_comp, hu', hg'i]
        simp only [assoc, ← (K i).map_comp, eqToHom_trans, eqToHom_refl, (K i).map_id, comp_id]
        rw [← assoc, ← (K i).map_comp, eqToHom_trans, eqToHom_refl, (K i).map_id, id_comp]
      · let u₁' := piUpdateBoth (C := fun j ↦ Over (B j)) (𝟙 base) i u₁
        let u₂' := piUpdateBoth (C := fun j ↦ Over (B j)) (𝟙 base) i u₂
        have hEq : (Functor.pi K).map u₁' = (Functor.pi K).map u₂' := funext fun j ↦ by
          by_cases hj : j = i
          · subst hj
            change (K j).map (piUpdateBoth (C := fun k ↦ Over (B k)) (𝟙 base) j u₁ j) =
              (K j).map (piUpdateBoth (C := fun k ↦ Over (B k)) (𝟙 base) j u₂ j)
            rw [piUpdateBoth_self, piUpdateBoth_self, (K j).map_comp, (K j).map_comp,
              (K j).map_comp, (K j).map_comp, h]
          · change (K j).map (piUpdateBoth (C := fun k ↦ Over (B k)) (𝟙 base) i u₁ j) =
              (K j).map (piUpdateBoth (C := fun k ↦ Over (B k)) (𝟙 base) i u₂ j)
            rw [piUpdateBoth_ne _ _ hj, piUpdateBoth_ne _ _ hj]
        have hi := congrFun ((Functor.pi K).map_injective hEq) i
        dsimp [u₁', u₂'] at hi
        rw [piUpdateBoth_self, piUpdateBoth_self] at hi
        have hi' := congrArg (fun k ↦
          eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i X).symm ≫ k ≫
            eqToHom (piUpdateObj_self (C := fun j ↦ Over (B j)) base i Y)) hi
        simpa [assoc] using hi'
    · intro h
      have (i : I) : (K i).Full := (h i).1
      have (i : I) : (K i).Faithful := (h i).2
      exact ⟨⟨fun g ↦ ⟨fun i ↦ (K i).preimage (g i), funext fun i ↦ (K i).map_preimage (g i)⟩⟩,
        ⟨fun hEq ↦ funext fun i ↦ (K i).map_injective (congrFun hEq i)⟩⟩
  change ((Monad.comparison (Over.mapPullbackAdj p)).Full ∧
    (Monad.comparison (Over.mapPullbackAdj p)).Faithful) ↔
      ∀ i, (K i).Full ∧ (K i).Faithful
  rw [← hPi_iff]
  constructor
  · rintro ⟨hFull, hFaith⟩
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Full := inferInstance
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Faithful := inferInstance
    have : (eB.functor ⋙ Functor.pi K).Full := Functor.Full.of_iso hIso
    have : (eB.functor ⋙ Functor.pi K).Faithful := Functor.Faithful.of_iso hIso
    let eId : eB.inverse ⋙ eB.functor ⋙ Functor.pi K ≅ Functor.pi K :=
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight eB.counitIso _ ≪≫ Functor.leftUnitor _
    exact ⟨Functor.Full.of_iso eId, Functor.Faithful.of_iso eId⟩
  · rintro ⟨hFull, hFaith⟩
    have : (eB.functor ⋙ Functor.pi K).Full := inferInstance
    have : (eB.functor ⋙ Functor.pi K).Faithful := inferInstance
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Full :=
      Functor.Full.of_iso hIso.symm
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).Faithful :=
      Functor.Faithful.of_iso hIso.symm
    exact ⟨Functor.Full.of_comp_faithful (Monad.comparison (Over.mapPullbackAdj p)) eAlg.functor,
      Functor.Faithful.of_comp _ eAlg.functor⟩

/-- A morphism in an indexed product category `∀ i, C i` with pullbacks is an effective descent
morphism if and only if every component `p i` is an effective descent morphism. -/
theorem Pi.isEffectiveDescent_iff [∀ i, HasPullbacks (C i)] [HasPullbacks (∀ i, C i)]
    {E B : ∀ i, C i} (p : E ⟶ B) :
    IsEffectiveDescent p ↔ ∀ i, IsEffectiveDescent (p i) := by
  classical
  let eB := piOverEquiv B
  obtain ⟨eAlg, hIso⟩ := piComparisonBundle p
  let K (i : I) := Monad.comparison (Over.mapPullbackAdj (p i))
  constructor
  · intro hp i
    have hDesc : IsDescent (p i) := (Pi.isDescent_iff p).mp hp.isDescent i
    have : (K i).Full := hDesc.1
    have : (K i).Faithful := hDesc.2
    have : (Monad.comparison (Over.mapPullbackAdj p)).IsEquivalence :=
      (isEffectiveDescent_iff_isEquivalence_comparison p).mp hp
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    have : (eB.functor ⋙ Functor.pi K).IsEquivalence := Functor.isEquivalence_of_iso hIso
    have : (Functor.pi K).IsEquivalence := Functor.isEquivalence_of_comp_left eB.functor _
    have hEssPi : (Functor.pi K).EssSurj := inferInstance
    have : (K i).EssSurj := ⟨fun A ↦ by
      let A' : ∀ j, (Over.mapPullbackAdj (p j)).toMonad.Algebra := fun j ↦
        if hj : j = i then hj ▸ A else (K j).obj (Over.mk (𝟙 (B j)))
      obtain ⟨X', ⟨eX'⟩⟩ := hEssPi.mem_essImage A'
      refine ⟨X' i, ⟨?_⟩⟩
      simpa [A'] using (Pi.eval _ i).mapIso eX'⟩
    exact (isEffectiveDescent_iff_isEquivalence_comparison (p i)).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  · intro hp
    have (i : I) : (K i).IsEquivalence :=
      (isEffectiveDescent_iff_isEquivalence_comparison (p i)).mp (hp i)
    have : (Functor.pi K).IsEquivalence :=
      (Equivalence.pi fun i ↦ (K i).asEquivalence).isEquivalence_functor
    have : (eB.functor ⋙ Functor.pi K).IsEquivalence := Functor.isEquivalence_trans _ _
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙ eAlg.functor).IsEquivalence :=
      Functor.isEquivalence_of_iso hIso.symm
    exact (isEffectiveDescent_iff_isEquivalence_comparison p).mpr
      (Functor.isEquivalence_of_comp_right (Monad.comparison (Over.mapPullbackAdj p)) eAlg.functor)

end ProductCategories

section Witnesses

/-- Positive witness: the constant map `Bool ⟶ PUnit` in `Type 0` is a descent morphism. -/
theorem isDescent_bool_to_punit :
    IsDescent (C := Type 0) (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit) := by
  have : IsSplitEpi (C := Type 0) (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit) :=
    ⟨⟨{ section_ := TypeCat.ofHom fun _ ↦ true, id := rfl }⟩⟩
  exact isDescent_of_isSplitEpi _

/-- Negative witness: `PEmpty.elim : PEmpty ⟶ PUnit` in `Type 0` is not a descent morphism. -/
theorem not_isDescent_pempty_to_punit :
    ¬ IsDescent (C := Type 0) (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)) := by
  intro h
  have hFaith :
      (Monad.comparison (Over.mapPullbackAdj
        (C := Type 0) (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)))).Faithful := h.2
  let X : Over (PUnit : Type 0) := Over.mk (TypeCat.ofHom fun _ : PUnit ↦ PUnit.unit)
  let Y : Over (PUnit : Type 0) := Over.mk (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit)
  let u₁ : X ⟶ Y := Over.homMk (TypeCat.ofHom fun _ ↦ true) rfl
  let u₂ : X ⟶ Y := Over.homMk (TypeCat.ofHom fun _ ↦ false) rfl
  have hEq :
      (Monad.comparison (Over.mapPullbackAdj
        (C := Type 0) (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)))).map u₁ =
      (Monad.comparison (Over.mapPullbackAdj
        (C := Type 0) (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)))).map u₂ := by
    apply Monad.Algebra.Hom.ext
    apply Over.OverMorphism.ext
    ext w
    exact PEmpty.elim (pullback.snd X.hom (TypeCat.ofHom (PEmpty.elim : PEmpty → PUnit)) w)
  have h12 : u₁ = u₂ := hFaith.map_injective hEq
  have htf : true = false :=
    congrFun (congrArg (fun k : (PUnit : Type 0) ⟶ Bool ↦ (k : PUnit → Bool))
      (congrArg Over.Hom.left h12)) PUnit.unit
  exact Bool.noConfusion htf

end Witnesses

end CategoryTheory
