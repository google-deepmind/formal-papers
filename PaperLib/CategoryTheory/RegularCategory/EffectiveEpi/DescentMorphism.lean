module

public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Descent

import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Descent Morphisms, Discrete Fibrations, and Coequalizer Descent Criteria
Develops categorical descent morphisms
(`PaperLib.CategoryTheory.DescentCategory.IsDescentMorphism`), unifies them with
`CategoryTheory.IsDescent` and `CategoryTheory.IsStableRegularEpi`, discrete fibrations of
internal equivalence relations over kernel pairs (`PaperLib.CategoryTheory.DiscreteFibEqRel`), the
coequalizer left adjoint `PaperLib.CategoryTheory.DescentCategory.comparisonLeftAdjoint p` to
`PaperLib.CategoryTheory.DescentCategory.comparison p`, the Janelidze–Tholen characterization,
base-change reduction, and the Sobral–Tholen criteria.

## Main declarations
- `PaperLib.CategoryTheory.DescentCategory.IsDescentMorphism`,
  `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_iff`,
  `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_iff_isDescent`,
  `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_map_iff_of_equivalence`,
  `PaperLib.CategoryTheory.DescentCategory.pi_isDescentMorphism_iff`,
  `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_iff_of_arrowIso`: descent morphisms,
  Bénabou–Roubaud unification with `CategoryTheory.IsDescent`, and invariance.
- `PaperLib.CategoryTheory.DescentCategory.snd`, `PaperLib.CategoryTheory.DescentCategory.symmIso`,
  `PaperLib.CategoryTheory.DescentCategory.isInternalEqRel`,
  `PaperLib.CategoryTheory.DiscreteFibEqRel`,
  `PaperLib.CategoryTheory.DescentCategory.equivDiscreteFibEqRel`: equivalence with
  $\mathrm{DFib}(\mathrm{Eq}(p))$.
- `PaperLib.CategoryTheory.HasCoequalizersOfInternalEqRel`,
  `PaperLib.CategoryTheory.DescentCategory.comparisonLeftAdjoint`,
  `PaperLib.CategoryTheory.DescentCategory.comparisonAdjunction`,
  `PaperLib.CategoryTheory.DiscreteFibEqRel.coequalizerFunctor`,
  `PaperLib.CategoryTheory.DiscreteFibEqRel.coequalizerFunctorIso`, and
  `DescentCategory.hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms`
  (in `PaperLib.CategoryTheory`).
- `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_iff_universalEffectiveEpi`,
  `PaperLib.CategoryTheory.DescentCategory.isDescentMorphism_iff_forall_isPullback_isRegularEpi`:
  Janelidze–Tholen.
- `PaperLib.CategoryTheory.DescentCategory.hasEffectiveDescent_of_morphismProperty_isIso_hom`,
  `PaperLib.CategoryTheory.DescentCategory.forall_isDescentMorphism_hasEffectiveDescent_iff`:
  base-change reduction.
- Sobral–Tholen criteria (in `PaperLib.CategoryTheory`):
  `DescentCategory.hasEffectiveDescent_iff_forall_isColimit_universalEffectiveEpi`,
  `DescentCategory.hasEffectiveDescent_iff_forall_universalEffectiveEpi_coequalizer`,
  `DescentCategory.hasEffectiveDescent_of_exact_coequalizer_morphismProperty`.

## References
* George Janelidze, Manuela Sobral, *Strict monadic topology II: descent for closure spaces*,
  arXiv:2310.16636 (2023) (source licensed under CC0 1.0). -/

public section

universe w v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

section DescentMorphismBasic
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
namespace DescentCategory
/-- `p : E ⟶ B` is a *descent morphism* if `DescentCategory.comparison p` is full and faithful. -/
@[expose]
def IsDescentMorphism {E B : C} (p : E ⟶ B) : Prop :=
  (comparison p).Full ∧ (comparison p).Faithful
/-- Definitional unfolding of `DescentCategory.IsDescentMorphism`. -/
lemma isDescentMorphism_def {E B : C} (p : E ⟶ B) :
    IsDescentMorphism p = ((comparison p).Full ∧ (comparison p).Faithful) := rfl
/-- `IsDescentMorphism p` holds if and only if `comparison p` is both full and faithful. -/
@[simp, grind =] lemma isDescentMorphism_iff {E B : C} (p : E ⟶ B) :
    IsDescentMorphism p ↔ (comparison p).Full ∧ (comparison p).Faithful := Iff.rfl
/-- `IsDescentMorphism p` is equivalent to `Nonempty (comparison p).FullyFaithful`. -/
theorem isDescentMorphism_iff_nonempty_fullyFaithful {E B : C} (p : E ⟶ B) :
    IsDescentMorphism p ↔ Nonempty (comparison p).FullyFaithful :=
  ⟨fun ⟨_, _⟩ ↦ ⟨Functor.FullyFaithful.ofFullyFaithful (comparison p)⟩,
    fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩⟩
/-- Bundled `(comparison p).FullyFaithful` witness associated to `IsDescentMorphism p`. -/
@[expose] noncomputable def IsDescentMorphism.fullyFaithful {E B : C} {p : E ⟶ B}
    (h : IsDescentMorphism p) : (comparison p).FullyFaithful :=
  let _ := h.1; let _ := h.2; Functor.FullyFaithful.ofFullyFaithful (comparison p)
/-- Every effective descent morphism (`HasEffectiveDescent p`) is a descent morphism. -/
theorem HasEffectiveDescent.isDescentMorphism {E B : C} {p : E ⟶ B}
    (h : HasEffectiveDescent p) : IsDescentMorphism p := by
  rw [hasEffectiveDescent_iff] at h; exact ⟨inferInstance, inferInstance⟩
/-- `HasEffectiveDescent p` holds iff `p` is a descent morphism and all data are effective. -/
theorem hasEffectiveDescent_iff_isDescentMorphism_and_forall_isEffective {E B : C} (p : E ⟶ B) :
    HasEffectiveDescent p ↔ IsDescentMorphism p ∧ ∀ D : DescentCategory p, D.IsEffective := by
  rw [hasEffectiveDescent_iff]
  refine ⟨fun h ↦ ⟨⟨inferInstance, inferInstance⟩,
      fun D ↦ ⟨(comparison p).objPreimage D, ⟨(comparison p).objObjPreimageIso D⟩⟩⟩,
    fun ⟨⟨_, _⟩, hess⟩ ↦ ?_⟩
  have : (comparison p).EssSurj := ⟨hess⟩; exact { }
/-- Every universally effective epimorphism is a descent morphism. -/
theorem isDescentMorphism_of_universalEffectiveEpi {E B : C} (p : E ⟶ B)
    [UniversalEffectiveEpi p] : IsDescentMorphism p := ⟨inferInstance, inferInstance⟩
/-- `DescentCategory.IsDescentMorphism` is invariant under isomorphisms in `Arrow C`. -/
theorem isDescentMorphism_iff_of_arrowIso {E B E' B' : C} {p : E ⟶ B} {p' : E' ⟶ B'}
    (e : Arrow.mk p ≅ Arrow.mk p') : IsDescentMorphism p ↔ IsDescentMorphism p' := by
  have aux : ∀ {A₁ B₁ A₂ B₂ : C} {f : A₁ ⟶ B₁} {f' : A₂ ⟶ B₂}, (Arrow.mk f ≅ Arrow.mk f') →
      IsDescentMorphism f → IsDescentMorphism f' := fun {A₁ B₁ A₂ B₂ f f'} i hf ↦ by
    have : IsIso i.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.map i.hom))
    let eMap : Over B₁ ≌ Over B₂ := (Over.map i.hom.right).asEquivalence
    let ffInv := eMap.fullyFaithfulInverse.comp
      ((hf.fullyFaithful.comp (transportArrowEquiv i).fullyFaithfulFunctor).ofIso
        (comparisonTransportArrowIso i).symm)
    let eCancel : eMap.inverse ⋙ Over.map i.hom.right ⋙ comparison f' ≅ comparison f' :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eMap.counitIso (comparison f') ≪≫
        Functor.leftUnitor (comparison f')
    exact (isDescentMorphism_iff_nonempty_fullyFaithful f').mpr ⟨ffInv.ofIso eCancel⟩
  exact ⟨aux e, aux e.symm⟩
variable (C) in
/-- The `MorphismProperty C` consisting of descent morphisms in `C`. -/
@[expose]
def descentMorphisms : MorphismProperty C := fun _ _ p ↦ IsDescentMorphism p
variable (C) in
/-- Definitional unfolding of `DescentCategory.descentMorphisms`. -/
lemma descentMorphisms_def : descentMorphisms C = fun _ _ p ↦ IsDescentMorphism p := rfl
/-- Membership in `descentMorphisms C` is equivalent to `IsDescentMorphism p`. -/
@[simp, grind =] lemma descentMorphisms_iff {E B : C} (p : E ⟶ B) :
    descentMorphisms C p ↔ IsDescentMorphism p := Iff.rfl
/-- **Bénabou–Roubaud Equivalence for Descent Morphisms**: `IsDescentMorphism p` holds if and
only if `_root_.CategoryTheory.IsDescent p` holds. -/
theorem isDescentMorphism_iff_isDescent {E B : C} (p : E ⟶ B) :
    IsDescentMorphism p ↔ _root_.CategoryTheory.IsDescent p := by
  rw [isDescentMorphism_iff, _root_.CategoryTheory.isDescent_iff,
    ← comparison_comp_toMonadAlgebra p]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦
    ⟨Functor.Full.of_comp_faithful (comparison p) (toMonadAlgebra p),
      Functor.Faithful.of_comp (comparison p) (toMonadAlgebra p)⟩⟩
end DescentCategory
/-- `DescentCategory.IsDescentMorphism` is preserved and reflected by any equivalence between
categories with pullbacks. -/
theorem DescentCategory.isDescentMorphism_map_iff_of_equivalence {C : Type*} [Category C]
    [HasPullbacks C] {D : Type*} [Category D] [HasPullbacks D]
    (e : C ≌ D) {E B : C} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism (e.functor.map p) ↔
      DescentCategory.IsDescentMorphism p := by
  rw [DescentCategory.isDescentMorphism_iff_isDescent,
    DescentCategory.isDescentMorphism_iff_isDescent]
  exact _root_.CategoryTheory.isDescent_map_iff_of_equivalence e p
/-- In an indexed product category `∀ i, C i` with pullbacks, `p` satisfies `IsDescentMorphism`
if and only if every component `p i` satisfies `IsDescentMorphism`. -/
theorem DescentCategory.pi_isDescentMorphism_iff {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, HasPullbacks (C i)] [HasPullbacks (∀ i, C i)]
    {E B : ∀ i, C i} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔ ∀ i, DescentCategory.IsDescentMorphism (p i) := by
  rw [DescentCategory.isDescentMorphism_iff_isDescent, _root_.CategoryTheory.Pi.isDescent_iff]
  simp_rw [DescentCategory.isDescentMorphism_iff_isDescent]
end DescentMorphismBasic

section DiscreteFibrations
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
namespace DescentCategory
variable {E B : C} {p : E ⟶ B}
/-- Second projection `pullback p (D.obj.hom ≫ p) ⟶ D.obj.left` of the action fiber product. -/
@[expose]
noncomputable def snd (D : DescentCategory p) : pullback p (D.obj.hom ≫ p) ⟶ D.obj.left :=
  pullback.snd p (D.obj.hom ≫ p)
/-- Definitional unfolding of `DescentCategory.snd`. -/
lemma snd_def (D : DescentCategory p) : D.snd = pullback.snd p (D.obj.hom ≫ p) := rfl
@[reassoc] private lemma act_comp_hom_comp (D : DescentCategory p) :
    D.datum.act ≫ D.obj.hom ≫ p = D.snd ≫ D.obj.hom ≫ p := D.datum.act_comp_hom_comp
private lemma symmLift_comp_act (D : DescentCategory p) :
    pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
      (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp]) ≫ D.datum.act = D.snd := by
  let t : pullback p (D.obj.hom ≫ p) ⟶ pullback p (pullback.fst p (D.obj.hom ≫ p) ≫ p) :=
    pullback.lift (D.snd ≫ D.obj.hom) (𝟙 _)
      (by rw [assoc, id_comp, snd_def, ← pullback.condition (f := p) (g := D.obj.hom ≫ p)])
  have hLHS : t ≫ pullback.lift (pullback.fst p (pullback.fst p (D.obj.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (D.obj.hom ≫ p) ≫ p) ≫ D.datum.act)
      (by rw [assoc, reassoc_of% D.datum.act_hom]; exact pullback.condition) =
      pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
        (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp]) :=
    pullback.hom_ext (by simp [t]) (by simp [t])
  have hRHS : t ≫ pullback.lift (pullback.fst p (pullback.fst p (D.obj.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (D.obj.hom ≫ p) ≫ p) ≫ pullback.snd p (D.obj.hom ≫ p))
      (by rw [assoc, ← pullback.condition (f := p) (g := D.obj.hom ≫ p)];
          exact pullback.condition) =
      D.snd ≫ pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp) :=
    pullback.hom_ext (by simp [t]) (by simp [t, snd_def])
  have key := t ≫= D.datum.act_assoc
  rwa [reassoc_of% hLHS, reassoc_of% hRHS, D.datum.lift_act, comp_id] at key
private lemma symmLift_involutive (D : DescentCategory p) :
    let σ := pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
      (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp])
    σ ≫ σ = 𝟙 _ := by
  intro σ
  refine pullback.hom_ext ?_ ?_
  · rw [assoc, pullback.lift_fst, ← assoc, snd_def, pullback.lift_snd, D.datum.act_hom, id_comp]
  · rw [assoc, pullback.lift_snd, symmLift_comp_act, id_comp, snd_def]
/-- Explicit involutive symmetry isomorphism on `pullback p (D.obj.hom ≫ p)` sending `(e, x)` to
`(D.obj.hom x, e · x)` and swapping `D.datum.act` with `D.snd`. -/
@[expose]
noncomputable def symmIso (D : DescentCategory p) :
    pullback p (D.obj.hom ≫ p) ≅ pullback p (D.obj.hom ≫ p) where
  hom := pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
    (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp])
  inv := pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
    (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp])
  hom_inv_id := by exact symmLift_involutive D
  inv_hom_id := by exact symmLift_involutive D
/-- Definitional formula for `D.symmIso.hom`. -/
lemma symmIso_hom_def (D : DescentCategory p) :
    D.symmIso.hom = pullback.lift (D.snd ≫ D.obj.hom) D.datum.act
      (by rw [assoc, snd_def, ← D.datum.act_comp_hom_comp]) := rfl
/-- `D.symmIso.hom` followed by `D.snd` equals `D.datum.act`. -/
@[reassoc (attr := simp)] lemma symmIso_hom_comp_snd (D : DescentCategory p) :
    D.symmIso.hom ≫ D.snd = D.datum.act := pullback.lift_snd _ _ _
/-- `D.symmIso.hom` followed by `D.datum.act` equals `D.snd`. -/
@[reassoc (attr := simp)] lemma symmIso_hom_comp_act (D : DescentCategory p) :
    D.symmIso.hom ≫ D.datum.act = D.snd := symmLift_comp_act D
/-- `D.symmIso.hom` followed by `pullback.fst` equals `D.snd ≫ D.obj.hom`. -/
@[reassoc (attr := simp)] lemma symmIso_hom_comp_fst (D : DescentCategory p) :
    D.symmIso.hom ≫ pullback.fst p (D.obj.hom ≫ p) = D.snd ≫ D.obj.hom := pullback.lift_fst _ _ _
/-- `D.symmIso` is involutive: `D.symmIso.symm = D.symmIso`. -/
@[simp, grind =] lemma symmIso_symm (D : DescentCategory p) : D.symmIso.symm = D.symmIso := rfl
/-- The inverse morphism of `D.symmIso` coincides with `D.symmIso.hom`. -/
@[simp, grind =] lemma symmIso_inv (D : DescentCategory p) : D.symmIso.inv = D.symmIso.hom := rfl
/-- `(D.datum.act, D.snd)` is an internal equivalence relation on `D.obj.left`. -/
theorem isInternalEqRel (D : DescentCategory p) : IsInternalEqRel D.datum.act D.snd := by
  refine (isInternalEqRel_iff D.datum.act D.snd).mpr ⟨fun _ _ _ hu₁ hu₂ ↦
      pullback.hom_ext (by rw [← D.datum.act_hom, ← assoc, hu₁, assoc]) hu₂,
    ⟨pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp),
      D.datum.lift_act, pullback.lift_snd _ _ _⟩,
    ⟨D.symmIso.hom, D.symmIso_hom_comp_act, D.symmIso_hom_comp_snd⟩, ?_⟩
  intro W a b hab
  have hcond_t : (a ≫ pullback.fst p (D.obj.hom ≫ p)) ≫ p =
      b ≫ pullback.fst p (D.obj.hom ≫ p) ≫ p := calc
    (a ≫ pullback.fst p (D.obj.hom ≫ p)) ≫ p
      = (a ≫ D.snd) ≫ D.obj.hom ≫ p := by rw [assoc, snd_def, pullback.condition, assoc]
    _ = (b ≫ D.datum.act) ≫ D.obj.hom ≫ p := by rw [hab]
    _ = b ≫ pullback.fst p (D.obj.hom ≫ p) ≫ p := by rw [assoc, D.datum.act_hom_assoc]
  let tW : W ⟶ pullback p (pullback.fst p (D.obj.hom ≫ p) ≫ p) :=
    pullback.lift (a ≫ pullback.fst p (D.obj.hom ≫ p)) b hcond_t
  have hcond_c : (a ≫ pullback.fst p (D.obj.hom ≫ p)) ≫ p = (b ≫ D.snd) ≫ (D.obj.hom ≫ p) := by
    rw [hcond_t, pullback.condition (f := p) (g := D.obj.hom ≫ p), snd_def, assoc]
  let c : W ⟶ pullback p (D.obj.hom ≫ p) :=
    pullback.lift (a ≫ pullback.fst p (D.obj.hom ≫ p)) (b ≫ D.snd) hcond_c
  have hLHS : tW ≫ pullback.lift (pullback.fst p (pullback.fst p (D.obj.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (D.obj.hom ≫ p) ≫ p) ≫ D.datum.act)
      (by rw [assoc, reassoc_of% D.datum.act_hom]; exact pullback.condition) = a :=
    pullback.hom_ext (by simp [tW]) (by simp [tW, ← hab, snd_def])
  have hRHS : tW ≫ pullback.lift (pullback.fst p (pullback.fst p (D.obj.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (D.obj.hom ≫ p) ≫ p) ≫ pullback.snd p (D.obj.hom ≫ p))
      (by rw [assoc, ← pullback.condition (f := p) (g := D.obj.hom ≫ p)];
          exact pullback.condition) = c :=
    pullback.hom_ext (by simp [tW, c]) (by simp [tW, c, snd_def])
  have key := tW ≫= D.datum.act_assoc
  rw [reassoc_of% hLHS, reassoc_of% hRHS] at key
  exact ⟨c, key.symm, pullback.lift_snd _ _ _⟩
/-- Every `D.datum.act` is a split epimorphism, split by `pullback.lift D.obj.hom (𝟙 _) _`. -/
instance instIsSplitEpiAct (D : DescentCategory p) : IsSplitEpi D.datum.act :=
  ⟨⟨{ section_ := pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp)
      id := D.datum.lift_act }⟩⟩
end DescentCategory

/-- A discrete fibration of internal equivalence relations (`DiscreteFibEqRel p`,
$\mathrm{DFib}(\mathrm{Eq}(p))$) over `(pullback.fst p p, pullback.snd p p : pullback p p ⇉ E)`. -/
@[ext]
structure DiscreteFibEqRel {E B : C} (p : E ⟶ B) where
  /-- The underlying object $C$ over $E$. -/
  carrier : C
  /-- The structure morphism $\gamma : C \to E$. -/
  γ : carrier ⟶ E
  /-- The relation object $R$. -/
  rel : C
  /-- First projection $d_1 : R \to C$ of the internal equivalence relation. -/
  d₁ : rel ⟶ carrier
  /-- Second projection $d_2 : R \to C$ of the internal equivalence relation. -/
  d₂ : rel ⟶ carrier
  /-- Lift $\gamma_R : R \to E \times_B E$ to the kernel pair of $p$. -/
  γR : rel ⟶ pullback p p
  /-- `(d₁, d₂)` is an internal equivalence relation on `carrier`. -/
  isInternalEqRel : IsInternalEqRel d₁ d₂
  /-- Compatibility with first projections: `γR ≫ pullback.fst p p = d₁ ≫ γ`. -/
  γR_fst : γR ≫ pullback.fst p p = d₁ ≫ γ
  /-- Compatibility with second projections: `γR ≫ pullback.snd p p = d₂ ≫ γ`. -/
  γR_snd : γR ≫ pullback.snd p p = d₂ ≫ γ
  /-- Discrete-fibration pullback condition `IsPullback γR d₂ (pullback.snd p p) γ`. -/
  isPullback : IsPullback γR d₂ (pullback.snd p p) γ

namespace DiscreteFibEqRel
variable {E B : C} {p : E ⟶ B}
attribute [reassoc] γR_fst γR_snd
/-- Both projections `d₁` and `d₂` of `F : DiscreteFibEqRel p` coequalize `F.γ ≫ p`. -/
@[reassoc] lemma d₁_γ_p_eq_d₂_γ_p (F : DiscreteFibEqRel p) :
    F.d₁ ≫ F.γ ≫ p = F.d₂ ≫ F.γ ≫ p := by
  rw [← F.γR_fst_assoc, pullback.condition, F.γR_snd_assoc]
/-- Morphisms in `DiscreteFibEqRel p` are commuting pairs `(uR, uC)` over `E`. -/
@[ext]
structure Hom (F₁ F₂ : DiscreteFibEqRel p) where
  /-- Morphism on relation objects `F₁.rel ⟶ F₂.rel`. -/
  uR : F₁.rel ⟶ F₂.rel
  /-- Morphism on carrier objects `F₁.carrier ⟶ F₂.carrier`. -/
  uC : F₁.carrier ⟶ F₂.carrier
  /-- Compatibility over `E`: `uC ≫ F₂.γ = F₁.γ`. -/
  uC_γ : uC ≫ F₂.γ = F₁.γ
  /-- Compatibility with `d₁`: `uR ≫ F₂.d₁ = F₁.d₁ ≫ uC`. -/
  uR_d₁ : uR ≫ F₂.d₁ = F₁.d₁ ≫ uC
  /-- Compatibility with `d₂`: `uR ≫ F₂.d₂ = F₁.d₂ ≫ uC`. -/
  uR_d₂ : uR ≫ F₂.d₂ = F₁.d₂ ≫ uC
attribute [reassoc (attr := simp)] Hom.uC_γ
attribute [reassoc] Hom.uR_d₁ Hom.uR_d₂
/-- Every morphism `(uR, uC)` in `DiscreteFibEqRel p` automatically commutes with `γR`. -/
@[reassoc (attr := simp)]
lemma Hom.uR_γR {F₁ F₂ : DiscreteFibEqRel p} (f : Hom F₁ F₂) : f.uR ≫ F₂.γR = F₁.γR :=
  pullback.hom_ext
    (by rw [assoc, F₂.γR_fst, f.uR_d₁_assoc, f.uC_γ, F₁.γR_fst])
    (by rw [assoc, F₂.γR_snd, f.uR_d₂_assoc, f.uC_γ, F₁.γR_snd])
private lemma Hom.ext_uC {F₁ F₂ : DiscreteFibEqRel p} {f g : Hom F₁ F₂} (h : f.uC = g.uC) :
    f = g :=
  Hom.ext (F₂.isInternalEqRel.hom_ext (by rw [f.uR_d₁, g.uR_d₁, h])
    (by rw [f.uR_d₂, g.uR_d₂, h])) h
/-- Category structure on `DiscreteFibEqRel p`. -/
instance instCategory (p : E ⟶ B) : Category (DiscreteFibEqRel p) where
  Hom := Hom
  id F := { uR := 𝟙 F.rel, uC := 𝟙 F.carrier, uC_γ := id_comp F.γ, uR_d₁ := by simp,
            uR_d₂ := by simp }
  comp f g :=
    { uR := f.uR ≫ g.uR, uC := f.uC ≫ g.uC, uC_γ := by simp
      uR_d₁ := by rw [assoc, g.uR_d₁, f.uR_d₁_assoc]
      uR_d₂ := by rw [assoc, g.uR_d₂, f.uR_d₂_assoc] }
  id_comp _ := by exact Hom.ext_uC (id_comp _)
  comp_id _ := by exact Hom.ext_uC (comp_id _)
  assoc _ _ _ := by exact Hom.ext_uC (assoc _ _ _)
/-- Extensionality for morphisms in `DiscreteFibEqRel p` via the carrier map `uC`. -/
@[ext] lemma hom_ext {F₁ F₂ : DiscreteFibEqRel p} {f g : F₁ ⟶ F₂} (h : f.uC = g.uC) : f = g :=
  Hom.ext_uC h
@[simp, grind =] lemma id_uR (F : DiscreteFibEqRel p) : (𝟙 F : F ⟶ F).uR = 𝟙 F.rel := rfl
@[simp, grind =] lemma id_uC (F : DiscreteFibEqRel p) : (𝟙 F : F ⟶ F).uC = 𝟙 F.carrier := rfl
@[simp, grind =] lemma comp_uR {F₁ F₂ F₃ : DiscreteFibEqRel p} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) :
    (f ≫ g).uR = f.uR ≫ g.uR := rfl
@[simp, grind =] lemma comp_uC {F₁ F₂ F₃ : DiscreteFibEqRel p} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) :
    (f ≫ g).uC = f.uC ≫ g.uC := rfl
/-- Construct an isomorphism in `DiscreteFibEqRel p` from componentwise isomorphisms `(eR, eC)`. -/
@[expose]
def isoMk {F₁ F₂ : DiscreteFibEqRel p} (eR : F₁.rel ≅ F₂.rel) (eC : F₁.carrier ≅ F₂.carrier)
    (hγ : eC.hom ≫ F₂.γ = F₁.γ) (hd₁ : eR.hom ≫ F₂.d₁ = F₁.d₁ ≫ eC.hom)
    (hd₂ : eR.hom ≫ F₂.d₂ = F₁.d₂ ≫ eC.hom) : F₁ ≅ F₂ where
  hom := ⟨eR.hom, eC.hom, hγ, hd₁, hd₂⟩
  inv :=
    { uR := eR.inv, uC := eC.inv, uC_γ := by rw [← hγ, eC.inv_hom_id_assoc]
      uR_d₁ := by
        rw [← cancel_epi eR.hom, eR.hom_inv_id_assoc, ← assoc, hd₁, assoc, eC.hom_inv_id, comp_id]
      uR_d₂ := by
        rw [← cancel_epi eR.hom, eR.hom_inv_id_assoc, ← assoc, hd₂, assoc, eC.hom_inv_id, comp_id] }
  hom_inv_id := hom_ext eC.hom_inv_id
  inv_hom_id := hom_ext eC.inv_hom_id
@[simp, grind =] lemma isoMk_hom_uC {F₁ F₂ : DiscreteFibEqRel p} (eR : F₁.rel ≅ F₂.rel)
    (eC : F₁.carrier ≅ F₂.carrier) (hγ : eC.hom ≫ F₂.γ = F₁.γ)
    (hd₁ : eR.hom ≫ F₂.d₁ = F₁.d₁ ≫ eC.hom) (hd₂ : eR.hom ≫ F₂.d₂ = F₁.d₂ ≫ eC.hom) :
    (isoMk eR eC hγ hd₁ hd₂).hom.uC = eC.hom := rfl
/-- Pasting `F.isPullback` with the kernel pair of `p` exhibits `F.rel` as `E ×_B C`. -/
lemma isPullback_rel (F : DiscreteFibEqRel p) :
    IsPullback (F.γR ≫ pullback.fst p p) F.d₂ p (F.γ ≫ p) :=
  F.isPullback.paste_horiz (IsPullback.of_hasPullback p p)
/-- Canonical isomorphism `pullback p (F.γ ≫ p) ≅ F.rel` induced by `F.isPullback_rel`. -/
noncomputable def relIso (F : DiscreteFibEqRel p) : pullback p (F.γ ≫ p) ≅ F.rel where
  hom := F.isPullback_rel.lift (pullback.fst p (F.γ ≫ p)) (pullback.snd p (F.γ ≫ p))
    pullback.condition
  inv := pullback.lift (F.γR ≫ pullback.fst p p) F.d₂ F.isPullback_rel.w
  hom_inv_id := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, F.isPullback_rel.lift_fst, id_comp])
    (by rw [assoc, pullback.lift_snd, F.isPullback_rel.lift_snd, id_comp])
  inv_hom_id := F.isPullback_rel.hom_ext
    (by rw [assoc, F.isPullback_rel.lift_fst, pullback.lift_fst, id_comp])
    (by rw [assoc, F.isPullback_rel.lift_snd, pullback.lift_snd, id_comp])
@[reassoc (attr := simp)] lemma relIso_hom_γR_fst (F : DiscreteFibEqRel p) :
    F.relIso.hom ≫ F.γR ≫ pullback.fst p p = pullback.fst p (F.γ ≫ p) :=
  F.isPullback_rel.lift_fst _ _ _
@[reassoc (attr := simp)] lemma relIso_hom_d₁_γ (F : DiscreteFibEqRel p) :
    F.relIso.hom ≫ F.d₁ ≫ F.γ = pullback.fst p (F.γ ≫ p) := by
  rw [← F.γR_fst, F.relIso_hom_γR_fst]
@[reassoc (attr := simp)] lemma relIso_hom_d₂ (F : DiscreteFibEqRel p) :
    F.relIso.hom ≫ F.d₂ = pullback.snd p (F.γ ≫ p) := F.isPullback_rel.lift_snd _ _ _
/-- Functor `DiscreteFibEqRel p ⥤ DescentCategory p` sending `(C, γ, R, d₁, d₂, γR)` to
`(Over.mk γ, relIso.hom ≫ d₁)`. -/
@[expose]
noncomputable def toDescentCategory (p : E ⟶ B) : DiscreteFibEqRel p ⥤ DescentCategory p where
  obj F :=
    { obj := Over.mk F.γ
      datum :=
        { act := F.relIso.hom ≫ F.d₁
          act_hom := by simpa only [Over.mk_left, Over.mk_hom, assoc] using F.relIso_hom_d₁_γ
          lift_act := by
            dsimp only [Over.mk_left, Over.mk_hom]
            obtain ⟨δ, hδ₁, hδ₂⟩ := F.isInternalEqRel.refl
            have hδ : pullback.lift (f := p) (g := F.γ ≫ p) F.γ (𝟙 F.carrier) (by simp) ≫
                F.relIso.hom = δ :=
              F.isPullback_rel.hom_ext
                (by rw [assoc, F.relIso_hom_γR_fst, pullback.lift_fst, F.γR_fst, reassoc_of% hδ₁])
                (by rw [assoc, F.relIso_hom_d₂, pullback.lift_snd, hδ₂])
            rw [reassoc_of% hδ, hδ₁]
          act_assoc := by
            dsimp only [Over.mk_left, Over.mk_hom]
            let b₀ := pullback.snd p (pullback.fst p (F.γ ≫ p) ≫ p)
            let fst₂ := pullback.fst p (pullback.fst p (F.γ ≫ p) ≫ p)
            let a₀ : pullback p (pullback.fst p (F.γ ≫ p) ≫ p) ⟶ pullback p (F.γ ≫ p) :=
              pullback.lift fst₂ (b₀ ≫ F.relIso.hom ≫ F.d₁)
                (by rw [assoc, assoc, F.relIso_hom_d₁_γ_assoc]; exact pullback.condition)
            let c₀ : pullback p (pullback.fst p (F.γ ≫ p) ≫ p) ⟶ pullback p (F.γ ≫ p) :=
              pullback.lift fst₂ (b₀ ≫ pullback.snd p (F.γ ≫ p))
                (by rw [assoc, ← pullback.condition (f := p) (g := F.γ ≫ p)];
                    exact pullback.condition)
            have hab : (a₀ ≫ F.relIso.hom) ≫ F.d₂ = (b₀ ≫ F.relIso.hom) ≫ F.d₁ := by
              rw [assoc, F.relIso_hom_d₂, pullback.lift_snd, assoc]
            obtain ⟨c, hc₁, hc₂⟩ := F.isInternalEqRel.trans (a₀ ≫ F.relIso.hom)
              (b₀ ≫ F.relIso.hom) hab
            have hc_eq : c = c₀ ≫ F.relIso.hom :=
              F.isPullback_rel.hom_ext
                (calc
                  c ≫ F.γR ≫ pullback.fst p p = (c ≫ F.d₁) ≫ F.γ := by rw [F.γR_fst, assoc]
                  _ = ((a₀ ≫ F.relIso.hom) ≫ F.d₁) ≫ F.γ := by rw [hc₁]
                  _ = a₀ ≫ pullback.fst p (F.γ ≫ p) := by rw [assoc, assoc, F.relIso_hom_d₁_γ]
                  _ = fst₂ := pullback.lift_fst _ _ _
                  _ = c₀ ≫ pullback.fst p (F.γ ≫ p) := (pullback.lift_fst _ _ _).symm
                  _ = (c₀ ≫ F.relIso.hom) ≫ F.γR ≫ pullback.fst p p := by
                    rw [assoc, F.relIso_hom_γR_fst])
                (by rw [hc₂, assoc, F.relIso_hom_d₂, assoc, F.relIso_hom_d₂, pullback.lift_snd])
            simpa only [a₀, c₀, b₀, fst₂, assoc] using
              hc₁.symm.trans (congrArg (· ≫ F.d₁) hc_eq) } }
  map {F₁ F₂} f :=
    { hom := Over.homMk f.uC f.uC_γ
      map_act := by
        change pullback.map p (F₁.γ ≫ p) p (F₂.γ ≫ p) (𝟙 E) f.uC (𝟙 B) (by simp) (by simp) ≫
          F₂.relIso.hom ≫ F₂.d₁ = (F₁.relIso.hom ≫ F₁.d₁) ≫ f.uC
        have hnat : pullback.map p (F₁.γ ≫ p) p (F₂.γ ≫ p) (𝟙 E) f.uC (𝟙 B)
            (by simp) (by simp) ≫ F₂.relIso.hom = F₁.relIso.hom ≫ f.uR :=
          F₂.isPullback_rel.hom_ext
            (by rw [assoc, F₂.relIso_hom_γR_fst, pullback.lift_fst, comp_id,
                assoc, f.uR_γR_assoc, F₁.relIso_hom_γR_fst])
            (by rw [assoc, F₂.relIso_hom_d₂, pullback.lift_snd, assoc, f.uR_d₂,
                F₁.relIso_hom_d₂_assoc])
        rw [reassoc_of% hnat, f.uR_d₁, assoc] }
  map_id _ := by apply DescentCategory.hom_ext; apply Over.OverMorphism.ext; simp
  map_comp _ _ := by apply DescentCategory.hom_ext; apply Over.OverMorphism.ext; simp
@[simp, grind =] lemma toDescentCategory_obj_obj (F : DiscreteFibEqRel p) :
    ((toDescentCategory p).obj F).obj = Over.mk F.γ := rfl
@[simp, grind =] lemma toDescentCategory_obj_datum_act (F : DiscreteFibEqRel p) :
    (((toDescentCategory p).obj F).datum).act = F.relIso.hom ≫ F.d₁ := rfl
@[simp, grind =] lemma toDescentCategory_map_hom_left {F₁ F₂ : DiscreteFibEqRel p} (f : F₁ ⟶ F₂) :
    (((toDescentCategory p).map f).hom).left = f.uC := rfl
end DiscreteFibEqRel

namespace DescentCategory
variable {E B : C}
/-- Functor `DescentCategory p ⥤ DiscreteFibEqRel p` sending `D` to `(D.datum.act, D.snd)` over the
kernel pair of `p`. -/
@[expose]
noncomputable def toDiscreteFibEqRel (p : E ⟶ B) : DescentCategory p ⥤ DiscreteFibEqRel p where
  obj D :=
    { carrier := D.obj.left, γ := D.obj.hom, rel := pullback p (D.obj.hom ≫ p)
      d₁ := D.datum.act, d₂ := D.snd
      γR := pullback.map p (D.obj.hom ≫ p) p p (𝟙 E) D.obj.hom (𝟙 B) (by simp) (by simp)
      isInternalEqRel := D.isInternalEqRel
      γR_fst := by rw [pullback.lift_fst, comp_id, D.datum.act_hom]
      γR_snd := by rw [pullback.lift_snd, snd_def]
      isPullback := IsPullback.of_right
        (by
          have hfst : pullback.map p (D.obj.hom ≫ p) p p (𝟙 E) D.obj.hom (𝟙 B)
              (by simp) (by simp) ≫ pullback.fst p p = pullback.fst p (D.obj.hom ≫ p) := by simp
          rw [hfst, snd_def]; exact IsPullback.of_hasPullback p (D.obj.hom ≫ p))
        (by rw [pullback.lift_snd, snd_def]) (IsPullback.of_hasPullback p p) }
  map {D₁ D₂} f :=
    { uR := pullback.map p (D₁.obj.hom ≫ p) p (D₂.obj.hom ≫ p) (𝟙 E) f.hom.left (𝟙 B)
        (by simp) (by simp)
      uC := f.hom.left, uC_γ := Over.w f.hom, uR_d₁ := f.map_act, uR_d₂ := pullback.lift_snd _ _ _ }
  map_id _ := DiscreteFibEqRel.hom_ext (by simp)
  map_comp _ _ := DiscreteFibEqRel.hom_ext (by simp)
@[simp, grind =] lemma toDiscreteFibEqRel_obj_carrier (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).carrier = D.obj.left := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_obj_γ (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).γ = D.obj.hom := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_obj_rel (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).rel = pullback p (D.obj.hom ≫ p) := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_obj_d₁ (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).d₁ = D.datum.act := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_obj_d₂ (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).d₂ = D.snd := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_obj_γR (p : E ⟶ B) (D : DescentCategory p) :
    ((toDiscreteFibEqRel p).obj D).γR =
      pullback.map p (D.obj.hom ≫ p) p p (𝟙 E) D.obj.hom (𝟙 B) (by simp) (by simp) := rfl
@[simp, grind =] lemma toDiscreteFibEqRel_map_uC (p : E ⟶ B) {D₁ D₂ : DescentCategory p}
    (f : D₁ ⟶ D₂) : ((toDiscreteFibEqRel p).map f).uC = f.hom.left := rfl
/-- Unit isomorphism `𝟭 (DescentCategory p) ≅ toDiscreteFibEqRel p ⋙ toDescentCategory p`. -/
noncomputable def discreteFibUnitIso (p : E ⟶ B) :
    𝟭 (DescentCategory p) ≅ toDiscreteFibEqRel p ⋙ DiscreteFibEqRel.toDescentCategory p :=
  NatIso.ofComponents
    (fun D ↦
      let F : DiscreteFibEqRel p := (toDiscreteFibEqRel p).obj D
      let eOver : D.obj ≅ ((DiscreteFibEqRel.toDescentCategory p).obj F).obj :=
        Over.isoMk (Iso.refl D.obj.left) (id_comp D.obj.hom)
      isoMk (D := D) (E := (DiscreteFibEqRel.toDescentCategory p).obj F) eOver (by
        let rHom : pullback p (((DiscreteFibEqRel.toDescentCategory p).obj F).obj.hom ≫ p) ⟶
            F.rel := F.relIso.hom
        let mMap : pullback p (D.obj.hom ≫ p) ⟶ pullback p (F.γ ≫ p) :=
          pullback.map p (D.obj.hom ≫ p) p
            (((DiscreteFibEqRel.toDescentCategory p).obj F).obj.hom ≫ p)
            (𝟙 E) eOver.hom.left (𝟙 B) (by simp) (by simp [eOver, F])
        have hm_fst : mMap ≫ pullback.fst p (F.γ ≫ p) = pullback.fst p (D.obj.hom ≫ p) :=
          (pullback.lift_fst _ _ _).trans (comp_id _)
        have hm_snd : mMap ≫ pullback.snd p (F.γ ≫ p) = pullback.snd p (D.obj.hom ≫ p) :=
          (pullback.lift_snd _ _ _).trans (comp_id _)
        let idRel : pullback p (D.obj.hom ≫ p) ⟶ F.rel := 𝟙 (pullback p (D.obj.hom ≫ p))
        have hrel' : mMap ≫ F.relIso.hom = idRel :=
          F.isPullback_rel.hom_ext
            (by rw [assoc, F.relIso_hom_γR_fst, hm_fst]
                change _ = 𝟙 F.rel ≫ (F.γR ≫ pullback.fst p p)
                rw [id_comp]; exact ((pullback.lift_fst _ _ _).trans (comp_id _)).symm)
            (by rw [assoc, F.relIso_hom_d₂, hm_snd]
                change _ = 𝟙 _ ≫ pullback.snd p (D.obj.hom ≫ p); rw [id_comp])
        have hrel : pullback.map p (D.obj.hom ≫ p) p
            (((DiscreteFibEqRel.toDescentCategory p).obj F).obj.hom ≫ p)
            (𝟙 E) eOver.hom.left (𝟙 B) (by simp) (by simp [eOver, F]) ≫ rHom =
            𝟙 (pullback p (D.obj.hom ≫ p)) := hrel'
        exact (assoc _ _ _).symm.trans
          ((congrArg (· ≫ D.datum.act) hrel).trans ((id_comp _).trans (comp_id _).symm))))
    (fun f ↦ by
      apply hom_ext; apply Over.OverMorphism.ext
      simp only [Functor.id_map, Functor.comp_map, comp_hom, Over.comp_left,
        toDiscreteFibEqRel_map_uC, DiscreteFibEqRel.toDescentCategory_map_hom_left]
      have h1 {X : DescentCategory p} {e : X.obj ≅ ((DiscreteFibEqRel.toDescentCategory p).obj
          ((toDiscreteFibEqRel p).obj X)).obj} {w} :
          (((isoMk e w).hom).hom).left = e.hom.left := congrArg Over.Hom.left (isoMk_hom_hom e w)
      erw [h1, h1]
      exact (comp_id f.hom.left).trans (id_comp f.hom.left).symm)
/-- Counit natural isomorphism `toDescentCategory p ⋙ toDiscreteFibEqRel p ≅ 𝟭 _`. -/
noncomputable def discreteFibCounitIso (p : E ⟶ B) :
    DiscreteFibEqRel.toDescentCategory p ⋙ toDiscreteFibEqRel p ≅ 𝟭 (DiscreteFibEqRel p) :=
  NatIso.ofComponents
    (fun F ↦ DiscreteFibEqRel.isoMk (F₁ := (toDiscreteFibEqRel p).obj
      ((DiscreteFibEqRel.toDescentCategory p).obj F)) (F₂ := F) F.relIso (Iso.refl F.carrier)
      (id_comp F.γ)
      (by change F.relIso.hom ≫ F.d₁ = (F.relIso.hom ≫ F.d₁) ≫ 𝟙 F.carrier; rw [comp_id])
      (by change F.relIso.hom ≫ F.d₂ = pullback.snd p (F.γ ≫ p) ≫ 𝟙 F.carrier
          rw [comp_id, F.relIso_hom_d₂]))
    (fun f ↦ DiscreteFibEqRel.hom_ext (by change f.uC ≫ 𝟙 _ = 𝟙 _ ≫ f.uC; rw [comp_id, id_comp]))
/-- Categorical equivalence `DescentCategory p ≌ DiscreteFibEqRel p`. -/
@[expose]
noncomputable def equivDiscreteFibEqRel (p : E ⟶ B) :
    DescentCategory p ≌ DiscreteFibEqRel p :=
  _root_.CategoryTheory.Equivalence.mk (toDiscreteFibEqRel p)
    (DiscreteFibEqRel.toDescentCategory p)
    (discreteFibUnitIso p) (discreteFibCounitIso p)
@[simp, grind =] lemma equivDiscreteFibEqRel_functor (p : E ⟶ B) :
    (equivDiscreteFibEqRel p).functor = toDiscreteFibEqRel p := rfl
@[simp, grind =] lemma equivDiscreteFibEqRel_inverse (p : E ⟶ B) :
    (equivDiscreteFibEqRel p).inverse = DiscreteFibEqRel.toDescentCategory p := rfl
/-- `DescentCategory.toDiscreteFibEqRel p` is an equivalence of categories. -/
instance instIsEquivalenceToDiscreteFibEqRel (p : E ⟶ B) :
    (toDiscreteFibEqRel p).IsEquivalence := (equivDiscreteFibEqRel p).isEquivalence_functor
/-- `DiscreteFibEqRel.toDescentCategory p` is an equivalence of categories. -/
instance DiscreteFibEqRel.instIsEquivalenceToDescentCategory (p : E ⟶ B) :
    (DiscreteFibEqRel.toDescentCategory p).IsEquivalence :=
  (equivDiscreteFibEqRel p).isEquivalence_inverse
end DescentCategory
end DiscreteFibrations

section CoequalizerLeftAdjointAndJanelidzeTholen
/-- `C` satisfies `HasCoequalizersOfInternalEqRel C` if every internal equivalence relation in `C`
admits a coequalizer. -/
class HasCoequalizersOfInternalEqRel (C : Type u) [Category.{v} C] : Prop where
  /-- Existence of a coequalizer for every internal equivalence relation in `C`. -/
  hasCoequalizer : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), IsInternalEqRel r₁ r₂ → HasCoequalizer r₁ r₂
/-- Explicit `iff` characterization of `HasCoequalizersOfInternalEqRel`. -/
@[grind =] theorem hasCoequalizersOfInternalEqRel_iff (C : Type u) [Category.{v} C] :
    HasCoequalizersOfInternalEqRel C ↔
      ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), IsInternalEqRel r₁ r₂ → HasCoequalizer r₁ r₂ :=
  ⟨fun h ↦ h.hasCoequalizer, fun h ↦ ⟨h⟩⟩
/-- Every category with all coequalizers admits coequalizers of internal equivalence relations. -/
instance (priority := 100) instHasCoequalizersOfInternalEqRelOfHasCoequalizers
    {C : Type u} [Category.{v} C] [HasCoequalizers C] : HasCoequalizersOfInternalEqRel C where
  hasCoequalizer _ _ _ _ _ := inferInstance
/-- Every Barr-exact category admits coequalizers of internal equivalence relations. -/
theorem IsBarrExact.hasCoequalizersOfInternalEqRel {C : Type u} [Category.{v} C]
    (hC : IsBarrExact C) : HasCoequalizersOfInternalEqRel C where
  hasCoequalizer _ _ _ _ hr := by
    have : Regular C := hC.regular
    obtain ⟨_, _, hkp⟩ := hC.exists_isKernelPair hr
    exact Regular.hasCoequalizer_of_isKernelPair hkp

section WithCoequalizers
variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasCoequalizersOfInternalEqRel C]
/-- For `D : DescentCategory p`, `(D.datum.act, D.snd)` admits a coequalizer. -/
instance DescentCategory.instHasCoequalizerActSnd {E B : C} {p : E ⟶ B} (D : DescentCategory p) :
    HasCoequalizer D.datum.act D.snd :=
  HasCoequalizersOfInternalEqRel.hasCoequalizer D.datum.act D.snd D.isInternalEqRel
/-- For `F : DiscreteFibEqRel p`, `(F.d₁, F.d₂)` admits a coequalizer. -/
instance DiscreteFibEqRel.instHasCoequalizer {E B : C} {p : E ⟶ B} (F : DiscreteFibEqRel p) :
    HasCoequalizer F.d₁ F.d₂ :=
  HasCoequalizersOfInternalEqRel.hasCoequalizer F.d₁ F.d₂ F.isInternalEqRel
/-- Every kernel pair `(pullback.fst f f, pullback.snd f f)` in `C` admits a coequalizer. -/
scoped instance instHasCoequalizerKernelPair {X Y : C} (f : X ⟶ Y) :
    HasCoequalizer (pullback.fst f f) (pullback.snd f f) :=
  HasCoequalizersOfInternalEqRel.hasCoequalizer _ _ (IsKernelPair.of_hasPullback f).isInternalEqRel

namespace DescentCategory
variable {E B : C}
private noncomputable def coequalizerUniqueIso {p : E ⟶ B} (D : DescentCategory p) {A : C}
    {q : D.obj.left ⟶ A} {hq : D.datum.act ≫ q = D.snd ≫ q} (hc : IsColimit (Cofork.ofπ q hq)) :
    coequalizer D.datum.act D.snd ≅ A :=
  (coequalizerIsCoequalizer D.datum.act D.snd).coconePointUniqueUpToIso hc
private lemma π_coequalizerUniqueIso_hom {p : E ⟶ B} (D : DescentCategory p) {A : C}
    {q : D.obj.left ⟶ A} {hq : D.datum.act ≫ q = D.snd ≫ q} (hc : IsColimit (Cofork.ofπ q hq)) :
    coequalizer.π D.datum.act D.snd ≫ (coequalizerUniqueIso D hc).hom = q :=
  (coequalizerIsCoequalizer D.datum.act D.snd).comp_coconePointUniqueUpToIso_hom hc
    WalkingParallelPair.one
/-- Coequalizer left adjoint `DescentCategory p ⥤ Over B` sending `D` to
`coequalizer D.datum.act D.snd` over `B` via the descent of `D.obj.hom ≫ p`. -/
@[expose]
noncomputable def comparisonLeftAdjoint (p : E ⟶ B) : DescentCategory p ⥤ Over B where
  obj D := Over.mk (coequalizer.desc (D.obj.hom ≫ p) (by exact act_comp_hom_comp D))
  map {D₁ D₂} f := Over.homMk
    (coequalizer.desc (f.hom.left ≫ coequalizer.π D₂.datum.act D₂.snd) (by
      have hsnd : pullback.map p (D₁.obj.hom ≫ p) p (D₂.obj.hom ≫ p) (𝟙 E) f.hom.left (𝟙 B)
          (by simp) (by simp) ≫ D₂.snd = D₁.snd ≫ f.hom.left := pullback.lift_snd _ _ _
      rw [← assoc, ← f.map_act, assoc, coequalizer.condition, reassoc_of% hsnd]))
    (coequalizer.hom_ext (by
      dsimp only [Over.mk_hom]
      rw [coequalizer.π_desc_assoc, assoc, coequalizer.π_desc, coequalizer.π_desc,
        ← assoc f.hom.left, Over.w f.hom]))
  map_id _ := Over.OverMorphism.ext (coequalizer.hom_ext (by simp))
  map_comp _ _ := Over.OverMorphism.ext (coequalizer.hom_ext (by simp))
@[simp, grind =] lemma comparisonLeftAdjoint_obj_left (p : E ⟶ B) (D : DescentCategory p) :
    ((comparisonLeftAdjoint p).obj D).left = coequalizer D.datum.act D.snd := rfl
@[simp, grind =] lemma comparisonLeftAdjoint_obj_hom (p : E ⟶ B) (D : DescentCategory p) :
    ((comparisonLeftAdjoint p).obj D).hom =
      coequalizer.desc (D.obj.hom ≫ p) (by exact act_comp_hom_comp D) := rfl
@[reassoc] lemma π_comparisonLeftAdjoint_obj_hom (p : E ⟶ B)
    (D : DescentCategory p) :
    coequalizer.π D.datum.act D.snd ≫ ((comparisonLeftAdjoint p).obj D).hom =
      D.obj.hom ≫ p := coequalizer.π_desc _ _
@[reassoc (attr := simp)] lemma π_comparisonLeftAdjoint_map_left (p : E ⟶ B)
    {D₁ D₂ : DescentCategory p} (f : D₁ ⟶ D₂) :
    coequalizer.π D₁.datum.act D₁.snd ≫ ((comparisonLeftAdjoint p).map f).left =
      f.hom.left ≫ coequalizer.π D₂.datum.act D₂.snd := coequalizer.π_desc _ _
omit [HasCoequalizersOfInternalEqRel C] in
private lemma act_comp_hom_fst_eq {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (φ : D ⟶ (comparison p).obj X₀) :
    D.datum.act ≫ ((φ.hom.left : D.obj.left ⟶ pullback X₀.hom p) ≫ pullback.fst X₀.hom p) =
      D.snd ≫ ((φ.hom.left : D.obj.left ⟶ pullback X₀.hom p) ≫ pullback.fst X₀.hom p) := by
  let φHom : D.datum.Hom (TauCeti.DescentDatum.baseChange p X₀) := φ
  have h := φHom.map_act =≫ pullback.fst X₀.hom p
  simp only [assoc, TauCeti.DescentDatum.baseChange_act_fst, pullback.lift_snd_assoc] at h
  exact h.symm
/-- Lift a morphism `g : (comparisonLeftAdjoint p).obj D ⟶ X₀` across `comparisonAdjunction p`. -/
noncomputable def liftToComparisonAdj {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (g : (comparisonLeftAdjoint p).obj D ⟶ X₀) : D ⟶ (comparison p).obj X₀ :=
  let gLeft : coequalizer D.datum.act D.snd ⟶ X₀.left := g.left
  let fLeft : D.obj.left ⟶ pullback X₀.hom p :=
    pullback.lift (coequalizer.π D.datum.act D.snd ≫ gLeft) D.obj.hom (by
      have hg_w : gLeft ≫ X₀.hom = ((comparisonLeftAdjoint p).obj D).hom := Over.w g
      rw [assoc, hg_w, π_comparisonLeftAdjoint_obj_hom])
  let homOver : D.obj ⟶ ((comparison p).obj X₀).obj :=
    Over.homMk (V := ((comparison p).obj X₀).obj) fLeft (pullback.lift_snd _ _ _)
  { hom := homOver
    map_act := by
      let mMap : pullback p (D.obj.hom ≫ p) ⟶ pullback p (((Over.pullback p).obj X₀).hom ≫ p) :=
        pullback.map p (D.obj.hom ≫ p) p (((comparison p).obj X₀).obj.hom ≫ p)
          (𝟙 E) homOver.left (𝟙 B) (by simp) (by simp [homOver, fLeft])
      have hm_snd : mMap ≫ pullback.snd p (((Over.pullback p).obj X₀).hom ≫ p) =
          D.snd ≫ fLeft := pullback.lift_snd _ _ _
      have hm_fst : mMap ≫ pullback.fst p (((Over.pullback p).obj X₀).hom ≫ p) =
          pullback.fst p (D.obj.hom ≫ p) := (pullback.lift_fst _ _ _).trans (comp_id _)
      have hact : (mMap ≫ (TauCeti.DescentDatum.baseChange p X₀).act :
          pullback p (D.obj.hom ≫ p) ⟶ pullback X₀.hom p) = D.datum.act ≫ fLeft :=
        pullback.hom_ext
          (by
            change (mMap ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ pullback.fst X₀.hom p = _
            rw [assoc, TauCeti.DescentDatum.baseChange_act_fst, ← assoc, hm_snd]
            have hf_fst : fLeft ≫ pullback.fst X₀.hom p =
                coequalizer.π D.datum.act D.snd ≫ gLeft := pullback.lift_fst _ _ _
            rw [assoc, hf_fst, assoc, hf_fst, coequalizer.condition_assoc])
          (by
            change (mMap ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ pullback.snd X₀.hom p = _
            have hf_snd : fLeft ≫ pullback.snd X₀.hom p = D.obj.hom := pullback.lift_snd _ _ _
            rw [assoc, TauCeti.DescentDatum.baseChange_act_snd, hm_fst, assoc, hf_snd,
              D.datum.act_hom])
      exact hact }
@[reassoc]
lemma liftToComparisonAdj_hom_left_fst {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (g : (comparisonLeftAdjoint p).obj D ⟶ X₀) :
    (((liftToComparisonAdj g).hom).left : D.obj.left ⟶ pullback X₀.hom p) ≫
      pullback.fst X₀.hom p =
      coequalizer.π D.datum.act D.snd ≫
        (g.left : coequalizer D.datum.act D.snd ⟶ X₀.left) :=
  pullback.lift_fst _ _ _
@[reassoc]
lemma liftToComparisonAdj_hom_left_snd {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (g : (comparisonLeftAdjoint p).obj D ⟶ X₀) :
    (((liftToComparisonAdj g).hom).left : D.obj.left ⟶ pullback X₀.hom p) ≫
      pullback.snd X₀.hom p = D.obj.hom :=
  pullback.lift_snd _ _ _
/-- Inverse of `liftToComparisonAdj`: descend `φ : D ⟶ (comparison p).obj X₀` to `Over B`. -/
noncomputable def descFromComparisonAdj {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (φ : D ⟶ (comparison p).obj X₀) : (comparisonLeftAdjoint p).obj D ⟶ X₀ :=
  let φLeft : D.obj.left ⟶ pullback X₀.hom p := φ.hom.left
  have hact : D.datum.act ≫ (φLeft ≫ pullback.fst X₀.hom p) =
      D.snd ≫ (φLeft ≫ pullback.fst X₀.hom p) := act_comp_hom_fst_eq φ
  Over.homMk (U := (comparisonLeftAdjoint p).obj D) (V := X₀)
    (coequalizer.desc (φLeft ≫ pullback.fst X₀.hom p) hact)
    (coequalizer.hom_ext (by
      dsimp only [comparisonLeftAdjoint_obj_left, comparisonLeftAdjoint_obj_hom]
      have hφ_w : φLeft ≫ pullback.snd X₀.hom p = D.obj.hom := Over.w φ.hom
      rw [coequalizer.π_desc_assoc, coequalizer.π_desc, assoc, pullback.condition,
        ← assoc, hφ_w]))
@[reassoc]
lemma π_descFromComparisonAdj_left {p : E ⟶ B} {D : DescentCategory p} {X₀ : Over B}
    (φ : D ⟶ (comparison p).obj X₀) :
    coequalizer.π D.datum.act D.snd ≫
      ((descFromComparisonAdj φ).left : coequalizer D.datum.act D.snd ⟶ X₀.left) =
      (φ.hom.left : D.obj.left ⟶ pullback X₀.hom p) ≫ pullback.fst X₀.hom p :=
  coequalizer.π_desc _ _
/-- Hom-set equivalence `((comparisonLeftAdjoint p).obj D ⟶ X₀) ≃ (D ⟶ (comparison p).obj X₀)`. -/
@[expose]
noncomputable def comparisonHomEquiv (p : E ⟶ B) (D : DescentCategory p) (X₀ : Over B) :
    ((comparisonLeftAdjoint p).obj D ⟶ X₀) ≃ (D ⟶ (comparison p).obj X₀) where
  toFun := liftToComparisonAdj
  invFun := descFromComparisonAdj
  left_inv g := Over.OverMorphism.ext (coequalizer.hom_ext (by
    exact (π_descFromComparisonAdj_left (liftToComparisonAdj g)).trans
      (liftToComparisonAdj_hom_left_fst g)))
  right_inv φ := by
    apply hom_ext; apply Over.OverMorphism.ext
    refine pullback.hom_ext (f := X₀.hom) (g := p) ?_ ?_
    · exact (liftToComparisonAdj_hom_left_fst _).trans (π_descFromComparisonAdj_left φ)
    · exact (liftToComparisonAdj_hom_left_snd _).trans (Over.w φ.hom).symm
@[simp] lemma comparisonHomEquiv_apply (p : E ⟶ B) (D : DescentCategory p) (X₀ : Over B)
    (g : (comparisonLeftAdjoint p).obj D ⟶ X₀) :
    comparisonHomEquiv p D X₀ g = liftToComparisonAdj g := rfl
@[simp] lemma comparisonHomEquiv_symm_apply (p : E ⟶ B) (D : DescentCategory p) (X₀ : Over B)
    (φ : D ⟶ (comparison p).obj X₀) :
    (comparisonHomEquiv p D X₀).symm φ = descFromComparisonAdj φ := rfl
/-- Canonical adjunction `comparisonLeftAdjoint p ⊣ comparison p`. -/
noncomputable def comparisonAdjunction (p : E ⟶ B) :
    comparisonLeftAdjoint p ⊣ comparison p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := comparisonHomEquiv p
      homEquiv_naturality_left_symm := fun {D₁ D₂ X₀} f φ ↦
        Over.OverMorphism.ext (coequalizer.hom_ext (
          (π_descFromComparisonAdj_left (f ≫ φ)).trans
            ((congrArg (· ≫ pullback.fst X₀.hom p) (congrArg Over.Hom.left (comp_hom f φ))).trans
              ((assoc _ _ _).trans ((congrArg (f.hom.left ≫ ·)
                (π_descFromComparisonAdj_left φ).symm).trans
                ((assoc _ _ _).symm.trans ((congrArg (· ≫ (descFromComparisonAdj φ).left)
                  (π_comparisonLeftAdjoint_map_left p f).symm).trans (assoc _ _ _))))))))
      homEquiv_naturality_right := fun {D X₀ Y₀} g h ↦ by
        apply hom_ext; apply Over.OverMorphism.ext
        have hcomp : (((liftToComparisonAdj g ≫ (comparison p).map h).hom).left :
            D.obj.left ⟶ pullback Y₀.hom p) =
            (liftToComparisonAdj g).hom.left ≫ ((Over.pullback p).map h).left :=
          congrArg Over.Hom.left ((comp_hom _ _).trans (congrArg (_ ≫ ·) (comparison_map_hom h)))
        refine pullback.hom_ext (f := Y₀.hom) (g := p)
          ((liftToComparisonAdj_hom_left_fst (g ≫ h)).trans ((assoc _ _ h.left).symm.trans
            ((congrArg (· ≫ h.left) (liftToComparisonAdj_hom_left_fst g).symm).trans
              ((assoc _ _ h.left).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _ :
                ((Over.pullback p).map h).left ≫ _ = _).symm).trans ((assoc _ _ _).symm.trans
                (congrArg (· ≫ _) hcomp.symm)))))))
          ((liftToComparisonAdj_hom_left_snd (g ≫ h)).trans
            ((liftToComparisonAdj_hom_left_snd g).symm.trans ((congrArg (_ ≫ ·)
              (pullback.lift_snd _ _ _ : ((Over.pullback p).map h).left ≫ _ = _).symm).trans
              ((assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp.symm))))) }
@[reassoc]
lemma comparisonAdjunction_unit_app_hom_left_fst (p : E ⟶ B) (D : DescentCategory p) :
    ((((comparisonAdjunction p).unit.app D).hom).left :
      D.obj.left ⟶ pullback (((comparisonLeftAdjoint p).obj D).hom) p) ≫
      pullback.fst (((comparisonLeftAdjoint p).obj D).hom) p =
      coequalizer.π D.datum.act D.snd :=
  (congrArg (fun φ ↦ φ.hom.left ≫ pullback.fst _ _)
    (Adjunction.mkOfHomEquiv_unit_app _ D :
      (comparisonAdjunction p).unit.app D =
        liftToComparisonAdj (𝟙 ((comparisonLeftAdjoint p).obj D)))).trans
    ((liftToComparisonAdj_hom_left_fst (𝟙 ((comparisonLeftAdjoint p).obj D))).trans (comp_id _))
@[reassoc]
lemma comparisonAdjunction_unit_app_hom_left_snd (p : E ⟶ B) (D : DescentCategory p) :
    ((((comparisonAdjunction p).unit.app D).hom).left :
      D.obj.left ⟶ pullback (((comparisonLeftAdjoint p).obj D).hom) p) ≫
      pullback.snd (((comparisonLeftAdjoint p).obj D).hom) p = D.obj.hom :=
  Over.w ((comparisonAdjunction p).unit.app D).hom
@[reassoc]
lemma π_comparisonAdjunction_counit_app_left (p : E ⟶ B) (X₀ : Over B) :
    coequalizer.π (((comparison p).obj X₀).datum.act) (((comparison p).obj X₀).snd) ≫
      (((comparisonAdjunction p).counit.app X₀).left :
        coequalizer (((comparison p).obj X₀).datum.act) (((comparison p).obj X₀).snd) ⟶ X₀.left) =
      pullback.fst X₀.hom p :=
  (congrArg (coequalizer.π _ _ ≫ Over.Hom.left ·)
    (Adjunction.mkOfHomEquiv_counit_app _ X₀ :
      (comparisonAdjunction p).counit.app X₀ =
        descFromComparisonAdj (𝟙 ((comparison p).obj X₀)))).trans
    ((π_descFromComparisonAdj_left _).trans
      ((congrArg (Over.Hom.left · ≫ _) (id_hom ((comparison p).obj X₀))).trans
        ((congrArg (· ≫ _) (Over.id_left _)).trans (id_comp _))))
/-- When `[IsRegularEpi p]`, `((comparisonLeftAdjoint p).obj D).hom` coincides with the morphism
between coequalizers induced by `(pullback.map ..., D.obj.hom)` into `(B, p)`. -/
theorem comparisonLeftAdjoint_obj_hom_eq_coequalizer_desc (p : E ⟶ B) [IsRegularEpi p]
    (D : DescentCategory p) :
    ∃ (hcond : D.datum.act ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) =
        D.snd ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p))),
      ((comparisonLeftAdjoint p).obj D).hom =
        coequalizer.desc (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) hcond ≫
          coequalizer.desc p pullback.condition ∧
      IsIso (coequalizer.desc p pullback.condition) := by
  let γR := pullback.map p (D.obj.hom ≫ p) p p (𝟙 E) D.obj.hom (𝟙 B) (by simp) (by simp)
  have h₁ : γR ≫ pullback.fst p p = D.datum.act ≫ D.obj.hom := by
    rw [pullback.lift_fst, comp_id, D.datum.act_hom]
  have h₂ : γR ≫ pullback.snd p p = D.snd ≫ D.obj.hom := by rw [pullback.lift_snd, snd_def]
  have hcond : D.datum.act ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) =
      D.snd ≫ (D.obj.hom ≫ coequalizer.π (pullback.fst p p) (pullback.snd p p)) := by
    rw [← assoc, ← h₁, assoc, coequalizer.condition, ← assoc, h₂, assoc]
  have : EffectiveEpi p := inferInstance
  let hc : IsColimit (Cofork.ofπ p (pullback.condition (f := p) (g := p))) :=
    isColimitCoforkOfEffectiveEpi p _ (pullback.isLimit p p)
  let eB : coequalizer (pullback.fst p p) (pullback.snd p p) ≅ B :=
    (coequalizerIsCoequalizer (pullback.fst p p) (pullback.snd p p)).coconePointUniqueUpToIso hc
  have heB : eB.hom = coequalizer.desc p pullback.condition := coequalizer.hom_ext (by
    rw [coequalizer.π_desc]
    exact (coequalizerIsCoequalizer (pullback.fst p p)
      (pullback.snd p p)).comp_coconePointUniqueUpToIso_hom hc WalkingParallelPair.one)
  have hiso : IsIso (coequalizer.desc p pullback.condition) := by rw [← heB]; infer_instance
  exact ⟨hcond, coequalizer.hom_ext (by
    rw [π_comparisonLeftAdjoint_obj_hom, coequalizer.π_desc_assoc, assoc, coequalizer.π_desc]),
    hiso⟩
end DescentCategory

namespace DiscreteFibEqRel
variable {E B : C}
/-- Coequalizer functor `DiscreteFibEqRel p ⥤ Over B` sending `(C, γ, R, d₁, d₂, γR)` to
`coequalizer d₁ d₂` over `B` via the descent of `γ ≫ p`. -/
@[expose]
noncomputable def coequalizerFunctor (p : E ⟶ B) : DiscreteFibEqRel p ⥤ Over B where
  obj F := Over.mk (coequalizer.desc (F.γ ≫ p) F.d₁_γ_p_eq_d₂_γ_p)
  map {F₁ F₂} f := Over.homMk
    (coequalizer.desc (f.uC ≫ coequalizer.π F₂.d₁ F₂.d₂) (by
      rw [← assoc, ← f.uR_d₁, assoc, coequalizer.condition, ← assoc, f.uR_d₂, assoc]))
    (coequalizer.hom_ext (by
      dsimp only [Over.mk_hom]
      rw [coequalizer.π_desc_assoc, assoc, coequalizer.π_desc, coequalizer.π_desc,
        ← assoc f.uC, f.uC_γ]))
  map_id _ := Over.OverMorphism.ext (coequalizer.hom_ext (by simp))
  map_comp _ _ := Over.OverMorphism.ext (coequalizer.hom_ext (by simp))
@[simp, grind =] lemma coequalizerFunctor_obj_left (p : E ⟶ B) (F : DiscreteFibEqRel p) :
    ((coequalizerFunctor p).obj F).left = coequalizer F.d₁ F.d₂ := rfl
@[simp, grind =] lemma coequalizerFunctor_obj_hom (p : E ⟶ B) (F : DiscreteFibEqRel p) :
    ((coequalizerFunctor p).obj F).hom = coequalizer.desc (F.γ ≫ p) F.d₁_γ_p_eq_d₂_γ_p := rfl
@[reassoc] lemma π_coequalizerFunctor_obj_hom (p : E ⟶ B) (F : DiscreteFibEqRel p) :
    coequalizer.π F.d₁ F.d₂ ≫ ((coequalizerFunctor p).obj F).hom = F.γ ≫ p :=
  coequalizer.π_desc _ _
@[reassoc (attr := simp)] lemma π_coequalizerFunctor_map_left (p : E ⟶ B)
    {F₁ F₂ : DiscreteFibEqRel p} (f : F₁ ⟶ F₂) :
    coequalizer.π F₁.d₁ F₁.d₂ ≫ ((coequalizerFunctor p).map f).left =
      f.uC ≫ coequalizer.π F₂.d₁ F₂.d₂ := coequalizer.π_desc _ _
/-- Natural isomorphism `coequalizerFunctor p ≅ toDescentCategory p ⋙ comparisonLeftAdjoint p`. -/
@[expose] noncomputable def coequalizerFunctorIso (p : E ⟶ B) :
    coequalizerFunctor p ≅
      toDescentCategory p ⋙ DescentCategory.comparisonLeftAdjoint p := by
  let DF (F : DiscreteFibEqRel p) : DescentCategory p := (toDescentCategory p).obj F
  let πDF (F : DiscreteFibEqRel p) : F.carrier ⟶ coequalizer (DF F).datum.act (DF F).snd :=
    coequalizer.π (DF F).datum.act (DF F).snd
  let πF (F : DiscreteFibEqRel p) : (DF F).obj.left ⟶ coequalizer F.d₁ F.d₂ :=
    coequalizer.π F.d₁ F.d₂
  have hfwd (F : DiscreteFibEqRel p) : F.d₁ ≫ πDF F = F.d₂ ≫ πDF F := by
    rw [← cancel_epi F.relIso.hom, ← assoc]
    have hact : F.relIso.hom ≫ F.d₁ = (DF F).datum.act := rfl
    have hd₂ : F.relIso.hom ≫ F.d₂ = (DF F).snd := F.relIso_hom_d₂
    rw [hact, ← assoc, hd₂]; exact coequalizer.condition (DF F).datum.act (DF F).snd
  have hinv (F : DiscreteFibEqRel p) : (DF F).datum.act ≫ πF F = (DF F).snd ≫ πF F := by
    change (F.relIso.hom ≫ F.d₁) ≫ coequalizer.π F.d₁ F.d₂ =
      pullback.snd p (F.γ ≫ p) ≫ coequalizer.π F.d₁ F.d₂
    rw [assoc, coequalizer.condition, ← F.relIso_hom_d₂_assoc]
  let eLeft (F : DiscreteFibEqRel p) :
      coequalizer F.d₁ F.d₂ ≅ coequalizer (DF F).datum.act (DF F).snd :=
    { hom := coequalizer.desc (πDF F) (hfwd F), inv := coequalizer.desc (πF F) (hinv F)
      hom_inv_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, comp_id]; exact coequalizer.π_desc (πF F) (hinv F))
      inv_hom_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, comp_id]; exact coequalizer.π_desc (πDF F) (hfwd F)) }
  let homDF (F : DiscreteFibEqRel p) : coequalizer (DF F).datum.act (DF F).snd ⟶ B :=
    ((DescentCategory.comparisonLeftAdjoint p).obj (DF F)).hom
  have hew (F : DiscreteFibEqRel p) :
      (eLeft F).hom ≫ homDF F = ((coequalizerFunctor p).obj F).hom :=
    coequalizer.hom_ext (by
      rw [coequalizer.π_desc_assoc, π_coequalizerFunctor_obj_hom]
      exact DescentCategory.π_comparisonLeftAdjoint_obj_hom p (DF F))
  refine NatIso.ofComponents
    (fun F ↦ Over.isoMk (f := (coequalizerFunctor p).obj F)
      (g := (DescentCategory.comparisonLeftAdjoint p).obj (DF F)) (eLeft F) (hew F))
    (fun {F₁ F₂} f ↦ Over.OverMorphism.ext (coequalizer.hom_ext ?_))
  have h₁ : coequalizer.π F₁.d₁ F₁.d₂ ≫ (eLeft F₁).hom = πDF F₁ := coequalizer.π_desc _ _
  have h₂ : coequalizer.π F₂.d₁ F₂.d₂ ≫ (eLeft F₂).hom = πDF F₂ := coequalizer.π_desc _ _
  let mapL : coequalizer F₁.d₁ F₁.d₂ ⟶ coequalizer F₂.d₁ F₂.d₂ :=
    ((coequalizerFunctor p).map f).left
  let mapR : coequalizer (DF F₁).datum.act (DF F₁).snd ⟶
      coequalizer (DF F₂).datum.act (DF F₂).snd :=
    ((DescentCategory.comparisonLeftAdjoint p).map ((toDescentCategory p).map f)).left
  have hmL : coequalizer.π F₁.d₁ F₁.d₂ ≫ mapL = f.uC ≫ coequalizer.π F₂.d₁ F₂.d₂ :=
    π_coequalizerFunctor_map_left p f
  have hmR : πDF F₁ ≫ mapR = f.uC ≫ πDF F₂ :=
    DescentCategory.π_comparisonLeftAdjoint_map_left p ((toDescentCategory p).map f)
  change coequalizer.π F₁.d₁ F₁.d₂ ≫ mapL ≫ (eLeft F₂).hom =
    coequalizer.π F₁.d₁ F₁.d₂ ≫ (eLeft F₁).hom ≫ mapR
  rw [← assoc, hmL, assoc, h₂, ← assoc, h₁, hmR]
end DiscreteFibEqRel

namespace DescentCategory
variable {E B : C}
private lemma hasEffectiveDescent_of_unit_counit_isIso {p : E ⟶ B}
    (hcounit : ∀ X₀ : Over B, IsIso ((comparisonAdjunction p).counit.app X₀))
    (hunit : ∀ D : DescentCategory p, IsIso ((comparisonAdjunction p).unit.app D)) :
    HasEffectiveDescent p :=
  (hasEffectiveDescent_iff p).mpr
    (@Adjunction.toEquivalence _ _ _ _ _ _ (comparisonAdjunction p)
      hunit hcounit).isEquivalence_inverse
private lemma isIso_comparisonAdjunction_unit_app {p : E ⟶ B} (hp : HasEffectiveDescent p)
    (D : DescentCategory p) : IsIso ((comparisonAdjunction p).unit.app D) := by
  rw [hasEffectiveDescent_iff] at hp
  have : (comparisonLeftAdjoint p).IsEquivalence :=
    (comparisonAdjunction p).isEquivalence_left_of_isEquivalence_right
  infer_instance
/-- **Conservativity Criterion for Effective Descent**: `HasEffectiveDescent p` holds iff `p` is a
descent morphism and `comparisonLeftAdjoint p` reflects isomorphisms. -/
theorem hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms (p : E ⟶ B) :
    HasEffectiveDescent p ↔
      IsDescentMorphism p ∧ (comparisonLeftAdjoint p).ReflectsIsomorphisms := by
  refine ⟨fun h ↦ ⟨h.isDescentMorphism, ?_⟩, fun ⟨hDesc, _⟩ ↦ ?_⟩
  · rw [hasEffectiveDescent_iff] at h
    have : (comparisonLeftAdjoint p).IsEquivalence :=
      (comparisonAdjunction p).isEquivalence_left_of_isEquivalence_right
    infer_instance
  · have : (comparison p).Full := hDesc.1
    have : (comparison p).Faithful := hDesc.2
    refine hasEffectiveDescent_of_unit_counit_isIso (fun _ ↦ inferInstance) fun D ↦ ?_
    have htri := (comparisonAdjunction p).left_triangle_components D
    have hmap : IsIso ((comparisonLeftAdjoint p).map ((comparisonAdjunction p).unit.app D)) := by
      have hid : IsIso ((comparisonLeftAdjoint p).map ((comparisonAdjunction p).unit.app D) ≫
          (comparisonAdjunction p).counit.app ((comparisonLeftAdjoint p).obj D)) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right
        ((comparisonLeftAdjoint p).map ((comparisonAdjunction p).unit.app D))
        ((comparisonAdjunction p).counit.app ((comparisonLeftAdjoint p).obj D))
    exact isIso_of_reflects_iso ((comparisonAdjunction p).unit.app D) (comparisonLeftAdjoint p)
end DescentCategory

/-- Equivalent conservativity criterion via `DiscreteFibEqRel.coequalizerFunctor p`. -/
theorem DiscreteFibEqRel.hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms
    {E B : C} (p : E ⟶ B) :
    DescentCategory.HasEffectiveDescent p ↔
      DescentCategory.IsDescentMorphism p ∧
        (DiscreteFibEqRel.coequalizerFunctor p).ReflectsIsomorphisms := by
  rw [DescentCategory.hasEffectiveDescent_iff_isDescentMorphism_and_reflectsIsomorphisms]
  refine and_congr_right' ⟨fun _ ↦ reflectsIsomorphisms_of_iso (coequalizerFunctorIso p).symm,
    fun _ ↦ ?_⟩
  have : (toDescentCategory p ⋙ DescentCategory.comparisonLeftAdjoint p).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (coequalizerFunctorIso p)
  have : (DescentCategory.toDiscreteFibEqRel p ⋙
      (toDescentCategory p ⋙ DescentCategory.comparisonLeftAdjoint p)).ReflectsIsomorphisms :=
    inferInstance
  exact reflectsIsomorphisms_of_iso ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (DescentCategory.discreteFibUnitIso p)
      (DescentCategory.comparisonLeftAdjoint p) ≪≫ Functor.associator _ _ _).symm

namespace DescentCategory
variable {E B : C}
/-- **Janelidze–Tholen Characterization of Descent Morphisms**: `p : E ⟶ B` is a descent morphism
if and only if `p` is a universally effective epimorphism. -/
theorem isDescentMorphism_iff_universalEffectiveEpi (p : E ⟶ B) :
    IsDescentMorphism p ↔ UniversalEffectiveEpi p := by
  refine ⟨fun hp ↦ ?_, fun _ ↦ isDescentMorphism_of_universalEffectiveEpi p⟩
  rw [universalEffectiveEpi_iff_forall_pullback_fst]; intro A α
  have : (comparison p).Full := hp.1; have : (comparison p).Faithful := hp.2
  let X₀ : Over B := Over.mk α; let D₀ : DescentCategory p := (comparison p).obj X₀
  have : IsIso ((comparisonAdjunction p).counit.app X₀) := inferInstance
  let εLeft : coequalizer D₀.datum.act D₀.snd ⟶ A := ((comparisonAdjunction p).counit.app X₀).left
  have : IsIso εLeft :=
    inferInstanceAs (IsIso ((Over.forget B).map ((comparisonAdjunction p).counit.app X₀)))
  let eC : coequalizer D₀.datum.act D₀.snd ≅ A := asIso εLeft
  have heC : coequalizer.π D₀.datum.act D₀.snd ≫ eC.hom = (pullback.fst α p : D₀.obj.left ⟶ A) :=
    π_comparisonAdjunction_counit_app_left p X₀
  have hw : D₀.datum.act ≫ (pullback.fst α p : D₀.obj.left ⟶ A) =
      D₀.snd ≫ (pullback.fst α p : D₀.obj.left ⟶ A) := by rw [← heC, coequalizer.condition_assoc]
  let hc : IsColimit (Cofork.ofπ (pullback.fst α p : D₀.obj.left ⟶ A) hw) :=
    IsColimit.ofIsoColimit (coequalizerIsCoequalizer D₀.datum.act D₀.snd) (Cofork.ext eC heC)
  have : IsRegularEpi (pullback.fst α p) := ⟨⟨⟨_, D₀.datum.act, D₀.snd, hw, hc⟩⟩⟩
  infer_instance
/-- **Janelidze–Tholen Pullback-Regular-Epimorphism Characterization**: `p : E ⟶ B` is a descent
morphism if and only if every pullback of `p` is a regular epimorphism. -/
theorem isDescentMorphism_iff_forall_isPullback_isRegularEpi (p : E ⟶ B) :
    IsDescentMorphism p ↔
      ∀ ⦃P A : C⦄ {fst : P ⟶ A} {snd : P ⟶ E} {α : A ⟶ B},
        IsPullback fst snd α p → IsRegularEpi fst := by
  rw [isDescentMorphism_iff_universalEffectiveEpi, universalEffectiveEpi_iff]
  refine ⟨fun h P A fst snd α hp ↦ (isRegularEpi_iff_effectiveEpi fst).mpr (h hp),
    fun h P A fst snd α hp ↦ ?_⟩
  have := h hp; infer_instance
/-- Under `[HasCoequalizersOfInternalEqRel C]`, `IsDescentMorphism p` holds if and only if
`_root_.CategoryTheory.IsStableRegularEpi p` holds. -/
theorem isDescentMorphism_iff_isStableRegularEpi (p : E ⟶ B) :
    IsDescentMorphism p ↔ _root_.CategoryTheory.IsStableRegularEpi p := by
  rw [isDescentMorphism_iff_forall_isPullback_isRegularEpi,
    _root_.CategoryTheory.isStableRegularEpi_iff]
/-- When `C` has coequalizers of internal equivalence relations, `descentMorphisms C` coincides
with `MorphismProperty.universalEffectiveEpimorphisms C`. -/
@[simp, grind =] theorem descentMorphisms_eq_universalEffectiveEpimorphisms :
    descentMorphisms C = MorphismProperty.universalEffectiveEpimorphisms C := by
  ext _ _ p; exact isDescentMorphism_iff_universalEffectiveEpi p
/-- `descentMorphisms C` is stable under base change under `[HasCoequalizersOfInternalEqRel C]`. -/
instance instIsStableUnderBaseChangeDescentMorphisms :
    (descentMorphisms C).IsStableUnderBaseChange := by
  rw [descentMorphisms_eq_universalEffectiveEpimorphisms]; infer_instance
end DescentCategory
end WithCoequalizers
end CoequalizerLeftAdjointAndJanelidzeTholen

section BaseChangeReduction
variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasCoequalizersOfInternalEqRel C]
namespace DescentCategory
/-- If `HasEffectiveDescent p`, then for any `D : DescentCategory p`, coequalizer
`q : D.obj.left ⟶ A` of `(D.datum.act, D.snd)`, and `α : A ⟶ B` with `q ≫ α = D.obj.hom ≫ p`,
`IsIso α → IsIso D.obj.hom`. -/
theorem HasEffectiveDescent.isIso_hom_of_isColimit_cofork {E B : C} {p : E ⟶ B}
    (hp : HasEffectiveDescent p) (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
    (hq : D.datum.act ≫ q = D.snd ≫ q) (hc : IsColimit (Cofork.ofπ q hq)) (α : A ⟶ B)
    (hcomm : q ≫ α = D.obj.hom ≫ p) [IsIso α] : IsIso D.obj.hom := by
  have : IsIso ((comparisonAdjunction p).unit.app D) := isIso_comparisonAdjunction_unit_app hp D
  let eOver : (comparisonLeftAdjoint p).obj D ≅ Over.mk α :=
    Over.isoMk (f := (comparisonLeftAdjoint p).obj D) (g := Over.mk α) (coequalizerUniqueIso D hc)
      (coequalizer.hom_ext (by
        dsimp only [comparisonLeftAdjoint_obj_left, comparisonLeftAdjoint_obj_hom, Over.mk_hom]
        rw [← assoc, π_coequalizerUniqueIso_hom, hcomm, coequalizer.π_desc]))
  let φ : D ⟶ (comparison p).obj (Over.mk α) :=
    (comparisonAdjunction p).unit.app D ≫ (comparison p).map eOver.hom
  have : IsIso φ := inferInstance; have : IsIso φ.hom := inferInstance
  let φLeft : D.obj.left ⟶ pullback α p := φ.hom.left
  have : IsIso φLeft := inferInstanceAs (IsIso ((Over.forget E).map φ.hom))
  have : IsIso (pullback.snd α p) := inferInstance
  have hfac : φLeft ≫ pullback.snd α p = D.obj.hom := Over.w φ.hom
  rw [← hfac]; infer_instance
omit [HasCoequalizersOfInternalEqRel C] in
private lemma isIso_overBaseChangeActionComparison {E B : C} {p : E ⟶ B}
    {X₀ : Over B} {D : DescentCategory p}
    (u : TauCeti.DescentDatum.Hom D.datum (TauCeti.DescentDatum.baseChange p X₀)) :
    IsIso (TauCeti.DescentDatum.overBaseChangeActionComparison u) := by
  let uLeft : D.obj.left ⟶ pullback X₀.hom p := u.hom.left
  have hu_snd : uLeft ≫ pullback.snd X₀.hom p = D.obj.hom := Over.w u.hom
  have hcond₁ : (D.snd ≫ uLeft ≫ pullback.fst X₀.hom p) ≫ X₀.hom =
      pullback.fst p (D.obj.hom ≫ p) ≫ p := by
    rw [assoc, assoc, pullback.condition, ← assoc uLeft, hu_snd, snd_def]
    exact (pullback.condition (f := p) (g := D.obj.hom ≫ p)).symm
  let κInv : pullback p (D.obj.hom ≫ p) ⟶
      pullback (pullback.fst X₀.hom p) (u.hom.left ≫ pullback.fst X₀.hom p) :=
    pullback.lift (pullback.lift (D.snd ≫ uLeft ≫ pullback.fst X₀.hom p)
      (pullback.fst p (D.obj.hom ≫ p)) hcond₁) D.snd (by rw [pullback.lift_fst])
  refine ⟨⟨κInv, ?_, ?_⟩⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [κInv, uLeft, assoc, pullback.lift_fst, id_comp, snd_def,
        TauCeti.DescentDatum.overBaseChangeActionComparison_snd_assoc]
      exact (pullback.condition (f := pullback.fst X₀.hom p)
        (g := u.hom.left ≫ pullback.fst X₀.hom p)).symm
    · simp only [κInv, assoc, pullback.lift_fst, pullback.lift_snd, id_comp,
        TauCeti.DescentDatum.overBaseChangeActionComparison_fst]
    · simp only [κInv, assoc, pullback.lift_snd, id_comp, snd_def,
        TauCeti.DescentDatum.overBaseChangeActionComparison_snd]
  · refine pullback.hom_ext ?_ ?_
    · rw [assoc, TauCeti.DescentDatum.overBaseChangeActionComparison_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, id_comp]
    · rw [assoc, TauCeti.DescentDatum.overBaseChangeActionComparison_snd,
        pullback.lift_snd, id_comp, snd_def]
omit [HasPullbacks C] [HasCoequalizersOfInternalEqRel C] in
private noncomputable def isColimitCoforkPrecompIso {R' R X Q : C} (e : R' ≅ R)
    {r₁ r₂ : R ⟶ X} {r₁' r₂' : R' ⟶ X} (hr₁ : r₁' = e.hom ≫ r₁) (hr₂ : r₂' = e.hom ≫ r₂)
    {q : X ⟶ Q} {hq : r₁ ≫ q = r₂ ≫ q} (hq' : r₁' ≫ q = r₂' ≫ q)
    (hc : IsColimit (Cofork.ofπ q hq)) : IsColimit (Cofork.ofπ q hq') :=
  Cofork.IsColimit.mk _
    (fun s ↦ hc.desc (Cofork.ofπ s.π
      (by rw [← cancel_epi e.hom, ← assoc, ← hr₁, ← assoc, ← hr₂]; exact s.condition)))
    (fun s ↦ Cofork.IsColimit.π_desc hc)
    (fun s m hm ↦ Cofork.IsColimit.hom_ext hc
      (hm.trans (Cofork.IsColimit.π_desc hc : q ≫ _ = s.π).symm))
/-- **Base-Change Reduction Criterion (`MorphismProperty` form)**: if `P : MorphismProperty C` is
stable under base change, contained in `IsDescentMorphism`, and satisfies
`IsIso α → IsIso D.obj.hom` for every `p` in `P`, then every `p` in `P` satisfies
`HasEffectiveDescent`. -/
theorem hasEffectiveDescent_of_morphismProperty_isIso_hom
    (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    (hDesc : ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → IsDescentMorphism p)
    (hIso : ∀ ⦃E B : C⦄ (p : E ⟶ B), P p →
      ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A) (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) →
        ∀ (α : A ⟶ B), q ≫ α = D.obj.hom ≫ p → IsIso α → IsIso D.obj.hom) :
    ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → HasEffectiveDescent p := by
  intro E B p hp
  have hDp : IsDescentMorphism p := hDesc p hp
  have : (comparison p).Full := hDp.1; have : (comparison p).Faithful := hDp.2
  refine hasEffectiveDescent_of_unit_counit_isIso (fun _ ↦ inferInstance) fun D ↦ ?_
  let X₀ : Over B := (comparisonLeftAdjoint p).obj D
  let A : C := coequalizer D.datum.act D.snd
  let q : D.obj.left ⟶ A := coequalizer.π D.datum.act D.snd
  let u : D ⟶ (comparison p).obj X₀ := (comparisonAdjunction p).unit.app D
  let uHom : TauCeti.DescentDatum.Hom D.datum (TauCeti.DescentDatum.baseChange p X₀) := u
  let p' : pullback X₀.hom p ⟶ X₀.left := pullback.fst X₀.hom p
  have hp' : P p' := P.pullback_fst X₀.hom p hp
  let D' : DescentCategory p' := ⟨Over.mk uHom.hom.left, D.datum.overBaseChange uHom⟩
  have : IsIso (TauCeti.DescentDatum.overBaseChangeActionComparison uHom) :=
    isIso_overBaseChangeActionComparison uHom
  let eκ : pullback p' (D'.obj.hom ≫ p') ≅ pullback p (D.obj.hom ≫ p) :=
    asIso (TauCeti.DescentDatum.overBaseChangeActionComparison uHom)
  have hact' : D'.datum.act = eκ.hom ≫ D.datum.act :=
    TauCeti.DescentDatum.overBaseChange_act uHom
  have hsnd' : D'.snd = eκ.hom ≫ D.snd := by
    change pullback.snd _ _ = TauCeti.DescentDatum.overBaseChangeActionComparison uHom ≫ D.snd
    rw [snd_def, TauCeti.DescentDatum.overBaseChangeActionComparison_snd]
  have hq' : D'.datum.act ≫ q = D'.snd ≫ q := by
    rw [hact', hsnd', assoc, coequalizer.condition, assoc]
  let hc' : IsColimit (Cofork.ofπ q hq') :=
    isColimitCoforkPrecompIso eκ hact' hsnd' hq' (coequalizerIsCoequalizer D.datum.act D.snd)
  have hcomm' : q ≫ (𝟙 A : A ⟶ X₀.left) = D'.obj.hom ≫ p' := by
    rw [comp_id]; exact (comparisonAdjunction_unit_app_hom_left_fst p D).symm
  have : IsIso D'.obj.hom := hIso p' hp' D' q hq' hc' (𝟙 A) hcomm' (IsIso.id A)
  have : IsIso ((Over.forget E).map u.hom) := this
  have : IsIso u.hom := isIso_of_reflects_iso u.hom (Over.forget E)
  exact isIso_of_isIso_hom u
/-- **Global Base-Change Reduction Equivalence**: every descent morphism in `C` satisfies
`HasEffectiveDescent` iff for every descent morphism `p : E ⟶ B`, `D : DescentCategory p`,
coequalizer `q : D.obj.left ⟶ A` of `(D.datum.act, D.snd)`, and `α : A ⟶ B` with
`q ≫ α = D.obj.hom ≫ p`, `IsIso α → IsIso D.obj.hom`. -/
theorem forall_isDescentMorphism_hasEffectiveDescent_iff :
    (∀ ⦃E B : C⦄ (p : E ⟶ B), IsDescentMorphism p → HasEffectiveDescent p) ↔
      (∀ ⦃E B : C⦄ (p : E ⟶ B), IsDescentMorphism p →
        ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
          (hq : D.datum.act ≫ q = D.snd ≫ q),
          IsColimit (Cofork.ofπ q hq) →
          ∀ (α : A ⟶ B), q ≫ α = D.obj.hom ≫ p → IsIso α → IsIso D.obj.hom) :=
  ⟨fun h _ _ p hp D _ q hq hc α hcomm _ ↦
      (h p hp).isIso_hom_of_isColimit_cofork D q hq hc α hcomm,
    fun hIso ↦ hasEffectiveDescent_of_morphismProperty_isIso_hom (descentMorphisms C)
      (fun _ _ _ hp ↦ hp) hIso⟩
end DescentCategory
end BaseChangeReduction

section SobralTholenAndConcreteExactCoequalizer
variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasCoequalizersOfInternalEqRel C]
namespace DescentCategory
/-- If `HasEffectiveDescent p`, then for every `D : DescentCategory p`, every coequalizer
`q : D.obj.left ⟶ A` of `(D.datum.act, D.snd)` is a universally effective epimorphism. -/
theorem HasEffectiveDescent.universalEffectiveEpi_of_isColimit_cofork {E B : C} {p : E ⟶ B}
    (hp : HasEffectiveDescent p) (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
    (hq : D.datum.act ≫ q = D.snd ≫ q) (hc : IsColimit (Cofork.ofπ q hq)) :
    UniversalEffectiveEpi q := by
  have : UniversalEffectiveEpi p :=
    (isDescentMorphism_iff_universalEffectiveEpi p).mp hp.isDescentMorphism
  have : IsIso ((comparisonAdjunction p).unit.app D) := isIso_comparisonAdjunction_unit_app hp D
  let u := (comparisonAdjunction p).unit.app D
  have : IsIso u.hom := inferInstance
  let uLeft : D.obj.left ⟶ pullback (((comparisonLeftAdjoint p).obj D).hom) p := u.hom.left
  have : IsIso uLeft := inferInstanceAs (IsIso ((Over.forget E).map u.hom))
  let eAHom : ((comparisonLeftAdjoint p).obj D).left ⟶ A := (coequalizerUniqueIso D hc).hom
  have : IsIso eAHom := inferInstanceAs (IsIso (coequalizerUniqueIso D hc).hom)
  have hu_fst : uLeft ≫ pullback.fst (((comparisonLeftAdjoint p).obj D).hom) p =
      coequalizer.π D.datum.act D.snd := comparisonAdjunction_unit_app_hom_left_fst p D
  have hfac : uLeft ≫ pullback.fst (((comparisonLeftAdjoint p).obj D).hom) p ≫ eAHom = q := by
    rw [← assoc, hu_fst]; exact π_coequalizerUniqueIso_hom D hc
  rw [← hfac]; infer_instance
/-- If `HasEffectiveDescent p`, then `coequalizer.π D.datum.act D.snd` is universally effective. -/
theorem HasEffectiveDescent.universalEffectiveEpi_coequalizer_π {E B : C} {p : E ⟶ B}
    (hp : HasEffectiveDescent p) (D : DescentCategory p) :
    UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd) :=
  hp.universalEffectiveEpi_of_isColimit_cofork D _ _ (coequalizerIsCoequalizer D.datum.act D.snd)
omit [HasCoequalizersOfInternalEqRel C] in
private lemma map_isInternalEqRel_act_snd (U : C ⥤ Type w)
    [PreservesLimitsOfShape WalkingCospan U] {E B : C} {p : E ⟶ B} (D : DescentCategory p) :
    IsInternalEqRel (U.map D.datum.act) (U.map D.snd) := by
  let sqR := (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map U
  let δ := pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp)
  refine (isInternalEqRel_iff (U.map D.datum.act) (U.map D.snd)).mpr ⟨?_,
    ⟨U.map δ, by rw [← U.map_comp, D.datum.lift_act, U.map_id],
      by rw [← U.map_comp, snd_def, pullback.lift_snd, U.map_id]⟩,
    ⟨U.map D.symmIso.hom, by rw [← U.map_comp, D.symmIso_hom_comp_act],
      by rw [← U.map_comp, D.symmIso_hom_comp_snd]⟩, ?_⟩
  · intro W u v hu₁ hu₂
    refine sqR.hom_ext ?_ (by simpa only [snd_def] using hu₂)
    rw [← D.datum.act_hom, U.map_comp, ← assoc, hu₁, assoc]
  · intro W a b hab
    obtain ⟨μ, hμ₁, hμ₂⟩ := D.isInternalEqRel.trans
      (pullback.fst D.snd D.datum.act) (pullback.snd D.snd D.datum.act) pullback.condition
    let sqTr := (IsPullback.of_hasPullback D.snd D.datum.act).map U
    refine ⟨sqTr.lift a b hab ≫ U.map μ, ?_, ?_⟩
    · rw [assoc, ← U.map_comp, hμ₁, U.map_comp, ← assoc, sqTr.lift_fst]
    · rw [assoc, ← U.map_comp, hμ₂, U.map_comp, ← assoc, sqTr.lift_snd]
omit [HasCoequalizersOfInternalEqRel C] in
private lemma map_coequalizer_isColimit_and_isKernelPair (U : C ⥤ Type w)
    [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    {E B : C} {p : E ⟶ B} (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
    (hq : D.datum.act ≫ q = D.snd ≫ q) (hc : IsColimit (Cofork.ofπ q hq)) :
    Nonempty (IsColimit (Cofork.ofπ (f := U.map D.datum.act) (g := U.map D.snd) (U.map q)
        (by rw [← U.map_comp, hq, U.map_comp]))) ∧
      IsKernelPair (U.map q) (U.map D.datum.act) (U.map D.snd) := by
  have : PreservesColimit (parallelPair D.datum.act D.snd) U :=
    hU D.datum.act D.snd D.isInternalEqRel
  let hcU := isColimitCoforkMapOfIsColimit U hq hc
  obtain ⟨Q₀, q₀, hkp₀⟩ := Types.isBarrExact.exists_isKernelPair (map_isInternalEqRel_act_snd U D)
  have hfac : U.map q ≫ hcU.desc (Cofork.ofπ q₀ hkp₀.w) = q₀ := Cofork.IsColimit.π_desc hcU
  rw [← hfac] at hkp₀
  exact ⟨⟨hcU⟩, hkp₀.cancel_right (by rw [← U.map_comp, hq, U.map_comp])⟩
private lemma universalEffectiveEpi_of_regularEpi_of_comparison_id {E B : C} (p : E ⟶ B)
    [IsRegularEpi p]
    (hD₀ : UniversalEffectiveEpi
      (coequalizer.π (((comparison p).obj (Over.mk (𝟙 B))).datum.act)
        (((comparison p).obj (Over.mk (𝟙 B))).snd))) :
    UniversalEffectiveEpi p := by
  have : EffectiveEpi p := inferInstance
  let X₀ : Over B := Over.mk (𝟙 B)
  let D₀ : DescentCategory p := (comparison p).obj X₀
  let q₀ := coequalizer.π D₀.datum.act D₀.snd
  let ε₀ : coequalizer D₀.datum.act D₀.snd ⟶ B := ((comparisonAdjunction p).counit.app X₀).left
  let s₀ : E ⟶ pullback (𝟙 B) p :=
    pullback.lift p (𝟙 E) ((comp_id p).trans (id_comp p).symm)
  let s₀' : E ⟶ D₀.obj.left := s₀
  have : IsIso (pullback.snd (𝟙 B) p) := inferInstance
  have hs₀_snd : s₀ ≫ pullback.snd (𝟙 B) p = 𝟙 E := pullback.lift_snd _ _ _
  have hsnd_s₀ : pullback.snd (𝟙 B) p ≫ s₀ = 𝟙 (pullback (𝟙 B) p) := by
    rw [← cancel_mono (pullback.snd (𝟙 B) p), assoc, hs₀_snd, comp_id, id_comp]
  have : IsIso s₀' := ⟨⟨(pullback.snd (𝟙 B) p : D₀.obj.left ⟶ E), hs₀_snd, hsnd_s₀⟩⟩
  have hcompat : ∀ {Z : C} (g₁ g₂ : Z ⟶ E), g₁ ≫ p = g₂ ≫ p →
      g₁ ≫ (s₀' ≫ q₀) = g₂ ≫ (s₀' ≫ q₀) := fun {Z} g₁ g₂ hg ↦ by
    have hl_cond : g₁ ≫ p = (g₂ ≫ s₀') ≫ (((Over.pullback p).obj X₀).hom ≫ p) := by
      change g₁ ≫ p = (g₂ ≫ s₀) ≫ pullback.snd (𝟙 B) p ≫ p
      rw [assoc, reassoc_of% hs₀_snd, hg]
    let l : Z ⟶ pullback p (((Over.pullback p).obj X₀).hom ≫ p) :=
      pullback.lift g₁ (g₂ ≫ s₀') hl_cond
    have hl_snd₀ : l ≫ pullback.snd p (((Over.pullback p).obj X₀).hom ≫ p) = g₂ ≫ s₀' :=
      pullback.lift_snd _ _ _
    have hl_fst₀ : l ≫ pullback.fst p (((Over.pullback p).obj X₀).hom ≫ p) = g₁ :=
      pullback.lift_fst _ _ _
    have hl_act : (l ≫ (TauCeti.DescentDatum.baseChange p X₀).act : Z ⟶ pullback (𝟙 B) p) =
        g₁ ≫ s₀ :=
      pullback.hom_ext
        (by
          change (l ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ pullback.fst X₀.hom p = _
          rw [assoc, TauCeti.DescentDatum.baseChange_act_fst, ← assoc, hl_snd₀]
          change (g₂ ≫ s₀) ≫ pullback.fst (𝟙 B) p = (g₁ ≫ s₀) ≫ pullback.fst (𝟙 B) p
          rw [assoc, pullback.lift_fst, assoc, pullback.lift_fst, hg])
        (by
          change (l ≫ (TauCeti.DescentDatum.baseChange p X₀).act) ≫ pullback.snd X₀.hom p = _
          rw [assoc, TauCeti.DescentDatum.baseChange_act_snd, hl_fst₀, assoc, hs₀_snd, comp_id])
    let l' : Z ⟶ pullback p (D₀.obj.hom ≫ p) := l
    have hl_snd : l' ≫ D₀.snd = g₂ ≫ s₀' := hl_snd₀
    have hl_act' : l' ≫ D₀.datum.act = g₁ ≫ s₀' := hl_act
    calc
      g₁ ≫ (s₀' ≫ q₀) = (l' ≫ D₀.datum.act) ≫ q₀ := by rw [← assoc, hl_act']
      _ = (l' ≫ D₀.snd) ≫ q₀ := by rw [assoc, coequalizer.condition, assoc]
      _ = g₂ ≫ (s₀' ≫ q₀) := by rw [hl_snd, assoc]
  let inv_ε₀ : B ⟶ coequalizer D₀.datum.act D₀.snd := EffectiveEpi.desc p (s₀' ≫ q₀) hcompat
  have hp_inv : p ≫ inv_ε₀ = s₀' ≫ q₀ := EffectiveEpi.fac p (s₀' ≫ q₀) hcompat
  have hq_ε : q₀ ≫ ε₀ = (pullback.fst (𝟙 B) p : D₀.obj.left ⟶ B) :=
    π_comparisonAdjunction_counit_app_left p X₀
  have hinv_hom : inv_ε₀ ≫ ε₀ = 𝟙 B := (cancel_epi p).mp (by
    rw [← assoc, hp_inv, assoc, hq_ε, comp_id]; exact pullback.lift_fst _ _ _)
  let q₀' : pullback (𝟙 B) p ⟶ coequalizer D₀.datum.act D₀.snd := q₀
  have hhom_inv : ε₀ ≫ inv_ε₀ = 𝟙 _ := coequalizer.hom_ext (by
    rw [← assoc, hq_ε, comp_id]
    change pullback.fst (𝟙 B) p ≫ inv_ε₀ = q₀'
    have h1 : pullback.fst (𝟙 B) p = pullback.snd (𝟙 B) p ≫ p := by
      simpa only [comp_id] using pullback.condition (f := 𝟙 B) (g := p)
    have hp_inv' : p ≫ inv_ε₀ = s₀ ≫ q₀' := hp_inv
    rw [h1, assoc, hp_inv', ← assoc, hsnd_s₀, id_comp])
  have : IsIso ε₀ := ⟨⟨inv_ε₀, hhom_inv, hinv_hom⟩⟩
  have hp_fac : s₀' ≫ q₀ ≫ ε₀ = p := by rw [hq_ε]; exact pullback.lift_fst _ _ _
  rw [← hp_fac]; infer_instance
/-- **Sobral–Tholen Coequalizer Criterion (`coequalizer.π` form)**: if `U : C ⥤ Type w` is faithful,
preserves pullbacks, and preserves coequalizers of internal equivalence relations, then a regular
epimorphism `p : E ⟶ B` satisfies `HasEffectiveDescent p` iff every `D : DescentCategory p` has
`UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd)`. -/
theorem hasEffectiveDescent_iff_forall_universalEffectiveEpi_coequalizer
    (U : C ⥤ Type w) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    {E B : C} (p : E ⟶ B) [IsRegularEpi p] :
    HasEffectiveDescent p ↔
      ∀ D : DescentCategory p, UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd) := by
  refine ⟨fun hp D ↦ hp.universalEffectiveEpi_coequalizer_π D, fun hq ↦ ?_⟩
  have : UniversalEffectiveEpi p :=
    universalEffectiveEpi_of_regularEpi_of_comparison_id p
      (hq ((comparison p).obj (Over.mk (𝟙 B))))
  refine hasEffectiveDescent_of_unit_counit_isIso (fun _ ↦ inferInstance) fun D ↦ ?_
  have : UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd) := hq D
  let q : D.obj.left ⟶ coequalizer D.datum.act D.snd := coequalizer.π D.datum.act D.snd
  let α : coequalizer D.datum.act D.snd ⟶ B := ((comparisonLeftAdjoint p).obj D).hom
  let u := (comparisonAdjunction p).unit.app D
  let η : D.obj.left ⟶ pullback α p := u.hom.left
  have hη_fst : η ≫ pullback.fst α p = q := comparisonAdjunction_unit_app_hom_left_fst p D
  have hη_snd : η ≫ pullback.snd α p = D.obj.hom := comparisonAdjunction_unit_app_hom_left_snd p D
  have hq_α : q ≫ α = D.obj.hom ≫ p := coequalizer.π_desc _ _
  let ψ : pullback p (D.obj.hom ≫ p) ⟶ pullback α p :=
    pullback.lift (D.snd ≫ q) (pullback.fst p (D.obj.hom ≫ p)) (by
      rw [assoc, hq_α, snd_def, pullback.condition (f := p) (g := D.obj.hom ≫ p)])
  have sq_ψ : IsPullback ψ D.snd (pullback.fst α p) q :=
    IsPullback.of_right
      (by
        have h1 : ψ ≫ pullback.snd α p = pullback.fst p (D.obj.hom ≫ p) := pullback.lift_snd _ _ _
        rw [h1, hq_α, snd_def]; exact IsPullback.of_hasPullback p (D.obj.hom ≫ p))
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback α p).flip
  have : EffectiveEpi ψ := IsPullback.effectiveEpi_fst sq_ψ
  have hact_η : D.datum.act ≫ η = ψ :=
    pullback.hom_ext
      (by rw [assoc, hη_fst, pullback.lift_fst]; exact coequalizer.condition D.datum.act D.snd)
      (by rw [assoc, hη_snd, pullback.lift_snd, D.datum.act_hom])
  have : EffectiveEpi (D.datum.act ≫ η) := by rwa [hact_η]
  have : EffectiveEpi η := effectiveEpi_of_effectiveEpi_epi_comp η D.datum.act
  have hkp_Uq : IsKernelPair (U.map q) (U.map D.datum.act) (U.map D.snd) :=
    (map_coequalizer_isColimit_and_isKernelPair U hU D q _
      (coequalizerIsCoequalizer D.datum.act D.snd)).2
  have hUη_mono : Mono (U.map η) := ⟨fun {W} g₁ g₂ hg ↦ by
    have hgq : g₁ ≫ U.map q = g₂ ≫ U.map q := by rw [← hη_fst, U.map_comp, ← assoc, hg, assoc]
    have hgγ : g₁ ≫ U.map D.obj.hom = g₂ ≫ U.map D.obj.hom := by
      rw [← hη_snd, U.map_comp, ← assoc, hg, assoc]
    let k := hkp_Uq.lift g₁ g₂ hgq
    have hk₁ : k ≫ U.map D.datum.act = g₁ := hkp_Uq.lift_fst _ _ _
    have hk₂ : k ≫ U.map D.snd = g₂ := hkp_Uq.lift_snd _ _ _
    let sqR := (IsPullback.of_hasPullback p (D.obj.hom ≫ p)).map U
    let δ := pullback.lift (f := p) (g := D.obj.hom ≫ p) D.obj.hom (𝟙 D.obj.left) (by simp)
    have hk_eq : k = g₂ ≫ U.map δ :=
      sqR.hom_ext
        (by rw [← D.datum.act_hom, U.map_comp, reassoc_of% hk₁, hgγ, assoc,
            ← assoc (U.map δ), ← U.map_comp δ, D.datum.lift_act, U.map_id, id_comp])
        (by rw [← snd_def, hk₂, assoc, ← U.map_comp, snd_def, pullback.lift_snd, U.map_id, comp_id])
    rw [← hk₁, hk_eq, assoc, ← U.map_comp, D.datum.lift_act, U.map_id, comp_id]⟩
  have : Mono η := U.mono_of_mono_map hUη_mono
  have : StrongEpi η := strongEpi_of_effectiveEpi η
  have : IsIso ((Over.forget E).map u.hom) := isIso_of_mono_of_strongEpi η
  have : IsIso u.hom := isIso_of_reflects_iso u.hom (Over.forget E)
  exact isIso_of_isIso_hom u
/-- **Sobral–Tholen Coequalizer Criterion**: under the assumptions on `U`, a regular epimorphism
`p : E ⟶ B` satisfies `HasEffectiveDescent p` iff for every `D : DescentCategory p`, every
coequalizer `q : D.obj.left ⟶ A` of `(D.datum.act, D.snd)` satisfies `UniversalEffectiveEpi q`. -/
theorem hasEffectiveDescent_iff_forall_isColimit_universalEffectiveEpi
    (U : C ⥤ Type w) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    {E B : C} (p : E ⟶ B) [IsRegularEpi p] :
    HasEffectiveDescent p ↔
      ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
        (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) → UniversalEffectiveEpi q := by
  rw [hasEffectiveDescent_iff_forall_universalEffectiveEpi_coequalizer U hU p]
  refine ⟨fun h D _ q _ hc ↦ ?_,
    fun h D ↦ h D _ _ (coequalizerIsCoequalizer D.datum.act D.snd)⟩
  have := h D; rw [← π_coequalizerUniqueIso_hom D hc]; infer_instance
/-- Convenience form of Sobral–Tholen when `U` preserves all coequalizers. -/
theorem hasEffectiveDescent_iff_forall_universalEffectiveEpi_of_preserves
    (U : C ⥤ Type w) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    [PreservesColimitsOfShape WalkingParallelPair U] {E B : C} (p : E ⟶ B) [IsRegularEpi p] :
    HasEffectiveDescent p ↔
      ∀ (D : DescentCategory p) {A : C} (q : D.obj.left ⟶ A)
        (hq : D.datum.act ≫ q = D.snd ≫ q),
        IsColimit (Cofork.ofπ q hq) → UniversalEffectiveEpi q :=
  hasEffectiveDescent_iff_forall_isColimit_universalEffectiveEpi U
    (fun _ _ _ _ _ ↦ inferInstance) p
/-- **Concrete Pullback-Stable Exact-Coequalizer Effective Descent Theorem**: if `P` is a
pullback-stable class of regular epimorphisms closed under `U`-exact coequalizers, then every
morphism `p : E ⟶ B` in `P` satisfies `HasEffectiveDescent p`. -/
theorem hasEffectiveDescent_of_exact_coequalizer_morphismProperty
    (U : C ⥤ Type w) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    (hU : ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U)
    (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    (hReg : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → IsRegularEpi f)
    (hCoeq : ∀ ⦃X Y Z : C⦄ (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h),
      Nonempty (IsColimit (Cofork.ofπ h w)) →
      Nonempty (IsColimit (Cofork.ofπ (f := U.map f) (g := U.map g) (U.map h)
        (by rw [← U.map_comp, w, U.map_comp]))) →
      IsKernelPair (U.map h) (U.map f) (U.map g) →
      P f → P g → P h) :
    ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → HasEffectiveDescent p := by
  have hUniv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → UniversalEffectiveEpi f := fun _ _ f hf ↦
    ⟨fun {P' Z fst snd g} hp ↦ by
      have : IsRegularEpi fst := hReg fst (P.of_isPullback hp.flip hf); infer_instance⟩
  intro E B p hp; have : IsRegularEpi p := hReg p hp
  refine (hasEffectiveDescent_iff_forall_universalEffectiveEpi_coequalizer U hU p).mpr fun D ↦ ?_
  have hsnd : P D.snd := P.of_isPullback (IsPullback.of_hasPullback p (D.obj.hom ≫ p)) hp
  have sq_act : IsPullback D.symmIso.hom D.datum.act D.snd (𝟙 D.obj.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [D.symmIso_hom_comp_snd, comp_id]⟩
  have hact : P D.datum.act := P.of_isPullback sq_act hsnd
  obtain ⟨hcU, hkpU⟩ := map_coequalizer_isColimit_and_isKernelPair U hU D
    (coequalizer.π D.datum.act D.snd) (coequalizer.condition D.datum.act D.snd)
    (coequalizerIsCoequalizer D.datum.act D.snd)
  exact hUniv _ (hCoeq D.datum.act D.snd (coequalizer.π D.datum.act D.snd)
    (coequalizer.condition D.datum.act D.snd)
    ⟨coequalizerIsCoequalizer D.datum.act D.snd⟩ hcU hkpU hact hsnd)
/-- Convenience corollary of `hasEffectiveDescent_of_exact_coequalizer_morphismProperty` when
`U : C ⥤ Type w` preserves all coequalizers. -/
theorem hasEffectiveDescent_of_exact_coequalizer_of_preservesColimits
    (U : C ⥤ Type w) [U.Faithful] [PreservesLimitsOfShape WalkingCospan U]
    [PreservesColimitsOfShape WalkingParallelPair U]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    (hReg : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → IsRegularEpi f)
    (hCoeq : ∀ ⦃X Y Z : C⦄ (f g : X ⟶ Y) (h : Y ⟶ Z) (w : f ≫ h = g ≫ h),
      Nonempty (IsColimit (Cofork.ofπ h w)) →
      Nonempty (IsColimit (Cofork.ofπ (f := U.map f) (g := U.map g) (U.map h)
        (by rw [← U.map_comp, w, U.map_comp]))) →
      IsKernelPair (U.map h) (U.map f) (U.map g) →
      P f → P g → P h) :
    ∀ ⦃E B : C⦄ (p : E ⟶ B), P p → HasEffectiveDescent p :=
  hasEffectiveDescent_of_exact_coequalizer_morphismProperty U
    (fun _ _ _ _ _ ↦ inferInstance) P hReg hCoeq
end DescentCategory
end SobralTholenAndConcreteExactCoequalizer

section Witnesses
/-- Concrete algebraic instantiation of
`DescentCategory.hasEffectiveDescent_of_exact_coequalizer_morphismProperty` in `GrpCat.{0}`:
surjective group homomorphisms satisfy effective descent. -/
theorem GrpCat.hasEffectiveDescent_of_surjective_via_exact_coequalizer {E B : GrpCat.{0}}
    (p : E ⟶ B) (hp : Function.Surjective p) : DescentCategory.HasEffectiveDescent p := by
  let U : GrpCat.{0} ⥤ Type := _root_.CategoryTheory.forget GrpCat.{0}
  have : HasCoequalizers GrpCat.{0} := GrpCat.hasCoequalizers
  have : Regular GrpCat.{0} := GrpCat.regular
  have : (MorphismProperty.regularEpi GrpCat.{0}).IsStableUnderBaseChange :=
    GrpCat.regular.regularEpiIsStableUnderBaseChange
  have hU : ∀ ⦃R X : GrpCat.{0}⦄ (r₁ r₂ : R ⟶ X),
      IsInternalEqRel r₁ r₂ → PreservesColimit (parallelPair r₁ r₂) U := by
    intro R X r₁ r₂ hr
    obtain ⟨Q, q, hkp⟩ := GrpCat.isBarrExact.exists_isKernelPair hr
    let π := coequalizer.π r₁ r₂
    have hπ_surj : Function.Surjective π :=
      (GrpCat.isRegularEpi_iff_surjective π).mp ⟨⟨coequalizerRegular r₁ r₂⟩⟩
    have hfac : π ≫ coequalizer.desc q hkp.w = q := coequalizer.π_desc q hkp.w
    have hkp_π : IsKernelPair π r₁ r₂ := by
      rw [← hfac] at hkp; exact hkp.cancel_right (coequalizer.condition r₁ r₂)
    have hkp_U : IsKernelPair (U.map π) (U.map r₁) (U.map r₂) := hkp_π.map U
    have : EffectiveEpi (U.map π) := (Types.effectiveEpi_iff_surjective (U.map π)).mpr hπ_surj
    let hcU : IsColimit (Cofork.ofπ (U.map π) hkp_U.w) :=
      (EffectiveEpi.getStruct (U.map π)).isColimitCoforkOfIsPullback hkp_U
    exact preservesColimit_of_preserves_colimit_cocone (coequalizerIsCoequalizer r₁ r₂)
      ((isColimitMapCoconeCoforkEquiv U (coequalizer.condition r₁ r₂)).symm hcU)
  refine DescentCategory.hasEffectiveDescent_of_exact_coequalizer_morphismProperty U hU
    (MorphismProperty.regularEpi GrpCat.{0}) (fun _ _ _ hf ↦ hf)
    (fun _ _ _ _ _ h _ _ ⟨hcU⟩ _ _ _ ↦ ?_) p ((GrpCat.isRegularEpi_iff_surjective p).mpr hp)
  have hEpi : Epi (U.map h) := epi_of_isColimit_cofork hcU
  exact (GrpCat.isRegularEpi_iff_surjective h).mpr ((epi_iff_surjective (U.map h)).mp hEpi)
/-- Positive `[Nontrivial]` non-isomorphism witness for `IsDescentMorphism` in `GrpCat.{0}`. -/
theorem DescentCategory.exists_nontrivial_isDescentMorphism :
    ∃ (E B : GrpCat.{0}) (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⟶ B),
      ¬ IsIso p ∧ IsDescentMorphism p := by
  obtain ⟨E, B, hE, hB, p, hni, hp⟩ := exists_nontrivial_hasEffectiveDescent
  exact ⟨E, B, hE, hB, p, hni, hp.isDescentMorphism⟩
/-- Positive `[Nontrivial]` non-isomorphism witness for `DiscreteFibEqRel` in `GrpCat.{0}` with
nontrivial `carrier` and nontrivial `rel`. -/
theorem DiscreteFibEqRel.exists_nontrivial :
    ∃ (E B : GrpCat.{0}) (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⟶ B) (_ : ¬ IsIso p)
      (F : DiscreteFibEqRel p), Nontrivial F.carrier ∧ Nontrivial F.rel := by
  obtain ⟨E, B, hE, hB, p, hni, _⟩ := DescentCategory.exists_nontrivial_hasEffectiveDescent
  let F := (DescentCategory.toDiscreteFibEqRel p).obj
    ((DescentCategory.comparison p).obj (Over.mk (𝟙 B)))
  let s₀ : E ⟶ F.carrier := pullback.lift (f := 𝟙 B) (g := p) p (𝟙 E)
    ((comp_id p).trans (id_comp p).symm)
  have hs₀ : s₀ ≫ (pullback.snd (𝟙 B) p : F.carrier ⟶ E) = 𝟙 E := pullback.lift_snd _ _ _
  have hC : Nontrivial F.carrier :=
    let ⟨x₁, x₂, hx⟩ := hE
    ⟨s₀ x₁, s₀ x₂, fun h ↦ hx ((ConcreteCategory.congr_hom hs₀ x₁).symm.trans
      ((congrArg (pullback.snd (𝟙 B) p : F.carrier ⟶ E) h).trans
        (ConcreteCategory.congr_hom hs₀ x₂)))⟩
  obtain ⟨δ, hδ₁, _⟩ := F.isInternalEqRel.refl
  refine ⟨E, B, hE, hB, p, hni, F, hC, ?_⟩
  obtain ⟨c₁, c₂, hc⟩ := hC
  exact ⟨δ c₁, δ c₂, fun h ↦ hc ((ConcreteCategory.congr_hom hδ₁ c₁).symm.trans
    ((congrArg F.d₁ h).trans (ConcreteCategory.congr_hom hδ₁ c₂)))⟩
/-- Negative `[Nontrivial]` witness: a map between nontrivial types failing `IsDescentMorphism`. -/
theorem DescentCategory.exists_nontrivial_not_isDescentMorphism :
    ∃ (E B : Type) (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⟶ B),
      ¬ IsDescentMorphism p := by
  obtain ⟨E, B, p, hE, hB, hnu⟩ := exists_not_universalEffectiveEpi
  exact ⟨E, B, hE, hB, p, mt (isDescentMorphism_iff_universalEffectiveEpi p).mp hnu⟩
/-- Hypothesis-sharpness witness for `[IsRegularEpi p]` in Sobral–Tholen: for `Bool ⟶ Fin 3` in
`Type`, every `D : DescentCategory p` has `UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd)`,
yet `¬ IsRegularEpi p`, `¬ IsDescentMorphism p`, and `¬ HasEffectiveDescent p`. -/
theorem DescentCategory.exists_nontrivial_coequalizer_universalEffectiveEpi_not_descent :
    ∃ (E B : Type) (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⟶ B),
      (∀ D : DescentCategory p, UniversalEffectiveEpi (coequalizer.π D.datum.act D.snd)) ∧
        ¬ IsRegularEpi p ∧ ¬ IsDescentMorphism p ∧ ¬ HasEffectiveDescent p := by
  obtain ⟨E, B, p, hE, hB, hnu⟩ := exists_not_universalEffectiveEpi
  refine ⟨E, B, hE, hB, p, fun D ↦ ?_, ?_,
    mt (isDescentMorphism_iff_universalEffectiveEpi p).mp hnu,
    fun hp ↦ hnu ((isDescentMorphism_iff_universalEffectiveEpi p).mp hp.isDescentMorphism)⟩
  · exact (universalEffectiveEpi_iff_isRegularEpi_of_regular _).mpr ⟨⟨coequalizerRegular _ _⟩⟩
  · exact mt (universalEffectiveEpi_iff_isRegularEpi_of_regular p).mpr hnu
end Witnesses

end CategoryTheory

end PaperLib
