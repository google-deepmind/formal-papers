module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Order.Heyting.Regular

import Mathlib.CategoryTheory.Subobject.Types

/-!
# Internal Truth-Value Algebra, Lawvere–Tierney Modalities, and Glivenko Booleanization

This module develops the internal truth-value calculus, generalized Heyting subobject structure,
Lawvere–Tierney modalities, categorical Glivenko Booleanization, and the `Type u` classifier on
categories with finite limits and a subobject classifier (`Subobject.Classifier C`):

- **Connectives & Heyting calculus**: `Classifier.trueConst`, `Classifier.χ_truth`,
  `Classifier.predEquiv`, `Classifier.eqPred`, `Classifier.conjHom`, `Classifier.orderEqualizer`,
  `Classifier.impHom`, `Classifier.falseHom`, `Classifier.falseConst`, `Classifier.negHom`,
  Heyting implication `Classifier.subobjectHimp`, `Classifier.generalizedHeytingAlgebraSubobject`,
  and internal equality, inclusion, commutativity, associativity, idempotence, unit, and modus
  ponens laws.
- **Modalities, Glivenko Booleanization & `Type u` classifier**: bundled
  `Subobject.LawvereTierneyModality`, `Subobject.UniversalSubobjectClosure`,
  `LawvereTierneyModality.orderIsoUniversalClosure`, `LawvereTierneyModality.IsDenseSubobject`,
  `LawvereTierneyModality.IsClosedSubobject`, `LawvereTierneyModality.doubleNeg`,
  coproduct-free `LawvereTierneyModality.booleanAlgebraDoubleNegClosed`, and `Types.classifier`
  with `[Nontrivial]` separation (`⊥ < ⊤`) and classical collapse `doubleNeg = ⊥`.

## Main declarations

- `CategoryTheory.Subobject.Classifier.trueConst`, `CategoryTheory.Subobject.Classifier.χ_truth`,
  `CategoryTheory.Subobject.Classifier.predEquiv`, `CategoryTheory.Subobject.Classifier.eqPred`,
  `CategoryTheory.Subobject.Classifier.conjHom`, `Classifier.orderEqualizer`, `Classifier.impHom`,
  `CategoryTheory.Subobject.Classifier.falseHom`, `CategoryTheory.Subobject.Classifier.falseConst`,
  `CategoryTheory.Subobject.Classifier.negHom`, `CategoryTheory.Subobject.Classifier.subobjectHimp`,
  `CategoryTheory.Subobject.Classifier.generalizedHeytingAlgebraSubobject`,
  `CategoryTheory.Subobject.Classifier.heytingAlgebraSubobject`
- `Subobject.LawvereTierneyModality`, `Subobject.UniversalSubobjectClosure`,
  `CategoryTheory.Subobject.LawvereTierneyModality.orderIsoUniversalClosure`,
  `CategoryTheory.Subobject.LawvereTierneyModality.IsDenseSubobject`,
  `CategoryTheory.Subobject.LawvereTierneyModality.IsClosedSubobject`,
  `CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg`,
  `CategoryTheory.Subobject.LawvereTierneyModality.booleanAlgebraDoubleNegClosed`,
  `CategoryTheory.Types.classifier`, `CategoryTheory.Types.instHasSubobjectClassifier`,
  `CategoryTheory.Types.instNontrivialLawvereTierneyModality`,
  `CategoryTheory.Types.doubleNeg_classifier_eq_bot`
-/

public section

universe v u
namespace CategoryTheory
open Category Limits ConcreteCategory
namespace Subobject
namespace Classifier

/-! ### 1. Internal Truth-Value Connectives -/
section Base
variable {C : Type u} [Category.{v} C]
/-- The truth constant `X ⟶ 𝒞.Ω` on an object `X`, defined as `𝒞.χ₀ X ≫ 𝒞.truth`. -/
@[expose]
def trueConst (𝒞 : Classifier C) (X : C) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ 𝒞.truth

/-- Definitional unfolding of `𝒞.trueConst X` as `𝒞.χ₀ X ≫ 𝒞.truth`. -/
theorem trueConst_def (𝒞 : Classifier C) (X : C) : 𝒞.trueConst X = 𝒞.χ₀ X ≫ 𝒞.truth := rfl

/-- The characteristic morphism of `𝒞.truth : 𝒞.Ω₀ ⟶ 𝒞.Ω` is `𝟙 𝒞.Ω`. -/
theorem χ_truth (𝒞 : Classifier C) : 𝒞.χ 𝒞.truth = 𝟙 𝒞.Ω := by
  symm
  refine 𝒞.uniq 𝒞.truth (χ₀' := 𝟙 𝒞.Ω₀) ?_
  simpa only [Category.id_comp, Category.comp_id] using IsPullback.of_id_snd

/-- Precomposing `𝒞.trueConst X` with any morphism `f : W ⟶ X` yields `𝒞.trueConst W`. -/
@[reassoc (attr := simp), grind =]
theorem comp_trueConst (𝒞 : Classifier C) {W X : C} (f : W ⟶ X) :
    f ≫ 𝒞.trueConst X = 𝒞.trueConst W := by
  simp only [trueConst, ← Category.assoc, Subsingleton.elim (f ≫ 𝒞.χ₀ X) (𝒞.χ₀ W)]

/-- On the terminal object `𝒞.Ω₀`, `𝒞.trueConst 𝒞.Ω₀` coincides with `𝒞.truth`. -/
@[simp, grind =]
theorem trueConst_Ω₀ (𝒞 : Classifier C) : 𝒞.trueConst 𝒞.Ω₀ = 𝒞.truth := by
  simp only [trueConst, Subsingleton.elim (𝒞.χ₀ 𝒞.Ω₀) (𝟙 𝒞.Ω₀), Category.id_comp]

private lemma exists_comp_eq_iff_eq_trueConst (𝒞 : Classifier C) {U X : C} (m : U ⟶ X) [Mono m]
    {W : C} (f : W ⟶ X) : (∃ u : W ⟶ U, u ≫ m = f) ↔ f ≫ 𝒞.χ m = 𝒞.trueConst W := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hf ↦ ⟨(𝒞.isPullback m).lift f (𝒞.χ₀ W) hf,
    (𝒞.isPullback m).lift_fst _ _ _⟩⟩
  rw [← hu, Category.assoc, (𝒞.isPullback m).w, ← Category.assoc,
    Subsingleton.elim (u ≫ 𝒞.χ₀ U) (𝒞.χ₀ W), trueConst]
end Base
section InitialBase
variable {C : Type u} [Category.{v} C] [HasInitial C]
section MonoInitial
variable [InitialMonoClass C]
/-- The falsehood constant `𝒞.Ω₀ ⟶ 𝒞.Ω` classifying `initial.to 𝒞.Ω₀ : ⊥_ C ⟶ 𝒞.Ω₀`. -/
@[expose]
noncomputable def falseHom (𝒞 : Classifier C) : 𝒞.Ω₀ ⟶ 𝒞.Ω := 𝒞.χ (initial.to 𝒞.Ω₀)

/-- Definitional unfolding of `𝒞.falseHom` as `𝒞.χ (initial.to 𝒞.Ω₀)`. -/
theorem falseHom_def (𝒞 : Classifier C) : 𝒞.falseHom = 𝒞.χ (initial.to 𝒞.Ω₀) := rfl

/-- The falsehood constant `X ⟶ 𝒞.Ω` on an object `X`, defined as `𝒞.χ₀ X ≫ 𝒞.falseHom`. -/
@[expose]
noncomputable def falseConst (𝒞 : Classifier C) (X : C) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ 𝒞.falseHom

/-- Definitional unfolding of `𝒞.falseConst X` as `𝒞.χ₀ X ≫ 𝒞.falseHom`. -/
theorem falseConst_def (𝒞 : Classifier C) (X : C) : 𝒞.falseConst X = 𝒞.χ₀ X ≫ 𝒞.falseHom := rfl

/-- Precomposing `𝒞.falseConst X` with any morphism `f : W ⟶ X` yields `𝒞.falseConst W`. -/
@[reassoc (attr := simp), grind =]
theorem comp_falseConst (𝒞 : Classifier C) {W X : C} (f : W ⟶ X) :
    f ≫ 𝒞.falseConst X = 𝒞.falseConst W := by
  simp only [falseConst, ← Category.assoc, Subsingleton.elim (f ≫ 𝒞.χ₀ X) (𝒞.χ₀ W)]

/-- On the terminal object `𝒞.Ω₀`, `𝒞.falseConst 𝒞.Ω₀` coincides with `𝒞.falseHom`. -/
@[simp, grind =]
theorem falseConst_Ω₀ (𝒞 : Classifier C) : 𝒞.falseConst 𝒞.Ω₀ = 𝒞.falseHom := by
  simp only [falseConst, Subsingleton.elim (𝒞.χ₀ 𝒞.Ω₀) (𝟙 𝒞.Ω₀), Category.id_comp]
end MonoInitial

/-- Under `[HasStrictInitialObjects C]`, the characteristic morphism of `initial.to X : ⊥_ C ⟶ X`
equals `𝒞.falseConst X` for every `X : C`. -/
theorem χ_initial_to_of_strict [HasStrictInitialObjects C] (𝒞 : Classifier C) (X : C) :
    𝒞.χ (initial.to X) = 𝒞.falseConst X := by
  symm
  refine 𝒞.uniq (initial.to X) (χ₀' := 𝒞.χ₀ (⊥_ C)) ?_
  have hw : initial.to X ≫ 𝒞.falseConst X = 𝒞.χ₀ (⊥_ C) ≫ 𝒞.truth := by
    rw [falseConst, ← Category.assoc, Subsingleton.elim (initial.to X ≫ 𝒞.χ₀ X) (initial.to 𝒞.Ω₀),
      falseHom, (𝒞.isPullback (initial.to 𝒞.Ω₀)).w]
  have hinitial : ∀ (s : PullbackCone (𝒞.falseConst X) 𝒞.truth), IsInitial s.pt := fun s ↦ by
    let v : s.pt ⟶ ⊥_ C := (𝒞.isPullback (initial.to 𝒞.Ω₀)).lift (s.fst ≫ 𝒞.χ₀ X) s.snd
      (by simpa only [Category.assoc, falseConst, falseHom] using s.condition)
    exact initialIsInitial.ofIso (asIso v).symm
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (hinitial s).to _)
    (fun s ↦ (hinitial s).hom_ext _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun s _ _ _ ↦ (hinitial s).hom_ext _ _)⟩⟩
end InitialBase
section Pullbacks
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
/-- Canonical classification bijection `(X ⟶ 𝒞.Ω) ≃ Subobject X` sending `φ` to the pullback of
`𝒞.truth_as_subobject` along `φ` and `P` to `𝒞.χ P.arrow`. -/
@[expose]
noncomputable def predEquiv (𝒞 : Classifier C) (X : C) : (X ⟶ 𝒞.Ω) ≃ Subobject X :=
  𝒞.representableBy.homEquiv

/-- Definitional unfolding of `𝒞.predEquiv X` as `𝒞.representableBy.homEquiv`. -/
theorem predEquiv_def (𝒞 : Classifier C) (X : C) : 𝒞.predEquiv X = 𝒞.representableBy.homEquiv := rfl

/-- Evaluation of `𝒞.predEquiv X` on a predicate `φ : X ⟶ 𝒞.Ω`. -/
theorem predEquiv_apply (𝒞 : Classifier C) {X : C} (φ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X φ = (Subobject.pullback φ).obj 𝒞.truth_as_subobject := rfl

/-- Evaluation of the inverse `(𝒞.predEquiv X).symm` on a subobject `P : Subobject X`. -/
@[simp, grind =]
theorem predEquiv_symm_apply (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    (𝒞.predEquiv X).symm P = 𝒞.χ P.arrow := rfl

/-- Contravariant naturality of `𝒞.predEquiv` under precomposition with `f : W ⟶ X`. -/
theorem predEquiv_comp (𝒞 : Classifier C) {W X : C} (f : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv W (f ≫ φ) = (Subobject.pullback f).obj (𝒞.predEquiv X φ) := by
  simp only [predEquiv_apply, Subobject.pullback_comp]

/-- Evaluating `𝒞.predEquiv X` on the characteristic morphism `𝒞.χ m` recovers `Subobject.mk m`. -/
@[simp, grind =]
theorem predEquiv_χ (𝒞 : Classifier C) {U X : C} (m : U ⟶ X) [Mono m] :
    𝒞.predEquiv X (𝒞.χ m) = Subobject.mk m := 𝒞.pullback_χ_obj_mk_truth m

/-- Taking the characteristic morphism of `(𝒞.predEquiv X φ).arrow` recovers `φ`. -/
@[simp, grind =]
theorem χ_predEquiv_arrow (𝒞 : Classifier C) {X : C} (φ : X ⟶ 𝒞.Ω) :
    𝒞.χ (𝒞.predEquiv X φ).arrow = φ := 𝒞.χ_pullback_obj_mk_truth_arrow φ

/-- `𝒞.truth` classifies the top subobject `⊤ : Subobject 𝒞.Ω₀`. -/
@[simp, grind =]
theorem predEquiv_truth (𝒞 : Classifier C) : 𝒞.predEquiv 𝒞.Ω₀ 𝒞.truth = ⊤ :=
  Subobject.pullback_self 𝒞.truth

/-- `𝒞.trueConst X` classifies the top subobject `⊤ : Subobject X`. -/
@[simp, grind =]
theorem predEquiv_trueConst (𝒞 : Classifier C) (X : C) : 𝒞.predEquiv X (𝒞.trueConst X) = ⊤ := by
  rw [trueConst, predEquiv_comp, predEquiv_truth, Subobject.pullback_top]

/-- The identity `𝟙 𝒞.Ω` classifies `𝒞.truth_as_subobject`. -/
@[simp, grind =]
theorem predEquiv_id (𝒞 : Classifier C) : 𝒞.predEquiv 𝒞.Ω (𝟙 𝒞.Ω) = 𝒞.truth_as_subobject := by
  simp [predEquiv_apply, Subobject.pullback_id]

/-- The characteristic morphism of `⊤ : Subobject X` under `(𝒞.predEquiv X).symm` is
`𝒞.trueConst X`. -/
theorem predEquiv_symm_top (𝒞 : Classifier C) (X : C) : (𝒞.predEquiv X).symm ⊤ = 𝒞.trueConst X :=
  (𝒞.predEquiv X).injective <| by rw [Equiv.apply_symm_apply, predEquiv_trueConst]

/-- The characteristic morphism of `(⊤ : Subobject X).arrow` is `𝒞.trueConst X`. -/
@[simp, grind =]
theorem χ_top_arrow (𝒞 : Classifier C) (X : C) : 𝒞.χ (⊤ : Subobject X).arrow = 𝒞.trueConst X :=
  𝒞.predEquiv_symm_top X

/-- The characteristic morphism of `𝟙 X` is `𝒞.trueConst X`. -/
@[simp, grind =]
theorem χ_id (𝒞 : Classifier C) (X : C) : 𝒞.χ (𝟙 X) = 𝒞.trueConst X :=
  (𝒞.predEquiv X).injective <| by rw [predEquiv_χ, predEquiv_trueConst, ← Subobject.top_eq_id]

/-- For a monomorphism `m : U ⟶ X` and predicate `φ : X ⟶ 𝒞.Ω`, `Subobject.mk m ≤ 𝒞.predEquiv X φ`
holds if and only if `m ≫ φ = 𝒞.trueConst U`. -/
theorem mk_le_predEquiv_iff (𝒞 : Classifier C) {U X : C} (m : U ⟶ X) [Mono m] (φ : X ⟶ 𝒞.Ω) :
    Subobject.mk m ≤ 𝒞.predEquiv X φ ↔ m ≫ φ = 𝒞.trueConst U := by
  obtain ⟨Z, i, _, rfl⟩ := 𝒞.surjective_χ φ
  rw [predEquiv_χ, ← 𝒞.exists_comp_eq_iff_eq_trueConst]
  exact ⟨fun h ↦ ⟨Subobject.ofMkLEMk _ _ h, Subobject.ofMkLEMk_comp h⟩,
    fun ⟨u, hu⟩ ↦ Subobject.mk_le_mk_of_comm u hu⟩

/-- Subobject-inclusion criterion via truth: `R ≤ 𝒞.predEquiv X φ` if and only if
`R.arrow ≫ φ = 𝒞.trueConst R`. -/
theorem le_predEquiv_iff (𝒞 : Classifier C) {X : C} (R : Subobject X) (φ : X ⟶ 𝒞.Ω) :
    R ≤ 𝒞.predEquiv X φ ↔ R.arrow ≫ φ = 𝒞.trueConst R := by
  conv_lhs => rw [← Subobject.mk_arrow R]
  exact 𝒞.mk_le_predEquiv_iff R.arrow φ

/-- Under `[HasStrictInitialObjects C]`, `𝒞.falseConst X` classifies `⊥ : Subobject X`. -/
theorem predEquiv_falseConst_of_strict [HasInitial C] [HasStrictInitialObjects C]
    (𝒞 : Classifier C) (X : C) :
    𝒞.predEquiv X (𝒞.falseConst X) = ⊥ := by
  rw [← 𝒞.χ_initial_to_of_strict X, predEquiv_χ, Subobject.bot_eq_initial_to]
end Pullbacks
/-! ### 2. Internal Equality, Conjunction, Implication, and Generalized Heyting Calculus -/
section FiniteLimits
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
/-- The internal equality predicate `X ⨯ X ⟶ 𝒞.Ω` classifying `Limits.diag X : X ⟶ X ⨯ X`. -/
@[expose]
noncomputable def eqPred (𝒞 : Classifier C) (X : C) : Limits.prod X X ⟶ 𝒞.Ω := 𝒞.χ (Limits.diag X)

/-- Definitional unfolding of `𝒞.eqPred X` as `𝒞.χ (Limits.diag X)`. -/
theorem eqPred_def (𝒞 : Classifier C) (X : C) : 𝒞.eqPred X = 𝒞.χ (Limits.diag X) := rfl

/-- The internal conjunction morphism `𝒞.Ω ⨯ 𝒞.Ω ⟶ 𝒞.Ω` classifying
`Limits.prod.lift 𝒞.truth 𝒞.truth : 𝒞.Ω₀ ⟶ 𝒞.Ω ⨯ 𝒞.Ω`. -/
@[expose]
noncomputable def conjHom (𝒞 : Classifier C) : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω :=
  𝒞.χ (Limits.prod.lift 𝒞.truth 𝒞.truth)

/-- Definitional unfolding of `𝒞.conjHom`. -/
theorem conjHom_def (𝒞 : Classifier C) : 𝒞.conjHom = 𝒞.χ (Limits.prod.lift 𝒞.truth 𝒞.truth) := rfl

/-- The internal order equalizer object `equalizer 𝒞.conjHom Limits.prod.fst`. -/
@[expose]
noncomputable def orderEqualizer (𝒞 : Classifier C) : C := equalizer 𝒞.conjHom Limits.prod.fst

/-- Definitional unfolding of `𝒞.orderEqualizer`. -/
theorem orderEqualizer_def (𝒞 : Classifier C) :
    𝒞.orderEqualizer = equalizer 𝒞.conjHom Limits.prod.fst := rfl

/-- The internal implication morphism `𝒞.Ω ⨯ 𝒞.Ω ⟶ 𝒞.Ω` classifying the equalizer monomorphism
`equalizer.ι 𝒞.conjHom Limits.prod.fst`. -/
@[expose]
noncomputable def impHom (𝒞 : Classifier C) : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω :=
  𝒞.χ (equalizer.ι 𝒞.conjHom Limits.prod.fst)

/-- Definitional unfolding of `𝒞.impHom`. -/
theorem impHom_def (𝒞 : Classifier C) :
    𝒞.impHom = 𝒞.χ (equalizer.ι 𝒞.conjHom Limits.prod.fst) := rfl

/-- Internal equality characterization: for `f, g : W ⟶ X`,
`Limits.prod.lift f g ≫ 𝒞.eqPred X = 𝒞.trueConst W` holds if and only if `f = g`. -/
theorem prod_lift_eqPred_eq_trueConst_iff (𝒞 : Classifier C) {W X : C} (f g : W ⟶ X) :
    Limits.prod.lift f g ≫ 𝒞.eqPred X = 𝒞.trueConst W ↔ f = g := by
  rw [eqPred, ← 𝒞.exists_comp_eq_iff_eq_trueConst (Limits.diag X)]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun h ↦ h ▸ ⟨f, by simp⟩⟩
  exact (by simpa [Category.assoc] using hh =≫ Limits.prod.fst : h = f).symm.trans
    (by simpa [Category.assoc] using hh =≫ Limits.prod.snd)

/-- `𝒞.conjHom` classifies binary intersections `⊓` of subobjects. -/
@[simp, grind =]
theorem predEquiv_conjHom (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ 𝒞.conjHom) = 𝒞.predEquiv X φ ⊓ 𝒞.predEquiv X ψ := by
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [le_inf_iff, 𝒞.le_predEquiv_iff, 𝒞.le_predEquiv_iff, 𝒞.le_predEquiv_iff,
    ← Category.assoc, conjHom, ← 𝒞.exists_comp_eq_iff_eq_trueConst]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨𝒞.χ₀ R, by ext <;> simp [h₁, h₂, trueConst]⟩⟩
  · simpa [Category.assoc, trueConst, Subsingleton.elim u (𝒞.χ₀ R)] using
      (hu =≫ Limits.prod.fst).symm
  · simpa [Category.assoc, trueConst, Subsingleton.elim u (𝒞.χ₀ R)] using
      (hu =≫ Limits.prod.snd).symm

/-- Heyting residuation for `𝒞.impHom`: `R ⊓ 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ` if and only if
`R ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ 𝒞.impHom)`. -/
theorem inf_le_iff_le_predEquiv_impHom (𝒞 : Classifier C) {X : C}
    (R : Subobject X) (φ ψ : X ⟶ 𝒞.Ω) :
    R ⊓ 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ ↔
      R ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ 𝒞.impHom) := by
  rw [𝒞.le_predEquiv_iff R (Limits.prod.lift φ ψ ≫ 𝒞.impHom), ← Category.assoc, impHom,
    ← 𝒞.exists_comp_eq_iff_eq_trueConst]
  have heq : (∃ u, u ≫ equalizer.ι 𝒞.conjHom Limits.prod.fst = R.arrow ≫ Limits.prod.lift φ ψ) ↔
      Limits.prod.lift (R.arrow ≫ φ) (R.arrow ≫ ψ) ≫ 𝒞.conjHom = R.arrow ≫ φ := by
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hcond ↦ ⟨equalizer.lift _ (by simpa using hcond),
      equalizer.lift_ι _ _⟩⟩
    have hc : (u ≫ equalizer.ι 𝒞.conjHom Limits.prod.fst) ≫ 𝒞.conjHom =
        (u ≫ equalizer.ι 𝒞.conjHom Limits.prod.fst) ≫ Limits.prod.fst := by
      simp [Category.assoc, equalizer.condition]
    simpa [hu] using hc
  rw [heq, ← (𝒞.predEquiv R).apply_eq_iff_eq, predEquiv_conjHom, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp]
  have hinj : Function.Injective (Subobject.map R.arrow).obj := fun A B hAB ↦ by
    simpa only [Subobject.pullback_map_self] using congrArg (Subobject.pullback R.arrow).obj hAB
  rw [← hinj.eq_iff, Subobject.inf_map, ← Subobject.inf_eq_map_pullback,
    ← Subobject.inf_eq_map_pullback, inf_eq_left, le_inf_iff]
  exact ⟨fun h ↦ ⟨_root_.inf_le_left, h⟩, fun h ↦ h.2⟩

/-- Heyting implication on `Subobject X` transported from `𝒞.impHom` along `𝒞.predEquiv X`. -/
@[expose]
noncomputable def subobjectHimp (𝒞 : Classifier C) {X : C} (P Q : Subobject X) : Subobject X :=
  𝒞.predEquiv X (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ 𝒞.impHom)

/-- Definitional unfolding of `𝒞.subobjectHimp P Q`. -/
theorem subobjectHimp_def (𝒞 : Classifier C) {X : C} (P Q : Subobject X) :
    𝒞.subobjectHimp P Q =
      𝒞.predEquiv X
        (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ 𝒞.impHom) := rfl

/-- Universal Heyting adjunction `R ≤ 𝒞.subobjectHimp P Q ↔ R ⊓ P ≤ Q` on `Subobject X`. -/
@[simp, grind =]
theorem le_subobjectHimp_iff (𝒞 : Classifier C) {X : C} (R P Q : Subobject X) :
    R ≤ 𝒞.subobjectHimp P Q ↔ R ⊓ P ≤ Q := by
  rw [subobjectHimp, ← 𝒞.inf_le_iff_le_predEquiv_impHom, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- `𝒞.impHom` classifies Heyting implication `𝒞.subobjectHimp` on `Subobject X`. -/
@[simp, grind =]
theorem predEquiv_impHom (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ 𝒞.impHom) =
      𝒞.subobjectHimp (𝒞.predEquiv X φ) (𝒞.predEquiv X ψ) := by simp [subobjectHimp]

/-- Pullback along any `f : W ⟶ X` commutes with `𝒞.subobjectHimp`. -/
theorem pullback_subobjectHimp (𝒞 : Classifier C) {W X : C} (f : W ⟶ X) (P Q : Subobject X) :
    (Subobject.pullback f).obj (𝒞.subobjectHimp P Q) =
      𝒞.subobjectHimp ((Subobject.pullback f).obj P) ((Subobject.pullback f).obj Q) := by
  have hsymm : ∀ R : Subobject X,
      (𝒞.predEquiv W).symm ((Subobject.pullback f).obj R) = f ≫ (𝒞.predEquiv X).symm R := fun R ↦
    (𝒞.predEquiv W).injective <| by
      rw [Equiv.apply_symm_apply, 𝒞.predEquiv_comp, Equiv.apply_symm_apply]
  rw [subobjectHimp, ← 𝒞.predEquiv_comp, ← Category.assoc, subobjectHimp, hsymm P, hsymm Q]
  congr 2; ext <;> simp

/-- Explicit `GeneralizedHeytingAlgebra (Subobject X)` induced by `𝒞` when `Subobject X` has
binary joins (`[HasImages C] [HasBinaryCoproducts C]`), kept as a `def` to avoid diamonds. -/
@[instance_reducible, expose]
noncomputable def generalizedHeytingAlgebraSubobject [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : Classifier C) (X : C) : GeneralizedHeytingAlgebra (Subobject X) where
  __ := (inferInstance : Lattice (Subobject X))
  __ := (inferInstance : OrderTop (Subobject X))
  himp := 𝒞.subobjectHimp
  le_himp_iff R P Q := 𝒞.le_subobjectHimp_iff R P Q

/-- Internal commutativity of `𝒞.conjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem conjHom_comm (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ ψ ≫ 𝒞.conjHom = Limits.prod.lift ψ φ ≫ 𝒞.conjHom :=
  (𝒞.predEquiv X).injective <| by rw [predEquiv_conjHom, predEquiv_conjHom, inf_comm]

/-- Internal associativity of `𝒞.conjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem conjHom_assoc (𝒞 : Classifier C) {X : C} (φ ψ θ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (Limits.prod.lift φ ψ ≫ 𝒞.conjHom) θ ≫ 𝒞.conjHom =
      Limits.prod.lift φ (Limits.prod.lift ψ θ ≫ 𝒞.conjHom) ≫ 𝒞.conjHom :=
  (𝒞.predEquiv X).injective <| by simp only [predEquiv_conjHom, inf_assoc]

/-- Internal idempotence of `𝒞.conjHom` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem conjHom_idem (𝒞 : Classifier C) {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ φ ≫ 𝒞.conjHom = φ :=
  (𝒞.predEquiv X).injective <| by rw [predEquiv_conjHom, inf_idem]

/-- Left unit law of `𝒞.trueConst X` for `𝒞.conjHom`. -/
@[simp, grind =]
theorem trueConst_conjHom (𝒞 : Classifier C) {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (𝒞.trueConst X) φ ≫ 𝒞.conjHom = φ :=
  (𝒞.predEquiv X).injective <| by rw [predEquiv_conjHom, predEquiv_trueConst, top_inf_eq]

/-- Right unit law of `𝒞.trueConst X` for `𝒞.conjHom`. -/
@[simp, grind =]
theorem conjHom_trueConst (𝒞 : Classifier C) {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (𝒞.trueConst X) ≫ 𝒞.conjHom = φ :=
  (𝒞.predEquiv X).injective <| by rw [predEquiv_conjHom, predEquiv_trueConst, inf_top_eq]

/-- Order characterization via `𝒞.conjHom`: `𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ` if and only if
`Limits.prod.lift φ ψ ≫ 𝒞.conjHom = φ`. -/
theorem predEquiv_le_iff_conjHom (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ ↔ Limits.prod.lift φ ψ ≫ 𝒞.conjHom = φ := by
  rw [← (𝒞.predEquiv X).apply_eq_iff_eq, predEquiv_conjHom, inf_eq_left]

/-- Order characterization via `𝒞.impHom`: `𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ` if and only if
`Limits.prod.lift φ ψ ≫ 𝒞.impHom = 𝒞.trueConst X`. -/
theorem predEquiv_le_iff_impHom (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ ↔
      Limits.prod.lift φ ψ ≫ 𝒞.impHom = 𝒞.trueConst X := by
  rw [← (𝒞.predEquiv X).apply_eq_iff_eq, predEquiv_trueConst, ← top_le_iff,
    ← 𝒞.inf_le_iff_le_predEquiv_impHom, top_inf_eq]

/-- Internal modus ponens `φ ∧ (φ ⇒ ψ) = φ ∧ ψ` on `(X ⟶ 𝒞.Ω)`. -/
theorem conjHom_modus_ponens (𝒞 : Classifier C) {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (Limits.prod.lift φ ψ ≫ 𝒞.impHom) ≫ 𝒞.conjHom =
      Limits.prod.lift φ ψ ≫ 𝒞.conjHom := by
  apply (𝒞.predEquiv X).injective
  rw [predEquiv_conjHom, predEquiv_conjHom]
  refine le_antisymm (_root_.le_inf _root_.inf_le_left ?_)
    (_root_.inf_le_inf_left _ ((𝒞.inf_le_iff_le_predEquiv_impHom _ φ ψ).mp _root_.inf_le_left))
  rw [inf_comm]
  exact (𝒞.inf_le_iff_le_predEquiv_impHom _ φ ψ).mpr le_rfl
section Initial
variable [HasInitial C]
section MonoInitial
variable [InitialMonoClass C]
/-- The internal negation morphism `𝒞.Ω ⟶ 𝒞.Ω`, defined as
`Limits.prod.lift (𝟙 𝒞.Ω) (𝒞.falseConst 𝒞.Ω) ≫ 𝒞.impHom`. -/
@[expose]
noncomputable def negHom (𝒞 : Classifier C) : 𝒞.Ω ⟶ 𝒞.Ω :=
  Limits.prod.lift (𝟙 𝒞.Ω) (𝒞.falseConst 𝒞.Ω) ≫ 𝒞.impHom

/-- Definitional unfolding of `𝒞.negHom`. -/
theorem negHom_def (𝒞 : Classifier C) :
    𝒞.negHom = Limits.prod.lift (𝟙 𝒞.Ω) (𝒞.falseConst 𝒞.Ω) ≫ 𝒞.impHom := rfl

/-- Heyting pseudocomplement `P ⇨ ⊥` on `Subobject X` induced by `𝒞`. -/
@[expose]
noncomputable def subobjectCompl (𝒞 : Classifier C) {X : C} (P : Subobject X) : Subobject X :=
  𝒞.subobjectHimp P ⊥

/-- Definitional unfolding of `𝒞.subobjectCompl P` as `𝒞.subobjectHimp P ⊥`. -/
theorem subobjectCompl_def (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    𝒞.subobjectCompl P = 𝒞.subobjectHimp P ⊥ := rfl

/-- Characterization of `R ≤ 𝒞.subobjectCompl P` by disjointness `R ⊓ P = ⊥`. -/
@[simp, grind =]
theorem le_subobjectCompl_iff (𝒞 : Classifier C) {X : C} (R P : Subobject X) :
    R ≤ 𝒞.subobjectCompl P ↔ R ⊓ P = ⊥ := by
  rw [subobjectCompl, 𝒞.le_subobjectHimp_iff, le_bot_iff]

/-- Explicit bounded `HeytingAlgebra (Subobject X)` induced by `𝒞` when `Subobject X` has binary
joins (`[HasImages C] [HasBinaryCoproducts C]`), even without strictness of `⊥_ C`. -/
@[instance_reducible, expose]
noncomputable def heytingAlgebraSubobject [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : Classifier C) (X : C) : HeytingAlgebra (Subobject X) where
  __ := 𝒞.generalizedHeytingAlgebraSubobject X
  __ := (inferInstance : OrderBot (Subobject X))
  compl := 𝒞.subobjectCompl
  himp_bot _ := rfl

/-- The pseudocomplement of `𝒞.heytingAlgebraSubobject X` agrees with `𝒞.subobjectCompl`. -/
@[simp]
theorem heytingAlgebraSubobject_compl [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    (@Compl.compl _ (𝒞.heytingAlgebraSubobject X).toCompl P) = 𝒞.subobjectCompl P := rfl

/-- When `𝒞.predEquiv X (𝒞.falseConst X) = ⊥`, postcomposition with `𝒞.negHom` classifies the
Heyting pseudocomplement `𝒞.subobjectCompl`. -/
theorem predEquiv_negHom_of_predEquiv_falseConst (𝒞 : Classifier C) {X : C}
    (h_bot : 𝒞.predEquiv X (𝒞.falseConst X) = ⊥) (φ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (φ ≫ 𝒞.negHom) = 𝒞.subobjectCompl (𝒞.predEquiv X φ) := by
  have hcomp : φ ≫ 𝒞.negHom = Limits.prod.lift φ (𝒞.falseConst X) ≫ 𝒞.impHom := by
    rw [negHom, ← Category.assoc]; congr 1; ext <;> simp
  rw [hcomp, 𝒞.predEquiv_impHom, h_bot, subobjectCompl]
end MonoInitial

/-- Under `[HasStrictInitialObjects C]`, `φ ≫ 𝒞.negHom` classifies the Heyting pseudocomplement
of `𝒞.predEquiv X φ`. -/
@[simp, grind =]
theorem predEquiv_negHom_of_strict [HasStrictInitialObjects C] (𝒞 : Classifier C)
    {X : C} (φ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (φ ≫ 𝒞.negHom) = 𝒞.subobjectCompl (𝒞.predEquiv X φ) :=
  𝒞.predEquiv_negHom_of_predEquiv_falseConst (𝒞.predEquiv_falseConst_of_strict X) φ

/-- Under `[HasStrictInitialObjects C]`, `R ⊓ 𝒞.predEquiv X φ = ⊥` holds if and only if
`R ≤ 𝒞.predEquiv X (φ ≫ 𝒞.negHom)`. -/
theorem inf_eq_bot_iff_le_predEquiv_negHom_of_strict [HasStrictInitialObjects C]
    (𝒞 : Classifier C) {X : C} (R : Subobject X) (φ : X ⟶ 𝒞.Ω) :
    R ⊓ 𝒞.predEquiv X φ = ⊥ ↔ R ≤ 𝒞.predEquiv X (φ ≫ 𝒞.negHom) := by
  rw [𝒞.predEquiv_negHom_of_strict φ, 𝒞.le_subobjectCompl_iff]
end Initial
end FiniteLimits
end Classifier
/-! ### 3. Lawvere–Tierney Modalities and Universal Subobject Closure Operators -/
section UniversalSubobjectClosure

/-- A universal subobject closure operator on a category `C` with pullbacks assigns to every object
`X : C` a closure operator `cl X : ClosureOperator (Subobject X)` preserving binary meets `⊓` and
commuting with pullback `(Subobject.pullback f).obj`. -/
structure UniversalSubobjectClosure (C : Type u) [Category.{v} C] [HasPullbacks C] where
  /-- The closure operator on `Subobject X` at each object `X : C`. -/
  cl : ∀ (X : C), ClosureOperator (Subobject X)
  /-- Preservation of binary meets of subobjects at every object `X : C`. -/
  map_inf : ∀ {X : C} (P Q : Subobject X), cl X (P ⊓ Q) = cl X P ⊓ cl X Q
  /-- Naturality of closure with respect to subobject pullback along any `f : X ⟶ Y`. -/
  pullback_cl : ∀ {X Y : C} (f : X ⟶ Y) (P : Subobject Y),
    (Subobject.pullback f).obj (cl Y P) = cl X ((Subobject.pullback f).obj P)

namespace UniversalSubobjectClosure
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Extensionality for `UniversalSubobjectClosure C`: two universal closures are equal if their
closure operators agree pointwise on every object `X : C` and subobject `P : Subobject X`. -/
@[ext]
theorem ext {c₁ c₂ : UniversalSubobjectClosure C}
    (h : ∀ (X : C) (P : Subobject X), c₁.cl X P = c₂.cl X P) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; funext X; exact ClosureOperator.ext _ _ (h X)

/-- Every universal subobject closure fixes `⊤ : Subobject X`. -/
theorem cl_top (c : UniversalSubobjectClosure C) (X : C) : c.cl X ⊤ = ⊤ := (c.cl X).closure_top

/-- Idempotence of a universal subobject closure on `Subobject X`. -/
theorem cl_idem (c : UniversalSubobjectClosure C) {X : C} (P : Subobject X) :
    c.cl X (c.cl X P) = c.cl X P := (c.cl X).idempotent P

/-- Inflationarity `P ≤ c.cl X P` of a universal subobject closure. -/
theorem le_cl (c : UniversalSubobjectClosure C) {X : C} (P : Subobject X) : P ≤ c.cl X P :=
  (c.cl X).le_closure P

/-- Every universal subobject closure preserves binary meets `⊓` on `Subobject X`. -/
@[simp, grind =]
theorem cl_inf (c : UniversalSubobjectClosure C) {X : C} (P Q : Subobject X) :
    c.cl X (P ⊓ Q) = c.cl X P ⊓ c.cl X Q := c.map_inf P Q

/-- Pointwise partial order on `UniversalSubobjectClosure C`. -/
instance instPartialOrder : PartialOrder (UniversalSubobjectClosure C) where
  le c₁ c₂ := ∀ (X : C) (P : Subobject X), c₁.cl X P ≤ c₂.cl X P
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ X P := (h₁₂ X P).trans (h₂₃ X P)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun X P ↦ (h₁₂ X P).antisymm (h₂₁ X P)

/-- Pointwise characterization of the partial order on `UniversalSubobjectClosure C`. -/
@[simp, grind =]
theorem le_iff {c₁ c₂ : UniversalSubobjectClosure C} :
    c₁ ≤ c₂ ↔ ∀ (X : C) (P : Subobject X), c₁.cl X P ≤ c₂.cl X P := Iff.rfl

/-- Bounded order on `UniversalSubobjectClosure C` with `⊥ = id` and `⊤ = const ⊤`. -/
instance instBoundedOrder : BoundedOrder (UniversalSubobjectClosure C) where
  bot := { cl X := ClosureOperator.id (Subobject X), map_inf _ _ := rfl, pullback_cl _ _ := rfl }
  bot_le c _ P := c.le_cl P
  top :=
    { cl _ :=
        { toFun _ := ⊤, monotone' _ _ _ := le_rfl, le_closure' _ := le_top, idempotent' _ := rfl }
      map_inf _ _ := (top_inf_eq ⊤).symm
      pullback_cl f _ := Subobject.pullback_top f }
  le_top _ _ _ := le_top

/-- Default `Inhabited` instance on `UniversalSubobjectClosure C`, given by `⊥`. -/
instance instInhabited : Inhabited (UniversalSubobjectClosure C) := ⟨⊥⟩

/-- The bottom universal subobject closure `⊥` acts as the identity on every `Subobject X`. -/
@[simp, grind =]
theorem bot_cl_apply (X : C) (P : Subobject X) :
    (⊥ : UniversalSubobjectClosure C).cl X P = P := rfl

/-- The top universal subobject closure `⊤` sends every subobject to `⊤ : Subobject X`. -/
@[simp, grind =]
theorem top_cl_apply (X : C) (P : Subobject X) :
    (⊤ : UniversalSubobjectClosure C).cl X P = ⊤ := rfl
end UniversalSubobjectClosure
end UniversalSubobjectClosure
section LawvereTierneyModality
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
/-- An internal Lawvere–Tierney modality (local operator) on a subobject classifier `𝒞` is an
endomorphism `hom : 𝒞.Ω ⟶ 𝒞.Ω` preserving `𝒞.truth`, idempotent under composition, and commuting
with internal conjunction `𝒞.conjHom`. -/
structure LawvereTierneyModality (𝒞 : Classifier C) where
  /-- The underlying endomorphism of `𝒞.Ω`. -/
  hom : 𝒞.Ω ⟶ 𝒞.Ω
  /-- Preservation of truth: `𝒞.truth ≫ hom = 𝒞.truth`. -/
  truth_comp : 𝒞.truth ≫ hom = 𝒞.truth
  /-- Idempotence: `hom ≫ hom = hom`. -/
  idem : hom ≫ hom = hom
  /-- Compatibility with internal conjunction:
  `𝒞.conjHom ≫ hom = Limits.prod.map hom hom ≫ 𝒞.conjHom`. -/
  conjHom_comp : 𝒞.conjHom ≫ hom = Limits.prod.map hom hom ≫ 𝒞.conjHom

namespace LawvereTierneyModality

attribute [reassoc (attr := simp), grind =] truth_comp idem
/-- Extensionality for `LawvereTierneyModality 𝒞`: two modalities are equal if their underlying
endomorphisms of `𝒞.Ω` agree. -/
@[ext]
theorem ext {𝒞 : Classifier C} {j₁ j₂ : LawvereTierneyModality 𝒞} (h : j₁.hom = j₂.hom) :
    j₁ = j₂ := by cases j₁; cases j₂; congr

/-- Every Lawvere–Tierney modality fixes the truth constant `𝒞.trueConst X` on every object `X`. -/
@[reassoc (attr := simp), grind =]
theorem trueConst_comp {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) :
    𝒞.trueConst X ≫ j.hom = 𝒞.trueConst X := by
  rw [Classifier.trueConst, Category.assoc, j.truth_comp]

/-- Postcomposing `Limits.prod.lift φ ψ ≫ 𝒞.conjHom` with `j.hom` distributes `j.hom` across
`φ` and `ψ`. -/
theorem prod_lift_conjHom_comp {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞)
    {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ ψ ≫ 𝒞.conjHom ≫ j.hom =
      Limits.prod.lift (φ ≫ j.hom) (ψ ≫ j.hom) ≫ 𝒞.conjHom := by
  rw [j.conjHom_comp, ← Category.assoc, Limits.prod.lift_map]

/-- Action of a Lawvere–Tierney modality `j` on `Subobject X` via `𝒞.predEquiv X`. -/
@[expose]
noncomputable def eval {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞)
    (X : C) (P : Subobject X) : Subobject X :=
  𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ j.hom)

/-- Definitional unfolding of `j.eval X P`. -/
theorem eval_def {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) (P : Subobject X) :
    j.eval X P = 𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ j.hom) := rfl

/-- Evaluating `j.eval X` on `𝒞.predEquiv X φ` corresponds to postcomposing `φ` with `j.hom`. -/
@[simp, grind =]
theorem eval_predEquiv {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) {X : C} (φ : X ⟶ 𝒞.Ω) :
    j.eval X (𝒞.predEquiv X φ) = 𝒞.predEquiv X (φ ≫ j.hom) := by simp [eval]

/-- Every Lawvere–Tierney modality fixes `⊤ : Subobject X`. -/
@[simp, grind =]
theorem eval_top {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) : j.eval X ⊤ = ⊤ := by
  rw [eval, 𝒞.predEquiv_symm_top, j.trueConst_comp, 𝒞.predEquiv_trueConst]

/-- Every Lawvere–Tierney modality preserves binary meets `⊓` on `Subobject X`. -/
@[simp, grind =]
theorem eval_inf {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) (P Q : Subobject X) :
    j.eval X (P ⊓ Q) = j.eval X P ⊓ j.eval X Q := by
  have hsymm : (𝒞.predEquiv X).symm (P ⊓ Q) =
      Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ 𝒞.conjHom :=
    (𝒞.predEquiv X).injective (by simp)
  rw [eval, hsymm, Category.assoc, j.prod_lift_conjHom_comp, Classifier.predEquiv_conjHom]; rfl

/-- Automatic monotonicity of `j.eval X`, deduced solely from `eval_inf`. -/
theorem monotone_eval {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) :
    Monotone (j.eval X) := fun P Q hPQ ↦
  (congrArg (j.eval X) (inf_of_le_left hPQ).symm).trans (j.eval_inf X P Q) |>.trans_le
    _root_.inf_le_right

/-- Automatic inflationarity `P ≤ j.eval X P`, deduced from `truth_comp`. -/
theorem le_eval {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) (P : Subobject X) :
    P ≤ j.eval X P := by
  rw [eval, 𝒞.le_predEquiv_iff, ← Category.assoc,
    (𝒞.le_predEquiv_iff P ((𝒞.predEquiv X).symm P)).mp (by simp), j.trueConst_comp]

/-- Idempotence of `j.eval X` on `Subobject X`. -/
@[simp, grind =]
theorem eval_idem {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) (P : Subobject X) :
    j.eval X (j.eval X P) = j.eval X P := by simp [eval]

/-- Subobject pullback along `f : X ⟶ Y` commutes with `j.eval`. -/
theorem pullback_eval {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞)
    {X Y : C} (f : X ⟶ Y) (P : Subobject Y) :
    (Subobject.pullback f).obj (j.eval Y P) = j.eval X ((Subobject.pullback f).obj P) := by
  have hsymm : (𝒞.predEquiv X).symm ((Subobject.pullback f).obj P) = f ≫ (𝒞.predEquiv Y).symm P :=
    (𝒞.predEquiv X).injective <| by
      rw [Equiv.apply_symm_apply, 𝒞.predEquiv_comp, Equiv.apply_symm_apply]
  rw [eval, eval, hsymm, Category.assoc, ← 𝒞.predEquiv_comp, ← Category.assoc]

/-- The universal subobject closure operator induced by a Lawvere–Tierney modality `j`. -/
@[expose]
noncomputable def toUniversalClosure {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) :
    UniversalSubobjectClosure C where
  cl X :=
    { toFun := j.eval X
      monotone' := j.monotone_eval X
      le_closure' := j.le_eval X
      idempotent' := j.eval_idem X }
  map_inf P Q := j.eval_inf _ P Q
  pullback_cl f P := j.pullback_eval f P

/-- Definitional unfolding of the underlying function of `j.toUniversalClosure.cl X`. -/
theorem toUniversalClosure_def {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞) (X : C) :
    ⇑(j.toUniversalClosure.cl X) = j.eval X := rfl

/-- Evaluation of `j.toUniversalClosure.cl X` on a subobject `P : Subobject X`. -/
@[simp, grind =]
theorem toUniversalClosure_cl_apply {𝒞 : Classifier C} (j : LawvereTierneyModality 𝒞)
    (X : C) (P : Subobject X) : j.toUniversalClosure.cl X P = j.eval X P := rfl

/-- The Lawvere–Tierney modality on `𝒞` reconstructed from a universal subobject closure operator
`c` by classifying `c.cl 𝒞.Ω 𝒞.truth_as_subobject`. -/
@[expose]
noncomputable def ofUniversalClosure (𝒞 : Classifier C) (c : UniversalSubobjectClosure C) :
    LawvereTierneyModality 𝒞 where
  hom := (𝒞.predEquiv 𝒞.Ω).symm (c.cl 𝒞.Ω 𝒞.truth_as_subobject)
  truth_comp := (𝒞.predEquiv 𝒞.Ω₀).injective <| by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, c.pullback_cl, ← 𝒞.predEquiv_apply,
      𝒞.predEquiv_truth, c.cl_top]
  idem := (𝒞.predEquiv 𝒞.Ω).injective <| by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, c.pullback_cl, ← 𝒞.predEquiv_apply,
      Equiv.apply_symm_apply, c.cl_idem]
  conjHom_comp := by
    let jhom : 𝒞.Ω ⟶ 𝒞.Ω := (𝒞.predEquiv 𝒞.Ω).symm (c.cl 𝒞.Ω 𝒞.truth_as_subobject)
    have key : ∀ {X : C} (φ : X ⟶ 𝒞.Ω), 𝒞.predEquiv X (φ ≫ jhom) = c.cl X (𝒞.predEquiv X φ) :=
      fun φ ↦ by
        rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, c.pullback_cl, Classifier.predEquiv_apply]
    apply (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective
    have hconj : 𝒞.conjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ 𝒞.conjHom := by simp
    have hmap : Limits.prod.map jhom jhom ≫ 𝒞.conjHom =
        Limits.prod.lift (Limits.prod.fst ≫ jhom) (Limits.prod.snd ≫ jhom) ≫ 𝒞.conjHom := by
      congr 1; ext <;> simp
    rw [key, hmap, Classifier.predEquiv_conjHom, key, key, ← c.map_inf,
      ← Classifier.predEquiv_conjHom, ← hconj]

/-- Underlying endomorphism of `ofUniversalClosure 𝒞 c`. -/
@[simp, grind =]
theorem ofUniversalClosure_hom (𝒞 : Classifier C) (c : UniversalSubobjectClosure C) :
    (ofUniversalClosure 𝒞 c).hom = (𝒞.predEquiv 𝒞.Ω).symm (c.cl 𝒞.Ω 𝒞.truth_as_subobject) := rfl

/-- Partial order on `LawvereTierneyModality 𝒞` given by the internal predicate order
`j₁ ≤ j₂ ↔ 𝒞.predEquiv 𝒞.Ω j₁.hom ≤ 𝒞.predEquiv 𝒞.Ω j₂.hom`. -/
instance instPartialOrder {𝒞 : Classifier C} : PartialOrder (LawvereTierneyModality 𝒞) where
  le j₁ j₂ := 𝒞.predEquiv 𝒞.Ω j₁.hom ≤ 𝒞.predEquiv 𝒞.Ω j₂.hom
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁₂ h₂₁ := ext <| (𝒞.predEquiv 𝒞.Ω).injective (h₁₂.antisymm h₂₁)

/-- Characterization of the order on `LawvereTierneyModality 𝒞` via `𝒞.predEquiv 𝒞.Ω`. -/
@[simp, grind =]
theorem le_iff {𝒞 : Classifier C} {j₁ j₂ : LawvereTierneyModality 𝒞} :
    j₁ ≤ j₂ ↔ 𝒞.predEquiv 𝒞.Ω j₁.hom ≤ 𝒞.predEquiv 𝒞.Ω j₂.hom := Iff.rfl

/-- Characterization of the order on `LawvereTierneyModality 𝒞` via internal conjunction
`Limits.prod.lift j₁.hom j₂.hom ≫ 𝒞.conjHom = j₁.hom`. -/
theorem le_iff_conjHom {𝒞 : Classifier C} {j₁ j₂ : LawvereTierneyModality 𝒞} :
    j₁ ≤ j₂ ↔ Limits.prod.lift j₁.hom j₂.hom ≫ 𝒞.conjHom = j₁.hom :=
  𝒞.predEquiv_le_iff_conjHom j₁.hom j₂.hom

/-- Bounded order on `LawvereTierneyModality 𝒞` with `⊥ = 𝟙 𝒞.Ω` and `⊤ = 𝒞.trueConst 𝒞.Ω`. -/
instance instBoundedOrder {𝒞 : Classifier C} : BoundedOrder (LawvereTierneyModality 𝒞) where
  bot :=
    { hom := 𝟙 𝒞.Ω
      truth_comp := Category.comp_id _
      idem := Category.comp_id _
      conjHom_comp := by simp }
  bot_le j := by
    rw [le_iff]; dsimp; rw [𝒞.predEquiv_id, 𝒞.mk_le_predEquiv_iff]
    exact j.truth_comp.trans 𝒞.trueConst_Ω₀.symm
  top :=
    { hom := 𝒞.trueConst 𝒞.Ω
      truth_comp := (𝒞.comp_trueConst 𝒞.truth).trans 𝒞.trueConst_Ω₀
      idem := 𝒞.comp_trueConst (𝒞.trueConst 𝒞.Ω)
      conjHom_comp := (𝒞.comp_trueConst 𝒞.conjHom).trans <| by
        symm
        rw [← (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).apply_eq_iff_eq]
        have hmap : Limits.prod.map (𝒞.trueConst 𝒞.Ω) (𝒞.trueConst 𝒞.Ω) =
            Limits.prod.lift (𝒞.trueConst _) (𝒞.trueConst _) := by ext <;> simp
        rw [hmap, Classifier.predEquiv_conjHom, 𝒞.predEquiv_trueConst, inf_idem] }
  le_top j := by rw [le_iff]; dsimp; rw [𝒞.predEquiv_trueConst]; exact le_top

/-- Default `Inhabited` instance on `LawvereTierneyModality 𝒞`, given by `⊥`. -/
instance instInhabited {𝒞 : Classifier C} : Inhabited (LawvereTierneyModality 𝒞) := ⟨⊥⟩

/-- Underlying endomorphism of the bottom modality `⊥ : LawvereTierneyModality 𝒞`. -/
@[simp, grind =]
theorem bot_hom {𝒞 : Classifier C} : (⊥ : LawvereTierneyModality 𝒞).hom = 𝟙 𝒞.Ω := rfl

/-- Underlying endomorphism of the top modality `⊤ : LawvereTierneyModality 𝒞`. -/
@[simp, grind =]
theorem top_hom {𝒞 : Classifier C} : (⊤ : LawvereTierneyModality 𝒞).hom = 𝒞.trueConst 𝒞.Ω := rfl

/-- Canonical order isomorphism between internal Lawvere–Tierney modalities on `𝒞` and universal
subobject closure operators on `C`. -/
@[expose]
noncomputable def orderIsoUniversalClosure (𝒞 : Classifier C) :
    LawvereTierneyModality 𝒞 ≃o UniversalSubobjectClosure C where
  toFun := toUniversalClosure
  invFun := ofUniversalClosure 𝒞
  left_inv j := ext <| by
    change (𝒞.predEquiv 𝒞.Ω).symm (𝒞.predEquiv 𝒞.Ω ((𝒞.predEquiv 𝒞.Ω).symm
      𝒞.truth_as_subobject ≫ j.hom)) = j.hom
    have hid : (𝒞.predEquiv 𝒞.Ω).symm 𝒞.truth_as_subobject = 𝟙 𝒞.Ω :=
      (𝒞.predEquiv 𝒞.Ω).injective (by simp)
    rw [Equiv.symm_apply_apply, hid, Category.id_comp]
  right_inv c := UniversalSubobjectClosure.ext fun X P ↦ by
    change 𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫
      (𝒞.predEquiv 𝒞.Ω).symm (c.cl 𝒞.Ω 𝒞.truth_as_subobject)) = c.cl X P
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, c.pullback_cl,
      ← Classifier.predEquiv_apply, Equiv.apply_symm_apply]
  map_rel_iff' {j₁ j₂} := by
    refine ⟨fun h ↦ ?_, fun h X P ↦ ?_⟩
    · have hΩ : j₁.eval 𝒞.Ω 𝒞.truth_as_subobject ≤ j₂.eval 𝒞.Ω 𝒞.truth_as_subobject :=
        h 𝒞.Ω 𝒞.truth_as_subobject
      have hid : (𝒞.predEquiv 𝒞.Ω).symm 𝒞.truth_as_subobject = 𝟙 𝒞.Ω :=
        (𝒞.predEquiv 𝒞.Ω).injective (by simp)
      rwa [eval, eval, hid, Category.id_comp, Category.id_comp] at hΩ
    · change 𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ j₁.hom) ≤
        𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ j₂.hom)
      rw [𝒞.predEquiv_comp, 𝒞.predEquiv_comp]
      exact (Subobject.pullback ((𝒞.predEquiv X).symm P)).monotone h

/-- Forward evaluation of `orderIsoUniversalClosure 𝒞` on a modality `j`. -/
@[simp, grind =]
theorem orderIsoUniversalClosure_apply (𝒞 : Classifier C) (j : LawvereTierneyModality 𝒞) :
    orderIsoUniversalClosure 𝒞 j = j.toUniversalClosure := rfl

/-- Inverse evaluation of `(orderIsoUniversalClosure 𝒞).symm` on a universal closure `c`. -/
@[simp, grind =]
theorem orderIsoUniversalClosure_symm_apply (𝒞 : Classifier C) (c : UniversalSubobjectClosure C) :
    (orderIsoUniversalClosure 𝒞).symm c = ofUniversalClosure 𝒞 c := rfl

section DenseAndClosed

variable {𝒞 : Classifier C}

/-- A subobject `P : Subobject X` is `j`-dense for a Lawvere–Tierney modality `j` if its
`j`-closure `j.eval X P` is `⊤ : Subobject X`. -/
@[expose]
def IsDenseSubobject (j : LawvereTierneyModality 𝒞) {X : C} (P : Subobject X) : Prop :=
  j.eval X P = ⊤

/-- Definitional characterization of `j.IsDenseSubobject P` as `j.eval X P = ⊤`. -/
theorem isDenseSubobject_def (j : LawvereTierneyModality 𝒞) {X : C} (P : Subobject X) :
    j.IsDenseSubobject P ↔ j.eval X P = ⊤ :=
  Iff.rfl

/-- The top subobject `⊤ : Subobject X` is `j`-dense for every Lawvere–Tierney modality `j`. -/
@[simp]
theorem isDenseSubobject_top (j : LawvereTierneyModality 𝒞) (X : C) :
    j.IsDenseSubobject (⊤ : Subobject X) :=
  j.eval_top X

/-- Binary meets of `j`-dense subobjects are `j`-dense. -/
theorem isDenseSubobject_inf (j : LawvereTierneyModality 𝒞) {X : C} {P Q : Subobject X}
    (hP : j.IsDenseSubobject P) (hQ : j.IsDenseSubobject Q) :
    j.IsDenseSubobject (P ⊓ Q) := by
  rw [IsDenseSubobject, j.eval_inf, hP, hQ, top_inf_eq]

/-- Pullbacks of `j`-dense subobjects along any morphism `f : W ⟶ X` are `j`-dense. -/
theorem isDenseSubobject_pullback (j : LawvereTierneyModality 𝒞) {W X : C} (f : W ⟶ X)
    {P : Subobject X} (hP : j.IsDenseSubobject P) :
    j.IsDenseSubobject ((Subobject.pullback f).obj P) := by
  rw [IsDenseSubobject, ← j.pullback_eval, hP, Subobject.pullback_top]

/-- Upward closure of `j`-density: if `P ≤ Q` and `P` is `j`-dense, then `Q` is `j`-dense. -/
theorem isDenseSubobject_of_le (j : LawvereTierneyModality 𝒞) {X : C} {P Q : Subobject X}
    (hPQ : P ≤ Q) (hP : j.IsDenseSubobject P) :
    j.IsDenseSubobject Q :=
  top_unique (hP ▸ j.monotone_eval X hPQ)

/-- Characteristic-morphism criterion for `j`-density: `P : Subobject X` is `j`-dense if and only
if `𝒞.χ P.arrow ≫ j.hom = 𝒞.trueConst X`. -/
theorem isDenseSubobject_iff_comp_eq_trueConst (j : LawvereTierneyModality 𝒞) {X : C}
    (P : Subobject X) :
    j.IsDenseSubobject P ↔ 𝒞.χ P.arrow ≫ j.hom = 𝒞.trueConst X := by
  rw [IsDenseSubobject, j.eval_def, 𝒞.predEquiv_symm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, 𝒞.predEquiv_trueConst]⟩
  have h1 := congrArg (𝒞.predEquiv X).symm h
  rwa [Equiv.symm_apply_apply, 𝒞.predEquiv_symm_top] at h1

/-- A subobject `P : Subobject X` is `j`-closed for a Lawvere–Tierney modality `j` if it is fixed
by `j.eval X`, i.e., `j.eval X P = P`. -/
@[expose]
def IsClosedSubobject (j : LawvereTierneyModality 𝒞) {X : C} (P : Subobject X) : Prop :=
  j.eval X P = P

/-- Definitional characterization of `j.IsClosedSubobject P` as `j.eval X P = P`. -/
theorem isClosedSubobject_def (j : LawvereTierneyModality 𝒞) {X : C} (P : Subobject X) :
    j.IsClosedSubobject P ↔ j.eval X P = P :=
  Iff.rfl

/-- The top subobject `⊤ : Subobject X` is `j`-closed for every Lawvere–Tierney modality `j`. -/
@[simp]
theorem isClosedSubobject_top (j : LawvereTierneyModality 𝒞) (X : C) :
    j.IsClosedSubobject (⊤ : Subobject X) :=
  j.eval_top X

/-- Binary meets of `j`-closed subobjects are `j`-closed. -/
theorem isClosedSubobject_inf (j : LawvereTierneyModality 𝒞) {X : C} {P Q : Subobject X}
    (hP : j.IsClosedSubobject P) (hQ : j.IsClosedSubobject Q) :
    j.IsClosedSubobject (P ⊓ Q) := by
  rw [IsClosedSubobject, j.eval_inf, hP, hQ]

/-- Pullbacks of `j`-closed subobjects along any morphism `f : W ⟶ X` are `j`-closed. -/
theorem isClosedSubobject_pullback (j : LawvereTierneyModality 𝒞) {W X : C} (f : W ⟶ X)
    {P : Subobject X} (hP : j.IsClosedSubobject P) :
    j.IsClosedSubobject ((Subobject.pullback f).obj P) := by
  rw [IsClosedSubobject, ← j.pullback_eval, hP]

/-- For every subobject `P : Subobject X`, its closure `j.eval X P` is `j`-closed. -/
@[simp]
theorem isClosedSubobject_eval (j : LawvereTierneyModality 𝒞) (X : C) (P : Subobject X) :
    j.IsClosedSubobject (j.eval X P) :=
  j.eval_idem X P

/-- Heyting implication into a `j`-closed subobject is `j`-closed: if `Q` is `j`-closed, then
`𝒞.subobjectHimp P Q` is `j`-closed for every `P : Subobject X`. -/
theorem isClosedSubobject_subobjectHimp (j : LawvereTierneyModality 𝒞) {X : C}
    (P : Subobject X) {Q : Subobject X} (hQ : j.IsClosedSubobject Q) :
    j.IsClosedSubobject (𝒞.subobjectHimp P Q) := by
  refine le_antisymm ?_ (j.le_eval X _)
  rw [𝒞.le_subobjectHimp_iff]
  calc
    j.eval X (𝒞.subobjectHimp P Q) ⊓ P
      ≤ j.eval X (𝒞.subobjectHimp P Q) ⊓ j.eval X P :=
        _root_.inf_le_inf_left _ (j.le_eval X P)
    _ = j.eval X (𝒞.subobjectHimp P Q ⊓ P) := (j.eval_inf X _ _).symm
    _ ≤ j.eval X Q := j.monotone_eval X ((𝒞.le_subobjectHimp_iff _ P Q).mp le_rfl)
    _ = Q := hQ

/-- Characteristic-morphism criterion for `j`-closedness: `P : Subobject X` is `j`-closed if and
only if `𝒞.χ P.arrow ≫ j.hom = 𝒞.χ P.arrow`. -/
theorem isClosedSubobject_iff_comp_eq_chi (j : LawvereTierneyModality 𝒞) {X : C}
    (P : Subobject X) :
    j.IsClosedSubobject P ↔ 𝒞.χ P.arrow ≫ j.hom = 𝒞.χ P.arrow := by
  rw [IsClosedSubobject, j.eval_def, 𝒞.predEquiv_symm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, 𝒞.predEquiv_χ, Subobject.mk_arrow]⟩
  have h1 := congrArg (𝒞.predEquiv X).symm h
  rwa [Equiv.symm_apply_apply, 𝒞.predEquiv_symm_apply] at h1

/-- A subobject is simultaneously `j`-dense and `j`-closed if and only if it equals `⊤`. -/
theorem isDenseSubobject_and_isClosedSubobject_iff (j : LawvereTierneyModality 𝒞) {X : C}
    (P : Subobject X) :
    j.IsDenseSubobject P ∧ j.IsClosedSubobject P ↔ P = ⊤ :=
  ⟨fun ⟨hd, hc⟩ ↦ hc.symm.trans hd,
    fun h ↦ h ▸ ⟨j.isDenseSubobject_top X, j.isClosedSubobject_top X⟩⟩

end DenseAndClosed

/-! ### 4. Double-Negation Modality and Categorical Glivenko Booleanization -/
section Glivenko
variable [HasInitial C] [InitialMonoClass C]
/-- Law of non-contradiction `𝒞.subobjectCompl P ⊓ P = ⊥` on `Subobject X`. -/
@[simp, grind =]
theorem subobjectCompl_inf_self (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    𝒞.subobjectCompl P ⊓ P = ⊥ := (𝒞.le_subobjectCompl_iff _ P).mp le_rfl

/-- Commuted law of non-contradiction `P ⊓ 𝒞.subobjectCompl P = ⊥` on `Subobject X`. -/
@[simp, grind =]
theorem inf_subobjectCompl_self (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    P ⊓ 𝒞.subobjectCompl P = ⊥ := inf_comm P _ ▸ subobjectCompl_inf_self 𝒞 P

/-- Inflationarity of double pseudocomplement `P ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl P)`. -/
theorem le_subobjectCompl_subobjectCompl (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    P ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl P) :=
  (𝒞.le_subobjectCompl_iff P _).mpr (inf_subobjectCompl_self 𝒞 P)

/-- Antitonicity of `𝒞.subobjectCompl`. -/
theorem subobjectCompl_anti (𝒞 : Classifier C) {X : C} {P Q : Subobject X} (h : P ≤ Q) :
    𝒞.subobjectCompl Q ≤ 𝒞.subobjectCompl P :=
  (𝒞.le_subobjectCompl_iff _ P).mpr <| le_bot_iff.mp <|
    (_root_.inf_le_inf_left _ h).trans_eq (subobjectCompl_inf_self 𝒞 Q)

/-- Triple-negation reduction `¬¬¬P = ¬P` for `𝒞.subobjectCompl`. -/
@[simp, grind =]
theorem subobjectCompl_subobjectCompl_subobjectCompl (𝒞 : Classifier C) {X : C} (P : Subobject X) :
    𝒞.subobjectCompl (𝒞.subobjectCompl (𝒞.subobjectCompl P)) = 𝒞.subobjectCompl P :=
  le_antisymm (subobjectCompl_anti 𝒞 (le_subobjectCompl_subobjectCompl 𝒞 P))
    (le_subobjectCompl_subobjectCompl 𝒞 (𝒞.subobjectCompl P))

/-- The Heyting pseudocomplement of `⊥ : Subobject X` is `⊤`. -/
@[simp, grind =]
theorem subobjectCompl_bot (𝒞 : Classifier C) (X : C) : 𝒞.subobjectCompl (⊥ : Subobject X) = ⊤ :=
  eq_top_iff.mpr ((𝒞.le_subobjectCompl_iff ⊤ ⊥).mpr (inf_bot_eq ⊤))

/-- The Heyting pseudocomplement of `⊤ : Subobject X` is `⊥`. -/
@[simp, grind =]
theorem subobjectCompl_top (𝒞 : Classifier C) (X : C) : 𝒞.subobjectCompl (⊤ : Subobject X) = ⊥ :=
  le_bot_iff.mp <| (inf_top_eq (𝒞.subobjectCompl (⊤ : Subobject X))).symm.trans_le
    (subobjectCompl_inf_self 𝒞 ⊤).le

/-- Double pseudocomplement commutes with binary meets `⊓` on `Subobject X`. -/
theorem subobjectCompl_subobjectCompl_inf (𝒞 : Classifier C) {X : C} (P Q : Subobject X) :
    𝒞.subobjectCompl (𝒞.subobjectCompl (P ⊓ Q)) =
      𝒞.subobjectCompl (𝒞.subobjectCompl P) ⊓ 𝒞.subobjectCompl (𝒞.subobjectCompl Q) := by
  refine le_antisymm
    (_root_.le_inf (subobjectCompl_anti 𝒞 (subobjectCompl_anti 𝒞 _root_.inf_le_left))
      (subobjectCompl_anti 𝒞 (subobjectCompl_anti 𝒞 _root_.inf_le_right))) ?_
  rw [𝒞.le_subobjectCompl_iff]
  have h1 : 𝒞.subobjectCompl (P ⊓ Q) ⊓ P ≤ 𝒞.subobjectCompl Q := by
    rw [𝒞.le_subobjectCompl_iff, inf_assoc]; exact subobjectCompl_inf_self 𝒞 (P ⊓ Q)
  have h2 : 𝒞.subobjectCompl (P ⊓ Q) ⊓ 𝒞.subobjectCompl (𝒞.subobjectCompl Q) ≤
      𝒞.subobjectCompl P := by
    rw [𝒞.le_subobjectCompl_iff, inf_right_comm]
    exact le_bot_iff.mp <| (_root_.inf_le_inf_right _ h1).trans_eq
      (inf_subobjectCompl_self 𝒞 (𝒞.subobjectCompl Q))
  exact le_bot_iff.mp <|
    (calc
      (𝒞.subobjectCompl (𝒞.subobjectCompl P) ⊓ 𝒞.subobjectCompl (𝒞.subobjectCompl Q)) ⊓
          𝒞.subobjectCompl (P ⊓ Q)
        = 𝒞.subobjectCompl (𝒞.subobjectCompl P) ⊓
            (𝒞.subobjectCompl (P ⊓ Q) ⊓ 𝒞.subobjectCompl (𝒞.subobjectCompl Q)) := by
          rw [inf_assoc, inf_comm (𝒞.subobjectCompl (𝒞.subobjectCompl Q))]
      _ ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl P) ⊓ 𝒞.subobjectCompl P :=
        _root_.inf_le_inf_left _ h2).trans_eq (subobjectCompl_inf_self 𝒞 (𝒞.subobjectCompl P))

/-- If `Q : Subobject X` is double-negation-closed, then `𝒞.subobjectHimp P Q` is also
double-negation-closed for every `P : Subobject X`. -/
theorem subobjectCompl_subobjectCompl_subobjectHimp_of_closed (𝒞 : Classifier C) {X : C}
    (P : Subobject X) {Q : Subobject X} (hQ : 𝒞.subobjectCompl (𝒞.subobjectCompl Q) = Q) :
    𝒞.subobjectCompl (𝒞.subobjectCompl (𝒞.subobjectHimp P Q)) = 𝒞.subobjectHimp P Q := by
  refine le_antisymm ?_ (le_subobjectCompl_subobjectCompl 𝒞 _)
  rw [𝒞.le_subobjectHimp_iff]
  calc
    𝒞.subobjectCompl (𝒞.subobjectCompl (𝒞.subobjectHimp P Q)) ⊓ P
      ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl (𝒞.subobjectHimp P Q)) ⊓
          𝒞.subobjectCompl (𝒞.subobjectCompl P) :=
        _root_.inf_le_inf_left _ (le_subobjectCompl_subobjectCompl 𝒞 P)
    _ = 𝒞.subobjectCompl (𝒞.subobjectCompl (𝒞.subobjectHimp P Q ⊓ P)) :=
      (subobjectCompl_subobjectCompl_inf 𝒞 _ _).symm
    _ ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl Q) :=
      subobjectCompl_anti 𝒞 (subobjectCompl_anti 𝒞 ((𝒞.le_subobjectHimp_iff _ P Q).mp le_rfl))
    _ = Q := hQ

end Glivenko

section StrictGlivenko
variable [HasInitial C] [HasStrictInitialObjects C]

/-- The double-negation Lawvere–Tierney modality `𝒞.negHom ≫ 𝒞.negHom : 𝒞.Ω ⟶ 𝒞.Ω` in a category
with finite limits, a subobject classifier `𝒞`, an initial object, and strict initial objects. -/
@[expose]
noncomputable def doubleNeg (𝒞 : Classifier C) : LawvereTierneyModality 𝒞 where
  hom := 𝒞.negHom ≫ 𝒞.negHom
  truth_comp := (𝒞.predEquiv 𝒞.Ω₀).injective <| by
    rw [← Category.assoc, 𝒞.predEquiv_negHom_of_strict, 𝒞.predEquiv_negHom_of_strict,
      𝒞.predEquiv_truth, subobjectCompl_top, subobjectCompl_bot]
  idem := (𝒞.predEquiv 𝒞.Ω).injective <| by
    have h4 : (𝒞.negHom ≫ 𝒞.negHom) ≫ 𝒞.negHom ≫ 𝒞.negHom =
        (((𝟙 𝒞.Ω ≫ 𝒞.negHom) ≫ 𝒞.negHom) ≫ 𝒞.negHom) ≫ 𝒞.negHom := by simp
    have h2 : 𝒞.negHom ≫ 𝒞.negHom = (𝟙 𝒞.Ω ≫ 𝒞.negHom) ≫ 𝒞.negHom := by simp
    rw [h4, h2]
    simp only [𝒞.predEquiv_negHom_of_strict, subobjectCompl_subobjectCompl_subobjectCompl]
  conjHom_comp := by
    apply (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective
    have hconj : 𝒞.conjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ 𝒞.conjHom := by simp
    have hmap : Limits.prod.map (𝒞.negHom ≫ 𝒞.negHom) (𝒞.negHom ≫ 𝒞.negHom) ≫ 𝒞.conjHom =
        Limits.prod.lift ((Limits.prod.fst ≫ 𝒞.negHom) ≫ 𝒞.negHom)
          ((Limits.prod.snd ≫ 𝒞.negHom) ≫ 𝒞.negHom) ≫ 𝒞.conjHom := by congr 1; ext <;> simp
    rw [← Category.assoc, 𝒞.predEquiv_negHom_of_strict, 𝒞.predEquiv_negHom_of_strict, hmap,
      Classifier.predEquiv_conjHom, 𝒞.predEquiv_negHom_of_strict, 𝒞.predEquiv_negHom_of_strict,
      𝒞.predEquiv_negHom_of_strict, 𝒞.predEquiv_negHom_of_strict]
    conv_lhs => rw [hconj, Classifier.predEquiv_conjHom]
    exact subobjectCompl_subobjectCompl_inf 𝒞 _ _

/-- Underlying endomorphism of `doubleNeg 𝒞` is `𝒞.negHom ≫ 𝒞.negHom`. -/
@[simp, grind =]
theorem doubleNeg_hom (𝒞 : Classifier C) : (doubleNeg 𝒞).hom = 𝒞.negHom ≫ 𝒞.negHom := rfl

/-- Evaluation of `doubleNeg 𝒞` on a subobject `P : Subobject X` is the double pseudocomplement
`𝒞.subobjectCompl (𝒞.subobjectCompl P)`. -/
@[simp, grind =]
theorem doubleNeg_eval (𝒞 : Classifier C) (X : C) (P : Subobject X) :
    (doubleNeg 𝒞).eval X P = 𝒞.subobjectCompl (𝒞.subobjectCompl P) := by
  rw [eval_def, doubleNeg_hom, ← Category.assoc, 𝒞.predEquiv_negHom_of_strict,
    𝒞.predEquiv_negHom_of_strict, Equiv.apply_symm_apply]

/-- The universal closure operator associated to `doubleNeg 𝒞` acts on every `Subobject X` as the
double Heyting pseudocomplement `P ↦ 𝒞.subobjectCompl (𝒞.subobjectCompl P)`. -/
theorem orderIsoUniversalClosure_doubleNeg_cl_apply (𝒞 : Classifier C)
    (X : C) (P : Subobject X) :
    (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P =
      𝒞.subobjectCompl (𝒞.subobjectCompl P) :=
  doubleNeg_eval 𝒞 X P

/-- Explicit `HeytingAlgebra` structure on double-negation-closed subobjects of `X : C`, defined
without assuming binary coproducts in `C`. -/
@[instance_reducible, expose]
noncomputable def heytingAlgebraDoubleNegClosed (𝒞 : Classifier C) (X : C) :
    HeytingAlgebra {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P} :=
  { PartialOrder.lift Subtype.val Subtype.val_injective with
    sup P Q := ⟨𝒞.subobjectCompl (𝒞.subobjectCompl P.val ⊓ 𝒞.subobjectCompl Q.val), by
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply,
        subobjectCompl_subobjectCompl_subobjectCompl]⟩
    le_sup_left P Q := Subtype.mk_le_mk.mpr <|
      (le_subobjectCompl_subobjectCompl 𝒞 P.val).trans (subobjectCompl_anti 𝒞 _root_.inf_le_left)
    le_sup_right P Q := Subtype.mk_le_mk.mpr <|
      (le_subobjectCompl_subobjectCompl 𝒞 Q.val).trans (subobjectCompl_anti 𝒞 _root_.inf_le_right)
    sup_le P Q R hPR hQR := Subtype.mk_le_mk.mpr <|
      (subobjectCompl_anti 𝒞 (_root_.le_inf (subobjectCompl_anti 𝒞 hPR)
        (subobjectCompl_anti 𝒞 hQR))).trans_eq
        ((orderIsoUniversalClosure_doubleNeg_cl_apply 𝒞 X R.val).symm.trans R.property)
    inf P Q := ⟨P.val ⊓ Q.val, by
      have hP := (orderIsoUniversalClosure_doubleNeg_cl_apply 𝒞 X P.val).symm.trans P.property
      have hQ := (orderIsoUniversalClosure_doubleNeg_cl_apply 𝒞 X Q.val).symm.trans Q.property
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply, subobjectCompl_subobjectCompl_inf, hP, hQ]⟩
    inf_le_left _ _ := Subtype.mk_le_mk.mpr _root_.inf_le_left
    inf_le_right _ _ := Subtype.mk_le_mk.mpr _root_.inf_le_right
    le_inf _ _ _ h1 h2 := Subtype.mk_le_mk.mpr (_root_.le_inf h1 h2)
    top := ⟨⊤, by
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply, subobjectCompl_top, subobjectCompl_bot]⟩
    le_top _ := Subtype.mk_le_mk.mpr le_top
    bot := ⟨⊥, by
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply, subobjectCompl_bot, subobjectCompl_top]⟩
    bot_le _ := Subtype.mk_le_mk.mpr bot_le
    himp P Q := ⟨𝒞.subobjectHimp P.val Q.val, by
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply]
      exact subobjectCompl_subobjectCompl_subobjectHimp_of_closed 𝒞 P.val
        ((orderIsoUniversalClosure_doubleNeg_cl_apply 𝒞 X Q.val).symm.trans Q.property)⟩
    compl P := ⟨𝒞.subobjectCompl P.val, by
      rw [orderIsoUniversalClosure_doubleNeg_cl_apply,
        subobjectCompl_subobjectCompl_subobjectCompl]⟩
    le_himp_iff R P Q := 𝒞.le_subobjectHimp_iff R.val P.val Q.val
    himp_bot _ := rfl }

/-- **Categorical Glivenko Booleanization**: without assuming binary coproducts in `C`, the subtype
of double-negation-closed subobjects of any `X : C` forms a `BooleanAlgebra` with meet `P ⊓ Q`,
join `¬(¬P ⊓ ¬Q)`, implication `𝒞.subobjectHimp P Q`, and complement `𝒞.subobjectCompl P`. -/
@[instance_reducible, expose]
noncomputable def booleanAlgebraDoubleNegClosed (𝒞 : Classifier C) (X : C) :
    BooleanAlgebra {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P} :=
  @BooleanAlgebra.ofRegular _ (heytingAlgebraDoubleNegClosed 𝒞 X) fun P ↦ by
    let _ := heytingAlgebraDoubleNegClosed 𝒞 X
    change (P ⊔ Pᶜ)ᶜᶜ = P ⊔ Pᶜ
    have htop : P ⊔ Pᶜ = ⊤ := Subtype.ext <| top_unique <| by
      change ⊤ ≤ 𝒞.subobjectCompl (𝒞.subobjectCompl P.val ⊓ 𝒞.subobjectCompl
        (𝒞.subobjectCompl P.val))
      rw [inf_subobjectCompl_self, subobjectCompl_bot]
    rw [htop, compl_top, compl_bot]

/-- Underlying subobject of the binary meet in `booleanAlgebraDoubleNegClosed 𝒞 X`. -/
@[simp, grind =]
theorem coe_booleanAlgebraDoubleNegClosed_inf (𝒞 : Classifier C) {X : C}
    (P Q : {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P}) :
    (@Min.min _ (booleanAlgebraDoubleNegClosed 𝒞 X).toMin P Q).val = P.val ⊓ Q.val := rfl

/-- Underlying subobject of the binary join in `booleanAlgebraDoubleNegClosed 𝒞 X`. -/
@[simp, grind =]
theorem coe_booleanAlgebraDoubleNegClosed_sup (𝒞 : Classifier C) {X : C}
    (P Q : {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P}) :
    (@Max.max _ (booleanAlgebraDoubleNegClosed 𝒞 X).toMax P Q).val =
      𝒞.subobjectCompl (𝒞.subobjectCompl P.val ⊓ 𝒞.subobjectCompl Q.val) := rfl

/-- Underlying subobject of the complement in `booleanAlgebraDoubleNegClosed 𝒞 X`. -/
@[simp, grind =]
theorem coe_booleanAlgebraDoubleNegClosed_compl (𝒞 : Classifier C) {X : C}
    (P : {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P}) :
    (@Compl.compl _ (booleanAlgebraDoubleNegClosed 𝒞 X).toCompl P).val =
      𝒞.subobjectCompl P.val := rfl

/-- Underlying subobject of the Heyting implication in `booleanAlgebraDoubleNegClosed 𝒞 X`. -/
@[simp, grind =]
theorem coe_booleanAlgebraDoubleNegClosed_himp (𝒞 : Classifier C) {X : C}
    (P Q : {P : Subobject X // (orderIsoUniversalClosure 𝒞 (doubleNeg 𝒞)).cl X P = P}) :
    (@HImp.himp _ (booleanAlgebraDoubleNegClosed 𝒞 X).toHImp P Q).val =
      𝒞.subobjectHimp P.val Q.val := rfl
end StrictGlivenko
end LawvereTierneyModality
end LawvereTierneyModality
end Subobject

/-! ### 5. Explicit Subobject Classifier of `Type u` and Nontriviality Witnesses -/
namespace Types

/-- Explicit subobject classifier on `Type u` with `Ω₀ = PUnit.{u + 1}`, `Ω = ULift.{u} Prop`,
`truth _ = ULift.up True`, and characteristic map `χ m x = ULift.up (∃ u, m u = x)`. -/
@[simps! Ω₀ Ω truth χ₀ χ, expose]
noncomputable def classifier : Subobject.Classifier (Type u) :=
  Subobject.Classifier.mkOfTerminalΩ₀ PUnit.{u + 1}
    (IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit)
      (fun _ _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl))
    (ULift.{u} Prop) (↾fun _ ↦ ULift.up True)
    (fun {U X} m _ ↦ ↾fun x ↦ ULift.up (∃ u : U, m u = x))
    (fun {U X} m hm ↦ by
      have hinj : Function.Injective m := (mono_iff_injective m).mp hm
      have hex (s : PullbackCone (↾fun x : X ↦ ULift.up (∃ u : U, m u = x))
          (↾fun _ : PUnit.{u + 1} ↦ ULift.up True)) (w : s.pt) : ∃ u : U, m u = s.fst w := by
        have hw : (∃ u : U, m u = s.fst w) = True :=
          congrArg ULift.down (ConcreteCategory.congr_hom s.condition w)
        exact hw.symm ▸ trivial
      refine ⟨⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun u ↦
        congrArg ULift.up (propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨u, rfl⟩⟩)⟩,
        ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ↾fun w ↦ Classical.choose (hex s w))
          (fun s ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun w ↦
            Classical.choose_spec (hex s w))
          (fun _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl)
          (fun s k hk _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun w ↦ hinj <|
            (ConcreteCategory.congr_hom hk w).trans (Classical.choose_spec (hex s w)).symm)⟩⟩)
    (fun {U X} m _ χ' hχ' ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦
      ULift.ext <| propext <| by
        refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
        · let fx : PUnit.{u + 1} ⟶ X := ↾fun _ ↦ x
          let fy : PUnit.{u + 1} ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
          have hcond : fx ≫ χ' = fy ≫ (↾fun _ : PUnit.{u + 1} ↦ ULift.up True) :=
            ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦
              ULift.ext (propext (iff_true_intro hx))
          exact ⟨hχ'.lift fx fy hcond PUnit.unit,
            ConcreteCategory.congr_hom (hχ'.lift_fst fx fy hcond) PUnit.unit⟩
        · subst hu
          have hw : ULift.down (χ' (m u)) = True :=
            congrArg ULift.down (ConcreteCategory.congr_hom hχ'.w u)
          exact hw.symm ▸ trivial)

/-- `Type u` has a subobject classifier, witnessed by `Types.classifier`. -/
instance instHasSubobjectClassifier : HasSubobjectClassifier (Type u) := ⟨⟨classifier⟩⟩

/-- On `Types.classifier`, `⊥ = 𝟙 Ω` is strictly below `⊤ = trueConst Ω`. -/
theorem bot_lt_top_lawvereTierneyModality :
    (⊥ : Subobject.LawvereTierneyModality classifier.{u}) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hhom : (𝟙 (ULift.{u} Prop)) = classifier.{u}.trueConst (ULift.{u} Prop) :=
    congrArg (·.hom) h
  have hf : False = True :=
    congrArg ULift.down (congrFun (congrArg TypeCat.Fun.toFun (congrArg TypeCat.Hom.hom hhom))
      (ULift.up False))
  exact False.elim (hf ▸ trivial)

/-- `Subobject.LawvereTierneyModality Types.classifier` is `[Nontrivial]`. -/
instance instNontrivialLawvereTierneyModality :
    Nontrivial (Subobject.LawvereTierneyModality classifier.{u}) :=
  ⟨⟨⊥, ⊤, bot_lt_top_lawvereTierneyModality.ne⟩⟩

/-- `Subobject.UniversalSubobjectClosure (Type u)` is `[Nontrivial]`. -/
instance instNontrivialUniversalSubobjectClosure :
    Nontrivial (Subobject.UniversalSubobjectClosure (Type u)) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_lt_top_lawvereTierneyModality.{u}.ne <|
    (Subobject.LawvereTierneyModality.orderIsoUniversalClosure classifier.{u}).injective <| by
      rw [map_bot, map_top, h]⟩⟩

/-- Non-tautology witness on `Types.classifier`: the constant-`False` endomorphism of `Ω` is not
the underlying morphism of any Lawvere–Tierney modality. -/
theorem exists_end_not_lawvereTierneyModality :
    ∃ f : classifier.{u}.Ω ⟶ classifier.{u}.Ω,
      ¬ ∃ j : Subobject.LawvereTierneyModality classifier.{u}, j.hom = f := by
  refine ⟨↾fun _ : ULift.{u} Prop ↦ ULift.up False, fun ⟨j, hj⟩ ↦ ?_⟩
  have ht := j.truth_comp
  rw [hj] at ht
  have hf : False = True := congrArg ULift.down (ConcreteCategory.congr_hom ht PUnit.unit)
  exact False.elim (hf ▸ trivial)

/-- In `Type u`, the double-negation Lawvere–Tierney modality on `Types.classifier` collapses to
the identity modality `⊥`. -/
@[simp, grind =]
theorem doubleNeg_classifier_eq_bot :
    Subobject.LawvereTierneyModality.doubleNeg classifier.{u} = ⊥ := by
  rw [← (Subobject.LawvereTierneyModality.orderIsoUniversalClosure classifier.{u}).apply_eq_iff_eq]
  apply Subobject.UniversalSubobjectClosure.ext; intro X P
  rw [Subobject.LawvereTierneyModality.orderIsoUniversalClosure_doubleNeg_cl_apply,
    map_bot, Subobject.UniversalSubobjectClosure.bot_cl_apply]
  let e : Subobject X ≃o Set X := Types.subobjectEquivSet X
  apply e.injective
  have hc : ∀ Q : Subobject X, e (classifier.{u}.subobjectCompl Q) = (e Q)ᶜ := fun Q ↦ by
    refine eq_of_forall_le_iff fun S ↦ ?_
    obtain ⟨R, rfl⟩ := e.surjective S
    have hrel : (e R ≤ e (classifier.{u}.subobjectCompl Q)) ↔
        R ≤ classifier.{u}.subobjectCompl Q := e.map_rel_iff
    rw [hrel, classifier.{u}.le_subobjectCompl_iff, le_compl_iff_disjoint_right,
      disjoint_iff_inf_le, le_bot_iff, ← e.map_bot, ← e.map_inf, e.apply_eq_iff_eq]
  rw [hc, hc, compl_compl]
end Types
end CategoryTheory
