module

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos

import Mathlib.CategoryTheory.Extensive

/-!
# Exactness of Elementary Topoi: Initial Objects, Subobject Joins, and Binary Coproducts

This module establishes the foundational impredicative exactness and finite-coproduct constructions
in any Lawvere–Tierney elementary topos `C` (`[IsElementaryTopos C]`) under standard Lean axioms,
without assuming external colimit or descent axioms.

## Main declarations

- `CategoryTheory.Subobject.pullback_forall_prod_fst`: universal Beck–Chevalley commutation of
  subobject pullback with universal quantification along a binary product projection.
- `CategoryTheory.Subobject.forall_prod_fst_factors_iff`: generalized-element Kripke–Joyal
  characterization of universal quantification along `Limits.prod.fst`.
- `CategoryTheory.hasInitial_of_isElementaryTopos`: existence of an initial object in any
  elementary topos.
- `CategoryTheory.hasStrictInitialObjects_of_isElementaryTopos`: strictness of initial objects in
  any elementary topos.
- `CategoryTheory.Subobject.toposSup`, `CategoryTheory.Subobject.le_toposSup_left`,
  `CategoryTheory.Subobject.le_toposSup_right`, `CategoryTheory.Subobject.toposSup_le`,
  `CategoryTheory.Subobject.pullback_toposSup`: impredicative binary joins of subobjects and their
  stability under pullback.
- `CategoryTheory.hasBinaryCoproducts_of_isElementaryTopos`: existence of binary coproducts in any
  elementary topos via disjoint singleton graphs and functional-relation descent.

## Source correspondence

- `CategoryTheory.Subobject.pullback_forall_prod_fst`,
  `CategoryTheory.Subobject.forall_prod_fst_factors_iff`
- `CategoryTheory.hasInitial_of_isElementaryTopos`,
  `CategoryTheory.hasStrictInitialObjects_of_isElementaryTopos`
-:
  `CategoryTheory.Subobject.toposSup`, `CategoryTheory.Subobject.le_toposSup_left`,
  `CategoryTheory.Subobject.le_toposSup_right`, `CategoryTheory.Subobject.toposSup_le`,
  `CategoryTheory.Subobject.pullback_toposSup`
- `CategoryTheory.hasBinaryCoproducts_of_isElementaryTopos`

## References

* Davide Castelnovo, Marino Miculan, *On The Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive
  Categories*, arXiv:2401.12638 (2024) (source licensed under CC BY 4.0).
-/

public section

universe w v u

namespace CategoryTheory

open Category Limits

/-! ### 1. Product-Projection Universal Beck–Chevalley & Kripke–Joyal Helpers -/

namespace Subobject

section ProductBeckChevalley

variable {C : Type u} [Category.{v} C]

private lemma mk_le_of_factors {X A : C} {m : A ⟶ X} [Mono m] {S : Subobject X}
    (h : S.Factors m) : Subobject.mk m ≤ S := by
  rw [← Subobject.mk_arrow S]
  exact Subobject.mk_le_mk_of_comm (S.factorThru m h) (S.factorThru_arrow m h)

private lemma eq_top_iff_factors_id {X : C} (S : Subobject X) :
    S = ⊤ ↔ S.Factors (𝟙 X) := by
  refine ⟨fun h ↦ h ▸ Subobject.top_factors (𝟙 X), fun h ↦ ?_⟩
  rw [← top_le_iff, Subobject.top_eq_id]
  exact mk_le_of_factors h

private lemma le_iff_forall_factors {X : C} (S₁ S₂ : Subobject X) :
    S₁ ≤ S₂ ↔ ∀ {W : C} (h : W ⟶ X), S₁.Factors h → S₂.Factors h :=
  ⟨fun hle _ _ h ↦ Subobject.factors_of_le _ hle h,
    fun H ↦ Subobject.le_of_comm (S₂.factorThru S₁.arrow (H S₁.arrow (Subobject.factors_self S₁)))
      (S₂.factorThru_arrow S₁.arrow _)⟩

private lemma eq_top_iff_forall_factors {X : C} (S : Subobject X) :
    S = ⊤ ↔ ∀ {W : C} (h : W ⟶ X), S.Factors h :=
  ⟨fun h _ _ ↦ h ▸ Subobject.top_factors _,
    fun H ↦ (eq_top_iff_factors_id S).mpr (H (𝟙 X))⟩

variable [HasFiniteLimits C]

private lemma pullback_eq_top_iff_factors {W X : C} (S : Subobject X) (h : W ⟶ X) :
    (Subobject.pullback h).obj S = ⊤ ↔ S.Factors h := by
  rw [eq_top_iff_factors_id, Limits.pullback_factors_iff, Category.id_comp]

private lemma subobjectHimp_factors_iff (𝒞 : Classifier C) {X W : C}
    (P Q : Subobject X) (h : W ⟶ X) :
    (𝒞.subobjectHimp P Q).Factors h ↔
      ∀ {W' : C} (k : W' ⟶ W), P.Factors (k ≫ h) → Q.Factors (k ≫ h) := by
  rw [← pullback_eq_top_iff_factors]
  have h1 : (Subobject.pullback h).obj (𝒞.subobjectHimp P Q) = ⊤ ↔
      (Subobject.pullback h).obj P ≤ (Subobject.pullback h).obj Q := by
    rw [𝒞.pullback_subobjectHimp, ← top_le_iff, 𝒞.le_subobjectHimp_iff, top_inf_eq]
  rw [h1, le_iff_forall_factors]
  simp only [Limits.pullback_factors_iff]

private lemma prod_braiding_comp_braiding (A B : C) :
    (Limits.prod.braiding A B).hom ≫ (Limits.prod.braiding B A).hom = 𝟙 (Limits.prod A B) := by
  apply Limits.prod.hom_ext <;> simp

private lemma isPullback_prod_map_fst {A B : C} (X : C) (f : A ⟶ B) :
    IsPullback (Limits.prod.map f (𝟙 X)) Limits.prod.fst Limits.prod.fst f := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun c ↦ Limits.prod.lift c.snd (c.fst ≫ Limits.prod.snd))
    (fun c ↦ by apply Limits.prod.hom_ext <;> simp [c.condition])
    (fun c ↦ by simp)
    (fun c m hm1 hm2 ↦ by
      apply Limits.prod.hom_ext
      · simp [hm2]
      · simpa using hm1 =≫ Limits.prod.snd)

private lemma pullback_prod_fst_mk {A B : C} (X : C) (m : A ⟶ B) [Mono m] :
    (Subobject.pullback (Limits.prod.fst : Limits.prod B X ⟶ B)).obj (Subobject.mk m) =
      Subobject.mk (Limits.prod.map m (𝟙 X)) :=
  Subobject.pullback_obj_mk (isPullback_prod_map_fst X m).flip

private lemma pullback_braiding_eq_mk {A B : C} (S : Subobject (Limits.prod B A)) :
    (Subobject.pullback (Limits.prod.braiding A B).hom).obj S =
      Subobject.mk (S.arrow ≫ (Limits.prod.braiding B A).hom) := by
  conv_lhs => rw [← Subobject.mk_arrow S]
  have hsq : IsPullback (S.arrow ≫ (Limits.prod.braiding B A).hom) (𝟙 (S : C))
      (Limits.prod.braiding A B).hom S.arrow :=
    IsPullback.of_vert_isIso ⟨by apply Limits.prod.hom_ext <;> simp⟩
  exact Subobject.pullback_obj_mk hsq.flip

private lemma relEquiv_braiding_pullback {V B X : C} (P : PowerObject X)
    (S : Subobject (Limits.prod B X)) (v : V ⟶ B) :
    (Subobject.pullback (Limits.prod.map (𝟙 X) v)).obj
        (P.relEquiv B (P.transpose (S.arrow ≫ (Limits.prod.braiding B X).hom))) =
      (Subobject.pullback (Limits.prod.braiding X V).hom).obj
        ((Subobject.pullback (Limits.prod.map v (𝟙 X))).obj S) := by
  rw [P.relEquiv_transpose, ← pullback_braiding_eq_mk, ← Subobject.pullback_comp,
    ← Subobject.pullback_comp]
  congr 2
  apply Limits.prod.hom_ext <;> simp

variable [HasPowerObjects C]

private lemma forall_prod_fst_eq_equalizer {B X : C} (S : Subobject (Limits.prod B X)) :
    (Subobject.forall (Limits.prod.fst : Limits.prod B X ⟶ B)).obj S =
      let P : PowerObject X := PowerObject.of X
      let topPX : ⊤_ C ⟶ P.obj := P.transpose (𝟙 (Limits.prod X (⊤_ C)))
      let s : B ⟶ P.obj := P.transpose (S.arrow ≫ (Limits.prod.braiding B X).hom)
      equalizerSubobject s (terminal.from B ≫ topPX) := by
  let P : PowerObject X := PowerObject.of X
  let topPX : ⊤_ C ⟶ P.obj := P.transpose (𝟙 (Limits.prod X (⊤_ C)))
  let s : B ⟶ P.obj := P.transpose (S.arrow ≫ (Limits.prod.braiding B X).hom)
  refine eq_of_forall_le_iff fun T ↦ ?_
  rw [← (Subobject.pullbackForallAdj (Limits.prod.fst : Limits.prod B X ⟶ B)).gc T S]
  have hT_eq : (Subobject.pullback (Limits.prod.fst : Limits.prod B X ⟶ B)).obj T ≤ S ↔
      T.arrow ≫ s = T.arrow ≫ (terminal.from B ≫ topPX) := by
    rw [← (P.relEquiv (T : C)).apply_eq_iff_eq, P.relEquiv_comp, ← Category.assoc,
      Subsingleton.elim (T.arrow ≫ terminal.from B) (terminal.from (T : C)),
      P.relEquiv_comp]
    have hcomp_top : (Subobject.pullback (Limits.prod.map (𝟙 X) (terminal.from (T : C)))).obj
        (P.relEquiv (⊤_ C) topPX) = ⊤ := by
      rw [P.relEquiv_transpose, ← Subobject.top_eq_id, Subobject.pullback_top]
    rw [hcomp_top, relEquiv_braiding_pullback P S T.arrow]
    have hiso_top : (Subobject.pullback (Limits.prod.braiding X (T : C)).hom).obj
        ((Subobject.pullback (Limits.prod.map T.arrow (𝟙 X))).obj S) = ⊤ ↔
        (Subobject.pullback (Limits.prod.map T.arrow (𝟙 X))).obj S = ⊤ := by
      constructor
      · intro h
        have := congrArg (Subobject.pullback (Limits.prod.braiding (T : C) X).hom).obj h
        rw [← Subobject.pullback_comp, prod_braiding_comp_braiding, Subobject.pullback_id,
          Subobject.pullback_top] at this
        exact this
      · intro h
        rw [h, Subobject.pullback_top]
    rw [hiso_top, pullback_eq_top_iff_factors]
    conv_lhs => rw [← Subobject.mk_arrow T, pullback_prod_fst_mk]
    exact ⟨fun h ↦ Subobject.factors_of_le _ h (Subobject.mk_factors_self _),
      fun h ↦ mk_le_of_factors h⟩
  rw [hT_eq]
  change _ ↔ T ≤ equalizerSubobject s (terminal.from B ≫ topPX)
  rw [← Limits.equalizerSubobject_factors_iff s (terminal.from B ≫ topPX) T.arrow]
  exact ⟨fun h ↦ Subobject.le_of_comm (Subobject.factorThru _ T.arrow h)
      (Subobject.factorThru_arrow _ _ _),
    fun h ↦ Subobject.factors_of_le _ h (Subobject.factors_self T)⟩

/-- **Product-Projection Universal Beck–Chevalley**: in any category with finite limits and power
objects, subobject pullback along `v : V ⟶ B` commutes with universal quantification along the
product projection `Limits.prod.fst : B ⨯ X ⟶ B`. -/
theorem pullback_forall_prod_fst [HasUniversalSubobject C] {B V X : C} (v : V ⟶ B)
    (S : Subobject (Limits.prod B X)) :
    (Subobject.pullback v).obj ((Subobject.forall (Limits.prod.fst : Limits.prod B X ⟶ B)).obj S) =
      (Subobject.forall (Limits.prod.fst : Limits.prod V X ⟶ V)).obj
        ((Subobject.pullback (Limits.prod.map v (𝟙 X))).obj S) := by
  rw [forall_prod_fst_eq_equalizer S, forall_prod_fst_eq_equalizer, Limits.pullback_equalizer]
  congr 1
  · apply ((PowerObject.of X).relEquiv V).injective
    rw [(PowerObject.of X).relEquiv_comp, relEquiv_braiding_pullback,
      (PowerObject.of X).relEquiv_transpose, pullback_braiding_eq_mk]
  · rw [← Category.assoc, Subsingleton.elim (v ≫ terminal.from B) (terminal.from V)]

/-- Generalized-element Kripke–Joyal criterion for universal quantification along a product
projection: `v : V ⟶ B` factors through `(Subobject.forall Limits.prod.fst).obj S` if and only
if `Limits.prod.lift (u ≫ v) x` factors through `S` for all `u : W ⟶ V` and `x : W ⟶ X`. -/
theorem forall_prod_fst_factors_iff [HasUniversalSubobject C] {B V X : C}
    (S : Subobject (Limits.prod B X)) (v : V ⟶ B) :
    ((Subobject.forall (Limits.prod.fst : Limits.prod B X ⟶ B)).obj S).Factors v ↔
      ∀ {W : C} (u : W ⟶ V) (x : W ⟶ X), S.Factors (Limits.prod.lift (u ≫ v) x) := by
  rw [← pullback_eq_top_iff_factors, pullback_forall_prod_fst]
  have htop : (Subobject.forall (Limits.prod.fst : Limits.prod V X ⟶ V)).obj
        ((Subobject.pullback (Limits.prod.map v (𝟙 X))).obj S) = ⊤ ↔
      (Subobject.pullback (Limits.prod.map v (𝟙 X))).obj S = ⊤ := by
    rw [← top_le_iff, ← (Subobject.pullbackForallAdj (Limits.prod.fst : Limits.prod V X ⟶ V)).gc,
      Subobject.pullback_top, top_le_iff]
  rw [htop, eq_top_iff_forall_factors]
  refine ⟨fun H W u x ↦ ?_, fun H W h ↦ ?_⟩
  · have hh := H (Limits.prod.lift u x)
    rw [Limits.pullback_factors_iff] at hh
    convert hh using 1
    apply Limits.prod.hom_ext <;> simp
  · rw [Limits.pullback_factors_iff]
    convert H (h ≫ Limits.prod.fst) (h ≫ Limits.prod.snd) using 1
    apply Limits.prod.hom_ext <;> simp

end ProductBeckChevalley

end Subobject

/-! ### 2. Strict Initial Objects and Impredicative Subobject Joins -/

section InitialAndSup

private noncomputable def elemClassifier (C : Type u) [Category.{v} C] [HasSubobjectClassifier C] :
    Subobject.Classifier C :=
  HasSubobjectClassifier.exists_classifier.some

private noncomputable def toposInitialSubobj (C : Type u) [Category.{v} C] [IsElementaryTopos C] :
    Subobject (⊤_ C) :=
  let 𝒞 := elemClassifier C
  (Subobject.forall (terminal.from 𝒞.Ω)).obj (Subobject.mk 𝒞.truth)

variable {C : Type u} [Category.{v} C] [IsElementaryTopos C]

private lemma pullback_toposInitialSubobj_le {X : C} (S : Subobject X) :
    (Subobject.pullback (terminal.from X)).obj (toposInitialSubobj C) ≤ S := by
  let 𝒞 := elemClassifier C
  have hgc : (Subobject.pullback (terminal.from 𝒞.Ω)).obj (toposInitialSubobj C) ≤
      Subobject.mk 𝒞.truth :=
    ((Subobject.pullbackForallAdj (terminal.from 𝒞.Ω)).gc _ _).mpr le_rfl
  have hpb := (Subobject.pullback (𝒞.χ S.arrow)).monotone hgc
  rw [← Subobject.pullback_comp, Subsingleton.elim (𝒞.χ S.arrow ≫ terminal.from 𝒞.Ω)
    (terminal.from X), 𝒞.pullback_χ_obj_mk_truth, Subobject.mk_arrow] at hpb
  exact hpb

private lemma subsingleton_hom_of_hom_toposInitial {W : C}
    (h : W ⟶ (toposInitialSubobj C : C)) (B : C) : Subsingleton (W ⟶ B) := by
  refine ⟨fun f g ↦ ?_⟩
  have hle : (Subobject.pullback (terminal.from W)).obj (toposInitialSubobj C) ≤
      equalizerSubobject f g := pullback_toposInitialSubobj_le _
  have htop : (Subobject.pullback (terminal.from W)).obj (toposInitialSubobj C) = ⊤ := by
    rw [Subobject.pullback_eq_top_iff_factors, Subobject.factors_iff]
    exact ⟨h, Subsingleton.elim _ _⟩
  rw [htop, top_le_iff] at hle
  have hfac : (equalizerSubobject f g).Factors (𝟙 W) := hle ▸ Subobject.top_factors (𝟙 W)
  rw [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac
  exact hfac

private noncomputable def isInitialToposInitialSubobj :
    IsInitial (toposInitialSubobj C : C) := by
  let I : C := (toposInitialSubobj C : C)
  have hhom : ∀ Y : C, Nonempty (I ⟶ Y) := fun Y ↦ by
    let p : Limits.prod I Y ⟶ I := Limits.prod.fst
    have _ : Mono p := ⟨fun {W} u v _ ↦
      @Subsingleton.elim _ (subsingleton_hom_of_hom_toposInitial (u ≫ p) (Limits.prod I Y)) u v⟩
    have _ : Epi p := ⟨fun {Z} f g _ ↦
      @Subsingleton.elim _ (subsingleton_hom_of_hom_toposInitial (𝟙 I) Z) f g⟩
    have _ : IsIso p := isIso_of_mono_of_epi p
    exact ⟨inv p ≫ Limits.prod.snd⟩
  exact IsInitial.ofUniqueHom (fun Y ↦ (hhom Y).some)
    (fun Y m ↦ @Subsingleton.elim _ (subsingleton_hom_of_hom_toposInitial (𝟙 I) Y) m _)

/-- Every elementary topos `C` admits an initial object (`HasInitial C`). -/
theorem hasInitial_of_isElementaryTopos : HasInitial C :=
  (isInitialToposInitialSubobj (C := C)).hasInitial

/-- Every elementary topos `C` has strict initial objects (`HasStrictInitialObjects C`). -/
theorem hasStrictInitialObjects_of_isElementaryTopos : HasStrictInitialObjects C := by
  have _ : HasInitial C := hasInitial_of_isElementaryTopos
  refine hasStrictInitialObjects_of_initial_is_strict fun {A} f ↦ ?_
  let hI : IsInitial (toposInitialSubobj C : C) := isInitialToposInitialSubobj
  let fI : A ⟶ (toposInitialSubobj C : C) := f ≫ initialIsInitial.to (toposInitialSubobj C : C)
  have _ : Subsingleton (A ⟶ A) := subsingleton_hom_of_hom_toposInitial fI A
  exact ⟨⟨initial.to A, Subsingleton.elim _ _, initial.hom_ext _ _⟩⟩

namespace Subobject

/-- Impredicative binary join `toposSup S₁ S₂` of subobjects `S₁, S₂ : Subobject X` in an
elementary topos `C`, constructed via universal quantification along `X ⨯ Ω ⟶ X` and internal
Heyting implication. -/
noncomputable def toposSup {X : C} (S₁ S₂ : Subobject X) : Subobject X :=
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let π₁ : Limits.prod X 𝒞.Ω ⟶ X := Limits.prod.fst
  let π₂ : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω := Limits.prod.snd
  let T : Subobject (Limits.prod X 𝒞.Ω) := (Subobject.pullback π₂).obj 𝒞.truth_as_subobject
  (Subobject.forall π₁).obj
    (𝒞.subobjectHimp (𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₁) T ⊓
      𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₂) T) T)

/-- Definitional unfolding of `Subobject.toposSup`. -/
lemma toposSup_def {X : C} (S₁ S₂ : Subobject X) :
    toposSup S₁ S₂ =
      let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
      let π₁ : Limits.prod X 𝒞.Ω ⟶ X := Limits.prod.fst
      let π₂ : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω := Limits.prod.snd
      let T : Subobject (Limits.prod X 𝒞.Ω) := (Subobject.pullback π₂).obj 𝒞.truth_as_subobject
      (Subobject.forall π₁).obj
        (𝒞.subobjectHimp (𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₁) T ⊓
          𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₂) T) T) := by rfl

/-- Left inclusion `S₁ ≤ toposSup S₁ S₂`. -/
theorem le_toposSup_left {X : C} (S₁ S₂ : Subobject X) : S₁ ≤ toposSup S₁ S₂ := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let π₁ : Limits.prod X 𝒞.Ω ⟶ X := Limits.prod.fst
  let π₂ : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω := Limits.prod.snd
  let T : Subobject (Limits.prod X 𝒞.Ω) := (Subobject.pullback π₂).obj 𝒞.truth_as_subobject
  rw [toposSup_def, ← (Subobject.pullbackForallAdj π₁).gc, 𝒞.le_subobjectHimp_iff]
  refine le_trans (inf_le_inf_left _ _root_.inf_le_left) ?_
  rw [inf_comm]
  exact (𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl

/-- Right inclusion `S₂ ≤ toposSup S₁ S₂`. -/
theorem le_toposSup_right {X : C} (S₁ S₂ : Subobject X) : S₂ ≤ toposSup S₁ S₂ := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let π₁ : Limits.prod X 𝒞.Ω ⟶ X := Limits.prod.fst
  let π₂ : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω := Limits.prod.snd
  let T : Subobject (Limits.prod X 𝒞.Ω) := (Subobject.pullback π₂).obj 𝒞.truth_as_subobject
  rw [toposSup_def, ← (Subobject.pullbackForallAdj π₁).gc, 𝒞.le_subobjectHimp_iff]
  refine le_trans (inf_le_inf_left _ _root_.inf_le_right) ?_
  rw [inf_comm]
  exact (𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl

/-- Least-upper-bound property `S₁ ≤ D → S₂ ≤ D → toposSup S₁ S₂ ≤ D`. -/
theorem toposSup_le {X : C} {S₁ S₂ D : Subobject X} (h₁ : S₁ ≤ D) (h₂ : S₂ ≤ D) :
    toposSup S₁ S₂ ≤ D := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let π₁ : Limits.prod X 𝒞.Ω ⟶ X := Limits.prod.fst
  let π₂ : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω := Limits.prod.snd
  let T : Subobject (Limits.prod X 𝒞.Ω) := (Subobject.pullback π₂).obj 𝒞.truth_as_subobject
  have hcounit : (Subobject.pullback π₁).obj (toposSup S₁ S₂) ≤
      𝒞.subobjectHimp (𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₁) T ⊓
        𝒞.subobjectHimp ((Subobject.pullback π₁).obj S₂) T) T :=
    ((Subobject.pullbackForallAdj π₁).gc (toposSup S₁ S₂) _).mpr le_rfl
  let g : X ⟶ Limits.prod X 𝒞.Ω := graphHom (𝒞.χ D.arrow)
  have hpb := (Subobject.pullback g).monotone hcounit
  have hg1 : g ≫ π₁ = 𝟙 X := graphHom_fst _
  have hg2 : g ≫ π₂ = 𝒞.χ D.arrow := graphHom_snd _
  have hgT : (Subobject.pullback (g ≫ π₂)).obj 𝒞.truth_as_subobject = D := by
    rw [hg2, ← 𝒞.predEquiv_apply, 𝒞.predEquiv_χ, Subobject.mk_arrow]
  have hD1 : 𝒞.subobjectHimp S₁ D = ⊤ := top_le_iff.mp ((𝒞.le_subobjectHimp_iff ⊤ S₁ D).mpr
    (le_trans _root_.inf_le_right h₁))
  have hD2 : 𝒞.subobjectHimp S₂ D = ⊤ := top_le_iff.mp ((𝒞.le_subobjectHimp_iff ⊤ S₂ D).mpr
    (le_trans _root_.inf_le_right h₂))
  dsimp [T] at hpb
  rw [𝒞.pullback_subobjectHimp, Subobject.inf_pullback,
    𝒞.pullback_subobjectHimp, 𝒞.pullback_subobjectHimp] at hpb
  simp_rw [← Subobject.pullback_comp, hg1, Subobject.pullback_id, hgT, hD1, hD2, top_inf_eq] at hpb
  exact le_trans hpb
    (le_trans (_root_.le_inf le_rfl le_top) ((𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl))

/-- Pullback preservation of impredicative subobject joins `toposSup`. -/
theorem pullback_toposSup {W X : C} (f : W ⟶ X) (S₁ S₂ : Subobject X) :
    (Subobject.pullback f).obj (toposSup S₁ S₂) =
      toposSup ((Subobject.pullback f).obj S₁) ((Subobject.pullback f).obj S₂) := by
  let 𝒞 := HasSubobjectClassifier.exists_classifier (C := C).some
  rw [toposSup_def, pullback_forall_prod_fst, toposSup_def]
  congr 1
  change (Subobject.pullback (Limits.prod.map f (𝟙 𝒞.Ω))).obj
      (𝒞.subobjectHimp
        (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj S₁)
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
        𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj S₂)
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
        ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)) =
      𝒞.subobjectHimp
        (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj ((Subobject.pullback f).obj S₁))
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
        𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj ((Subobject.pullback f).obj S₂))
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
        ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)
  rw [𝒞.pullback_subobjectHimp, Subobject.inf_pullback,
    𝒞.pullback_subobjectHimp, 𝒞.pullback_subobjectHimp]
  simp_rw [← Subobject.pullback_comp]
  have hf1 : Limits.prod.map f (𝟙 𝒞.Ω) ≫
      (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X) = Limits.prod.fst ≫ f := by simp
  have hf2 : Limits.prod.map f (𝟙 𝒞.Ω) ≫
      (Limits.prod.snd : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω) = Limits.prod.snd := by simp
  rw [hf1, hf2]

end Subobject

end InitialAndSup

/-! ### 3. Binary Coproducts, Coequalizers, and Finite Cocompleteness -/

section BinaryCoproductsAndCoequalizers

variable {C : Type u} [Category.{v} C]

private lemma subobject_factors_iff {Z W : C} (P : Subobject Z) (f : W ⟶ Z) :
    P.Factors f ↔ ∃ k : W ⟶ (P : C), k ≫ P.arrow = f :=
  ⟨fun h ↦ ⟨P.factorThru f h, P.factorThru_arrow f h⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ Subobject.factors_of_le _ le_rfl (Subobject.factors_comp_arrow k)⟩

private lemma mk_factors_iff_exists {Z W : C} (m : W ⟶ Z) [Mono m] {V : C} (f : V ⟶ Z) :
    (Subobject.mk m).Factors f ↔ ∃ k : V ⟶ W, k ≫ m = f :=
  ⟨fun h ↦ ⟨(Subobject.mk m).factorThru f h ≫ (Subobject.underlyingIso m).hom, by
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]⟩,
   fun ⟨k, hk⟩ ↦ by
      obtain ⟨u, hu⟩ := (subobject_factors_iff _ _).mp (Subobject.mk_factors_self m)
      exact (subobject_factors_iff _ _).mpr ⟨k ≫ u, by rw [Category.assoc, hu, hk]⟩⟩

private lemma isPullback_initial_to [HasInitial C] [HasStrictInitialObjects C]
    {X Y : C} (f : X ⟶ Y) :
    IsPullback (initial.to X) (𝟙 (⊥_ C)) f (initial.to Y) := by
  refine IsPullback.of_isLimit' ⟨initial.hom_ext _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c ↦ c.snd)
    (fun c ↦ by
      have _ : IsIso c.snd := initialIsInitial.isIso_to c.snd
      exact (initialIsInitial.ofIso (asIso c.snd).symm).hom_ext _ _)
    (fun _ ↦ Category.comp_id _)
    (fun _ _ _ hm2 ↦ by simpa using hm2)

variable [IsElementaryTopos C]

private lemma isIso_fst_of_functional_graph
    {A B : C} (Γ : Subobject (Limits.prod A B))
    (hmono : ∀ {W : C} (a : W ⟶ A) (b₁ b₂ : W ⟶ B),
      Γ.Factors (Limits.prod.lift a b₁) → Γ.Factors (Limits.prod.lift a b₂) → b₁ = b₂)
    (hepi : Epi (Γ.arrow ≫ Limits.prod.fst)) :
    ∃! h : A ⟶ B, ∀ {W : C} (a : W ⟶ A) (b : W ⟶ B),
      Γ.Factors (Limits.prod.lift a b) ↔ a ≫ h = b := by
  let p : (Γ : C) ⟶ A := Γ.arrow ≫ Limits.prod.fst
  have hp_mono : Mono p := ⟨fun {W} u v huv ↦ by
    have hb : u ≫ (Γ.arrow ≫ Limits.prod.snd) = v ≫ (Γ.arrow ≫ Limits.prod.snd) := by
      refine hmono (u ≫ p) (u ≫ Γ.arrow ≫ Limits.prod.snd) (v ≫ Γ.arrow ≫ Limits.prod.snd)
        ((subobject_factors_iff _ _).mpr ⟨u, by apply Limits.prod.hom_ext <;> simp [p]⟩)
        ((subobject_factors_iff _ _).mpr ⟨v, by apply Limits.prod.hom_ext <;> simp [p, huv]⟩)
    refine (cancel_mono Γ.arrow).mp ?_
    apply Limits.prod.hom_ext
    · simpa [p, Category.assoc] using huv
    · simpa [Category.assoc] using hb⟩
  have _ : Mono p := hp_mono
  have _ : IsIso p := isIso_of_mono_of_epi p
  let h : A ⟶ B := inv p ≫ Γ.arrow ≫ Limits.prod.snd
  refine ⟨h, fun {W} a b ↦ ⟨fun hab ↦ ?_, fun heq ↦ ?_⟩, fun h' hh' ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (subobject_factors_iff _ _).mp hab
    have hkp : k ≫ p = a := by dsimp [p]; rw [← Category.assoc, hk, Limits.prod.lift_fst]
    have hks : k ≫ Γ.arrow ≫ Limits.prod.snd = b := by
      rw [← Category.assoc, hk, Limits.prod.lift_snd]
    rw [← hkp]; dsimp [h]; rw [Category.assoc, IsIso.hom_inv_id_assoc, hks]
  · refine (subobject_factors_iff _ _).mpr ⟨a ≫ inv p, ?_⟩
    apply Limits.prod.hom_ext
    · simp [p]
    · simp [h, heq]
  · have h_rel : Γ.Factors (Limits.prod.lift (Γ.arrow ≫ Limits.prod.fst)
        (Γ.arrow ≫ Limits.prod.snd)) :=
      (subobject_factors_iff _ _).mpr ⟨𝟙 (Γ : C), by apply Limits.prod.hom_ext <;> simp⟩
    have hh_eq := (hh' (Γ.arrow ≫ Limits.prod.fst) (Γ.arrow ≫ Limits.prod.snd)).mp h_rel
    exact (cancel_epi p).mp (hh_eq.trans (by simp [h, p]))

/-- Direct construction of binary coproducts `HasBinaryCoproducts C` in an elementary topos `C`.
The coproduct `X ⨿ Y` is realized as `Subobject.toposSup (Subobject.mk i₁) (Subobject.mk i₂)`
inside `P(X).obj ⨯ P(Y).obj` for `i₁ = ⟨singleton_X, !_X ≫ ∅_Y⟩` and
`i₂ = ⟨!_Y ≫ ∅_X, singleton_Y⟩`, with unique desc `U ⟶ Z` constructed via its functional graph
inside `(U : C) ⨯ Z`. -/
theorem hasBinaryCoproducts_of_isElementaryTopos : HasBinaryCoproducts C := by
  have _ : HasInitial C := hasInitial_of_isElementaryTopos
  have _ : HasStrictInitialObjects C := hasStrictInitialObjects_of_isElementaryTopos
  refine ⟨fun F ↦ ?_⟩
  let X : C := F.obj ⟨WalkingPair.left⟩
  let Y : C := F.obj ⟨WalkingPair.right⟩
  let PX : PowerObject X := PowerObject.of X
  let PY : PowerObject Y := PowerObject.of Y
  let empX : ⊤_ C ⟶ PX.obj := PX.transpose (initial.to (Limits.prod X (⊤_ C)))
  let empY : ⊤_ C ⟶ PY.obj := PY.transpose (initial.to (Limits.prod Y (⊤_ C)))
  let PXY : C := Limits.prod PX.obj PY.obj
  let i₁ : X ⟶ PXY := Limits.prod.lift PX.singleton (terminal.from X ≫ empY)
  let i₂ : Y ⟶ PXY := Limits.prod.lift (terminal.from Y ≫ empX) PY.singleton
  have _ : Mono i₁ := mono_of_mono_fac (Limits.prod.lift_fst PX.singleton (terminal.from X ≫ empY))
  have _ : Mono i₂ := mono_of_mono_fac (Limits.prod.lift_snd (terminal.from Y ≫ empX) PY.singleton)
  let S₁ : Subobject PXY := Subobject.mk i₁
  let S₂ : Subobject PXY := Subobject.mk i₂
  let U : Subobject PXY := Subobject.toposSup S₁ S₂
  let inl : X ⟶ (U : C) :=
    U.factorThru i₁ (Subobject.factors_of_le _ (Subobject.le_toposSup_left S₁ S₂)
      (Subobject.mk_factors_self i₁))
  let inr : Y ⟶ (U : C) :=
    U.factorThru i₂ (Subobject.factors_of_le _ (Subobject.le_toposSup_right S₁ S₂)
      (Subobject.mk_factors_self i₂))
  have hinl : inl ≫ U.arrow = i₁ := U.factorThru_arrow _ _
  have hinr : inr ≫ U.arrow = i₂ := U.factorThru_arrow _ _
  have _ : Mono inl := mono_of_mono_fac hinl
  have _ : Mono inr := mono_of_mono_fac hinr
  have hS₁_inl :
      ∀ {W : C} (a : W ⟶ (U : C)), S₁.Factors (a ≫ U.arrow) ↔ ∃ x : W ⟶ X, x ≫ inl = a :=
    fun {W} a ↦ ⟨fun h ↦ by
        obtain ⟨x, hx⟩ := (mk_factors_iff_exists _ _).mp h
        exact ⟨x, (cancel_mono U.arrow).mp (by simpa [Category.assoc, hinl] using hx)⟩,
      fun ⟨x, hx⟩ ↦ (mk_factors_iff_exists _ _).mpr
        ⟨x, by simpa [Category.assoc, hinl] using hx =≫ U.arrow⟩⟩
  have hS₂_inr :
      ∀ {W : C} (a : W ⟶ (U : C)), S₂.Factors (a ≫ U.arrow) ↔ ∃ y : W ⟶ Y, y ≫ inr = a :=
    fun {W} a ↦ ⟨fun h ↦ by
        obtain ⟨y, hy⟩ := (mk_factors_iff_exists _ _).mp h
        exact ⟨y, (cancel_mono U.arrow).mp (by simpa [Category.assoc, hinr] using hy)⟩,
      fun ⟨y, hy⟩ ↦ (mk_factors_iff_exists _ _).mpr
        ⟨y, by simpa [Category.assoc, hinr] using hy =≫ U.arrow⟩⟩
  have hdisj : S₁ ⊓ S₂ ≤ Subobject.mk (initial.to PXY) := by
    let B : Subobject PXY := S₁ ⊓ S₂
    have hfac1 : S₁.Factors B.arrow := Subobject.factors_of_le _ _root_.inf_le_left
      (Subobject.factors_self B)
    have hfac2 : S₂.Factors B.arrow := Subobject.factors_of_le _ _root_.inf_le_right
      (Subobject.factors_self B)
    rw [mk_factors_iff_exists] at hfac1 hfac2
    obtain ⟨x, hx⟩ := hfac1
    obtain ⟨y, hy⟩ := hfac2
    have hfst : x ≫ PX.singleton = terminal.from (B : C) ≫ empX := by
      have h1 := (hx.trans hy.symm) =≫ Limits.prod.fst
      simpa [i₁, i₂, Category.assoc, Subsingleton.elim (x ≫ terminal.from X)
        (terminal.from (B : C)), Subsingleton.elim (y ≫ terminal.from Y)
        (terminal.from (B : C))] using h1
    have hrel : (Subobject.pullback (Limits.prod.map (𝟙 X) x)).obj
        (PX.relEquiv X PX.singleton) =
        (Subobject.pullback (Limits.prod.map (𝟙 X) (terminal.from (B : C)))).obj
          (PX.relEquiv (⊤_ C) empX) := by
      rw [← PX.relEquiv_comp, ← PX.relEquiv_comp, hfst]
    rw [PX.relEquiv_singleton, PX.relEquiv_transpose] at hrel
    have hpb_emp : (Subobject.pullback (Limits.prod.map (𝟙 X) (terminal.from (B : C)))).obj
        (Subobject.mk (initial.to (Limits.prod X (⊤_ C)))) =
        Subobject.mk (initial.to (Limits.prod X (B : C))) :=
      Subobject.pullback_obj_mk (isPullback_initial_to _).flip
    rw [hpb_emp] at hrel
    have hgr_fac : ((Subobject.pullback (Limits.prod.map (𝟙 X) x)).obj
        (Subobject.mk (Limits.diag X))).Factors (Limits.prod.lift x (𝟙 (B : C))) := by
      rw [Limits.pullback_factors_iff, mk_factors_iff_exists]
      refine ⟨x, ?_⟩
      apply Limits.prod.hom_ext <;> simp
    rw [hrel, mk_factors_iff_exists] at hgr_fac
    obtain ⟨z, _⟩ := hgr_fac
    have _ : IsIso z := initialIsInitial.isIso_to z
    have hB : IsInitial (B : C) := initialIsInitial.ofIso (asIso z).symm
    exact Subobject.le_of_comm (hB.to _) (hB.hom_ext _ _)
  have hdisj_eq : ∀ {W : C} {x : W ⟶ X} {y : W ⟶ Y}, x ≫ inl = y ≫ inr → IsInitial W := by
    intro W x y hxy
    have hfac : (S₁ ⊓ S₂).Factors (x ≫ i₁) := by
      rw [Subobject.inf_factors]
      exact ⟨(mk_factors_iff_exists _ _).mpr ⟨x, rfl⟩,
        (mk_factors_iff_exists _ _).mpr
          ⟨y, by rw [← hinr, ← Category.assoc, ← hxy, Category.assoc, hinl]⟩⟩
    have hbot := Subobject.factors_of_le _ hdisj hfac
    have hw : ∃ w : W ⟶ ⊥_ C, w ≫ initial.to PXY = x ≫ i₁ :=
      (mk_factors_iff_exists _ _).mp hbot
    have _ : IsIso hw.choose := initialIsInitial.isIso_to hw.choose
    exact initialIsInitial.ofIso (asIso hw.choose).symm
  have hS_split : ∀ {Z : C} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃! (h : (U : C) ⟶ Z), inl ≫ h = f ∧ inr ≫ h = g := fun {Z} f g ↦ by
    let 𝒞 := HasSubobjectClassifier.exists_classifier (C := C).some
    let UZ : C := Limits.prod (U : C) Z
    let UZX : C := Limits.prod UZ X
    let UZY : C := Limits.prod UZ Y
    let diagU := Subobject.mk (Limits.diag (U : C))
    let diagZ := Subobject.mk (Limits.diag Z)
    let gx : Subobject UZX :=
      𝒞.subobjectHimp
        ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.snd ≫ inl))).obj diagU)
        ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
          (Limits.prod.snd ≫ f))).obj diagZ)
    let gy : Subobject UZY :=
      𝒞.subobjectHimp
        ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.snd ≫ inr))).obj diagU)
        ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
          (Limits.prod.snd ≫ g))).obj diagZ)
    let Γ₁ : Subobject UZ := (Subobject.forall Limits.prod.fst).obj gx
    let Γ₂ : Subobject UZ := (Subobject.forall Limits.prod.fst).obj gy
    let Γ : Subobject UZ := Γ₁ ⊓ Γ₂
    have hdiagU_iff : ∀ {W : C} {u₁ u₂ : W ⟶ (U : C)},
        diagU.Factors (Limits.prod.lift u₁ u₂) ↔ u₁ = u₂ := fun {W} u₁ u₂ ↦
      ⟨fun h ↦ by
          obtain ⟨k, hk⟩ := (mk_factors_iff_exists _ _).mp h
          exact (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.fst :
            k = u₁).symm.trans (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.snd),
        fun h ↦ (mk_factors_iff_exists _ _).mpr
          ⟨u₁, by apply Limits.prod.hom_ext <;> simp [h]⟩⟩
    have hdiagZ_iff : ∀ {W : C} {z₁ z₂ : W ⟶ Z},
        diagZ.Factors (Limits.prod.lift z₁ z₂) ↔ z₁ = z₂ := fun {W} z₁ z₂ ↦
      ⟨fun h ↦ by
          obtain ⟨k, hk⟩ := (mk_factors_iff_exists _ _).mp h
          exact (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.fst :
            k = z₁).symm.trans (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.snd),
        fun h ↦ (mk_factors_iff_exists _ _).mpr
          ⟨z₁, by apply Limits.prod.hom_ext <;> simp [h]⟩⟩
    have hΓ₁_iff : ∀ {W : C} (a : W ⟶ (U : C)) (b : W ⟶ Z),
        Γ₁.Factors (Limits.prod.lift a b) ↔
          ∀ {W' : C} (k : W' ⟶ W) (x : W' ⟶ X), k ≫ a = x ≫ inl → k ≫ b = x ≫ f := by
      intro W a b
      rw [Subobject.forall_prod_fst_factors_iff]
      constructor
      · intro H W' k x hka
        have h1 := H k x
        rw [Subobject.subobjectHimp_factors_iff] at h1
        have hh := h1 (𝟙 W') (by
          rw [Limits.pullback_factors_iff]
          have hlift : (𝟙 W' ≫ Limits.prod.lift (k ≫ Limits.prod.lift a b) x) ≫
              Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ inl) =
              Limits.prod.lift (k ≫ a) (x ≫ inl) := by
            apply Limits.prod.hom_ext <;> simp
          rw [hlift, hdiagU_iff]
          exact hka)
        rw [Limits.pullback_factors_iff] at hh
        have hlift2 : (𝟙 W' ≫ Limits.prod.lift (k ≫ Limits.prod.lift a b) x) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ f) =
            Limits.prod.lift (k ≫ b) (x ≫ f) := by
          apply Limits.prod.hom_ext <;> simp
        rwa [hlift2, hdiagZ_iff] at hh
      · intro H W' u x
        rw [Subobject.subobjectHimp_factors_iff]
        intro W'' k hk
        rw [Limits.pullback_factors_iff] at hk ⊢
        have hlift1 : (k ≫ Limits.prod.lift (u ≫ Limits.prod.lift a b) x) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ inl) =
            Limits.prod.lift ((k ≫ u) ≫ a) ((k ≫ x) ≫ inl) := by
          apply Limits.prod.hom_ext <;> simp
        have hlift2 : (k ≫ Limits.prod.lift (u ≫ Limits.prod.lift a b) x) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ f) =
            Limits.prod.lift ((k ≫ u) ≫ b) ((k ≫ x) ≫ f) := by
          apply Limits.prod.hom_ext <;> simp
        rw [hlift1, hdiagU_iff] at hk
        rw [hlift2, hdiagZ_iff]
        exact H (k ≫ u) (k ≫ x) hk
    have hΓ₂_iff : ∀ {W : C} (a : W ⟶ (U : C)) (b : W ⟶ Z),
        Γ₂.Factors (Limits.prod.lift a b) ↔
          ∀ {W' : C} (k : W' ⟶ W) (y : W' ⟶ Y), k ≫ a = y ≫ inr → k ≫ b = y ≫ g := by
      intro W a b
      rw [Subobject.forall_prod_fst_factors_iff]
      constructor
      · intro H W' k y hka
        have h1 := H k y
        rw [Subobject.subobjectHimp_factors_iff] at h1
        have hh := h1 (𝟙 W') (by
          rw [Limits.pullback_factors_iff]
          have hlift : (𝟙 W' ≫ Limits.prod.lift (k ≫ Limits.prod.lift a b) y) ≫
              Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ inr) =
              Limits.prod.lift (k ≫ a) (y ≫ inr) := by
            apply Limits.prod.hom_ext <;> simp
          rw [hlift, hdiagU_iff]
          exact hka)
        rw [Limits.pullback_factors_iff] at hh
        have hlift2 : (𝟙 W' ≫ Limits.prod.lift (k ≫ Limits.prod.lift a b) y) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ g) =
            Limits.prod.lift (k ≫ b) (y ≫ g) := by
          apply Limits.prod.hom_ext <;> simp
        rwa [hlift2, hdiagZ_iff] at hh
      · intro H W' u y
        rw [Subobject.subobjectHimp_factors_iff]
        intro W'' k hk
        rw [Limits.pullback_factors_iff] at hk ⊢
        have hlift1 : (k ≫ Limits.prod.lift (u ≫ Limits.prod.lift a b) y) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ inr) =
            Limits.prod.lift ((k ≫ u) ≫ a) ((k ≫ y) ≫ inr) := by
          apply Limits.prod.hom_ext <;> simp
        have hlift2 : (k ≫ Limits.prod.lift (u ≫ Limits.prod.lift a b) y) ≫
            Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ g) =
            Limits.prod.lift ((k ≫ u) ≫ b) ((k ≫ y) ≫ g) := by
          apply Limits.prod.hom_ext <;> simp
        rw [hlift1, hdiagU_iff] at hk
        rw [hlift2, hdiagZ_iff]
        exact H (k ≫ u) (k ≫ y) hk
    have hΓ_iff : ∀ {W : C} (a : W ⟶ (U : C)) (b : W ⟶ Z),
        Γ.Factors (Limits.prod.lift a b) ↔
          (∀ {W' : C} (k : W' ⟶ W) (x : W' ⟶ X), k ≫ a = x ≫ inl → k ≫ b = x ≫ f) ∧
          (∀ {W' : C} (k : W' ⟶ W) (y : W' ⟶ Y), k ≫ a = y ≫ inr → k ≫ b = y ≫ g) := by
      intro W a b
      rw [Subobject.inf_factors, hΓ₁_iff, hΓ₂_iff]
    have hΓ_mono : ∀ {W : C} (a : W ⟶ (U : C)) (b₁ b₂ : W ⟶ Z),
        Γ.Factors (Limits.prod.lift a b₁) → Γ.Factors (Limits.prod.lift a b₂) → b₁ = b₂ := by
      intro W a b₁ b₂ h1 h2
      rw [hΓ_iff] at h1 h2
      let E : Subobject W := equalizerSubobject b₁ b₂
      let S_a : Subobject W := (Subobject.pullback (a ≫ U.arrow)).obj S₁
      let S_b : Subobject W := (Subobject.pullback (a ≫ U.arrow)).obj S₂
      have hSa : S_a ≤ E := by
        have hfac1 : S_a.Factors S_a.arrow := Subobject.factors_self S_a
        rw [Limits.pullback_factors_iff, ← Category.assoc, hS₁_inl] at hfac1
        obtain ⟨x, hx⟩ := hfac1
        have hfacE : E.Factors S_a.arrow := by
          rw [Limits.equalizerSubobject_factors_iff]
          exact (h1.1 S_a.arrow x hx.symm).trans (h2.1 S_a.arrow x hx.symm).symm
        exact Subobject.le_of_comm (E.factorThru S_a.arrow hfacE) (E.factorThru_arrow _ _)
      have hSb : S_b ≤ E := by
        have hfac2 : S_b.Factors S_b.arrow := Subobject.factors_self S_b
        rw [Limits.pullback_factors_iff, ← Category.assoc, hS₂_inr] at hfac2
        obtain ⟨y, hy⟩ := hfac2
        have hfacE : E.Factors S_b.arrow := by
          rw [Limits.equalizerSubobject_factors_iff]
          exact (h1.2 S_b.arrow y hy.symm).trans (h2.2 S_b.arrow y hy.symm).symm
        exact Subobject.le_of_comm (E.factorThru S_b.arrow hfacE) (E.factorThru_arrow _ _)
      have htop_W : Subobject.toposSup S_a S_b = ⊤ := by
        dsimp [S_a, S_b]
        rw [← Subobject.pullback_toposSup]
        change (Subobject.pullback (a ≫ U.arrow)).obj U = ⊤
        rw [Subobject.pullback_eq_top_iff_factors]
        exact (Subobject.factors_iff _ _).mpr ⟨a, rfl⟩
      have htop_E : ⊤ ≤ E := htop_W ▸ Subobject.toposSup_le hSa hSb
      have hfac : E.Factors (𝟙 W) := Subobject.factors_of_le _ htop_E (Subobject.top_factors _)
      rwa [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac
    have hinl_fac : Γ.Factors (Limits.prod.lift inl f) := by
      rw [hΓ_iff]
      refine ⟨fun {W'} k x hkx ↦ ?_, fun {W'} k y hky ↦ ?_⟩
      · rw [(cancel_mono inl).mp hkx]
      · exact (hdisj_eq hky).hom_ext _ _
    have hinr_fac : Γ.Factors (Limits.prod.lift inr g) := by
      rw [hΓ_iff]
      refine ⟨fun {W'} k x hkx ↦ ?_, fun {W'} k y hky ↦ ?_⟩
      · exact (hdisj_eq hkx.symm).hom_ext _ _
      · rw [(cancel_mono inr).mp hky]
    have hΓ_epi : Epi (Γ.arrow ≫ Limits.prod.fst) := ⟨fun {Q} p₁ p₂ hp ↦ by
      let p : (Γ : C) ⟶ (U : C) := Γ.arrow ≫ Limits.prod.fst
      let E : Subobject (U : C) := equalizerSubobject p₁ p₂
      have hS₁_U : (Subobject.pullback U.arrow).obj S₁ ≤ E := by
        let A₁ := (Subobject.pullback U.arrow).obj S₁
        have h1 : A₁.Factors A₁.arrow := Subobject.factors_self A₁
        rw [Limits.pullback_factors_iff, hS₁_inl] at h1
        obtain ⟨x, hx⟩ := h1
        have hxp : E.Factors inl := by
          have hk := Γ.factorThru_arrow (Limits.prod.lift inl f) hinl_fac
          have hkp : Γ.factorThru (Limits.prod.lift inl f) hinl_fac ≫ p = inl := by
            dsimp [p]
            rw [← Category.assoc, hk, Limits.prod.lift_fst]
          rw [Limits.equalizerSubobject_factors_iff, ← hkp, Category.assoc, hp, ← Category.assoc]
        have hfacE : E.Factors A₁.arrow := by
          rw [Limits.equalizerSubobject_factors_iff, ← hx, Category.assoc, Category.assoc,
            (Limits.equalizerSubobject_factors_iff p₁ p₂ inl).mp hxp]
        exact Subobject.le_of_comm (E.factorThru A₁.arrow hfacE) (E.factorThru_arrow _ _)
      have hS₂_U : (Subobject.pullback U.arrow).obj S₂ ≤ E := by
        let A₂ := (Subobject.pullback U.arrow).obj S₂
        have h2 : A₂.Factors A₂.arrow := Subobject.factors_self A₂
        rw [Limits.pullback_factors_iff, hS₂_inr] at h2
        obtain ⟨y, hy⟩ := h2
        have hyp : E.Factors inr := by
          have hk := Γ.factorThru_arrow (Limits.prod.lift inr g) hinr_fac
          have hkp : Γ.factorThru (Limits.prod.lift inr g) hinr_fac ≫ p = inr := by
            dsimp [p]; rw [← Category.assoc, hk, Limits.prod.lift_fst]
          rw [Limits.equalizerSubobject_factors_iff, ← hkp, Category.assoc, hp, ← Category.assoc]
        have hfacE : E.Factors A₂.arrow := by
          rw [Limits.equalizerSubobject_factors_iff, ← hy, Category.assoc, Category.assoc,
            (Limits.equalizerSubobject_factors_iff p₁ p₂ inr).mp hyp]
        exact Subobject.le_of_comm (E.factorThru A₂.arrow hfacE) (E.factorThru_arrow _ _)
      have htop_U : Subobject.toposSup ((Subobject.pullback U.arrow).obj S₁)
          ((Subobject.pullback U.arrow).obj S₂) = ⊤ := by
        rw [← Subobject.pullback_toposSup]; change (Subobject.pullback U.arrow).obj U = ⊤
        rw [Subobject.pullback_eq_top_iff_factors]
        exact (Subobject.factors_iff _ _).mpr ⟨𝟙 (U : C), Category.id_comp _⟩
      have htop_E : ⊤ ≤ E := htop_U ▸ Subobject.toposSup_le hS₁_U hS₂_U
      have hfac_id : E.Factors (𝟙 (U : C)) :=
        Subobject.factors_of_le _ htop_E (Subobject.top_factors _)
      rwa [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac_id⟩
    obtain ⟨h, hh, huniq⟩ := isIso_fst_of_functional_graph Γ hΓ_mono hΓ_epi
    refine ⟨h, ⟨(hh inl f).mp hinl_fac, (hh inr g).mp hinr_fac⟩, fun h' ⟨hf', hg'⟩ ↦ ?_⟩
    refine huniq h' fun {W} a b ↦ ?_
    rw [hΓ_iff]; constructor
    · intro ⟨hfa, hga⟩
      let E : Subobject W := equalizerSubobject (a ≫ h') b
      have hSa : (Subobject.pullback (a ≫ U.arrow)).obj S₁ ≤ E := by
        let Sa := (Subobject.pullback (a ≫ U.arrow)).obj S₁
        have h1 : Sa.Factors Sa.arrow := Subobject.factors_self Sa
        rw [Limits.pullback_factors_iff, ← Category.assoc, hS₁_inl] at h1; obtain ⟨x, hx⟩ := h1
        have hfacE : E.Factors Sa.arrow := by
          rw [Limits.equalizerSubobject_factors_iff, ← Category.assoc, ← hx, Category.assoc, hf']
          exact (hfa _ x hx.symm).symm
        exact Subobject.le_of_comm (E.factorThru Sa.arrow hfacE) (E.factorThru_arrow _ _)
      have hSb : (Subobject.pullback (a ≫ U.arrow)).obj S₂ ≤ E := by
        let Sb := (Subobject.pullback (a ≫ U.arrow)).obj S₂
        have h2 : Sb.Factors Sb.arrow := Subobject.factors_self Sb
        rw [Limits.pullback_factors_iff, ← Category.assoc, hS₂_inr] at h2; obtain ⟨y, hy⟩ := h2
        have hfacE : E.Factors Sb.arrow := by
          rw [Limits.equalizerSubobject_factors_iff, ← Category.assoc, ← hy, Category.assoc, hg']
          exact (hga _ y hy.symm).symm
        exact Subobject.le_of_comm (E.factorThru Sb.arrow hfacE) (E.factorThru_arrow _ _)
      have htop_W : Subobject.toposSup ((Subobject.pullback (a ≫ U.arrow)).obj S₁)
          ((Subobject.pullback (a ≫ U.arrow)).obj S₂) = ⊤ := by
        rw [← Subobject.pullback_toposSup]; change (Subobject.pullback (a ≫ U.arrow)).obj U = ⊤
        rw [Subobject.pullback_eq_top_iff_factors]; exact (Subobject.factors_iff _ _).mpr ⟨a, rfl⟩
      have htop_E : ⊤ ≤ E := htop_W ▸ Subobject.toposSup_le hSa hSb
      have hfac : E.Factors (𝟙 W) := Subobject.factors_of_le _ htop_E (Subobject.top_factors _)
      rwa [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac
    · intro hab
      refine ⟨fun {W'} k x hkx ↦ ?_, fun {W'} k y hky ↦ ?_⟩
      · rw [← hab, ← Category.assoc, hkx, Category.assoc, hf']
      · rw [← hab, ← Category.assoc, hky, Category.assoc, hg']
  let c : BinaryCofan X Y := BinaryCofan.mk inl inr
  have hc : IsColimit c := BinaryCofan.IsColimit.mk c
    (fun {Z} f g ↦ (hS_split f g).choose) (fun {Z} f g ↦ (hS_split f g).choose_spec.1.1)
    (fun {Z} f g ↦ (hS_split f g).choose_spec.1.2)
    (fun {Z} f g m hm1 hm2 ↦ ((hS_split f g).choose_spec.2 m ⟨hm1, hm2⟩).trans rfl)
  have e : F ≅ pair X Y := Discrete.natIso fun ⟨b⟩ ↦ by cases b <;> exact Iso.refl _
  exact ⟨⟨(Cocone.precompose e.hom).obj c, (IsColimit.precomposeHomEquiv e c).symm hc⟩⟩

end BinaryCoproductsAndCoequalizers

end CategoryTheory
