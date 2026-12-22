module

public import PaperLib.CategoryTheory.HigherToposAlgebra.UniversalColimit
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Adhesive.Basic

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import PaperLib.CategoryTheory.Logic.ToposExactnessExt
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Slice Topoi, Finite Colimits, Van Kampen Pushouts, and Sheaf Topoi

This module establishes exactness, Cartesian closure, slice local Cartesian closure, colimit
universality, adhesiveness, and arbitrary-site sheaf topos realization for Lawvere–Tierney
elementary topoi under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coequalizers and finite colimits**: impredicative Mikkelsen–Beck construction of coequalizers
  (`CategoryTheory.hasCoequalizers_of_isElementaryTopos`) and finite cocompleteness
  (`CategoryTheory.hasFiniteColimits_of_isElementaryTopos`).
- **Cartesian closure and slice topoi**: internal functional-relation exponentials from power
  objects (`CategoryTheory.isCartesianClosed_of_hasPowerObjects`), power objects on `Over X`,
  local Cartesian closure (`CategoryTheory.isLocallyCartesianClosed_of_isElementaryTopos`), and
  pullback adjunction (`CategoryTheory.Over.isLeftAdjoint_pullback_of_isElementaryTopos`).
- **Universal colimits and adhesiveness**: universality of all existing colimits
  (`CategoryTheory.hasUniversalColimitsOfShape_of_isElementaryTopos`,
  `CategoryTheory.isUniversalColimit_of_isElementaryTopos`), Johnstone A2.4.3 pushouts along
  monomorphisms (`CategoryTheory.isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos`), and
  adhesiveness (`CategoryTheory.adhesive_of_isElementaryTopos`).
- **Arbitrary-site sheaf topoi**: elementary topos structure on `Sheaf J (Type (max u v))` without
  smallness hypotheses on `D` (`CategoryTheory.isElementaryTopos_sheaf`).

## Main declarations

- `CategoryTheory.hasCoequalizers_of_isElementaryTopos`
- `CategoryTheory.hasFiniteColimits_of_isElementaryTopos`
- `CategoryTheory.isCartesianClosed_of_hasPowerObjects`
- `CategoryTheory.isLocallyCartesianClosed_of_isElementaryTopos`
- `CategoryTheory.Over.isLeftAdjoint_pullback_of_isElementaryTopos`
- `CategoryTheory.hasUniversalColimitsOfShape_of_isElementaryTopos`
- `CategoryTheory.isUniversalColimit_of_isElementaryTopos`
- `CategoryTheory.isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos`
- `CategoryTheory.adhesive_of_isElementaryTopos`
- `CategoryTheory.isElementaryTopos_sheaf`

## References

* Davide Castelnovo, Marino Miculan, *On The Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive
  Categories*, arXiv:2401.12638 (2024) (source licensed under CC BY 4.0).
-/

public section

universe w' w v u

namespace CategoryTheory

open Category Limits

/-! ### 1. Coequalizers and Finite Colimits in Elementary Topoi -/

section FiniteColimits

private lemma subobject_factors_iff {C : Type u} [Category.{v} C] {Z W : C}
    (P : Subobject Z) (f : W ⟶ Z) :
    P.Factors f ↔ ∃ k : W ⟶ (P : C), k ≫ P.arrow = f :=
  ⟨fun h ↦ ⟨P.factorThru f h, P.factorThru_arrow f h⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ Subobject.factors_of_le _ le_rfl (Subobject.factors_comp_arrow k)⟩

private lemma mk_factors_iff_exists {C : Type u} [Category.{v} C] {Z W : C}
    (m : W ⟶ Z) [Mono m] {V : C} (f : V ⟶ Z) :
    (Subobject.mk m).Factors f ↔ ∃ k : V ⟶ W, k ≫ m = f :=
  ⟨fun h ↦ ⟨(Subobject.mk m).factorThru f h ≫ (Subobject.underlyingIso m).hom, by
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]⟩,
   fun ⟨k, hk⟩ ↦ by
      obtain ⟨u, hu⟩ := (subobject_factors_iff _ _).mp (Subobject.mk_factors_self m)
      exact (subobject_factors_iff _ _).mpr ⟨k ≫ u, by rw [Category.assoc, hu, hk]⟩⟩

private lemma mk_le_of_factors {C : Type u} [Category.{v} C] {X A : C} {m : A ⟶ X} [Mono m]
    {S : Subobject X} (h : S.Factors m) : Subobject.mk m ≤ S := by
  rw [← Subobject.mk_arrow S]
  exact Subobject.mk_le_mk_of_comm (S.factorThru m h) (S.factorThru_arrow m h)

private lemma eq_top_iff_factors_id {C : Type u} [Category.{v} C] {X : C} (S : Subobject X) :
    S = ⊤ ↔ S.Factors (𝟙 X) := by
  refine ⟨fun h ↦ h ▸ Subobject.top_factors (𝟙 X), fun h ↦ ?_⟩
  rw [← top_le_iff, Subobject.top_eq_id]
  exact mk_le_of_factors h

private lemma le_iff_forall_factors {C : Type u} [Category.{v} C] {X : C}
    (S₁ S₂ : Subobject X) :
    S₁ ≤ S₂ ↔ ∀ {W : C} (h : W ⟶ X), S₁.Factors h → S₂.Factors h :=
  ⟨fun hle _ _ h ↦ Subobject.factors_of_le _ hle h,
    fun H ↦ Subobject.le_of_comm
      (S₂.factorThru S₁.arrow (H S₁.arrow (Subobject.factors_self S₁)))
      (S₂.factorThru_arrow S₁.arrow _)⟩

private lemma pullback_eq_top_iff_factors {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {W X : C} (S : Subobject X) (h : W ⟶ X) :
    (Subobject.pullback h).obj S = ⊤ ↔ S.Factors h := by
  rw [eq_top_iff_factors_id, Limits.pullback_factors_iff, Category.id_comp]

private lemma subobjectHimp_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (𝒞 : Subobject.Classifier C) {X W : C} (P Q : Subobject X) (h : W ⟶ X) :
    (𝒞.subobjectHimp P Q).Factors h ↔
      ∀ {W' : C} (k : W' ⟶ W), P.Factors (k ≫ h) → Q.Factors (k ≫ h) := by
  rw [← pullback_eq_top_iff_factors]
  have h1 : (Subobject.pullback h).obj (𝒞.subobjectHimp P Q) = ⊤ ↔
      (Subobject.pullback h).obj P ≤ (Subobject.pullback h).obj Q := by
    rw [𝒞.pullback_subobjectHimp, ← top_le_iff, 𝒞.le_subobjectHimp_iff, top_inf_eq]
  rw [h1, le_iff_forall_factors]
  simp only [Limits.pullback_factors_iff]

private lemma forall_pullback_prod_fst_factors_iff {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasPowerObjects C] {B V X Z : C} (p : Limits.prod B X ⟶ Z)
    (S : Subobject Z) (v : V ⟶ B) :
    ((Subobject.forall (Limits.prod.fst : Limits.prod B X ⟶ B)).obj
        ((Subobject.pullback p).obj S)).Factors v ↔
      ∀ {W : C} (u : W ⟶ V) (x : W ⟶ X), S.Factors (Limits.prod.lift (u ≫ v) x ≫ p) := by
  rw [Subobject.forall_prod_fst_factors_iff]
  simp only [Limits.pullback_factors_iff]

private lemma forall_himp_prod_fst_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (𝒞 : Subobject.Classifier C) {B V X : C}
    (P Q : Subobject (Limits.prod B X)) (v : V ⟶ B) :
    ((Subobject.forall (Limits.prod.fst : Limits.prod B X ⟶ B)).obj
        (𝒞.subobjectHimp P Q)).Factors v ↔
      ∀ {W : C} (u : W ⟶ V) (x : W ⟶ X),
        P.Factors (Limits.prod.lift (u ≫ v) x) → Q.Factors (Limits.prod.lift (u ≫ v) x) := by
  rw [Subobject.forall_prod_fst_factors_iff]
  refine ⟨fun H W u x hx ↦
      by simpa using (subobjectHimp_factors_iff 𝒞 P Q _).mp (H u x) (𝟙 W) (by simpa using hx),
    fun H W u x ↦ (subobjectHimp_factors_iff 𝒞 P Q _).mpr fun {W'} k hk ↦ ?_⟩
  have hcomp : k ≫ Limits.prod.lift (u ≫ v) x = Limits.prod.lift ((k ≫ u) ≫ v) (k ≫ x) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp] at hk ⊢
  exact H (k ≫ u) (k ≫ x) hk

private lemma rel_mem_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {B A : C} (P : PowerObject B) (S : Subobject (Limits.prod B A))
    {W : C} (b : W ⟶ B) (a : W ⟶ A) :
    P.memSubobject.Factors (Limits.prod.lift b (a ≫ P.transpose S.arrow)) ↔
      S.Factors (Limits.prod.lift b a) := by
  have hcomp : Limits.prod.lift b (a ≫ P.transpose S.arrow) =
      Limits.prod.lift b (𝟙 W) ≫ Limits.prod.map (𝟙 B) (a ≫ P.transpose S.arrow) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp, ← Limits.pullback_factors_iff, ← P.relEquiv_apply, P.relEquiv_comp,
    P.relEquiv_transpose, Subobject.mk_arrow, Limits.pullback_factors_iff,
    show Limits.prod.lift b (𝟙 W) ≫ Limits.prod.map (𝟙 B) a = Limits.prod.lift b a by
      apply Limits.prod.hom_ext <;> simp]

private lemma rel_mem_factors_relEquiv_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {B A : C} (P : PowerObject B) (t : A ⟶ P.obj) {W : C} (b : W ⟶ B) (a : W ⟶ A) :
    P.memSubobject.Factors (Limits.prod.lift b (a ≫ t)) ↔
      (P.relEquiv A t).Factors (Limits.prod.lift b a) := by
  have hcomp : Limits.prod.lift b (a ≫ t) =
      Limits.prod.lift b a ≫ Limits.prod.map (𝟙 B) t := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp, ← Limits.pullback_factors_iff, ← P.relEquiv_apply]

private lemma diag_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {X W : C} (a b : W ⟶ X) :
    (Subobject.mk (Limits.diag X)).Factors (Limits.prod.lift a b) ↔ a = b := by
  rw [mk_factors_iff_exists]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨a, by apply Limits.prod.hom_ext <;> simp [h]⟩⟩
  exact (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.fst : k = a).symm.trans
    (by simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.snd)

private lemma isIso_fst_of_functional_graph {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {A B : C} (Γ : Subobject (Limits.prod A B))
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

private lemma hasCoequalizer_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {X Y : C} (f g : X ⟶ Y) : HasCoequalizer f g := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let PY : PowerObject Y := PowerObject.of Y
  let PYY : PowerObject (Limits.prod Y Y) := PowerObject.of (Limits.prod Y Y)
  let PPY : PowerObject PY.obj := PowerObject.of PY.obj
  let eq₁ : Subobject PYY.obj :=
    (Subobject.forall (Limits.prod.fst : Limits.prod PYY.obj X ⟶ PYY.obj)).obj
      ((Subobject.pullback (Limits.prod.lift
        (Limits.prod.lift (Limits.prod.snd ≫ f) (Limits.prod.snd ≫ g))
        Limits.prod.fst)).obj PYY.memSubobject)
  let eq₂ : Subobject PYY.obj :=
    (Subobject.forall (Limits.prod.fst : Limits.prod PYY.obj Y ⟶ PYY.obj)).obj
      ((Subobject.pullback (Limits.prod.lift
        (Limits.prod.lift Limits.prod.snd Limits.prod.snd)
        Limits.prod.fst)).obj PYY.memSubobject)
  let eq₃ : Subobject PYY.obj :=
    (Subobject.forall (Limits.prod.fst : Limits.prod PYY.obj (Limits.prod Y Y) ⟶ PYY.obj)).obj
      (𝒞.subobjectHimp
        ((Subobject.pullback (Limits.prod.lift Limits.prod.snd Limits.prod.fst)).obj
          PYY.memSubobject)
        ((Subobject.pullback (Limits.prod.lift
          (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd)
            (Limits.prod.snd ≫ Limits.prod.fst))
          Limits.prod.fst)).obj PYY.memSubobject))
  let y₁ : Limits.prod PYY.obj (Limits.prod Y (Limits.prod Y Y)) ⟶ Y :=
    Limits.prod.snd ≫ Limits.prod.fst
  let y₂ : Limits.prod PYY.obj (Limits.prod Y (Limits.prod Y Y)) ⟶ Y :=
    Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst
  let y₃ : Limits.prod PYY.obj (Limits.prod Y (Limits.prod Y Y)) ⟶ Y :=
    Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd
  let eq₄ : Subobject PYY.obj :=
    (Subobject.forall
      (Limits.prod.fst : Limits.prod PYY.obj (Limits.prod Y (Limits.prod Y Y)) ⟶ PYY.obj)).obj
      (𝒞.subobjectHimp
        (((Subobject.pullback (Limits.prod.lift (Limits.prod.lift y₁ y₂)
            Limits.prod.fst)).obj PYY.memSubobject) ⊓
          ((Subobject.pullback (Limits.prod.lift (Limits.prod.lift y₂ y₃)
            Limits.prod.fst)).obj PYY.memSubobject))
        ((Subobject.pullback (Limits.prod.lift (Limits.prod.lift y₁ y₃)
          Limits.prod.fst)).obj PYY.memSubobject))
  let IsEquivRel : Subobject PYY.obj := eq₁ ⊓ eq₂ ⊓ eq₃ ⊓ eq₄
  have heq₁ : ∀ {V : C} (r : V ⟶ PYY.obj), eq₁.Factors r ↔
      ∀ {W : C} (u : W ⟶ V) (x : W ⟶ X),
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift (x ≫ f) (x ≫ g)) (u ≫ r)) :=
    fun r ↦ by
      rw [forall_pullback_prod_fst_factors_iff]
      refine ⟨fun H W u x ↦ ?_, fun H W u x ↦ ?_⟩ <;>
        [convert H u x using 2; convert H u x using 2] <;> apply Limits.prod.hom_ext <;> simp
  have heq₂ : ∀ {V : C} (r : V ⟶ PYY.obj), eq₂.Factors r ↔
      ∀ {W : C} (u : W ⟶ V) (y : W ⟶ Y),
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift y y) (u ≫ r)) :=
    fun r ↦ by
      rw [forall_pullback_prod_fst_factors_iff]
      refine ⟨fun H W u y ↦ ?_, fun H W u y ↦ ?_⟩ <;>
        [convert H u y using 2; convert H u y using 2] <;> apply Limits.prod.hom_ext <;> simp
  have heq₃ : ∀ {V : C} (r : V ⟶ PYY.obj), eq₃.Factors r ↔
      ∀ {W : C} (u : W ⟶ V) (a b : W ⟶ Y),
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift a b) (u ≫ r)) →
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift b a) (u ≫ r)) := fun r ↦ by
    rw [forall_himp_prod_fst_factors_iff]
    refine ⟨fun H W u a b hab ↦ ?_, fun H W u z hz ↦ ?_⟩
    · have h := H u (Limits.prod.lift a b) (by
        rw [Limits.pullback_factors_iff]; convert hab using 2; apply Limits.prod.hom_ext <;> simp)
      rw [Limits.pullback_factors_iff] at h
      convert h using 2; apply Limits.prod.hom_ext <;> simp
    · rw [Limits.pullback_factors_iff] at hz ⊢
      have hz' : PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift
          (z ≫ Limits.prod.fst) (z ≫ Limits.prod.snd)) (u ≫ r)) := by
        convert hz using 2
        apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
      convert H u (z ≫ Limits.prod.fst) (z ≫ Limits.prod.snd) hz' using 2
      apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
  have heq₄ : ∀ {V : C} (r : V ⟶ PYY.obj), eq₄.Factors r ↔
      ∀ {W : C} (u : W ⟶ V) (a b c : W ⟶ Y),
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift a b) (u ≫ r)) →
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift b c) (u ≫ r)) →
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift a c) (u ≫ r)) := fun r ↦ by
    rw [forall_himp_prod_fst_factors_iff]
    refine ⟨fun H W u a b c hab hbc ↦ ?_, fun H W u z hz ↦ ?_⟩
    · have h := H u (Limits.prod.lift a (Limits.prod.lift b c)) (by
        rw [Subobject.inf_factors, Limits.pullback_factors_iff, Limits.pullback_factors_iff]
        exact ⟨by convert hab using 2; apply Limits.prod.hom_ext <;> simp [y₁, y₂],
          by convert hbc using 2; apply Limits.prod.hom_ext <;> simp [y₂, y₃]⟩)
      rw [Limits.pullback_factors_iff] at h
      convert h using 2; apply Limits.prod.hom_ext <;> simp [y₁, y₃]
    · rw [Subobject.inf_factors, Limits.pullback_factors_iff, Limits.pullback_factors_iff] at hz
      rw [Limits.pullback_factors_iff]
      convert H u (z ≫ Limits.prod.fst) (z ≫ Limits.prod.snd ≫ Limits.prod.fst)
        (z ≫ Limits.prod.snd ≫ Limits.prod.snd)
        (by convert hz.1 using 2; apply Limits.prod.hom_ext <;> simp [y₁, y₂])
        (by convert hz.2 using 2; apply Limits.prod.hom_ext <;> simp [y₂, y₃]) using 2
      apply Limits.prod.hom_ext <;> simp [y₁, y₃]
  let E : Subobject (Limits.prod Y Y) :=
    (Subobject.forall (Limits.prod.fst : Limits.prod (Limits.prod Y Y) PYY.obj ⟶
      Limits.prod Y Y)).obj
      (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.snd).obj IsEquivRel) PYY.memSubobject)
  have hE_iff : ∀ {W : C} (a b : W ⟶ Y), E.Factors (Limits.prod.lift a b) ↔
      ∀ {W' : C} (u : W' ⟶ W) (r : W' ⟶ PYY.obj), IsEquivRel.Factors r →
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift (u ≫ a) (u ≫ b)) r) :=
    fun a b ↦ by
      rw [forall_himp_prod_fst_factors_iff]
      refine ⟨fun H W' u r hr ↦ ?_, fun H W' u r hr ↦ ?_⟩
      · convert H u r (by simpa [Limits.pullback_factors_iff] using hr) using 2
        apply Limits.prod.hom_ext <;> simp
      · rw [Limits.pullback_factors_iff, Limits.prod.lift_snd] at hr
        convert H u r hr using 2; apply Limits.prod.hom_ext <;> simp
  have hE_fg : E.Factors (Limits.prod.lift f g) := (hE_iff _ _).mpr fun {W'} u r hr ↦ by
    have hr1 : eq₁.Factors r :=
      Subobject.factors_of_le _ (le_trans inf_le_left (le_trans inf_le_left inf_le_left)) hr
    simpa [Category.id_comp] using (heq₁ r).mp hr1 (𝟙 W') u
  have hE_refl : ∀ {W : C} (a : W ⟶ Y), E.Factors (Limits.prod.lift a a) := fun a ↦
    (hE_iff _ _).mpr fun {W'} _ r hr ↦ by
      have hr2 : eq₂.Factors r :=
        Subobject.factors_of_le _ (le_trans inf_le_left (le_trans inf_le_left inf_le_right)) hr
      simpa [Category.id_comp] using (heq₂ r).mp hr2 (𝟙 W') (_ ≫ a)
  have hE_symm : ∀ {W : C} {a b : W ⟶ Y},
      E.Factors (Limits.prod.lift a b) → E.Factors (Limits.prod.lift b a) := fun hab ↦
    (hE_iff _ _).mpr fun {W'} u r hr ↦ by
      have hr3 : eq₃.Factors r := Subobject.factors_of_le _ (le_trans inf_le_left inf_le_right) hr
      simpa [Category.id_comp] using
        (heq₃ r).mp hr3 (𝟙 W') (_ ≫ _) (_ ≫ _) (by simpa using (hE_iff _ _).mp hab u r hr)
  have hE_trans : ∀ {W : C} {a b c : W ⟶ Y},
      E.Factors (Limits.prod.lift a b) → E.Factors (Limits.prod.lift b c) →
      E.Factors (Limits.prod.lift a c) := fun hab hbc ↦
    (hE_iff _ _).mpr fun {W'} u r hr ↦ by
      have hr4 : eq₄.Factors r := Subobject.factors_of_le _ inf_le_right hr
      simpa [Category.id_comp] using (heq₄ r).mp hr4 (𝟙 W') (_ ≫ _) (_ ≫ _) (_ ≫ _)
        (by simpa using (hE_iff _ _).mp hab u r hr) (by simpa using (hE_iff _ _).mp hbc u r hr)
  have hE_min : ∀ (K : Subobject (Limits.prod Y Y)),
      K.Factors (Limits.prod.lift f g) →
      (∀ {W : C} (a : W ⟶ Y), K.Factors (Limits.prod.lift a a)) →
      (∀ {W : C} {a b : W ⟶ Y}, K.Factors (Limits.prod.lift a b) →
        K.Factors (Limits.prod.lift b a)) →
      (∀ {W : C} {a b c : W ⟶ Y}, K.Factors (Limits.prod.lift a b) →
        K.Factors (Limits.prod.lift b c) → K.Factors (Limits.prod.lift a c)) →
      E ≤ K := by
    intro K hKfg hKrefl hKsymm hKtrans
    let K₁ : Subobject (Limits.prod (Limits.prod Y Y) (⊤_ C)) :=
      (Subobject.pullback Limits.prod.fst).obj K
    let k_pt : ⊤_ C ⟶ PYY.obj := PYY.transpose K₁.arrow
    have hk_mem : ∀ {W : C} (u : W ⟶ ⊤_ C) (a b : W ⟶ Y),
        PYY.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift a b) (u ≫ k_pt)) ↔
          K.Factors (Limits.prod.lift a b) := fun u a b ↦ by
      rw [rel_mem_factors_iff PYY K₁, Limits.pullback_factors_iff, Limits.prod.lift_fst]
    have hk_equiv : IsEquivRel.Factors k_pt := by
      rw [Subobject.inf_factors, Subobject.inf_factors, Subobject.inf_factors]
      refine ⟨⟨⟨(heq₁ _).mpr fun {W} u x ↦ by
          rw [hk_mem]; simpa using Subobject.factors_of_factors_right x hKfg,
        (heq₂ _).mpr fun {W} u y ↦ by rw [hk_mem]; exact hKrefl y⟩,
        (heq₃ _).mpr fun {W} u a b ↦ by rw [hk_mem, hk_mem]; exact hKsymm⟩,
        (heq₄ _).mpr fun {W} u a b c ↦ by rw [hk_mem, hk_mem, hk_mem]; exact hKtrans⟩
    refine (le_iff_forall_factors E K).mpr fun {W} h hEh ↦ ?_
    have hEh' : E.Factors (Limits.prod.lift (h ≫ Limits.prod.fst) (h ≫ Limits.prod.snd)) := by
      convert hEh using 1; apply Limits.prod.hom_ext <;> simp
    have hk_fac := (hE_iff _ _).mp hEh' (𝟙 W) (terminal.from W ≫ k_pt)
      (Subobject.factors_of_factors_right (terminal.from W) hk_equiv)
    rw [Category.id_comp, Category.id_comp, hk_mem] at hk_fac
    convert hk_fac using 1; apply Limits.prod.hom_ext <;> simp
  let e : Y ⟶ PY.obj := PY.transpose E.arrow
  have he_eq_iff : ∀ {W : C} (a b : W ⟶ Y), a ≫ e = b ≫ e ↔ E.Factors (Limits.prod.lift a b) := by
    intro W a b
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have hmem : PY.memSubobject.Factors (Limits.prod.lift a (a ≫ e)) :=
        (rel_mem_factors_iff PY E a a).mpr (hE_refl a)
      rw [hab] at hmem
      exact (rel_mem_factors_iff PY E a b).mp hmem
    · apply (PY.relEquiv W).injective
      rw [PY.relEquiv_comp, PY.relEquiv_comp, PY.relEquiv_transpose, Subobject.mk_arrow]
      have hsub : ∀ {x y : W ⟶ Y}, E.Factors (Limits.prod.lift x y) →
          (Subobject.pullback (Limits.prod.map (𝟙 Y) x)).obj E ≤
            (Subobject.pullback (Limits.prod.map (𝟙 Y) y)).obj E := fun {x y} hxy ↦
        (le_iff_forall_factors _ _).mpr fun {V} h hh ↦ by
          rw [Limits.pullback_factors_iff] at hh ⊢
          have hh' : E.Factors (Limits.prod.lift (h ≫ Limits.prod.fst)
              ((h ≫ Limits.prod.snd) ≫ x)) := by
            convert hh using 2; apply Limits.prod.hom_ext <;> simp
          have hxy' : E.Factors (Limits.prod.lift ((h ≫ Limits.prod.snd) ≫ x)
              ((h ≫ Limits.prod.snd) ≫ y)) := by
            convert Subobject.factors_of_factors_right (h ≫ Limits.prod.snd) hxy using 1
            apply Limits.prod.hom_ext <;> simp
          convert hE_trans hh' hxy' using 1; apply Limits.prod.hom_ext <;> simp
      exact le_antisymm (hsub hab) (hsub (hE_symm hab))
  let allE : Subobject PPY.obj :=
    (Subobject.forall (Limits.prod.fst : Limits.prod PPY.obj Y ⟶ PPY.obj)).obj
      ((Subobject.pullback (Limits.prod.lift (Limits.prod.snd ≫ e) Limits.prod.fst)).obj
        PPY.memSubobject)
  have hallE_iff : ∀ {V : C} (r : V ⟶ PPY.obj), allE.Factors r ↔
      ∀ {W : C} (u : W ⟶ V) (y : W ⟶ Y),
        PPY.memSubobject.Factors (Limits.prod.lift (y ≫ e) (u ≫ r)) := fun r ↦ by
    rw [forall_pullback_prod_fst_factors_iff]
    refine ⟨fun H W u y ↦ ?_, fun H W u y ↦ ?_⟩ <;>
      [convert H u y using 2; convert H u y using 2] <;> apply Limits.prod.hom_ext <;> simp
  let Q : Subobject PY.obj :=
    (Subobject.forall (Limits.prod.fst : Limits.prod PY.obj PPY.obj ⟶ PY.obj)).obj
      (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.snd).obj allE) PPY.memSubobject)
  have hQ_iff : ∀ {W : C} (b : W ⟶ PY.obj), Q.Factors b ↔
      ∀ {W' : C} (u : W' ⟶ W) (r : W' ⟶ PPY.obj),
        allE.Factors r → PPY.memSubobject.Factors (Limits.prod.lift (u ≫ b) r) := fun b ↦ by
    rw [forall_himp_prod_fst_factors_iff]
    refine ⟨fun H W' u r hr ↦ H u r (by simpa [Limits.pullback_factors_iff] using hr),
      fun H W' u r hr ↦ ?_⟩
    rw [Limits.pullback_factors_iff, Limits.prod.lift_snd] at hr; exact H u r hr
  have hQe : Q.Factors e := (hQ_iff _).mpr fun {W'} u r hr ↦ by
    simpa using (hallE_iff r).mp hr (𝟙 W') u
  let π : Y ⟶ (Q : C) := Q.factorThru e hQe
  have hπ : π ≫ Q.arrow = e := Q.factorThru_arrow e hQe
  have hfgπ : f ≫ π = g ≫ π := by
    apply (cancel_mono Q.arrow).mp
    rw [Category.assoc, Category.assoc, hπ, he_eq_iff]; exact hE_fg
  have hπ_univ_epi : ∀ {W Z : C} (q : W ⟶ (Q : C)) (u v : W ⟶ Z),
      (∀ {W' : C} (k : W' ⟶ W) (y : W' ⟶ Y), k ≫ q = y ≫ π → k ≫ u = k ≫ v) → u = v := by
    intro W Z q u v huv
    let U : Subobject PY.obj :=
      (Subobject.forall (Limits.prod.fst : Limits.prod PY.obj W ⟶ PY.obj)).obj
        (𝒞.subobjectHimp
          ((Subobject.pullback (Limits.prod.lift Limits.prod.fst
            (Limits.prod.snd ≫ q ≫ Q.arrow))).obj (Subobject.mk (Limits.diag PY.obj)))
          ((Subobject.pullback (Limits.prod.lift
            (Limits.prod.snd ≫ u) (Limits.prod.snd ≫ v))).obj (Subobject.mk (Limits.diag Z))))
    have hU_iff : ∀ {V : C} (b : V ⟶ PY.obj), U.Factors b ↔
        ∀ {W' : C} (t : W' ⟶ V) (w : W' ⟶ W),
          t ≫ b = w ≫ q ≫ Q.arrow → w ≫ u = w ≫ v := fun b ↦ by
      rw [forall_himp_prod_fst_factors_iff]
      refine ⟨fun H W' t w htw ↦ ?_, fun H W' t w hw ↦ ?_⟩
      · have h := H t w (by
          rw [Limits.pullback_factors_iff]
          convert (diag_factors_iff (t ≫ b) (w ≫ q ≫ Q.arrow)).mpr htw using 2
          apply Limits.prod.hom_ext <;> simp)
        rw [Limits.pullback_factors_iff] at h
        exact (diag_factors_iff _ _).mp (by convert h using 2; apply Limits.prod.hom_ext <;> simp)
      · rw [Limits.pullback_factors_iff] at hw ⊢
        have htw := (diag_factors_iff (t ≫ b) (w ≫ q ≫ Q.arrow)).mp
          (by convert hw using 2; apply Limits.prod.hom_ext <;> simp)
        convert (diag_factors_iff (w ≫ u) (w ≫ v)).mpr (H t w htw) using 2
        apply Limits.prod.hom_ext <;> simp
    let U₁ : Subobject (Limits.prod PY.obj (⊤_ C)) := (Subobject.pullback Limits.prod.fst).obj U
    let r_U : ⊤_ C ⟶ PPY.obj := PPY.transpose U₁.arrow
    have hrU_allE : allE.Factors r_U := by
      rw [hallE_iff]; intro W' t y
      rw [rel_mem_factors_iff PPY U₁, Limits.pullback_factors_iff, Limits.prod.lift_fst, hU_iff]
      intro W'' s w hsw
      refine huv w (s ≫ y) ?_
      apply (cancel_mono Q.arrow).mp
      rw [Category.assoc, Category.assoc, hπ, Category.assoc, ← hsw]
    have hq_fac : Q.Factors (q ≫ Q.arrow) := Subobject.factors_of_factors_right q
      (Subobject.factors_self Q)
    have hUq := (hQ_iff _).mp hq_fac (𝟙 W) (terminal.from W ≫ r_U)
      (Subobject.factors_of_factors_right (terminal.from W) hrU_allE)
    rw [Category.id_comp, rel_mem_factors_iff PPY U₁, Limits.pullback_factors_iff,
      Limits.prod.lift_fst, hU_iff] at hUq
    simpa using hUq (𝟙 W) (𝟙 W) rfl
  have hπ_epi : Epi π := ⟨fun {Z} u v huv ↦ hπ_univ_epi (𝟙 (Q : C)) u v fun k y hky ↦ by
    have := congrArg (y ≫ ·) huv
    rw [← Category.assoc, ← Category.assoc, ← hky, Category.comp_id] at this; exact this⟩
  have hdesc : ∀ {Z : C} (l : Y ⟶ Z), f ≫ l = g ≫ l → ∃! m : (Q : C) ⟶ Z, π ≫ m = l := by
    intro Z l hl
    let Γ : Subobject (Limits.prod (Q : C) Z) :=
      (Subobject.forall (Limits.prod.fst : Limits.prod (Limits.prod (Q : C) Z) Y ⟶
        Limits.prod (Q : C) Z)).obj
        (𝒞.subobjectHimp
          ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
            (Limits.prod.snd ≫ π))).obj (Subobject.mk (Limits.diag (Q : C))))
          ((Subobject.pullback (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
            (Limits.prod.snd ≫ l))).obj (Subobject.mk (Limits.diag Z))))
    have hΓ_iff : ∀ {W : C} (a : W ⟶ (Q : C)) (b : W ⟶ Z),
        Γ.Factors (Limits.prod.lift a b) ↔
          ∀ {W' : C} (k : W' ⟶ W) (y : W' ⟶ Y), k ≫ a = y ≫ π → k ≫ b = y ≫ l := fun a b ↦ by
      rw [forall_himp_prod_fst_factors_iff]
      refine ⟨fun H W' k y hka ↦ ?_, fun H W' k y hk ↦ ?_⟩
      · have h := H k y (by
          rw [Limits.pullback_factors_iff]
          convert (diag_factors_iff (k ≫ a) (y ≫ π)).mpr hka using 2
          apply Limits.prod.hom_ext <;> simp)
        rw [Limits.pullback_factors_iff] at h
        exact (diag_factors_iff _ _).mp (by convert h using 2; apply Limits.prod.hom_ext <;> simp)
      · rw [Limits.pullback_factors_iff] at hk ⊢
        have hka := (diag_factors_iff (k ≫ a) (y ≫ π)).mp
          (by convert hk using 2; apply Limits.prod.hom_ext <;> simp)
        convert (diag_factors_iff (k ≫ b) (y ≫ l)).mpr (H k y hka) using 2
        apply Limits.prod.hom_ext <;> simp
    let K : Subobject (Limits.prod Y Y) :=
      equalizerSubobject (Limits.prod.fst ≫ l) (Limits.prod.snd ≫ l)
    have hK_iff : ∀ {W : C} (a b : W ⟶ Y), K.Factors (Limits.prod.lift a b) ↔ a ≫ l = b ≫ l :=
      fun a b ↦ by rw [Limits.equalizerSubobject_factors_iff]; simp
    have hEK : E ≤ K := hE_min K ((hK_iff f g).mpr hl) (fun a ↦ (hK_iff a a).mpr rfl)
      (fun h ↦ (hK_iff _ _).mpr ((hK_iff _ _).mp h).symm)
      (fun h1 h2 ↦ (hK_iff _ _).mpr (((hK_iff _ _).mp h1).trans ((hK_iff _ _).mp h2)))
    have hΓ_fac : Γ.Factors (Limits.prod.lift π l) := (hΓ_iff _ _).mpr fun {W'} k y hky ↦ by
      have hke : k ≫ e = y ≫ e := by rw [← hπ, ← Category.assoc, hky, Category.assoc]
      exact (hK_iff k y).mp (Subobject.factors_of_le _ hEK ((he_eq_iff k y).mp hke))
    have hΓ_mono : ∀ {W : C} (a : W ⟶ (Q : C)) (b₁ b₂ : W ⟶ Z),
        Γ.Factors (Limits.prod.lift a b₁) → Γ.Factors (Limits.prod.lift a b₂) → b₁ = b₂ :=
      fun a b₁ b₂ h1 h2 ↦ hπ_univ_epi a b₁ b₂ fun k y hky ↦
        ((hΓ_iff _ _).mp h1 k y hky).trans ((hΓ_iff _ _).mp h2 k y hky).symm
    have hΓ_epi : Epi (Γ.arrow ≫ Limits.prod.fst) := by
      let γ : Y ⟶ (Γ : C) := Γ.factorThru (Limits.prod.lift π l) hΓ_fac
      have hγ : γ ≫ (Γ.arrow ≫ Limits.prod.fst) = π := by
        rw [← Category.assoc, Γ.factorThru_arrow, Limits.prod.lift_fst]
      exact epi_of_epi_fac hγ
    obtain ⟨m, hm, _⟩ := isIso_fst_of_functional_graph Γ hΓ_mono hΓ_epi
    exact ⟨m, (hm π l).mp hΓ_fac,
      fun m' hm' ↦ (cancel_epi π).mp (hm'.trans ((hm π l).mp hΓ_fac).symm)⟩
  let c : Cofork f g := Cofork.ofπ π hfgπ
  exact ⟨⟨c, Cofork.IsColimit.mk c (fun s ↦ (hdesc s.π s.condition).choose)
    (fun s ↦ (hdesc s.π s.condition).choose_spec.1)
    (fun s m hm ↦ (hdesc s.π s.condition).choose_spec.2 m hm)⟩⟩

/-- **Existence of Coequalizers**: every elementary topos admits all coequalizers
(`HasCoequalizers C`), constructed impredicatively via the minimal equivalence relation
containing a parallel pair and its quotient subobject inside the power object. -/
theorem hasCoequalizers_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] : HasCoequalizers C where
  has_colimit F := by
    have _ : HasCoequalizer (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right) := hasCoequalizer_of_isElementaryTopos _ _
    exact hasColimit_of_iso (diagramIsoParallelPair F)

/-- **Finite Cocompleteness**: every elementary topos admits all finite colimits
(`HasFiniteColimits C`). -/
theorem hasFiniteColimits_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] : HasFiniteColimits C :=
  have _ : HasInitial C := hasInitial_of_isElementaryTopos
  have _ : HasBinaryCoproducts C := hasBinaryCoproducts_of_isElementaryTopos
  have _ : HasCoequalizers C := hasCoequalizers_of_isElementaryTopos
  have _ : HasFiniteCoproducts C := hasFiniteCoproducts_of_has_binary_and_initial
  Limits.hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end FiniteColimits

/-! ### 2. Cartesian Closure from Power Objects -/

section CartesianClosed

private noncomputable def prodAssocSwapIso {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (A B X : C) : Limits.prod (Limits.prod A B) X ≅ Limits.prod B (Limits.prod A X) where
  hom := Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd)
  inv := Limits.prod.lift
    (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst) Limits.prod.fst)
    (Limits.prod.snd ≫ Limits.prod.snd)
  hom_inv_id := by apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
  inv_hom_id := by apply Limits.prod.hom_ext <;> [simp; apply Limits.prod.hom_ext <;> simp]

private noncomputable def expEvalSet {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (A B : C) :
    Limits.prod A (PowerObject.of (Limits.prod A B)).obj ⟶ (PowerObject.of B).obj :=
  (PowerObject.of B).transpose ((PowerObject.of (Limits.prod A B)).mem ≫
    (prodAssocSwapIso A B (PowerObject.of (Limits.prod A B)).obj).hom)

private noncomputable def expSubobject {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (A B : C) : Subobject (PowerObject.of (Limits.prod A B)).obj :=
  (Subobject.forall (Limits.prod.fst : Limits.prod (PowerObject.of (Limits.prod A B)).obj A ⟶
      (PowerObject.of (Limits.prod A B)).obj)).obj
    ((Subobject.pullback ((Limits.prod.braiding _ A).hom ≫ expEvalSet A B)).obj
      (Subobject.mk (PowerObject.of B).singleton))

private lemma mem_expEvalSet_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (A B : C) {W : C} (a : W ⟶ A) (b : W ⟶ B)
    (r : W ⟶ (PowerObject.of (Limits.prod A B)).obj) :
    (PowerObject.of B).memSubobject.Factors
        (Limits.prod.lift b (Limits.prod.lift a r ≫ expEvalSet A B)) ↔
      (PowerObject.of (Limits.prod A B)).memSubobject.Factors
        (Limits.prod.lift (Limits.prod.lift a b) r) := by
  let PAB := PowerObject.of (Limits.prod A B)
  let PB := PowerObject.of B
  change PB.memSubobject.Factors (Limits.prod.lift b (Limits.prod.lift a r ≫ expEvalSet A B)) ↔
    PAB.memSubobject.Factors (Limits.prod.lift (Limits.prod.lift a b) r)
  rw [rel_mem_factors_relEquiv_iff PB (expEvalSet A B), expEvalSet, PB.relEquiv_transpose,
    mk_factors_iff_exists, PowerObject.memSubobject_def, mk_factors_iff_exists]
  have hswap1 : Limits.prod.lift b (Limits.prod.lift a r) ≫ (prodAssocSwapIso A B PAB.obj).inv =
      Limits.prod.lift (Limits.prod.lift a b) r := by
    dsimp only [PAB]
    apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp [prodAssocSwapIso];
      simp [prodAssocSwapIso]]
  have hswap2 : Limits.prod.lift (Limits.prod.lift a b) r ≫ (prodAssocSwapIso A B PAB.obj).hom =
      Limits.prod.lift b (Limits.prod.lift a r) := by
    dsimp only [PAB]
    apply Limits.prod.hom_ext <;> [simp [prodAssocSwapIso];
      apply Limits.prod.hom_ext <;> simp [prodAssocSwapIso]]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [← hswap1, ← hk, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← hswap2, ← hk, Category.assoc]

private lemma expSubobject_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (A B : C) {W : C} (r : W ⟶ (PowerObject.of (Limits.prod A B)).obj) :
    (expSubobject A B).Factors r ↔ ∀ {W' : C} (u : W' ⟶ W) (a : W' ⟶ A),
      ∃ b : W' ⟶ B, b ≫ (PowerObject.of B).singleton =
        Limits.prod.lift a (u ≫ r) ≫ expEvalSet A B := by
  rw [expSubobject, forall_pullback_prod_fst_factors_iff]
  refine ⟨fun H W' u a ↦ ?_, fun H W' u a ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (mk_factors_iff_exists _ _).mp (H u a)
    refine ⟨b, hb.trans ?_⟩
    rw [← Category.assoc]; congr 1; apply Limits.prod.hom_ext <;> simp
  · obtain ⟨b, hb⟩ := H u a
    refine (mk_factors_iff_exists _ _).mpr ⟨b, hb.trans ?_⟩
    rw [← Category.assoc]; congr 1; apply Limits.prod.hom_ext <;> simp

private noncomputable def graphRel {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {A B W : C} (f : Limits.prod A W ⟶ B) :
    Limits.prod A W ⟶ Limits.prod (Limits.prod A B) W :=
  Limits.prod.lift (Limits.prod.lift Limits.prod.fst f) Limits.prod.snd

private lemma graphRel_mono {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {A B W : C} (f : Limits.prod A W ⟶ B) : Mono (graphRel f) :=
  ⟨fun {V} u v huv ↦ by
    apply Limits.prod.hom_ext
    · simpa [graphRel] using (huv =≫ Limits.prod.fst) =≫ Limits.prod.fst
    · simpa [graphRel] using huv =≫ Limits.prod.snd⟩

private noncomputable def graphTranspose {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W : C} (f : Limits.prod A W ⟶ B) :
    W ⟶ (PowerObject.of (Limits.prod A B)).obj :=
  have _ : Mono (graphRel f) := graphRel_mono f
  (PowerObject.of (Limits.prod A B)).transpose (graphRel f)

private lemma graphRel_factors_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W V : C} (f : Limits.prod A W ⟶ B)
    (a : V ⟶ A) (b : V ⟶ B) (w : V ⟶ W) :
    ((PowerObject.of (Limits.prod A B)).relEquiv W (graphTranspose f)).Factors
        (Limits.prod.lift (Limits.prod.lift a b) w) ↔ b = Limits.prod.lift a w ≫ f := by
  have _ : Mono (graphRel f) := graphRel_mono f
  dsimp [graphTranspose]
  rw [PowerObject.relEquiv_transpose, mk_factors_iff_exists]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hb ↦ ⟨Limits.prod.lift a w, ?_⟩⟩
  · have hk1 : k ≫ Limits.prod.fst = a := by
      simpa [graphRel] using (hk =≫ Limits.prod.fst) =≫ Limits.prod.fst
    have hk2 : k ≫ f = b := by
      simpa [graphRel] using (hk =≫ Limits.prod.fst) =≫ Limits.prod.snd
    have hk3 : k ≫ Limits.prod.snd = w := by simpa [graphRel] using hk =≫ Limits.prod.snd
    rw [← hk2, show k = Limits.prod.lift a w by apply Limits.prod.hom_ext <;> simp [hk1, hk3]]
  · apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;> simp [graphRel, hb]
    · simp [graphRel]

private lemma factors_prod_lift_eval_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W V : C} (r : W ⟶ (PowerObject.of (Limits.prod A B)).obj)
    (b : V ⟶ B) (a : V ⟶ A) (w : V ⟶ W) :
    ((PowerObject.of B).relEquiv (Limits.prod A W)
        (Limits.prod.map (𝟙 A) r ≫ expEvalSet A B)).Factors
        (Limits.prod.lift b (Limits.prod.lift a w)) ↔
      ((PowerObject.of (Limits.prod A B)).relEquiv W r).Factors
        (Limits.prod.lift (Limits.prod.lift a b) w) := by
  rw [← rel_mem_factors_relEquiv_iff (PowerObject.of B),
    ← rel_mem_factors_relEquiv_iff (PowerObject.of (Limits.prod A B)),
    ← mem_expEvalSet_iff A B a b (w ≫ r), ← Category.assoc (Limits.prod.lift a w),
    show Limits.prod.lift a w ≫ Limits.prod.map (𝟙 A) r = Limits.prod.lift a (w ≫ r) by
      apply Limits.prod.hom_ext <;> simp]

private lemma factors_prod_lift_singleton_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W V : C} (f : Limits.prod A W ⟶ B)
    (b : V ⟶ B) (a : V ⟶ A) (w : V ⟶ W) :
    ((PowerObject.of B).relEquiv (Limits.prod A W) (f ≫ (PowerObject.of B).singleton)).Factors
        (Limits.prod.lift b (Limits.prod.lift a w)) ↔ b = Limits.prod.lift a w ≫ f := by
  rw [← rel_mem_factors_relEquiv_iff (PowerObject.of B), ← Category.assoc,
    rel_mem_factors_relEquiv_iff (PowerObject.of B) (PowerObject.of B).singleton,
    PowerObject.relEquiv_singleton, diag_factors_iff]

private lemma exp_transpose_eq_iff {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W : C} (f : Limits.prod A W ⟶ B)
    (r : W ⟶ (PowerObject.of (Limits.prod A B)).obj) :
    f ≫ (PowerObject.of B).singleton = Limits.prod.map (𝟙 A) r ≫ expEvalSet A B ↔
      r = graphTranspose f := by
  let PAB := PowerObject.of (Limits.prod A B)
  have heq_iff : ∀ {S₁ S₂ : Subobject (Limits.prod B (Limits.prod A W))}, S₁ ≤ S₂ ↔
      ∀ {V : C} (b : V ⟶ B) (a : V ⟶ A) (w : V ⟶ W),
        S₁.Factors (Limits.prod.lift b (Limits.prod.lift a w)) →
        S₂.Factors (Limits.prod.lift b (Limits.prod.lift a w)) := fun {S₁ S₂} ↦
    ⟨fun hle _ b a w h ↦ Subobject.factors_of_le _ hle h, fun H ↦ (le_iff_forall_factors _ _).mpr
      fun {V} h hh ↦ by
        have hh' : S₁.Factors (Limits.prod.lift (h ≫ Limits.prod.fst)
            (Limits.prod.lift (h ≫ Limits.prod.snd ≫ Limits.prod.fst)
              (h ≫ Limits.prod.snd ≫ Limits.prod.snd))) := by
          convert hh using 1
          apply Limits.prod.hom_ext <;> [simp; apply Limits.prod.hom_ext <;> simp]
        convert H _ _ _ hh' using 1
        apply Limits.prod.hom_ext <;> [simp; apply Limits.prod.hom_ext <;> simp]⟩
  constructor
  · intro heq
    apply (PAB.relEquiv W).injective
    apply le_antisymm <;> rw [le_iff_forall_factors] <;> intro V h hh
    · have hh' : (PAB.relEquiv W r).Factors (Limits.prod.lift (Limits.prod.lift
          (h ≫ Limits.prod.fst ≫ Limits.prod.fst) (h ≫ Limits.prod.fst ≫ Limits.prod.snd))
          (h ≫ Limits.prod.snd)) := by
        convert hh using 1
        apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
      rw [← factors_prod_lift_eval_iff, ← heq, factors_prod_lift_singleton_iff] at hh'
      convert (graphRel_factors_iff f _ _ _).mpr hh' using 1
      apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
    · have hh' : (PAB.relEquiv W (graphTranspose f)).Factors (Limits.prod.lift (Limits.prod.lift
          (h ≫ Limits.prod.fst ≫ Limits.prod.fst) (h ≫ Limits.prod.fst ≫ Limits.prod.snd))
          (h ≫ Limits.prod.snd)) := by
        convert hh using 1
        apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
      rw [graphRel_factors_iff, ← factors_prod_lift_singleton_iff, heq,
        factors_prod_lift_eval_iff] at hh'
      convert hh' using 1
      apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext <;> simp; simp]
  · intro heq
    apply ((PowerObject.of B).relEquiv (Limits.prod A W)).injective
    refine le_antisymm (heq_iff.mpr fun b a w hh ↦ ?_) (heq_iff.mpr fun b a w hh ↦ ?_)
    · rw [factors_prod_lift_singleton_iff, ← graphRel_factors_iff f, ← heq,
        ← factors_prod_lift_eval_iff] at hh
      exact hh
    · rw [factors_prod_lift_eval_iff, heq, graphRel_factors_iff,
        ← factors_prod_lift_singleton_iff] at hh
      exact hh

private lemma expToFun_factors {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] {A B W : C} (f : Limits.prod A W ⟶ B) :
    (expSubobject A B).Factors (graphTranspose f) := by
  rw [expSubobject_factors_iff]
  intro W' u a
  refine ⟨Limits.prod.lift a u ≫ f, ?_⟩
  rw [Category.assoc, (exp_transpose_eq_iff f (graphTranspose f)).mpr rfl, ← Category.assoc]
  congr 1; apply Limits.prod.hom_ext <;> simp

/-- **Cartesian Closure from Power Objects**: in any finitely complete category `C` admitting
power objects (`[HasFiniteLimits C] [HasPowerObjects C]`), every binary product functor `A ⨯ -`
admits a right adjoint, constructed as the subobject of functional relations inside `P(A ⨯ B)`. -/
theorem isCartesianClosed_of_hasPowerObjects {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasPowerObjects C] (A : C) : (Limits.prod.functor.obj A).IsLeftAdjoint := by
  let invFn : ∀ {W B : C}, (W ⟶ (expSubobject A B : C)) → (Limits.prod A W ⟶ B) :=
    fun {_ _} g ↦ (((expSubobject_factors_iff A _ (g ≫ (expSubobject A _).arrow)).mp
      (Subobject.factors_comp_arrow g)) Limits.prod.snd Limits.prod.fst).choose
  have hinv_spec : ∀ {W B : C} (g : W ⟶ (expSubobject A B : C)),
      invFn g ≫ (PowerObject.of B).singleton =
        Limits.prod.map (𝟙 A) (g ≫ (expSubobject A B).arrow) ≫ expEvalSet A B := fun g ↦
    ((((expSubobject_factors_iff A _ _).mp (Subobject.factors_comp_arrow g))
      Limits.prod.snd Limits.prod.fst).choose_spec).trans
      (by congr 1; apply Limits.prod.hom_ext <;> simp)
  let e : ∀ W B : C, ((Limits.prod.functor.obj A).obj W ⟶ B) ≃ (W ⟶ (expSubobject A B : C)) :=
    fun W B ↦
    { toFun := fun f ↦ (expSubobject A B).factorThru (graphTranspose f) (expToFun_factors f)
      invFun := invFn
      left_inv := fun f ↦ by
        have hspec := (hinv_spec ((expSubobject A B).factorThru (graphTranspose f)
          (expToFun_factors f))).trans (by rw [(expSubobject A B).factorThru_arrow])
        apply (cancel_mono (PowerObject.of B).singleton).mp
        exact hspec.trans ((exp_transpose_eq_iff f (graphTranspose f)).mpr rfl).symm
      right_inv := fun g ↦ by
        dsimp only
        apply (cancel_mono (expSubobject A B).arrow).mp
        rw [(expSubobject A B).factorThru_arrow]
        exact ((exp_transpose_eq_iff (invFn g) (g ≫ (expSubobject A B).arrow)).mp
          (hinv_spec g)).symm }
  have he : ∀ W' W B (k : W' ⟶ W) (f : (Limits.prod.functor.obj A).obj W ⟶ B),
      e W' B ((Limits.prod.functor.obj A).map k ≫ f) = k ≫ e W B f := fun W' W B k f ↦ by
    dsimp [e]
    apply (cancel_mono (expSubobject A B).arrow).mp
    rw [(expSubobject A B).factorThru_arrow, Category.assoc, (expSubobject A B).factorThru_arrow]
    symm
    rw [← exp_transpose_eq_iff (Limits.prod.map (𝟙 A) k ≫ f) (k ≫ graphTranspose f),
      Category.assoc, (exp_transpose_eq_iff f (graphTranspose f)).mpr rfl, ← Category.assoc]
    congr 1; apply Limits.prod.hom_ext <;> simp
  exact Adjunction.isLeftAdjoint (Adjunction.adjunctionOfEquivRight e he)

end CartesianClosed

/-! ### 3. Slice Topoi, Local Cartesian Closure, and Universal Colimits -/

section SliceAndUniversalColimits

private lemma over_mono_left_of_mono {C : Type u} [Category.{v} C] {X : C} {A B : Over X}
    (r : A ⟶ B) [Mono r] : Mono r.left :=
  IsKernelPair.mono_of_isIso_fst ((IsKernelPair.id_of_mono r).map (Over.forget X))

private lemma overRel_mono {C : Type u} [Category.{v} C] [HasFiniteLimits C] {X : C}
    {A B R : Over X} (r : R ⟶ let _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits;
      Limits.prod B A) [Mono r] :
    Mono (let _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits
      Limits.prod.lift (r ≫ Limits.prod.fst (X := B) (Y := A)).left
        (r ≫ Limits.prod.snd (X := B) (Y := A)).left) := by
  let _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits
  have _ : Mono r.left := over_mono_left_of_mono r
  have hBA_pb : IsPullback (Limits.prod.fst (X := B) (Y := A)).left
      (Limits.prod.snd (X := B) (Y := A)).left B.hom A.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk _ _) (Limits.prodIsProd B A)
  refine ⟨fun {W} u v huv ↦ ?_⟩
  apply (cancel_mono r.left).mp
  apply hBA_pb.hom_ext
  · simpa using huv =≫ Limits.prod.fst
  · simpa using huv =≫ Limits.prod.snd

private noncomputable def overPowerObject {C : Type u} [Category.{v} C] [IsElementaryTopos C]
    {X : C} (B : Over X) :
    @PowerObject (Over X) _ Over.hasFiniteLimits B := by
  let _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let PB : PowerObject B.left := PowerObject.of B.left
  let xProj : Limits.prod (Limits.prod X PB.obj) B.left ⟶ X :=
    Limits.prod.fst ≫ Limits.prod.fst
  let sProj : Limits.prod (Limits.prod X PB.obj) B.left ⟶ PB.obj :=
    Limits.prod.fst ≫ Limits.prod.snd
  let bProj : Limits.prod (Limits.prod X PB.obj) B.left ⟶ B.left :=
    Limits.prod.snd
  let PX_sub : Subobject (Limits.prod X PB.obj) :=
    (Subobject.forall (Limits.prod.fst : Limits.prod (Limits.prod X PB.obj) B.left ⟶
      Limits.prod X PB.obj)).obj
      (𝒞.subobjectHimp
        ((Subobject.pullback (Limits.prod.lift bProj sProj)).obj PB.memSubobject)
        ((Subobject.pullback (Limits.prod.lift (bProj ≫ B.hom) xProj)).obj
          (Subobject.mk (Limits.diag X))))
  have hPX_iff : ∀ {V : C} (x : V ⟶ X) (s : V ⟶ PB.obj),
      PX_sub.Factors (Limits.prod.lift x s) ↔
        ∀ {W : C} (u : W ⟶ V) (b : W ⟶ B.left),
          PB.memSubobject.Factors (Limits.prod.lift b (u ≫ s)) → b ≫ B.hom = u ≫ x :=
    fun x s ↦ by
      rw [forall_himp_prod_fst_factors_iff]
      refine ⟨fun H W u b hb ↦ ?_, fun H W u b hb ↦ ?_⟩
      · have h := H u b (by
          rw [Limits.pullback_factors_iff]; convert hb using 1
          apply Limits.prod.hom_ext <;> simp [bProj, sProj])
        rw [Limits.pullback_factors_iff] at h
        exact (diag_factors_iff _ _).mp
          (by convert h using 1; apply Limits.prod.hom_ext <;> simp [bProj, xProj])
      · rw [Limits.pullback_factors_iff] at hb ⊢
        have hres := H u b (by
          convert hb using 1; apply Limits.prod.hom_ext <;> simp [bProj, sProj])
        convert (diag_factors_iff _ _).mpr hres using 1
        apply Limits.prod.hom_ext <;> simp [bProj, xProj]
  let PX : Over X := Over.mk (PX_sub.arrow ≫ Limits.prod.fst)
  let q_mem : (Limits.prod B PX).left ⟶ Limits.prod B.left PB.obj :=
    Limits.prod.lift (Limits.prod.fst (X := B) (Y := PX)).left
      ((Limits.prod.snd (X := B) (Y := PX)).left ≫ PX_sub.arrow ≫ Limits.prod.snd)
  let E_mem : Subobject (Limits.prod B PX).left :=
    (Subobject.pullback q_mem).obj PB.memSubobject
  let memDom : Over X := Over.mk (E_mem.arrow ≫ (Limits.prod B PX).hom)
  let mem : memDom ⟶ Limits.prod B PX := Over.homMk E_mem.arrow rfl
  have hmono_mem : Mono mem := (Over.forget X).mono_of_mono_map (by
    change Mono E_mem.arrow; infer_instance)
  let rRel : ∀ {A R : Over X}, (R ⟶ Limits.prod B A) → (R.left ⟶ Limits.prod B.left A.left) :=
    fun {A _} r ↦ Limits.prod.lift (r ≫ Limits.prod.fst (X := B) (Y := A)).left
      (r ≫ Limits.prod.snd (X := B) (Y := A)).left
  let transSub : ∀ {A R : Over X} (r : R ⟶ Limits.prod B A) [Mono r], A.left ⟶ PB.obj :=
    fun {_ _} r _ ↦ by have _ : Mono (rRel r) := overRel_mono r; exact PB.transpose (rRel r)
  let trans : ∀ {A R : Over X} (r : R ⟶ Limits.prod B A) [Mono r], A ⟶ PX :=
    fun {A _} r _ ↦
      have hPX_fac : PX_sub.Factors (Limits.prod.lift A.hom (transSub r)) := by
        rw [hPX_iff]
        intro W u b hb
        dsimp [transSub] at hb
        rw [rel_mem_factors_relEquiv_iff PB _, PB.relEquiv_transpose, mk_factors_iff_exists] at hb
        obtain ⟨k, hk⟩ := hb
        have hk1 : k ≫ (r ≫ Limits.prod.fst (X := B) (Y := A)).left = b := by
          simpa [rRel] using hk =≫ Limits.prod.fst
        have hk2 : k ≫ (r ≫ Limits.prod.snd (X := B) (Y := A)).left = u := by
          simpa [rRel] using hk =≫ Limits.prod.snd
        calc b ≫ B.hom = k ≫ (r ≫ Limits.prod.fst (X := B) (Y := A)).left ≫ B.hom := by
              rw [← hk1, Category.assoc]
          _ = k ≫ _ := by rw [Over.w (r ≫ Limits.prod.fst (X := B) (Y := A))]
          _ = k ≫ (r ≫ Limits.prod.snd (X := B) (Y := A)).left ≫ A.hom := by
              rw [Over.w (r ≫ Limits.prod.snd (X := B) (Y := A))]
          _ = u ≫ A.hom := by rw [← Category.assoc, hk2]
      Over.homMk (PX_sub.factorThru (Limits.prod.lift A.hom (transSub r)) hPX_fac) (by
        change PX_sub.factorThru _ hPX_fac ≫ PX_sub.arrow ≫ Limits.prod.fst = A.hom
        rw [← Category.assoc, PX_sub.factorThru_arrow, Limits.prod.lift_fst])
  have htrans_snd : ∀ {A R : Over X} (r : R ⟶ Limits.prod B A) [Mono r],
      (trans r).left ≫ PX_sub.arrow ≫ Limits.prod.snd = transSub r := by
    intro A R r _
    simp only [trans, Over.homMk_left, ← Category.assoc, PX_sub.factorThru_arrow,
      Limits.prod.lift_snd]
  have hmap_snd_assoc : ∀ {A : Over X} (t : A ⟶ PX) {Z : C} (z : PX.left ⟶ Z),
      (Limits.prod.map (𝟙 B) t).left ≫
        (Limits.prod.snd (X := B) (Y := PX)).left ≫ z =
      (Limits.prod.snd (X := B) (Y := A)).left ≫ t.left ≫ z := by
    intro A t Z z
    rw [← Category.assoc, ← Over.comp_left (Limits.prod.map (𝟙 B) t) Limits.prod.snd,
      Limits.prod.map_snd, Over.comp_left, Category.assoc]
  have hE_fac : ∀ {A R : Over X} (r : R ⟶ Limits.prod B A) [Mono r],
      E_mem.Factors (r ≫ Limits.prod.map (𝟙 B) (trans r)).left := fun {A R} r _ ↦ by
    have _ : Mono (rRel r) := overRel_mono r
    rw [Limits.pullback_factors_iff]
    have hq_eq : (r ≫ Limits.prod.map (𝟙 B) (trans r)).left ≫ q_mem =
        Limits.prod.lift (r ≫ Limits.prod.fst (X := B) (Y := A)).left
          ((r ≫ Limits.prod.snd (X := B) (Y := A)).left ≫ PB.transpose (rRel r)) := by
      apply Limits.prod.hom_ext
      · simp [q_mem, ← Over.comp_left]
      · simp only [q_mem, Category.assoc, Limits.prod.lift_snd, Over.comp_left]
        rw [hmap_snd_assoc (trans r), htrans_snd r]
    rw [hq_eq, rel_mem_factors_relEquiv_iff, PB.relEquiv_transpose]
    exact Subobject.mk_factors_self (rRel r)
  let transLift : ∀ {A R : Over X} (r : R ⟶ Limits.prod B A) [Mono r], R ⟶ memDom :=
    fun {A R} r _ ↦ Over.homMk (E_mem.factorThru _ (hE_fac r)) (by
      change E_mem.factorThru _ (hE_fac r) ≫ E_mem.arrow ≫ (Limits.prod B PX).hom = R.hom
      rw [← Category.assoc, E_mem.factorThru_arrow, Over.w])
  refine
    { obj := PX
      memDom := memDom
      mem := mem
      mono_mem := hmono_mem
      transpose := trans
      transposeLift := transLift
      isPullback := fun {A R} r _ ↦ ?_
      uniq := fun {A R} r _ l' t' ht' ↦ ?_ }
  · have _ : Mono (rRel r) := overRel_mono r
    have hBA_pb : IsPullback (Limits.prod.fst (X := B) (Y := A)).left
        (Limits.prod.snd (X := B) (Y := A)).left B.hom A.hom :=
      Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk _ _) (Limits.prodIsProd B A)
    have hw : r ≫ Limits.prod.map (𝟙 B) (trans r) = transLift r ≫ mem := by
      apply Over.OverMorphism.ext
      change (r ≫ Limits.prod.map (𝟙 B) (trans r)).left =
        E_mem.factorThru _ (hE_fac r) ≫ E_mem.arrow
      exact (E_mem.factorThru_arrow _ (hE_fac r)).symm
    have hcone_fac : ∀ c : PullbackCone (Limits.prod.map (𝟙 B) (trans r)) mem,
        ∃ k : c.pt.left ⟶ R.left, k ≫ rRel r = rRel c.fst := fun c ↦ by
      have hc_mem : PB.memSubobject.Factors
          (Limits.prod.lift (c.fst ≫ Limits.prod.fst (X := B) (Y := A)).left
            ((c.fst ≫ Limits.prod.snd (X := B) (Y := A)).left ≫ PB.transpose (rRel r))) := by
        have hq : Limits.prod.lift (c.fst ≫ Limits.prod.fst (X := B) (Y := A)).left
            ((c.fst ≫ Limits.prod.snd (X := B) (Y := A)).left ≫ PB.transpose (rRel r)) =
            (c.snd.left ≫ E_mem.arrow) ≫ q_mem := by
          have hcond : (c.fst ≫ Limits.prod.map (𝟙 B) (trans r)).left =
              c.snd.left ≫ E_mem.arrow := congrArg CommaMorphism.left c.condition
          rw [← hcond]
          apply Limits.prod.hom_ext
          · simp [q_mem, ← Over.comp_left]
          · simp only [q_mem, Category.assoc, Limits.prod.lift_snd, Over.comp_left]
            rw [hmap_snd_assoc (trans r), htrans_snd r]
        rw [hq, Category.assoc]
        exact Subobject.factors_of_factors_right c.snd.left
          (by rw [← Limits.pullback_factors_iff]; exact Subobject.factors_self E_mem)
      rw [rel_mem_factors_relEquiv_iff, PB.relEquiv_transpose, mk_factors_iff_exists] at hc_mem
      exact hc_mem
    have hk_fst : ∀ (c : PullbackCone (Limits.prod.map (𝟙 B) (trans r)) mem)
        (k : c.pt.left ⟶ R.left), k ≫ rRel r = rRel c.fst → k ≫ r.left = c.fst.left :=
      fun c k hk ↦ by
        apply hBA_pb.hom_ext
        · simpa [rRel] using hk =≫ Limits.prod.fst
        · simpa [rRel] using hk =≫ Limits.prod.snd
    refine IsPullback.of_isLimit' ⟨hw⟩ ?_
    refine PullbackCone.IsLimit.mk hw
      (fun c ↦ Over.homMk (hcone_fac c).choose (by
        rw [← Over.w r, ← Category.assoc, hk_fst c _ (hcone_fac c).choose_spec, Over.w c.fst]))
      (fun c ↦ Over.OverMorphism.ext (hk_fst c _ (hcone_fac c).choose_spec))
      (fun c ↦ by
        apply (cancel_mono mem).mp
        rw [Category.assoc, ← hw, ← Category.assoc,
          show (Over.homMk (hcone_fac c).choose _ : c.pt ⟶ R) ≫ r = c.fst from
            Over.OverMorphism.ext (hk_fst c _ (hcone_fac c).choose_spec), c.condition])
      (fun c m hm1 _ ↦ (cancel_mono r).mp (hm1.trans
        (Over.OverMorphism.ext (hk_fst c _ (hcone_fac c).choose_spec)).symm))
  · have _ : Mono (rRel r) := overRel_mono r
    have hBA_pb : IsPullback (Limits.prod.fst (X := B) (Y := A)).left
        (Limits.prod.snd (X := B) (Y := A)).left B.hom A.hom :=
      Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk _ _) (Limits.prodIsProd B A)
    let t₀' : A.left ⟶ PB.obj := t'.left ≫ PX_sub.arrow ≫ Limits.prod.snd
    have hmap_fst : (Limits.prod.map (𝟙 B) t').left ≫
        (Limits.prod.fst (X := B) (Y := PX)).left =
        (Limits.prod.fst (X := B) (Y := A)).left := by
      rw [← Over.comp_left (Limits.prod.map (𝟙 B) t') Limits.prod.fst,
        Limits.prod.map_fst, Category.comp_id]
    have ht₀' : t₀' = PB.transpose (rRel r) := by
      apply (PB.relEquiv A.left).injective
      rw [PB.relEquiv_transpose]
      apply le_antisymm <;> rw [le_iff_forall_factors] <;> intro W h hh
      · rw [PB.relEquiv_apply, Limits.pullback_factors_iff] at hh
        have hh_mem : PB.memSubobject.Factors
            (Limits.prod.lift (h ≫ Limits.prod.fst) ((h ≫ Limits.prod.snd) ≫ t₀')) := by
          convert hh using 1
          apply Limits.prod.hom_ext <;> simp
        have ht'_px : PX_sub.Factors (t'.left ≫ PX_sub.arrow) := Subobject.factors_comp_arrow _
        have ht'_lift : t'.left ≫ PX_sub.arrow = Limits.prod.lift A.hom t₀' := by
          apply Limits.prod.hom_ext
          · simpa [PX] using Over.w t'
          · simp [t₀']
        rw [ht'_lift, hPX_iff] at ht'_px
        have hhom_eq : (h ≫ Limits.prod.fst) ≫ B.hom = (h ≫ Limits.prod.snd) ≫ A.hom :=
          ht'_px (h ≫ Limits.prod.snd) (h ≫ Limits.prod.fst) hh_mem
        let W₀ : Over X := Over.mk ((h ≫ Limits.prod.fst) ≫ B.hom)
        let z_left : W ⟶ (Limits.prod B A).left :=
          hBA_pb.lift (h ≫ Limits.prod.fst) (h ≫ Limits.prod.snd) hhom_eq
        let z : W₀ ⟶ Limits.prod B A := Over.homMk z_left (by
          rw [← Over.w (Limits.prod.fst (X := B) (Y := A)), ← Category.assoc,
            hBA_pb.lift_fst]; rfl)
        have hz_left : z.left = z_left := rfl
        have hzq_eq : (z ≫ Limits.prod.map (𝟙 B) t').left ≫ q_mem =
            Limits.prod.lift (h ≫ Limits.prod.fst) ((h ≫ Limits.prod.snd) ≫ t₀') := by
          apply Limits.prod.hom_ext
          · simp only [q_mem, Limits.prod.lift_fst, Category.assoc, Over.comp_left, hmap_fst,
              hz_left]
            exact hBA_pb.lift_fst _ _ _
          · simp only [q_mem, Limits.prod.lift_snd, Category.assoc, Over.comp_left]
            rw [hmap_snd_assoc t', hz_left]
            have hz2 : z_left ≫ (Limits.prod.snd (X := B) (Y := A)).left = h ≫ Limits.prod.snd :=
              hBA_pb.lift_snd _ _ _
            rw [← Category.assoc z_left, hz2, Category.assoc]
        have hz_mem : E_mem.Factors (z ≫ Limits.prod.map (𝟙 B) t').left := by
          rw [Limits.pullback_factors_iff, hzq_eq]; exact hh_mem
        let m : W₀ ⟶ memDom := Over.homMk (E_mem.factorThru _ hz_mem) (by
          change E_mem.factorThru _ hz_mem ≫ E_mem.arrow ≫ (Limits.prod B PX).hom = W₀.hom
          rw [← Category.assoc, E_mem.factorThru_arrow, Over.w])
        have hzm : z ≫ Limits.prod.map (𝟙 B) t' = m ≫ mem := by
          apply Over.OverMorphism.ext
          change (z ≫ Limits.prod.map (𝟙 B) t').left = E_mem.factorThru _ hz_mem ≫ E_mem.arrow
          exact (E_mem.factorThru_arrow _ hz_mem).symm
        let k : W₀ ⟶ R := ht'.lift z m hzm
        have hkr : k ≫ r = z := ht'.lift_fst z m hzm
        rw [mk_factors_iff_exists]
        refine ⟨k.left, ?_⟩
        apply Limits.prod.hom_ext
        · simp only [rRel, Category.assoc, Limits.prod.lift_fst]
          rw [Over.comp_left, ← Category.assoc, ← Over.comp_left k r, hkr]
          exact hBA_pb.lift_fst _ _ _
        · simp only [rRel, Category.assoc, Limits.prod.lift_snd]
          rw [Over.comp_left, ← Category.assoc, ← Over.comp_left k r, hkr]
          exact hBA_pb.lift_snd _ _ _
      · rw [mk_factors_iff_exists] at hh
        obtain ⟨k, hk⟩ := hh
        let W₀ : Over X := Over.mk (k ≫ R.hom)
        let k_over : W₀ ⟶ R := Over.homMk k rfl
        have hk_left : k_over.left = k := rfl
        have hk_cond : (k_over ≫ r ≫ Limits.prod.map (𝟙 B) t').left =
            (k_over ≫ l').left ≫ E_mem.arrow := by
          simpa [mem, ← Category.assoc] using congrArg CommaMorphism.left (k_over ≫= ht'.w)
        have hk_mem : PB.memSubobject.Factors
            ((k_over ≫ r ≫ Limits.prod.map (𝟙 B) t').left ≫ q_mem) := by
          rw [hk_cond, Category.assoc]
          exact Subobject.factors_of_factors_right (k_over ≫ l').left
            (by rw [← Limits.pullback_factors_iff]; exact Subobject.factors_self E_mem)
        have hk1 : k ≫ (r ≫ Limits.prod.fst (X := B) (Y := A)).left = h ≫ Limits.prod.fst := by
          simpa [rRel] using hk =≫ Limits.prod.fst
        have hk2 : k ≫ (r ≫ Limits.prod.snd (X := B) (Y := A)).left = h ≫ Limits.prod.snd := by
          simpa [rRel] using hk =≫ Limits.prod.snd
        have hkq_eq : (k_over ≫ r ≫ Limits.prod.map (𝟙 B) t').left ≫ q_mem =
            h ≫ Limits.prod.map (𝟙 B.left) t₀' := by
          apply Limits.prod.hom_ext
          · simp only [q_mem, Category.assoc, Over.comp_left, Limits.prod.lift_fst,
              Limits.prod.map_fst, Category.comp_id, hmap_fst, hk_left]
            rw [← Over.comp_left r Limits.prod.fst]
            exact hk1
          · simp only [q_mem, Category.assoc, Over.comp_left, Limits.prod.lift_snd,
              Limits.prod.map_snd]
            rw [hmap_snd_assoc t', hk_left, ← Category.assoc r.left,
              ← Over.comp_left r Limits.prod.snd, ← Category.assoc k, hk2, Category.assoc]
        rw [PB.relEquiv_apply, Limits.pullback_factors_iff, ← hkq_eq]
        exact hk_mem
    apply Over.OverMorphism.ext
    apply (cancel_mono PX_sub.arrow).mp
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact (Over.w t').trans (Over.w (trans r)).symm
    · rw [Category.assoc, Category.assoc]
      exact ht₀'.trans ((htrans_snd r).trans (by dsimp [transSub])).symm

private theorem overHasPowerObjects {C : Type u} [Category.{v} C] [IsElementaryTopos C] (X : C) :
    @HasPowerObjects (Over X) _ Over.hasFiniteLimits :=
  let _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits
  ⟨fun B ↦ ⟨overPowerObject B⟩⟩

/-- **Local Cartesian Closure**: every Lawvere–Tierney elementary topos equipped with chosen
pullbacks is locally Cartesian closed (`PaperLib.CategoryTheory.IsLocallyCartesianClosed C`),
proved by constructing internal power objects in every slice category `Over X`. -/
theorem isLocallyCartesianClosed_of_isElementaryTopos (C : Type u) [Category.{v} C]
    [IsElementaryTopos C] [ChosenPullbacks C] :
    PaperLib.CategoryTheory.IsLocallyCartesianClosed C := by
  let _ := ChosenPullbacksAlong.cartesianMonoidalCategoryOver (C := C)
  rw [PaperLib.CategoryTheory.isLocallyCartesianClosed_iff_forall_nonempty_monoidalClosed_over]
  intro X
  have _ : HasFiniteLimits (Over X) := Over.hasFiniteLimits
  have _ : HasPowerObjects (Over X) := overHasPowerObjects X
  refine ⟨⟨fun A ↦ ?_⟩⟩
  have _ : (Limits.prod.functor.obj A).IsLeftAdjoint :=
    isCartesianClosed_of_hasPowerObjects A
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj A)
  exact ⟨_, adj.ofNatIsoLeft (CartesianMonoidalCategory.tensorLeftIsoProd A).symm⟩

/-- **Slice Pullbacks Are Left Adjoints**: in any elementary topos `C`, the base-change functor
`Over.pullback f : Over X ⥤ Over Y` along any morphism `f : Y ⟶ X` is a left adjoint, without
requiring a global `ChosenPullbacks C` instance. -/
theorem Over.isLeftAdjoint_pullback_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {Y X : C} (f : Y ⟶ X) : (Over.pullback f).IsLeftAdjoint := by
  let _ : ChosenPullbacks C := fun {_ _} g ↦ ChosenPullbacksAlong.ofHasPullbacksAlong g
  exact PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mp
    (isLocallyCartesianClosed_of_isElementaryTopos C) f

/-- **Universal Colimits of Any Shape**: in an elementary topos `C`, every shape `J` admitting
colimits in `C` has universal colimits (`HasUniversalColimitsOfShape J C`), because every slice
pullback functor `Over.pullback f` is a left adjoint and therefore preserves all colimits. -/
theorem hasUniversalColimitsOfShape_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    HasUniversalColimitsOfShape J C := by
  rw [hasUniversalColimitsOfShape_iff_forall_preservesColimitsOfShape_pullback]
  intro T S f
  have _ : (Over.pullback f).IsLeftAdjoint :=
    Over.isLeftAdjoint_pullback_of_isElementaryTopos f
  have _ : PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
    (Adjunction.ofIsLeftAdjoint (Over.pullback f)).leftAdjoint_preservesColimits
  infer_instance

/-- **Universality of Any Colimit Cocone**: in an elementary topos `C`, every colimit cocone `c`
over a diagram `F : J ⥤ C` is a universal colimit (`IsUniversalColimit c`). -/
theorem isUniversalColimit_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {J : Type w} [Category.{w'} J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c := by
  rw [isUniversalColimit_iff_preservesColimit_pullback_toOver_of_hasBinaryProducts]
  refine ⟨⟨hc⟩, fun T f ↦ ?_⟩
  have _ : (Over.pullback f).IsLeftAdjoint :=
    Over.isLeftAdjoint_pullback_of_isElementaryTopos f
  have _ : PreservesColimitsOfSize.{w', w} (Over.pullback f) :=
    (Adjunction.ofIsLeftAdjoint (Over.pullback f)).leftAdjoint_preservesColimits
  infer_instance

end SliceAndUniversalColimits

/-! ### 4. Pushouts Along Monomorphisms and Adhesiveness -/

section VanKampenAndAdhesive

private lemma mono_fst_of_isPullback {C : Type u} [Category.{v} C] {P X Y Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback fst snd f g) [Mono g] : Mono fst where
  right_cancellation {W} u v huv :=
    pb.hom_ext huv ((cancel_mono g).mp (by
      rw [Category.assoc, Category.assoc, ← pb.w, reassoc_of% huv]))

/-- **Johnstone A2.4.3**: in any elementary topos `C`, every pushout square along a monomorphism
`m : A ⟶ C₀` is also a pullback square, and the opposite cobase-change morphism `n : B ⟶ D` is a
monomorphism. -/
theorem isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos
    {C : Type u} [Category.{v} C] [IsElementaryTopos C]
    {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    [Mono m] (H : IsPushout f m n g) : IsPullback f m n g ∧ Mono n := by
  let PB : PowerObject B := PowerObject.of B
  let fm : A ⟶ Limits.prod B C₀ := Limits.prod.lift f m
  have _ : Mono fm := mono_of_mono_fac (Limits.prod.lift_snd f m)
  let r : C₀ ⟶ PB.obj := PB.transpose fm
  have hmr : f ≫ PB.singleton = m ≫ r := by
    symm
    apply (PB.relEquiv A).injective
    rw [PB.relEquiv_comp, PB.relEquiv_comp, PB.relEquiv_transpose, PB.relEquiv_singleton]
    apply le_antisymm <;> rw [le_iff_forall_factors] <;> intro W h hh
    · rw [Limits.pullback_factors_iff, mk_factors_iff_exists] at hh ⊢
      obtain ⟨k, hk⟩ := hh
      have hk1 : k ≫ f = h ≫ Limits.prod.fst := by simpa [fm] using hk =≫ Limits.prod.fst
      have hk2 : k = h ≫ Limits.prod.snd :=
        (cancel_mono m).mp (by simpa [fm, Category.assoc] using hk =≫ Limits.prod.snd)
      refine ⟨h ≫ Limits.prod.fst, ?_⟩
      apply Limits.prod.hom_ext <;> simp [← hk1, hk2]
    · rw [Limits.pullback_factors_iff, mk_factors_iff_exists] at hh ⊢
      obtain ⟨k, hk⟩ := hh
      have hk1 : k = h ≫ Limits.prod.fst := by
        simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.fst
      have hk2 : k = (h ≫ Limits.prod.snd) ≫ f := by
        simpa [Limits.diag, Category.assoc] using hk =≫ Limits.prod.snd
      refine ⟨h ≫ Limits.prod.snd, ?_⟩
      apply Limits.prod.hom_ext
      · simpa [fm] using hk2.symm.trans hk1
      · simp [fm]
  let φ : D ⟶ PB.obj := H.desc PB.singleton r hmr
  have hn : n ≫ φ = PB.singleton := H.inl_desc PB.singleton r hmr
  have hg : g ≫ φ = r := H.inr_desc PB.singleton r hmr
  have hcone : ∀ c : PullbackCone n g, ∃ k : c.pt ⟶ A, k ≫ fm = Limits.prod.lift c.fst c.snd :=
    fun c ↦ by
      have hc_eq : c.fst ≫ PB.singleton = c.snd ≫ r := by
        rw [← hn, ← hg, ← Category.assoc, c.condition, Category.assoc]
      have hc_mem : PB.memSubobject.Factors (Limits.prod.lift c.fst (c.snd ≫ r)) := by
        rw [← hc_eq, rel_mem_factors_relEquiv_iff PB PB.singleton, PB.relEquiv_singleton,
          diag_factors_iff]
      rw [rel_mem_factors_relEquiv_iff PB r, PB.relEquiv_transpose, mk_factors_iff_exists]
        at hc_mem
      exact hc_mem
  refine ⟨IsPullback.of_isLimit' H.toCommSq ?_, mono_of_mono_fac hn⟩
  refine PullbackCone.IsLimit.mk H.w (fun c ↦ (hcone c).choose)
    (fun c ↦ by simpa [fm] using (hcone c).choose_spec =≫ Limits.prod.fst)
    (fun c ↦ by simpa [fm] using (hcone c).choose_spec =≫ Limits.prod.snd)
    (fun c k _ hk2 ↦ by
      have hm : (hcone c).choose ≫ m = c.snd := by
        simpa [fm] using (hcone c).choose_spec =≫ Limits.prod.snd
      exact (cancel_mono m).mp (hk2.trans hm.symm))

private lemma isPushout_of_isPullback_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {W X Y Z W' X' Y' Z' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    {αW : W' ⟶ W} {αX : X' ⟶ X} {αY : Y' ⟶ Y} {αZ : Z' ⟶ Z}
    (H : IsPushout f g h i) (hf : IsPullback f' αW αX f) (hg : IsPullback g' αW αY g)
    (hh : IsPullback h' αX αZ h) (hi : IsPullback i' αY αZ i) (cs : CommSq f' g' h' i') :
    IsPushout f' g' h' i' := by
  have hc := isUniversalColimit_of_isElementaryTopos H.isColimit
  let α : span f' g' ⟶ span f g :=
    { app := by rintro (_ | _ | _); exacts [αW, αX, αY]
      naturality := by
        rintro j _ (_ | _ | _)
        · simp
        · exact hf.w
        · exact hg.w }
  have hα : α.Equifibered := by
    rintro j _ (_ | _ | _)
    · dsimp [α]; simp_rw [Functor.map_id]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
    · exact hf
    · exact hg
  have hw : α ≫ (PushoutCocone.mk h i H.w).ι =
      (PushoutCocone.mk h' i' cs.w).ι ≫ (Functor.const WalkingSpan).map αZ := by
    ext (_ | _ | _)
    · simp [α, hf.w_assoc, hh.w]
    · exact hh.w.symm
    · exact hi.w.symm
  have ⟨hc'⟩ := hc (PushoutCocone.mk h' i' cs.w) α αZ hw hα (by
    rintro (_ | _ | _)
    · dsimp; rw [PushoutCocone.condition_zero]; exact hf.paste_horiz hh
    · exact hh
    · exact hi)
  exact IsPushout.of_isColimit' cs hc'

private lemma pushout_mono_toposSup_eq_top {C : Type u} [Category.{v} C] [IsElementaryTopos C]
    {W' X' Y' Z' T : C} {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    (H' : IsPushout f' g' h' i') [Mono f'] {p q : T ⟶ X'} (hpq : p ≫ h' = q ≫ h') :
    ⊤ ≤ Subobject.toposSup (equalizerSubobject p q)
      ((Subobject.pullback p).obj (Subobject.mk f')) := by
  let PX' : PowerObject X' := PowerObject.of X'
  let S₁ : Subobject (Limits.prod X' X') := Subobject.mk (Limits.diag X')
  let S₂ : Subobject (Limits.prod X' X') :=
    (Subobject.pullback Limits.prod.fst).obj (Subobject.mk f')
  let R_X : Subobject (Limits.prod X' X') := Subobject.toposSup S₁ S₂
  let ψ_X : X' ⟶ PX'.obj := PX'.transpose R_X.arrow
  let F_c : Subobject (Limits.prod X' (⊤_ C)) :=
    (Subobject.pullback Limits.prod.fst).obj (Subobject.mk f')
  let ψ_Y : Y' ⟶ PX'.obj := terminal.from Y' ≫ PX'.transpose F_c.arrow
  have hcomm : f' ≫ ψ_X = g' ≫ ψ_Y := by
    apply (PX'.relEquiv W').injective
    have hg_term : g' ≫ ψ_Y = terminal.from W' ≫ PX'.transpose F_c.arrow := by
      rw [← Category.assoc, Subsingleton.elim (g' ≫ terminal.from Y') (terminal.from W')]
    rw [PX'.relEquiv_comp, PX'.relEquiv_transpose, Subobject.mk_arrow,
      Subobject.pullback_toposSup, hg_term, PX'.relEquiv_comp, PX'.relEquiv_transpose,
      Subobject.mk_arrow]
    have hS₂_W : (Subobject.pullback (Limits.prod.map (𝟙 X') f')).obj S₂ =
        (Subobject.pullback (Limits.prod.map (𝟙 X') (terminal.from W'))).obj F_c := by
      dsimp [S₂, F_c]
      rw [← Subobject.pullback_comp, ← Subobject.pullback_comp,
        Limits.prod.map_fst, Limits.prod.map_fst, Category.comp_id]
    have hS₁_le : (Subobject.pullback (Limits.prod.map (𝟙 X') f')).obj S₁ ≤
        (Subobject.pullback (Limits.prod.map (𝟙 X') f')).obj S₂ := by
      rw [le_iff_forall_factors]; intro V h hh
      rw [Limits.pullback_factors_iff] at hh
      have hh' : S₁.Factors (Limits.prod.lift (h ≫ Limits.prod.fst)
          ((h ≫ Limits.prod.snd) ≫ f')) := by
        convert hh using 1; apply Limits.prod.hom_ext <;> simp
      have h1 := (diag_factors_iff _ _).mp hh'
      dsimp [S₂]; rw [Limits.pullback_factors_iff, Limits.pullback_factors_iff]
      exact (mk_factors_iff_exists _ _).mpr ⟨h ≫ Limits.prod.snd, by
        simpa [Category.assoc] using h1.symm⟩
    rw [hS₂_W] at hS₁_le ⊢
    exact le_antisymm (Subobject.toposSup_le hS₁_le le_rfl) (Subobject.le_toposSup_right _ _)
  let φ : Z' ⟶ PX'.obj := H'.desc ψ_X ψ_Y hcomm
  have hψ_eq : p ≫ ψ_X = q ≫ ψ_X := by
    rw [← H'.inl_desc ψ_X ψ_Y hcomm, ← Category.assoc, hpq, Category.assoc]
  have hp_mem : PX'.memSubobject.Factors (Limits.prod.lift p (p ≫ ψ_X)) := by
    rw [rel_mem_factors_relEquiv_iff PX' ψ_X, PX'.relEquiv_transpose, Subobject.mk_arrow]
    exact Subobject.factors_of_le _ (Subobject.le_toposSup_left S₁ S₂)
      ((diag_factors_iff p p).mpr rfl)
  rw [hψ_eq, rel_mem_factors_relEquiv_iff PX' ψ_X, PX'.relEquiv_transpose, Subobject.mk_arrow]
    at hp_mem
  have htop_R : (Subobject.pullback (Limits.prod.lift p q)).obj R_X = ⊤ :=
    (pullback_eq_top_iff_factors R_X _).mpr hp_mem
  rw [← htop_R]
  dsimp [R_X]
  rw [Subobject.pullback_toposSup]
  have hpb1 : (Subobject.pullback (Limits.prod.lift p q)).obj S₁ = equalizerSubobject p q := by
    apply le_antisymm <;> rw [le_iff_forall_factors] <;> intro V h hh
    · rw [Limits.pullback_factors_iff] at hh
      have hh' : S₁.Factors (Limits.prod.lift (h ≫ p) (h ≫ q)) := by
        convert hh using 1; apply Limits.prod.hom_ext <;> simp
      rw [Limits.equalizerSubobject_factors_iff]
      exact (diag_factors_iff _ _).mp hh'
    · rw [Limits.equalizerSubobject_factors_iff] at hh
      rw [Limits.pullback_factors_iff]
      convert (diag_factors_iff (h ≫ p) (h ≫ q)).mpr hh using 1
      apply Limits.prod.hom_ext <;> simp
  have hpb2 : (Subobject.pullback (Limits.prod.lift p q)).obj S₂ =
      (Subobject.pullback p).obj (Subobject.mk f') := by
    dsimp [S₂]; rw [← Subobject.pullback_comp, Limits.prod.lift_fst]
  rw [hpb1, hpb2]

private lemma isPushout_isVanKampen_of_mono {C : Type u} [Category.{v} C] [IsElementaryTopos C]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono f] (H : IsPushout f g h i) : H.IsVanKampen := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hf hg sq_h sq_i cs
  refine ⟨fun H' ↦ ?_, fun ⟨hh, hi⟩ ↦
    isPushout_of_isPullback_isElementaryTopos H hf hg hh hi cs⟩
  have _ : Mono f' := mono_fst_of_isPullback hf
  obtain ⟨H'_pb_flip, hmono_i'⟩ :=
    isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos H'.flip
  have H'_pb : IsPullback f' g' h' i' := H'_pb_flip.flip
  let X'' := pullback αZ h
  let h'' : X'' ⟶ Z' := pullback.fst αZ h
  let βX : X'' ⟶ X := pullback.snd αZ h
  have hpb_X : IsPullback h'' βX αZ h := IsPullback.of_hasPullback αZ h
  let Y'' := pullback αZ i
  let i'' : Y'' ⟶ Z' := pullback.fst αZ i
  let βY : Y'' ⟶ Y := pullback.snd αZ i
  have hpb_Y : IsPullback i'' βY αZ i := IsPullback.of_hasPullback αZ i
  let W'' := pullback βX f
  let f'' : W'' ⟶ X'' := pullback.fst βX f
  let βW : W'' ⟶ W := pullback.snd βX f
  have hpb_W_f : IsPullback f'' βW βX f := IsPullback.of_hasPullback βX f
  have _ : Mono f'' := mono_fst_of_isPullback hpb_W_f
  let g'' : W'' ⟶ Y'' := hpb_Y.lift (f'' ≫ h'') (βW ≫ g) (by
    rw [Category.assoc, hpb_X.w, ← Category.assoc, hpb_W_f.w, Category.assoc, H.w,
      ← Category.assoc])
  have hg''_i : g'' ≫ i'' = f'' ≫ h'' := hpb_Y.lift_fst _ _ _
  have hg''_β : g'' ≫ βY = βW ≫ g := hpb_Y.lift_snd _ _ _
  have hpb_W_g : IsPullback g'' βW βY g := by
    refine IsPullback.of_right' ?_ hpb_Y
    rw [← H.w]
    exact hpb_W_f.paste_horiz hpb_X
  have H'' : IsPushout f'' g'' h'' i'' :=
    isPushout_of_isPullback_isElementaryTopos H hpb_W_f hpb_W_g hpb_X hpb_Y ⟨hg''_i.symm⟩
  obtain ⟨H''_pb_flip, hmono_i''⟩ :=
    isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos H''.flip
  have H''_pb : IsPullback f'' g'' h'' i'' := H''_pb_flip.flip
  let uX : X' ⟶ X'' := hpb_X.lift h' αX sq_h.w
  have huX_h : uX ≫ h'' = h' := hpb_X.lift_fst _ _ _
  have huX_β : uX ≫ βX = αX := hpb_X.lift_snd _ _ _
  let uY : Y' ⟶ Y'' := hpb_Y.lift i' αY sq_i.w
  have huY_i : uY ≫ i'' = i' := hpb_Y.lift_fst _ _ _
  have huY_β : uY ≫ βY = αY := hpb_Y.lift_snd _ _ _
  let uW : W' ⟶ W'' := hpb_W_f.lift (f' ≫ uX) αW (by
    rw [Category.assoc, huX_β, hf.w])
  have huW_f : uW ≫ f'' = f' ≫ uX := hpb_W_f.lift_fst _ _ _
  have huW_β : uW ≫ βW = αW := hpb_W_f.lift_snd _ _ _
  have huW_g : uW ≫ g'' = g' ≫ uY := by
    apply hpb_Y.hom_ext
    · rw [Category.assoc, hg''_i, ← Category.assoc, huW_f, Category.assoc, huX_h, cs.w,
        Category.assoc, huY_i]
    · rw [Category.assoc, hg''_β, ← Category.assoc, huW_β, Category.assoc, huY_β, hg.w]
  have sq_uW_X : IsPullback f' uW uX f'' :=
    IsPullback.of_bot (by rw [huW_β, huX_β]; exact hf) huW_f.symm hpb_W_f
  have sq_uW_Y : IsPullback g' uW uY g'' :=
    IsPullback.of_bot (by rw [huW_β, huY_β]; exact hg) huW_g.symm hpb_W_g
  have hpb_i : IsPullback (𝟙 Y') uY i' i'' := by
    refine IsPullback.of_isLimit' ⟨by rw [Category.id_comp, huY_i]⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun c ↦ c.fst)
      (fun _ ↦ Category.comp_id _)
      (fun c ↦ (cancel_mono i'').mp (by rw [Category.assoc, huY_i, c.condition]))
      (fun _ _ hm1 _ ↦ by simpa using hm1)
  have hpb_h : IsPullback f' (g' ≫ uY) h' i'' := by
    refine IsPullback.of_isLimit' ⟨by rw [cs.w, Category.assoc, huY_i]⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ (sq_uW_X.lift c.fst (H''_pb.lift (c.fst ≫ uX) c.snd (by
        rw [Category.assoc, huX_h, c.condition])) (H''_pb.lift_fst _ _ _).symm))
      (fun _ ↦ sq_uW_X.lift_fst _ _ _)
      (fun c ↦ by
        rw [← huW_g, ← Category.assoc]
        have hu1 := sq_uW_X.lift_snd c.fst (H''_pb.lift (c.fst ≫ uX) c.snd
          (by rw [Category.assoc, huX_h, c.condition])) (H''_pb.lift_fst _ _ _).symm
        rw [hu1, H''_pb.lift_snd])
      (fun c k hk1 _ ↦ (cancel_mono f').mp (hk1.trans (sq_uW_X.lift_fst _ _ _).symm))
  have H_uY : IsPushout (𝟙 W') g' (g' ≫ uY) uY :=
    isPushout_of_isPullback_isElementaryTopos H' (IsKernelPair.id_of_mono f')
      (IsPullback.of_vert_isIso ⟨by simp⟩) hpb_h.flip hpb_i.flip ⟨by simp⟩
  let inv_uY : Y'' ⟶ Y' := H_uY.desc g' (𝟙 Y') (by simp)
  have hiso_uY : IsIso uY := ⟨⟨inv_uY,
    H_uY.inr_desc g' (𝟙 Y') (by simp),
    H_uY.hom_ext (by rw [← Category.assoc, H_uY.inl_desc, Category.comp_id])
      (by rw [← Category.assoc, H_uY.inr_desc, Category.id_comp, Category.comp_id])⟩⟩
  have _ : IsIso uW := sq_uW_Y.isIso_snd_of_isIso
  have hepi_uX : Epi uX := ⟨fun {M} p₁ p₂ hp ↦ by
    let E : Subobject X'' := equalizerSubobject p₁ p₂
    have hf''_eq : f'' ≫ p₁ = f'' ≫ p₂ := (cancel_epi uW).mp (by
      rw [← Category.assoc, huW_f, Category.assoc, hp, ← Category.assoc, ← huW_f, Category.assoc])
    have hf''_χ : f'' ≫ 𝒞.χ E.arrow = 𝒞.trueConst W'' := by
      have hfac : E.Factors f'' := (Limits.equalizerSubobject_factors_iff p₁ p₂ f'').mpr hf''_eq
      rw [← E.factorThru_arrow f'' hfac, Category.assoc,
        (𝒞.le_predEquiv_iff E (𝒞.χ E.arrow)).mp (by rw [𝒞.predEquiv_χ, Subobject.mk_arrow]),
        𝒞.comp_trueConst]
    have huX_χ : uX ≫ 𝒞.χ E.arrow = 𝒞.trueConst X' := by
      have hfac : E.Factors uX := (Limits.equalizerSubobject_factors_iff p₁ p₂ uX).mpr hp
      rw [← E.factorThru_arrow uX hfac, Category.assoc,
        (𝒞.le_predEquiv_iff E (𝒞.χ E.arrow)).mp (by rw [𝒞.predEquiv_χ, Subobject.mk_arrow]),
        𝒞.comp_trueConst]
    have hcomm_χ : f'' ≫ 𝒞.χ E.arrow = g'' ≫ 𝒞.trueConst Y'' := by
      rw [hf''_χ, 𝒞.comp_trueConst]
    let φ : Z' ⟶ 𝒞.Ω := H''.desc (𝒞.χ E.arrow) (𝒞.trueConst Y'') hcomm_χ
    have hφ_eq : φ = 𝒞.trueConst Z' := H'.hom_ext
      (by rw [← huX_h, Category.assoc, H''.inl_desc, huX_χ, 𝒞.comp_trueConst])
      (by rw [← huY_i, Category.assoc, H''.inr_desc, 𝒞.comp_trueConst, 𝒞.comp_trueConst])
    have hE_top : E = ⊤ := by
      have hχ_top : 𝒞.χ E.arrow = 𝒞.trueConst X'' := by
        rw [← H''.inl_desc _ _ hcomm_χ]
        change h'' ≫ φ = 𝒞.trueConst X''
        rw [hφ_eq, 𝒞.comp_trueConst]
      have hsub := congrArg (𝒞.predEquiv X'') hχ_top
      rw [𝒞.predEquiv_χ, Subobject.mk_arrow, 𝒞.predEquiv_trueConst] at hsub
      exact hsub
    have hfac_id : E.Factors (𝟙 X'') := hE_top ▸ Subobject.top_factors (𝟙 X'')
    rwa [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac_id⟩
  have hmono_uX : Mono uX := ⟨fun {T} p q hpq ↦ by
    have hpq_h : p ≫ h' = q ≫ h' := by
      rw [← huX_h, ← Category.assoc, hpq, Category.assoc]
    let S₁ : Subobject T := (Subobject.pullback p).obj (Subobject.mk f')
    let E : Subobject T := equalizerSubobject p q
    have hS₁_le : S₁ ≤ E := by
      have hfac1 : (Subobject.mk f').Factors (S₁.arrow ≫ p) := by
        rw [← Limits.pullback_factors_iff]; exact Subobject.factors_self S₁
      obtain ⟨w₁, hw₁⟩ := (mk_factors_iff_exists _ _).mp hfac1
      have hw₂_cond : (S₁.arrow ≫ q) ≫ h' = (w₁ ≫ g') ≫ i' := by
        rw [Category.assoc, ← hpq_h, ← Category.assoc, ← hw₁, Category.assoc, H'.w,
          Category.assoc]
      let w₂ : (S₁ : C) ⟶ W' := H'_pb.lift (S₁.arrow ≫ q) (w₁ ≫ g') hw₂_cond
      have hw_uW : w₁ ≫ uW = w₂ ≫ uW := (cancel_mono f'').mp (by
        rw [Category.assoc, Category.assoc, huW_f, ← Category.assoc, hw₁, ← Category.assoc]
        dsimp [w₂]
        rw [H'_pb.lift_fst, Category.assoc, Category.assoc, hpq])
      have hw_eq : w₁ = w₂ := (cancel_mono uW).mp hw_uW
      have hfacE : E.Factors S₁.arrow := by
        rw [Limits.equalizerSubobject_factors_iff, ← hw₁, hw_eq, H'_pb.lift_fst]
      exact Subobject.le_of_comm (E.factorThru S₁.arrow hfacE) (E.factorThru_arrow _ _)
    have htop_E : ⊤ ≤ E := le_trans (pushout_mono_toposSup_eq_top H' hpq_h)
      (Subobject.toposSup_le le_rfl hS₁_le)
    have hfac_id : E.Factors (𝟙 T) := Subobject.factors_of_le _ htop_E (Subobject.top_factors _)
    rwa [Limits.equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hfac_id⟩
  have _ : IsIso uX := isIso_of_mono_of_epi uX
  refine ⟨?_, ?_⟩
  · have h1 := (IsPullback.of_vert_isIso (f := 𝟙 Z')
      ⟨by rw [Category.comp_id, huX_h]⟩).paste_vert hpb_X
    rwa [huX_β, Category.id_comp] at h1
  · have h2 := (IsPullback.of_vert_isIso (f := 𝟙 Z')
      ⟨by rw [Category.comp_id, huY_i]⟩).paste_vert hpb_Y
    rwa [huY_β, Category.id_comp] at h2

/-- **Adhesiveness of Elementary Topoi** (Lack–Sobociński): every Lawvere–Tierney elementary
topos `C` is adhesive (`Adhesive C`), because `C` admits all finite limits and finite colimits and
every pushout along a monomorphism is a van Kampen pushout. -/
theorem adhesive_of_isElementaryTopos {C : Type u} [Category.{v} C] [IsElementaryTopos C] :
    Adhesive C :=
  have _ : HasFiniteColimits C := hasFiniteColimits_of_isElementaryTopos
  ⟨fun H ↦ isPushout_isVanKampen_of_mono H⟩

end VanKampenAndAdhesive

/-! ### 5. Elementary Topos Structure on Arbitrary-Site Sheaf Categories -/

section SheafTopoi

/-- **Arbitrary-Site Sheaf Topoi**: for any category `D : Type u` with `Category.{v} D` and any
Grothendieck topology `J : GrothendieckTopology D`, without requiring `D` to be essentially small,
the category `Sheaf J (Type (max u v))` is an elementary topos. -/
theorem isElementaryTopos_sheaf (D : Type u) [Category.{v} D] (J : GrothendieckTopology D) :
    IsElementaryTopos (Sheaf J (Type (max u v))) :=
  have instCl : HasSubobjectClassifier (Sheaf J (Type (max u v))) := ⟨⟨Sheaf.classifier J⟩⟩
  have instMC : MonoidalClosed (Sheaf J (Type (max u v))) :=
    cartesianClosedOfReflective (sheafToPresheaf _ _)
  @IsElementaryTopos.ofCartesianClosed _ _ _ _ instMC instCl

end SheafTopoi

end CategoryTheory
