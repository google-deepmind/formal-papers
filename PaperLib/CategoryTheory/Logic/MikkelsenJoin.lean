module

public import PaperLib.CategoryTheory.Logic.InternalOrders

import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Mikkelsen's Internal Join Operator and Power-Object Sup-Lattices

This module constructs Mikkelsen's internal join (union) operator on power objects in any regular
category with finite limits and power objects (in particular any elementary topos), establishes its
internal Kripke–Joyal membership characterization, and derives the internal adjunction `⋁ ⊣ ↓`
making every power object `P_X.obj` an internal sup-lattice:

- **Internal join on truth values**: `Subobject.Classifier.bigveeOmega`, evaluating a family of
  truth values at `true`, together with its compatibility with `PowerObject.toOmegaIso`.
- **Mikkelsen internal join on power objects**: `PowerObject.bigveeSourceMap`,
  `PowerObject.bigveeClassifyingMap`, `PowerObject.bigvee`, and the reduction identity
  `PowerObject.prod_lift_bigvee_comp_memPred`.
- **Forcing semantics and internal sup-lattice adjunction**:
  `PowerObject.comp_bigvee_memPred_eq_trueConst_iff`, `PowerObject.bigvee_isInternalMonotone`,
  `PowerObject.isInternalAdjunction_bigvee_downsegment`, and `PowerObject.isInternalSupLattice`.

## Main declarations

- `CategoryTheory.Subobject.Classifier.bigveeOmega`,
  `CategoryTheory.Subobject.Classifier.comp_bigveeOmega`,
  `CategoryTheory.Subobject.Classifier.bigveeOmega_comp_toOmegaIso_inv`
- `CategoryTheory.PowerObject.bigveeSourceMap`,
  `CategoryTheory.PowerObject.bigveeClassifyingMap`, `CategoryTheory.PowerObject.bigvee`,
  `CategoryTheory.PowerObject.prod_lift_bigvee_comp_memPred`
- `CategoryTheory.PowerObject.comp_bigvee_memPred_eq_trueConst_iff`,
  `CategoryTheory.PowerObject.bigvee_isInternalMonotone`,
  `CategoryTheory.PowerObject.isInternalAdjunction_bigvee_downsegment`,
  `CategoryTheory.PowerObject.isInternalSupLattice`

## References

* Michael J. Lambert, *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an
  Application to the Logic of Branching Spacetime*, arXiv:2410.13078 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits

namespace Subobject.Classifier

section InternalJoinOmega

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The internal join morphism `⋁_Ω : P_Ω.obj ⟶ 𝒞.Ω` on the subobject classifier, evaluating
`S ⊆ 𝒞.Ω` at truth: `⟨trueConst P_Ω.obj, 𝟙 P_Ω.obj⟩ ≫ P_Ω.memPred 𝒞`. -/
noncomputable def bigveeOmega (𝒞 : Classifier C) (P_Ω : PowerObject 𝒞.Ω) : P_Ω.obj ⟶ 𝒞.Ω :=
  Limits.prod.lift (𝒞.trueConst P_Ω.obj) (𝟙 P_Ω.obj) ≫ P_Ω.memPred 𝒞

/-- Definitional unfolding of `𝒞.bigveeOmega P_Ω`. -/
theorem bigveeOmega_def (𝒞 : Classifier C) (P_Ω : PowerObject 𝒞.Ω) :
    𝒞.bigveeOmega P_Ω =
      Limits.prod.lift (𝒞.trueConst P_Ω.obj) (𝟙 P_Ω.obj) ≫ P_Ω.memPred 𝒞 :=
  rfl

/-- Precomposing `𝒞.bigveeOmega P_Ω` with `s : W ⟶ P_Ω.obj` evaluates to `𝒞.trueConst W ∈_Ω s`. -/
@[simp, grind =]
theorem comp_bigveeOmega (𝒞 : Classifier C) (P_Ω : PowerObject 𝒞.Ω) {W : C} (s : W ⟶ P_Ω.obj) :
    s ≫ 𝒞.bigveeOmega P_Ω = Limits.prod.lift (𝒞.trueConst W) s ≫ P_Ω.memPred 𝒞 := by
  rw [bigveeOmega_def, ← assoc]
  congr 1
  apply Limits.prod.hom_ext <;> simp

/-- Compatibility of `𝒞.bigveeOmega P_Ω` with the terminal power-object isomorphism
`P₁.toOmegaIso 𝒞` along `Limits.prod.map _ (𝟙 P_Ω.obj) ≫ P_Ω.memPred 𝒞`. -/
theorem bigveeOmega_comp_toOmegaIso_inv (𝒞 : Classifier C) (P_Ω : PowerObject 𝒞.Ω)
    (P₁ : PowerObject (⊤_ C)) :
    Limits.prod.map (𝟙 (⊤_ C)) (𝒞.bigveeOmega P_Ω ≫ (P₁.toOmegaIso 𝒞).inv) ≫ P₁.memPred 𝒞 =
      Limits.prod.map ((terminalIsTerminal.uniqueUpToIso 𝒞.isTerminalΩ₀).hom ≫ 𝒞.truth)
        (𝟙 P_Ω.obj) ≫ P_Ω.memPred 𝒞 := by
  have hmem_eval : ∀ {W : C} (g : W ⟶ 𝒞.Ω),
      Limits.prod.lift (terminal.from W) (g ≫ (P₁.toOmegaIso 𝒞).inv) ≫ P₁.memPred 𝒞 = g := by
    intro W g
    let R : Subobject W := 𝒞.predEquiv W g
    have hto : P₁.toClassifier.predEquiv W (g ≫ (P₁.toOmegaIso 𝒞).inv) = R := by
      have hcomp : P₁.toClassifier.predEquiv W (g ≫ (P₁.toOmegaIso 𝒞).inv) =
          (Subobject.pullback g).obj (P₁.toClassifier.predEquiv 𝒞.Ω (P₁.toOmegaIso 𝒞).inv) :=
        P₁.toClassifier.predEquiv_comp g (P₁.toOmegaIso 𝒞).inv
      have hinv : (P₁.toOmegaIso 𝒞).inv = P₁.toClassifier.χ 𝒞.truth := by
        rw [PowerObject.toOmegaIso_def]
        rfl
      rw [hcomp, hinv, P₁.toClassifier.predEquiv_χ]
      exact (𝒞.predEquiv_apply g).symm
    have htruth : (P₁.toClassifier.truth_as_subobject : Subobject P₁.obj) =
        P₁.subobjectRepresentableBy.Ω₀ := by
      change Subobject.mk
          (P₁.subobjectRepresentableBy.isoΩ₀.inv ≫ P₁.subobjectRepresentableBy.Ω₀.arrow) = _
      exact (Subobject.mk_eq_mk_of_comm
        (P₁.subobjectRepresentableBy.isoΩ₀.inv ≫ P₁.subobjectRepresentableBy.Ω₀.arrow)
        P₁.subobjectRepresentableBy.Ω₀.arrow
        P₁.subobjectRepresentableBy.isoΩ₀.symm rfl).trans (Subobject.mk_arrow _)
    have hrep : ∀ f : W ⟶ P₁.obj,
        P₁.toClassifier.predEquiv W f =
          (Subobject.pullback (Limits.prod.lift (terminal.from W) (𝟙 W))).obj
            (P₁.relEquiv W f) := fun f ↦ by
      change (Subobject.pullback f).obj
          (P₁.toClassifier.truth_as_subobject : Subobject P₁.obj) = _
      rw [htruth, ← SubobjectRepresentableBy.homEquiv_eq]
      rfl
    have hpb := (hrep (g ≫ (P₁.toOmegaIso 𝒞).inv)).symm.trans hto
    apply (𝒞.predEquiv W).injective
    have hmap : Limits.prod.lift (terminal.from W) (g ≫ (P₁.toOmegaIso 𝒞).inv) =
        Limits.prod.lift (terminal.from W) (𝟙 W) ≫
          Limits.prod.map (𝟙 (⊤_ C)) (g ≫ (P₁.toOmegaIso 𝒞).inv) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hmap, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, PowerObject.predEquiv_memPred,
      ← P₁.relEquiv_apply, hpb]
  have h1 : Limits.prod.map (𝟙 (⊤_ C)) (𝒞.bigveeOmega P_Ω ≫ (P₁.toOmegaIso 𝒞).inv) =
      Limits.prod.lift (terminal.from (Limits.prod (⊤_ C) P_Ω.obj))
        ((Limits.prod.snd ≫ 𝒞.bigveeOmega P_Ω) ≫ (P₁.toOmegaIso 𝒞).inv) := by
    apply Limits.prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp
  rw [h1, hmem_eval (Limits.prod.snd ≫ 𝒞.bigveeOmega P_Ω), bigveeOmega_def, ← assoc]
  congr 1
  apply Limits.prod.hom_ext
  · simp only [Limits.prod.comp_lift, Limits.prod.lift_fst, Limits.prod.map_fst]
    rw [𝒞.trueConst_def, ← assoc, ← assoc]
    congr 1
    exact Subsingleton.elim _ _
  · simp

end InternalJoinOmega

end Subobject.Classifier

namespace PowerObject

section MikkelsenJoin

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The intermediate morphism `X × P_PX.memDom ⟶ 𝒞.Ω × (X × P_PX.obj)` in Mikkelsen's internal
join construction, sending `(x, (y, s))` to `(x ∈_X y, (x, s))`. -/
noncomputable def bigveeSourceMap (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    Limits.prod X P_PX.memDom ⟶ Limits.prod 𝒞.Ω (Limits.prod X P_PX.obj) :=
  Limits.prod.lift
    (Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ P_PX.mem ≫ Limits.prod.fst) ≫
      P_X.memPred 𝒞)
    (Limits.prod.map (𝟙 X) (P_PX.mem ≫ Limits.prod.snd))

/-- Definitional unfolding of `PowerObject.bigveeSourceMap`. -/
theorem bigveeSourceMap_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    bigveeSourceMap 𝒞 P_X P_PX = Limits.prod.lift
      (Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ P_PX.mem ≫ Limits.prod.fst) ≫
        P_X.memPred 𝒞)
      (Limits.prod.map (𝟙 X) (P_PX.mem ≫ Limits.prod.snd)) := rfl

variable [HasImages C]

/-- The classifying morphism `φ : 𝒞.Ω × (X × P_PX.obj) ⟶ 𝒞.Ω` of the image of
`bigveeSourceMap 𝒞 P_X P_PX` in Mikkelsen's internal join construction. -/
noncomputable def bigveeClassifyingMap (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    Limits.prod 𝒞.Ω (Limits.prod X P_PX.obj) ⟶ 𝒞.Ω :=
  𝒞.χ (imageSubobject (bigveeSourceMap 𝒞 P_X P_PX)).arrow

/-- Definitional unfolding of `PowerObject.bigveeClassifyingMap`. -/
theorem bigveeClassifyingMap_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) :
    bigveeClassifyingMap 𝒞 P_X P_PX =
      𝒞.χ (imageSubobject (bigveeSourceMap 𝒞 P_X P_PX)).arrow := rfl

/-- Mikkelsen's internal join operator `⋁ : P_PX.obj ⟶ P_X.obj` on a power object `P_X`. -/
noncomputable def bigvee (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) :
    P_PX.obj ⟶ P_X.obj :=
  P_X.predTranspose 𝒞
    (P_Ω.predTranspose 𝒞 (bigveeClassifyingMap 𝒞 P_X P_PX) ≫ 𝒞.bigveeOmega P_Ω)

/-- Definitional unfolding of `PowerObject.bigvee`. -/
theorem bigvee_def (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) :
    bigvee 𝒞 P_X P_PX P_Ω = P_X.predTranspose 𝒞
      (P_Ω.predTranspose 𝒞 (bigveeClassifyingMap 𝒞 P_X P_PX) ≫ 𝒞.bigveeOmega P_Ω) := rfl

/-- Reduction of membership in `s ≫ bigvee`: for any `x : W ⟶ X` and `s : W ⟶ P_PX.obj`,
`⟨x, s ≫ bigvee⟩ ≫ P_X.memPred 𝒞 = ⟨𝒞.trueConst W, ⟨x, s⟩⟩ ≫ bigveeClassifyingMap`. -/
theorem prod_lift_bigvee_comp_memPred (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (x : W ⟶ X) (s : W ⟶ P_PX.obj) :
    Limits.prod.lift x (s ≫ bigvee 𝒞 P_X P_PX P_Ω) ≫ P_X.memPred 𝒞 =
      Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) ≫
        bigveeClassifyingMap 𝒞 P_X P_PX := by
  have h1 : Limits.prod.lift x (s ≫ bigvee 𝒞 P_X P_PX P_Ω) =
      Limits.prod.lift x s ≫ Limits.prod.map (𝟙 X) (bigvee 𝒞 P_X P_PX P_Ω) := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.lift (𝒞.trueConst W)
      (Limits.prod.lift x s ≫ P_Ω.predTranspose 𝒞 (bigveeClassifyingMap 𝒞 P_X P_PX)) =
      Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) ≫
        Limits.prod.map (𝟙 𝒞.Ω) (P_Ω.predTranspose 𝒞 (bigveeClassifyingMap 𝒞 P_X P_PX)) := by
    apply Limits.prod.hom_ext <;> simp
  rw [h1, assoc, bigvee_def, prod_map_id_predTranspose_comp_memPred, ← assoc,
    𝒞.comp_bigveeOmega, h2, assoc, prod_map_id_predTranspose_comp_memPred]

end MikkelsenJoin

section MikkelsenJoinRegular

variable {C : Type u} [Category.{v} C] [Regular C]

private lemma isRegularEpi_factorThruImageSubobject {A B : C} (f : A ⟶ B) :
    IsRegularEpi (factorThruImageSubobject f) := by
  have _ : StrongEpi (factorThruImage f) :=
    strongEpi_factorThruImage_of_strongEpiMonoFactorisation
      (Regular.strongEpiMonoFactorisation f)
  have _ : StrongEpi (factorThruImageSubobject f) := by
    dsimp [factorThruImageSubobject]
    exact strongEpi_comp _ _
  exact Regular.isRegularEpi_of_extremalEpi _

/-- **Forcing Semantics of Mikkelsen Internal Join**: in any regular category with finite limits
and power objects (in particular any elementary topos), `⟨x, s ≫ bigvee⟩ ≫ P_X.memPred 𝒞 =
𝒞.trueConst W` holds if and only if there exists an epimorphism `p : V ⟶ W` and a section
`y : V ⟶ P_X.obj` such that `⟨p ≫ x, y⟩ ≫ P_X.memPred 𝒞 = 𝒞.trueConst V` and
`⟨y, p ≫ s⟩ ≫ P_PX.memPred 𝒞 = 𝒞.trueConst V`. -/
theorem comp_bigvee_memPred_eq_trueConst_iff (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω)
    (x : W ⟶ X) (s : W ⟶ P_PX.obj) :
    Limits.prod.lift x (s ≫ bigvee 𝒞 P_X P_PX P_Ω) ≫ P_X.memPred 𝒞 = 𝒞.trueConst W ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (y : V ⟶ P_X.obj),
        Limits.prod.lift (p ≫ x) y ≫ P_X.memPred 𝒞 = 𝒞.trueConst V ∧
        Limits.prod.lift y (p ≫ s) ≫ P_PX.memPred 𝒞 = 𝒞.trueConst V := by
  rw [prod_lift_bigvee_comp_memPred]
  have hiff : Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) ≫
        bigveeClassifyingMap 𝒞 P_X P_PX = 𝒞.trueConst W ↔
      (imageSubobject (bigveeSourceMap 𝒞 P_X P_PX)).Factors
        (Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s)) := by
    rw [← (𝒞.predEquiv W).apply_eq_iff_eq, 𝒞.predEquiv_comp, bigveeClassifyingMap_def,
      𝒞.predEquiv_χ, Subobject.mk_arrow, 𝒞.predEquiv_trueConst,
      ← Subobject.factors_iff_pullback_eq_top]
  rw [hiff]
  constructor
  · intro hfac
    let I := imageSubobject (bigveeSourceMap 𝒞 P_X P_PX)
    let w : W ⟶ (I : C) := I.factorThru _ hfac
    let e : Limits.prod X P_PX.memDom ⟶ (I : C) :=
      factorThruImageSubobject (bigveeSourceMap 𝒞 P_X P_PX)
    let V : C := pullback e w
    let p : V ⟶ W := pullback.snd e w
    let q : V ⟶ Limits.prod X P_PX.memDom := pullback.fst e w
    have _ : IsRegularEpi e := isRegularEpi_factorThruImageSubobject (bigveeSourceMap 𝒞 P_X P_PX)
    have hp : Epi p := inferInstance
    let y : V ⟶ P_X.obj := q ≫ Limits.prod.snd ≫ P_PX.mem ≫ Limits.prod.fst
    have hq_img : q ≫ bigveeSourceMap 𝒞 P_X P_PX =
        p ≫ Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) := by
      calc q ≫ bigveeSourceMap 𝒞 P_X P_PX
        _ = q ≫ (e ≫ I.arrow) := by rw [imageSubobject_arrow_comp]
        _ = (q ≫ e) ≫ I.arrow := (assoc _ _ _).symm
        _ = (p ≫ w) ≫ I.arrow := by rw [pullback.condition]
        _ = p ≫ (w ≫ I.arrow) := assoc _ _ _
        _ = p ≫ Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) := by
              rw [Subobject.factorThru_arrow]
    refine ⟨V, p, hp, y, ?_, ?_⟩
    · have h_omega := hq_img =≫ Limits.prod.fst
      have h_x := (hq_img =≫ Limits.prod.snd) =≫ Limits.prod.fst
      simp only [bigveeSourceMap_def, assoc, Limits.prod.lift_fst, Limits.prod.lift_snd,
        Limits.prod.map_fst] at h_omega h_x
      have h_true : p ≫ 𝒞.trueConst W = 𝒞.trueConst V := 𝒞.comp_trueConst p
      rw [h_true] at h_omega
      have h_qx : q ≫ Limits.prod.fst = p ≫ x := by simpa [assoc] using h_x
      have h_comp : Limits.prod.lift (q ≫ Limits.prod.fst) (q ≫ Limits.prod.snd ≫ P_PX.mem ≫
          Limits.prod.fst) = q ≫ Limits.prod.lift Limits.prod.fst
            (Limits.prod.snd ≫ P_PX.mem ≫ Limits.prod.fst) := by
        apply Limits.prod.hom_ext <;> simp
      rw [← h_qx]
      change Limits.prod.lift (q ≫ Limits.prod.fst) (q ≫ Limits.prod.snd ≫ P_PX.mem ≫
        Limits.prod.fst) ≫ P_X.memPred 𝒞 = 𝒞.trueConst V
      rw [h_comp, assoc]
      exact h_omega
    · have h_s := (hq_img =≫ Limits.prod.snd) =≫ Limits.prod.snd
      simp only [bigveeSourceMap_def, assoc, Limits.prod.lift_snd, Limits.prod.map_snd] at h_s
      have h_pair : Limits.prod.lift y (p ≫ s) = (q ≫ Limits.prod.snd) ≫ P_PX.mem := by
        apply Limits.prod.hom_ext
        · simp [y]
        · simpa [assoc] using h_s.symm
      rw [h_pair, assoc]
      have hmem_true : P_PX.mem ≫ P_PX.memPred 𝒞 = 𝒞.trueConst P_PX.memDom := by
        rw [memPred_def, (𝒞.isPullback P_PX.mem).w, 𝒞.trueConst_def]
      rw [hmem_true, 𝒞.comp_trueConst]
  · rintro ⟨V, p, hp, y, hyx, hys⟩
    have hys_fac : (Subobject.mk P_PX.mem).Factors (Limits.prod.lift y (p ≫ s)) := by
      rw [← P_PX.memSubobject_def]
      exact (prod_lift_memPred_eq_trueConst_iff 𝒞 P_PX y (p ≫ s)).mp hys
    let u₂ : V ⟶ P_PX.memDom := (Subobject.mk P_PX.mem).factorThru _ hys_fac ≫
      (Subobject.underlyingIso P_PX.mem).hom
    have hu₂ : u₂ ≫ P_PX.mem = Limits.prod.lift y (p ≫ s) := by
      dsimp only [u₂]
      rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
    let u : V ⟶ Limits.prod X P_PX.memDom := Limits.prod.lift (p ≫ x) u₂
    have hu_img : u ≫ bigveeSourceMap 𝒞 P_X P_PX =
        p ≫ Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) := by
      apply Limits.prod.hom_ext
      · simp only [bigveeSourceMap_def, u, assoc, Limits.prod.lift_fst, 𝒞.comp_trueConst]
        have heq : Limits.prod.lift (p ≫ x) u₂ ≫ Limits.prod.lift Limits.prod.fst
            (Limits.prod.snd ≫ P_PX.mem ≫ Limits.prod.fst) = Limits.prod.lift (p ≫ x) y := by
          apply Limits.prod.hom_ext
          · simp
          · simp only [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd_assoc]
            calc u₂ ≫ P_PX.mem ≫ Limits.prod.fst
              _ = (u₂ ≫ P_PX.mem) ≫ Limits.prod.fst := (assoc _ _ _).symm
              _ = Limits.prod.lift y (p ≫ s) ≫ Limits.prod.fst := by rw [hu₂]
              _ = y := Limits.prod.lift_fst _ _
        rw [← assoc, heq, hyx]
      · apply Limits.prod.hom_ext
        · simp [bigveeSourceMap_def, u]
        · simp only [bigveeSourceMap_def, u, assoc, Limits.prod.lift_snd,
            Limits.prod.lift_snd_assoc, Limits.prod.map_snd]
          calc u₂ ≫ P_PX.mem ≫ Limits.prod.snd
            _ = (u₂ ≫ P_PX.mem) ≫ Limits.prod.snd := (assoc _ _ _).symm
            _ = Limits.prod.lift y (p ≫ s) ≫ Limits.prod.snd := by rw [hu₂]
            _ = p ≫ s := Limits.prod.lift_snd _ _
    have hfac_p : (imageSubobject (bigveeSourceMap 𝒞 P_X P_PX)).Factors
        (p ≫ Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s)) := by
      rw [← hu_img]
      exact Subobject.factors_of_factors_right u
        (by simpa only [id_comp] using imageSubobject_factors_comp_self _ (𝟙 _))
    have heq_p : p ≫ Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) ≫
        bigveeClassifyingMap 𝒞 P_X P_PX = p ≫ 𝒞.trueConst W := by
      rw [← assoc, bigveeClassifyingMap_def, ← (𝒞.predEquiv V).apply_eq_iff_eq, 𝒞.predEquiv_comp,
        𝒞.predEquiv_χ, Subobject.mk_arrow, 𝒞.comp_trueConst, 𝒞.predEquiv_trueConst,
        ← Subobject.factors_iff_pullback_eq_top]
      exact hfac_p
    have heq : Limits.prod.lift (𝒞.trueConst W) (Limits.prod.lift x s) ≫
        bigveeClassifyingMap 𝒞 P_X P_PX = 𝒞.trueConst W :=
      (cancel_epi p).mp heq_p
    rw [← (𝒞.predEquiv W).apply_eq_iff_eq, 𝒞.predEquiv_comp, bigveeClassifyingMap_def,
      𝒞.predEquiv_χ, Subobject.mk_arrow, 𝒞.predEquiv_trueConst,
      ← Subobject.factors_iff_pullback_eq_top] at heq
    exact heq

/-- Internal monotonicity of Mikkelsen's join operator `PowerObject.bigvee` with respect to
`P_PX.leRelSubobject 𝒞` and `P_X.leRelSubobject 𝒞`. -/
theorem bigvee_isInternalMonotone (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) :
    Subobject.IsInternalMonotone (P_PX.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (bigvee 𝒞 P_X P_PX P_Ω) := by
  rw [Subobject.isInternalMonotone_iff_factors]
  intro W s₁ s₂ h12
  rw [leRelSubobject_factors_iff] at h12 ⊢
  refine Subobject.le_of_factors ?_
  let M : Subobject (Limits.prod X W) := P_X.relEquiv W (s₁ ≫ bigvee 𝒞 P_X P_PX P_Ω)
  let x₀ : (M : C) ⟶ X := M.arrow ≫ Limits.prod.fst
  let w₀ : (M : C) ⟶ W := M.arrow ≫ Limits.prod.snd
  have hm_eq : Limits.prod.lift x₀ w₀ = M.arrow := by apply Limits.prod.hom_ext <;> simp [x₀, w₀]
  have hx0 : Limits.prod.lift x₀ ((w₀ ≫ s₁) ≫ bigvee 𝒞 P_X P_PX P_Ω) ≫ P_X.memPred 𝒞 =
      𝒞.trueConst (M : C) := by
    rw [assoc w₀ s₁, prod_lift_comp_memPred_eq_trueConst_iff, hm_eq]
    exact Subobject.factors_self M
  rw [comp_bigvee_memPred_eq_trueConst_iff] at hx0
  obtain ⟨V, p, hp, y, hyx, hys1⟩ := hx0
  rw [← assoc p w₀ s₁] at hys1
  have hys1_fac : (P_PX.relEquiv W s₁).Factors (Limits.prod.lift y (p ≫ w₀)) :=
    (prod_lift_comp_memPred_eq_trueConst_iff 𝒞 P_PX y (p ≫ w₀) s₁).mp hys1
  have hys2_fac : (P_PX.relEquiv W s₂).Factors (Limits.prod.lift y (p ≫ w₀)) :=
    Subobject.factors_of_le _ h12 hys1_fac
  have hys2 : Limits.prod.lift y (p ≫ w₀ ≫ s₂) ≫ P_PX.memPred 𝒞 = 𝒞.trueConst V := by
    rw [← assoc p w₀ s₂]
    exact (prod_lift_comp_memPred_eq_trueConst_iff 𝒞 P_PX y (p ≫ w₀) s₂).mpr hys2_fac
  have hx2 := (comp_bigvee_memPred_eq_trueConst_iff 𝒞 P_X P_PX P_Ω x₀ (w₀ ≫ s₂)).mpr
    ⟨V, p, hp, y, hyx, hys2⟩
  rw [assoc w₀ s₂, prod_lift_comp_memPred_eq_trueConst_iff, hm_eq] at hx2
  exact hx2

/-- **Internal Adjunction `⋁ ⊣ ↓` (Johnstone 5.36)**: Mikkelsen's internal join `bigvee` on
`P_X.obj` is internally left adjoint to `P_PX.downsegment (P_X.leRelSubobject 𝒞)`. -/
theorem isInternalAdjunction_bigvee_downsegment (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) :
    Subobject.IsInternalAdjunction (P_PX.leRelSubobject 𝒞) (P_X.leRelSubobject 𝒞)
      (bigvee 𝒞 P_X P_PX P_Ω) (P_PX.downsegment (P_X.leRelSubobject 𝒞)) := by
  refine ⟨bigvee_isInternalMonotone 𝒞 P_X P_PX P_Ω,
    downsegment_leRelSubobject_isInternalMonotone 𝒞 P_X P_PX, ?_, ?_⟩
  · rw [leRelSubobject_factors_iff]
    refine Subobject.le_of_factors ?_
    let M := P_PX.relEquiv P_PX.obj (𝟙 P_PX.obj)
    let y : (M : C) ⟶ P_X.obj := M.arrow ≫ Limits.prod.fst
    let s : (M : C) ⟶ P_PX.obj := M.arrow ≫ Limits.prod.snd
    have hm_eq : Limits.prod.lift y s = M.arrow := by apply Limits.prod.hom_ext <;> simp [y, s]
    have hys : Limits.prod.lift y s ≫ P_PX.memPred 𝒞 = 𝒞.trueConst (M : C) := by
      have hcomp := (prod_lift_comp_memPred_eq_trueConst_iff 𝒞 P_PX y s (𝟙 P_PX.obj)).mpr
        (by rw [hm_eq]; exact Subobject.factors_self M)
      simpa only [comp_id] using hcomp
    have hle : (P_X.leRelSubobject 𝒞).Factors
        (Limits.prod.lift y (s ≫ bigvee 𝒞 P_X P_PX P_Ω)) := by
      rw [leRelSubobject_factors_iff]
      refine Subobject.le_of_factors ?_
      let N := P_X.relEquiv (M : C) y
      let x₀ : (N : C) ⟶ X := N.arrow ≫ Limits.prod.fst
      let u₀ : (N : C) ⟶ (M : C) := N.arrow ≫ Limits.prod.snd
      have hx0y : Limits.prod.lift (𝟙 (N : C) ≫ x₀) (u₀ ≫ y) ≫ P_X.memPred 𝒞 =
          𝒞.trueConst (N : C) := by
        rw [id_comp, prod_lift_comp_memPred_eq_trueConst_iff]
        have hn : Limits.prod.lift x₀ u₀ = N.arrow := by
          apply Limits.prod.hom_ext <;> simp [x₀, u₀]
        rw [hn]
        exact Subobject.factors_self N
      have hu0s : Limits.prod.lift (u₀ ≫ y) (𝟙 (N : C) ≫ u₀ ≫ s) ≫ P_PX.memPred 𝒞 =
          𝒞.trueConst (N : C) := by
        have hcomp : Limits.prod.lift (u₀ ≫ y) (𝟙 (N : C) ≫ u₀ ≫ s) =
            u₀ ≫ Limits.prod.lift y s := by
          apply Limits.prod.hom_ext <;> simp
        rw [hcomp, assoc, hys, 𝒞.comp_trueConst]
      have hx2 := (comp_bigvee_memPred_eq_trueConst_iff 𝒞 P_X P_PX P_Ω x₀ (u₀ ≫ s)).mpr
        ⟨(N : C), 𝟙 (N : C), inferInstance, u₀ ≫ y, hx0y, hu0s⟩
      rw [assoc u₀ s, prod_lift_comp_memPred_eq_trueConst_iff] at hx2
      have hn : Limits.prod.lift x₀ u₀ = N.arrow := by apply Limits.prod.hom_ext <;> simp [x₀, u₀]
      rwa [hn] at hx2
    rw [← mem_factors_downsegment_iff P_PX (P_X.leRelSubobject 𝒞) y
      (s ≫ bigvee 𝒞 P_X P_PX P_Ω)] at hle
    have hpair : Limits.prod.lift y
        (s ≫ bigvee 𝒞 P_X P_PX P_Ω ≫ P_PX.downsegment (P_X.leRelSubobject 𝒞)) =
        M.arrow ≫ Limits.prod.map (𝟙 P_X.obj)
          (bigvee 𝒞 P_X P_PX P_Ω ≫ P_PX.downsegment (P_X.leRelSubobject 𝒞)) := by
      apply Limits.prod.hom_ext <;> simp [y, s]
    rw [assoc, hpair, ← pullback_factors_iff, ← P_PX.relEquiv_apply] at hle
    exact hle
  · rw [leRelSubobject_factors_iff]
    refine Subobject.le_of_factors ?_
    let M := P_X.relEquiv P_X.obj
      (P_PX.downsegment (P_X.leRelSubobject 𝒞) ≫ bigvee 𝒞 P_X P_PX P_Ω)
    let x₀ : (M : C) ⟶ X := M.arrow ≫ Limits.prod.fst
    let t₀ : (M : C) ⟶ P_X.obj := M.arrow ≫ Limits.prod.snd
    have hm_eq : Limits.prod.lift x₀ t₀ = M.arrow := by apply Limits.prod.hom_ext <;> simp [x₀, t₀]
    have hx0 : Limits.prod.lift x₀ ((t₀ ≫ P_PX.downsegment (P_X.leRelSubobject 𝒞)) ≫
        bigvee 𝒞 P_X P_PX P_Ω) ≫ P_X.memPred 𝒞 = 𝒞.trueConst (M : C) := by
      rw [assoc t₀, prod_lift_comp_memPred_eq_trueConst_iff, hm_eq]
      exact Subobject.factors_self M
    rw [comp_bigvee_memPred_eq_trueConst_iff] at hx0
    obtain ⟨V, p, hp, y, hyx, hy_down⟩ := hx0
    have hy_le : (P_X.leRelSubobject 𝒞).Factors (Limits.prod.lift y (p ≫ t₀)) := by
      rw [← mem_factors_downsegment_iff P_PX (P_X.leRelSubobject 𝒞) y (p ≫ t₀),
        ← prod_lift_memPred_eq_trueConst_iff 𝒞 P_PX]
      simpa only [assoc] using hy_down
    rw [leRelSubobject_factors_iff] at hy_le
    have hyx_fac : (P_X.relEquiv V y).Factors (Limits.prod.lift (p ≫ x₀) (𝟙 V)) :=
      (prod_lift_comp_memPred_eq_trueConst_iff 𝒞 P_X (p ≫ x₀) (𝟙 V) y).mp
        (by simpa only [id_comp] using hyx)
    have hpt_fac := Subobject.factors_of_le _ hy_le hyx_fac
    have heq : M.arrow ≫ P_X.memPred 𝒞 = 𝒞.trueConst (M : C) := by
      refine (cancel_epi p).mp ?_
      have hcomp_t : Limits.prod.lift (p ≫ x₀) (𝟙 V) ≫ Limits.prod.map (𝟙 X) (p ≫ t₀) =
          p ≫ M.arrow := by
        apply Limits.prod.hom_ext <;> simp [x₀, t₀]
      rw [P_X.relEquiv_apply, pullback_factors_iff, hcomp_t] at hpt_fac
      have hm_pair : Limits.prod.lift (p ≫ x₀) (p ≫ t₀) = p ≫ M.arrow := by
        apply Limits.prod.hom_ext <;> simp [x₀, t₀]
      rw [← hm_pair] at hpt_fac
      rw [← assoc, 𝒞.comp_trueConst, ← hm_pair]
      exact (prod_lift_memPred_eq_trueConst_iff 𝒞 P_X (p ≫ x₀) (p ≫ t₀)).mpr hpt_fac
    have hm_fac : (P_X.relEquiv P_X.obj (𝟙 P_X.obj)).Factors (Limits.prod.lift x₀ t₀) :=
      (prod_lift_comp_memPred_eq_trueConst_iff 𝒞 P_X x₀ t₀ (𝟙 P_X.obj)).mp
        (by simpa only [comp_id, hm_eq] using heq)
    rwa [hm_eq] at hm_fac

/-- Every power object `P_X.obj` in a regular category with finite limits and power objects carries
an internal sup-lattice structure `(P_X.obj, P_X.leRelSubobject 𝒞, bigvee)`. -/
theorem isInternalSupLattice (𝒞 : Subobject.Classifier C) {X : C}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) :
    Subobject.IsInternalSupLattice P_PX (P_X.leRelSubobject 𝒞) (P_PX.leRelSubobject 𝒞)
      (bigvee 𝒞 P_X P_PX P_Ω) :=
  isInternalAdjunction_bigvee_downsegment 𝒞 P_X P_PX P_Ω

end MikkelsenJoinRegular

end PowerObject

end CategoryTheory
