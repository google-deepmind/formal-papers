module

public import PaperLib.CategoryTheory.Logic.MikkelsenJoin
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Kripke–Joyal Forcing Semantics and Presheaf Relation Calculus

This module develops internal Kripke–Joyal forcing semantics in elementary topoi (and categories
with finite limits and a subobject classifier) together with pointwise relations and representable
forcing in presheaf categories:

- **Abstract Kripke–Joyal forcing (`Subobject.Classifier.Forces`)**: forcing of truth constants,
  equality `eqPred`, relations `relPred`, membership `memPred`, inclusion `lePred`, conjunction
  `conjHom`, implication `impHom`, falsehood `falseConst`, negation `negHom`, universal and
  existential quantification `forallProp`, `existsProp`, closed quantifiers `PowerObject.forallMor`,
  `PowerObject.existsMor`, elementwise subset containment, direct image `PowerObject.existsImage`,
  and Mikkelsen's internal join `PowerObject.bigvee`.
- **Presheaf relations**: componentwise relations `Subobject.presheafComponentRel`, natural
  relation construction `Subobject.ofPointwiseRel`, component subobjects
  `Subobject.presheafComponentSubobject`, and pointwise characterizations of reflexivity, symmetry,
  transitivity, preorders, and equivalence relations in `K ⥤ Type w`.
- **Presheaf representable forcing**: evaluation of `Presheaf.classifier D` forcing on
  representables `uliftYoneda.obj c`, projective splitting of representables, and existential
  forcing at representables.

## Main declarations

- `CategoryTheory.Subobject.Classifier.Forces`,
  `CategoryTheory.Subobject.Classifier.forces_iff_factors`,
  `CategoryTheory.Subobject.Classifier.forces_eqPred_iff`,
  `CategoryTheory.Subobject.Classifier.forces_relPred_iff`,
  `CategoryTheory.Subobject.Classifier.forces_memPred_iff`,
  `CategoryTheory.Subobject.Classifier.forces_lePred_iff`,
  `CategoryTheory.Subobject.Classifier.forces_conjHom_iff`,
  `CategoryTheory.Subobject.Classifier.forces_impHom_iff`,
  `CategoryTheory.Subobject.Classifier.forces_falseConst_iff`,
  `CategoryTheory.Subobject.Classifier.forces_negHom_iff`
- `CategoryTheory.Subobject.Classifier.forallProp`,
  `CategoryTheory.Subobject.Classifier.existsProp`,
  `CategoryTheory.Subobject.Classifier.forces_forallProp_iff`,
  `CategoryTheory.Subobject.Classifier.forces_forallMor_iff`,
  `CategoryTheory.Subobject.Classifier.lePred_eq_forallProp`,
  `CategoryTheory.Subobject.Classifier.forces_existsProp_iff`,
  `CategoryTheory.Subobject.Classifier.forces_existsMor_iff`,
  `CategoryTheory.Subobject.Classifier.forces_existsImage_iff`,
  `CategoryTheory.Subobject.Classifier.forces_memPred_bigvee_iff`,
  `CategoryTheory.Subobject.Classifier.predTranspose_comp_forallMor_eq_forallProp`,
  `CategoryTheory.Subobject.Classifier.predTranspose_comp_existsMor_eq_existsProp`
- `CategoryTheory.Subobject.presheafComponentRel`,
  `CategoryTheory.Subobject.presheafComponentLift`,
  `CategoryTheory.Subobject.presheafComponentSubobject`,
  `CategoryTheory.Subobject.ofPointwiseRel`,
  `CategoryTheory.Subobject.isReflexiveRel_iff_pointwise`,
  `CategoryTheory.Subobject.isSymmetricRel_iff_pointwise`,
  `CategoryTheory.Subobject.isTransitiveRel_iff_pointwise`,
  `CategoryTheory.Subobject.isPreorderRel_iff_pointwise`,
  `CategoryTheory.Subobject.isEquivRel_iff_pointwise`,
  `CategoryTheory.Subobject.isEquivRel_iff_pointwise_subobject`,
  `CategoryTheory.Subobject.isEquivRel_iff_equivalence_pointwise`
- `CategoryTheory.Subobject.Classifier.presheaf_forces_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_forces_uliftYoneda_iff`,
  `CategoryTheory.Subobject.Classifier.presheaf_forces_uliftYoneda_iff_mem_range`,
  `CategoryTheory.Subobject.Classifier.presheaf_epi_from_uliftYoneda_split`,
  `CategoryTheory.Subobject.Classifier.presheaf_forces_existsProp_uliftYoneda_iff`

## References

* Michael J. Lambert, *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an
  Application to the Logic of Branching Spacetime*, arXiv:2410.13078 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits ConcreteCategory

/-! ### 1. Abstract Kripke–Joyal Forcing Semantics -/

namespace Subobject.Classifier

section ForcingBase

variable {C : Type u} [Category.{v} C]

/-- Kripke–Joyal forcing relation `W ⊩ φ(a)`: stage `a : W ⟶ X` forces predicate
`φ : X ⟶ 𝒞.Ω` iff `a ≫ φ = 𝒞.trueConst W`. -/
def Forces (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ : X ⟶ 𝒞.Ω) : Prop :=
  a ≫ φ = 𝒞.trueConst W

/-- Definitional unfolding of `Subobject.Classifier.Forces`. -/
theorem forces_def (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a φ ↔ a ≫ φ = 𝒞.trueConst W := Iff.rfl

/-- Monotonicity (persistence) of forcing under base change `p : V ⟶ W`. -/
theorem Forces.comp (𝒞 : Classifier C) {V W X : C} {a : W ⟶ X} {φ : X ⟶ 𝒞.Ω}
    (h : 𝒞.Forces a φ) (p : V ⟶ W) : 𝒞.Forces (p ≫ a) φ := by
  rw [forces_def, assoc, h, 𝒞.comp_trueConst]

/-- Epimorphism descent for forcing: if `Epi p` and `p ≫ a` forces `φ`, then `a` forces `φ`. -/
theorem forces_of_epi (𝒞 : Classifier C) {V W X : C} {p : V ⟶ W} [Epi p] {a : W ⟶ X}
    {φ : X ⟶ 𝒞.Ω} (h : 𝒞.Forces (p ≫ a) φ) : 𝒞.Forces a φ := by
  rw [forces_def] at h ⊢
  refine (cancel_epi p).mp ?_
  rw [← assoc, h, 𝒞.comp_trueConst]

/-- Every generalized element forces the truth constant `𝒞.trueConst X`. -/
@[simp, grind =]
theorem forces_trueConst (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) :
    𝒞.Forces a (𝒞.trueConst X) ↔ True := by
  simp only [forces_def, 𝒞.comp_trueConst]

end ForcingBase

section ForcingPullbacks

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Factorization characterization of forcing: `𝒞.Forces a φ ↔ (𝒞.predEquiv X φ).Factors a`. -/
theorem forces_iff_factors (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a φ ↔ (𝒞.predEquiv X φ).Factors a := by
  rw [forces_def, ← (𝒞.predEquiv W).apply_eq_iff_eq, 𝒞.predEquiv_comp, 𝒞.predEquiv_trueConst,
    ← Subobject.factors_iff_pullback_eq_top]

/-- Pullback characterization of forcing:
`𝒞.Forces a φ ↔ (Subobject.pullback a).obj (𝒞.predEquiv X φ) = ⊤`. -/
theorem forces_iff_pullback_eq_top (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a φ ↔ (Subobject.pullback a).obj (𝒞.predEquiv X φ) = ⊤ := by
  rw [forces_iff_factors, Subobject.factors_iff_pullback_eq_top]

/-- Forcing of a classifying morphism `𝒞.χ m` is factorization through `Subobject.mk m`. -/
theorem forces_χ_iff (𝒞 : Classifier C) {U X W : C} (m : U ⟶ X) [Mono m] (a : W ⟶ X) :
    𝒞.Forces a (𝒞.χ m) ↔ (Subobject.mk m).Factors a := by
  rw [forces_iff_factors, 𝒞.predEquiv_χ]

end ForcingPullbacks

section ForcingFiniteLimits

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Forcing semantics of internal equality: `⟨a, b⟩` forces `𝒞.eqPred X` iff `a = b`. -/
theorem forces_eqPred_iff (𝒞 : Classifier C) {W X : C} (a b : W ⟶ X) :
    𝒞.Forces (Limits.prod.lift a b) (𝒞.eqPred X) ↔ a = b :=
  𝒞.prod_lift_eqPred_eq_trueConst_iff a b

/-- Forcing semantics of an internal relation predicate `r.relPred 𝒞`. -/
theorem forces_relPred_iff (𝒞 : Classifier C) {W X Y : C} (r : Subobject (Limits.prod X Y))
    (a : W ⟶ X) (b : W ⟶ Y) :
    𝒞.Forces (Limits.prod.lift a b) (r.relPred 𝒞) ↔ r.Factors (Limits.prod.lift a b) :=
  r.prod_lift_relPred_eq_trueConst_iff 𝒞 a b

/-- Forcing semantics of power-object membership `P.memPred 𝒞`. -/
theorem forces_memPred_iff (𝒞 : Classifier C) {W B : C} (P : PowerObject B)
    (a : W ⟶ B) (s : W ⟶ P.obj) :
    𝒞.Forces (Limits.prod.lift a s) (P.memPred 𝒞) ↔
      P.memSubobject.Factors (Limits.prod.lift a s) :=
  P.prod_lift_memPred_eq_trueConst_iff 𝒞 a s

/-- Forcing semantics of power-object inclusion `P.lePred 𝒞`. -/
theorem forces_lePred_iff (𝒞 : Classifier C) {W B : C} (P : PowerObject B)
    (g₁ g₂ : W ⟶ P.obj) :
    𝒞.Forces (Limits.prod.lift g₁ g₂) (P.lePred 𝒞) ↔ P.relEquiv W g₁ ≤ P.relEquiv W g₂ :=
  P.prod_lift_lePred_eq_trueConst_iff 𝒞 g₁ g₂

/-- Forcing semantics of `P.downsegment r`: `⟨a, b ≫ P.downsegment r⟩` forces `P.memPred 𝒞` iff
`⟨a, b⟩` factors through `r`. -/
theorem forces_memPred_downsegment_iff (𝒞 : Classifier C) {W X : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    𝒞.Forces (Limits.prod.lift a (b ≫ P.downsegment r)) (P.memPred 𝒞) ↔
      r.Factors (Limits.prod.lift a b) := by
  rw [forces_def, P.memPred_downsegment, r.prod_lift_relPred_eq_trueConst_iff 𝒞]

/-- Forcing semantics of `P.upsegment r`: `⟨a, b ≫ P.upsegment r⟩` forces `P.memPred 𝒞` iff
`⟨b, a⟩` factors through `r`. -/
theorem forces_memPred_upsegment_iff (𝒞 : Classifier C) {W X : C} (P : PowerObject X)
    (r : Subobject (Limits.prod X X)) (a b : W ⟶ X) :
    𝒞.Forces (Limits.prod.lift a (b ≫ P.upsegment r)) (P.memPred 𝒞) ↔
      r.Factors (Limits.prod.lift b a) := by
  rw [forces_def, P.memPred_upsegment, r.prod_lift_relPred_eq_trueConst_iff 𝒞]

/-- Forcing semantics of inverse image `P_X.invImage P_Y f`: `a ∈ P(f)(s)` iff `f(a) ∈ s`. -/
theorem forces_memPred_invImage_iff (𝒞 : Classifier C) {W X Y : C} (P_X : PowerObject X)
    (P_Y : PowerObject Y) (f : X ⟶ Y) (a : W ⟶ X) (s : W ⟶ P_Y.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ P_X.invImage P_Y f)) (P_X.memPred 𝒞) ↔
      𝒞.Forces (Limits.prod.lift (a ≫ f) s) (P_Y.memPred 𝒞) := by
  rw [forces_def, P_X.memPred_invImage 𝒞 P_Y f a s, forces_def]

/-- Forcing semantics of conjunction: `a` forces `φ ∧ ψ` iff `a` forces `φ` and `a` forces `ψ`. -/
@[simp, grind =]
theorem forces_conjHom_iff (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a (Limits.prod.lift φ ψ ≫ 𝒞.conjHom) ↔ 𝒞.Forces a φ ∧ 𝒞.Forces a ψ := by
  rw [forces_iff_factors, 𝒞.predEquiv_conjHom, Subobject.inf_factors,
    forces_iff_factors, forces_iff_factors]

/-- Forcing semantics of Heyting implication: `a` forces `φ ⇒ ψ` iff for every `b : V ⟶ W`,
if `b ≫ a` forces `φ` then `b ≫ a` forces `ψ`. -/
theorem forces_impHom_iff (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a (Limits.prod.lift φ ψ ≫ 𝒞.impHom) ↔
      ∀ ⦃V : C⦄ (b : V ⟶ W), 𝒞.Forces (b ≫ a) φ → 𝒞.Forces (b ≫ a) ψ := by
  rw [forces_iff_pullback_eq_top, 𝒞.predEquiv_impHom, 𝒞.pullback_subobjectHimp, eq_top_iff,
    𝒞.le_subobjectHimp_iff, top_inf_eq, ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp]
  constructor
  · intro hle V b hb
    rw [forces_iff_factors, ← pullback_factors_iff, ← 𝒞.predEquiv_comp] at hb ⊢
    exact Subobject.factors_of_le _ hle hb
  · intro h
    refine Subobject.le_of_factors ?_
    let S := 𝒞.predEquiv W (a ≫ φ)
    have hS : 𝒞.Forces (S.arrow ≫ a) φ := by
      rw [forces_iff_factors, ← pullback_factors_iff, ← 𝒞.predEquiv_comp]
      exact Subobject.factors_self S
    have hT := h S.arrow hS
    rwa [forces_iff_factors, ← pullback_factors_iff, ← 𝒞.predEquiv_comp] at hT

/-- Elementwise subset inclusion characterization via forcing of membership (without universal
quantifier syntax). -/
theorem powerObject_le_iff_forces_memPred (𝒞 : Classifier C) {W B : C} (P : PowerObject B)
    (g₁ g₂ : W ⟶ P.obj) :
    P.relEquiv W g₁ ≤ P.relEquiv W g₂ ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (x : V ⟶ B),
        𝒞.Forces (Limits.prod.lift x (p ≫ g₁)) (P.memPred 𝒞) →
        𝒞.Forces (Limits.prod.lift x (p ≫ g₂)) (P.memPred 𝒞) := by
  constructor
  · intro hle V p x h1
    rw [forces_def, P.prod_lift_comp_memPred_eq_trueConst_iff] at h1 ⊢
    exact Subobject.factors_of_le _ hle h1
  · intro h
    refine Subobject.le_of_factors ?_
    let M := P.relEquiv W g₁
    have hm_eq : Limits.prod.lift (M.arrow ≫ Limits.prod.fst) (M.arrow ≫ Limits.prod.snd) =
        M.arrow := by
      apply Limits.prod.hom_ext <;> simp
    have h1 : 𝒞.Forces (Limits.prod.lift (M.arrow ≫ Limits.prod.fst)
        ((M.arrow ≫ Limits.prod.snd) ≫ g₁)) (P.memPred 𝒞) := by
      rw [forces_def, P.prod_lift_comp_memPred_eq_trueConst_iff, hm_eq]
      exact Subobject.factors_self M
    have h2 := h (M.arrow ≫ Limits.prod.snd) (M.arrow ≫ Limits.prod.fst) h1
    rw [forces_def, P.prod_lift_comp_memPred_eq_trueConst_iff, hm_eq] at h2
    exact h2

end ForcingFiniteLimits

section ForcingInitial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasInitial C]
  [HasStrictInitialObjects C]

/-- Forcing semantics of falsehood under strict initial objects: `a : W ⟶ X` forces
`𝒞.falseConst X` iff `W` is initial. -/
theorem forces_falseConst_iff (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) :
    𝒞.Forces a (𝒞.falseConst X) ↔ Nonempty (IsInitial W) := by
  rw [forces_iff_factors, 𝒞.predEquiv_falseConst_of_strict X, Subobject.bot_eq_initial_to]
  change (∃ k : W ⟶ ⊥_ C, k ≫ initial.to X = a) ↔ Nonempty (IsInitial W)
  constructor
  · rintro ⟨k, _⟩
    exact ⟨initialIsInitial.ofIso (asIso k).symm⟩
  · rintro ⟨hW⟩
    exact ⟨hW.to (⊥_ C), hW.hom_ext _ _⟩

end ForcingInitial

section ForcingNegation

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasInitial C]
  [HasStrictInitialObjects C]

/-- Forcing semantics of internal negation: `a : W ⟶ X` forces `φ ≫ 𝒞.negHom` iff for every
`b : V ⟶ W` such that `b ≫ a` forces `φ`, `V` is initial. -/
theorem forces_negHom_iff (𝒞 : Classifier C) {W X : C} (a : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    𝒞.Forces a (φ ≫ 𝒞.negHom) ↔
      ∀ ⦃V : C⦄ (b : V ⟶ W), 𝒞.Forces (b ≫ a) φ → Nonempty (IsInitial V) := by
  have hcomp : φ ≫ 𝒞.negHom = Limits.prod.lift φ (𝒞.falseConst X) ≫ 𝒞.impHom := by
    rw [𝒞.negHom_def, ← assoc]
    congr 1
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp, forces_impHom_iff]
  constructor
  · intro h V b hb
    exact (𝒞.forces_falseConst_iff (b ≫ a)).mp (h b hb)
  · intro h V b hb
    exact (𝒞.forces_falseConst_iff (b ≫ a)).mpr (h b hb)

end ForcingNegation

section ForcingUniversal

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Internal universal quantification predicate `∀ y, φ(x, y) : X ⟶ 𝒞.Ω` of a two-variable
predicate `φ : Limits.prod X Y ⟶ 𝒞.Ω`. -/
noncomputable def forallProp [HasUniversalSubobject C] (𝒞 : Classifier C) {X Y : C}
    (φ : Limits.prod X Y ⟶ 𝒞.Ω) : X ⟶ 𝒞.Ω :=
  𝒞.χ ((Subobject.forall (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
    (𝒞.predEquiv (Limits.prod X Y) φ)).arrow

/-- Definitional unfolding of `𝒞.forallProp φ`. -/
theorem forallProp_def [HasUniversalSubobject C] (𝒞 : Classifier C) {X Y : C}
    (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.forallProp φ = 𝒞.χ ((Subobject.forall (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
      (𝒞.predEquiv (Limits.prod X Y) φ)).arrow := rfl

/-- The subobject classified by `𝒞.forallProp φ` is `(Subobject.forall Limits.prod.fst).obj`. -/
@[simp, grind =]
theorem predEquiv_forallProp [HasUniversalSubobject C] (𝒞 : Classifier C) {X Y : C}
    (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (𝒞.forallProp φ) =
      (Subobject.forall (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
        (𝒞.predEquiv (Limits.prod X Y) φ) := by
  rw [forallProp_def, 𝒞.predEquiv_χ, Subobject.mk_arrow]

/-- **Forcing Semantics of Universal Quantification**: in any category with finite limits and power
objects, `a : W ⟶ X` forces `𝒞.forallProp φ` iff for every `p : V ⟶ W` and `b : V ⟶ Y`,
`⟨p ≫ a, b⟩` forces `φ`. -/
theorem forces_forallProp_iff [HasPowerObjects C] (𝒞 : Classifier C) {W X Y : C}
    (a : W ⟶ X) (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.Forces a (𝒞.forallProp φ) ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (b : V ⟶ Y), 𝒞.Forces (Limits.prod.lift (p ≫ a) b) φ := by
  rw [forces_iff_factors, predEquiv_forallProp, forall_prod_fst_factors_iff]
  constructor
  · intro hfac V p b
    rw [forces_iff_factors]
    have heq : Limits.prod.lift (p ≫ a) b =
        Limits.prod.lift p b ≫ Limits.prod.map a (𝟙 Y) := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Subobject.factors_of_factors_right _ hfac
  · intro h
    rw [← forces_iff_factors]
    have h0 := h (Limits.prod.fst : Limits.prod W Y ⟶ W) Limits.prod.snd
    convert h0 using 1
    apply Limits.prod.hom_ext <;> simp

/-- **Forcing Semantics of Closed Universal Quantification (`PowerObject.forallMor`)**:
`s : W ⟶ P_X.obj` forces `P_X.forallMor 𝒞` iff for every `p : V ⟶ W` and `x : V ⟶ X`,
`⟨x, p ≫ s⟩` forces `P_X.memPred 𝒞`. -/
theorem forces_forallMor_iff [HasPowerObjects C] (𝒞 : Classifier C) {W X : C}
    (P_X : PowerObject X) (s : W ⟶ P_X.obj) :
    𝒞.Forces s (P_X.forallMor 𝒞) ↔
      ∀ ⦃V : C⦄ (p : V ⟶ W) (x : V ⟶ X),
        𝒞.Forces (Limits.prod.lift x (p ≫ s)) (P_X.memPred 𝒞) := by
  rw [forces_iff_factors, PowerObject.forallMor_def, 𝒞.predEquiv_χ, Subobject.mk_arrow,
    forall_prod_snd_factors_iff]
  constructor
  · intro hfac V p x
    rw [forces_iff_factors, PowerObject.predEquiv_memPred]
    have heq : Limits.prod.lift x (p ≫ s) =
        Limits.prod.lift x p ≫ Limits.prod.map (𝟙 X) s := by
      apply Limits.prod.hom_ext <;> simp
    rw [heq]
    exact Subobject.factors_of_factors_right _ hfac
  · intro h
    rw [← PowerObject.predEquiv_memPred 𝒞 P_X, ← forces_iff_factors]
    have h0 := h (Limits.prod.snd : Limits.prod X W ⟶ W) Limits.prod.fst
    convert h0 using 1
    apply Limits.prod.hom_ext <;> simp

/-- Internal identity equating `P.lePred 𝒞` with the universally quantified elementwise membership
implication `∀ x, (x ∈_B g₁) ⇒ (x ∈_B g₂)`. -/
theorem lePred_eq_forallProp [HasPowerObjects C] (𝒞 : Classifier C) {B : C} (P : PowerObject B) :
    P.lePred 𝒞 = 𝒞.forallProp
      (Limits.prod.lift
        (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.fst) ≫ P.memPred 𝒞)
        (Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) ≫ P.memPred 𝒞) ≫
        𝒞.impHom) := by
  apply (𝒞.predEquiv (Limits.prod P.obj P.obj)).injective
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [𝒞.le_predEquiv_iff, 𝒞.le_predEquiv_iff]
  change 𝒞.Forces R.arrow (P.lePred 𝒞) ↔ 𝒞.Forces R.arrow _
  have hr : R.arrow =
      Limits.prod.lift (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hr, forces_lePred_iff, forces_forallProp_iff, powerObject_le_iff_forces_memPred 𝒞 P]
  simp only [forces_impHom_iff]
  constructor
  · intro h V p x U q hxq
    have h1 : Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ R.arrow ≫ Limits.prod.fst) =
        (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift (R.arrow ≫ Limits.prod.fst)
          (R.arrow ≫ Limits.prod.snd)) x) ≫
          Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.fst) := by
      apply Limits.prod.hom_ext <;> simp
    have h2 : Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ R.arrow ≫ Limits.prod.snd) =
        (q ≫ Limits.prod.lift (p ≫ Limits.prod.lift (R.arrow ≫ Limits.prod.fst)
          (R.arrow ≫ Limits.prod.snd)) x) ≫
          Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    have hxq' : 𝒞.Forces (Limits.prod.lift (q ≫ x) ((q ≫ p) ≫ R.arrow ≫ Limits.prod.fst))
        (P.memPred 𝒞) := by
      rw [forces_def, h1]
      simpa only [forces_def, assoc] using hxq
    have h2' := h (q ≫ p) (q ≫ x) hxq'
    rw [forces_def, h2] at h2'
    simpa only [forces_def, assoc] using h2'
  · intro h V p x hpx
    have h0 := h p x (𝟙 V)
    have h1 : Limits.prod.lift x (p ≫ R.arrow ≫ Limits.prod.fst) =
        (𝟙 V ≫ Limits.prod.lift (p ≫ Limits.prod.lift (R.arrow ≫ Limits.prod.fst)
          (R.arrow ≫ Limits.prod.snd)) x) ≫
          Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.fst) := by
      apply Limits.prod.hom_ext <;> simp
    have h2 : Limits.prod.lift x (p ≫ R.arrow ≫ Limits.prod.snd) =
        (𝟙 V ≫ Limits.prod.lift (p ≫ Limits.prod.lift (R.arrow ≫ Limits.prod.fst)
          (R.arrow ≫ Limits.prod.snd)) x) ≫
          Limits.prod.lift Limits.prod.snd (Limits.prod.fst ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    rw [forces_def] at hpx ⊢
    simp only [forces_def, ← assoc] at h0
    rw [← h1, ← h2] at h0
    exact h0 hpx

end ForcingUniversal

section ForcingRegular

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

/-- Internal existential quantification predicate `∃ y, φ(x, y) : X ⟶ 𝒞.Ω` of a two-variable
predicate `φ : Limits.prod X Y ⟶ 𝒞.Ω`. -/
noncomputable def existsProp (𝒞 : Classifier C) {X Y : C} (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    X ⟶ 𝒞.Ω :=
  𝒞.χ ((Subobject.exists (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
    (𝒞.predEquiv (Limits.prod X Y) φ)).arrow

/-- Definitional unfolding of `𝒞.existsProp φ`. -/
theorem existsProp_def (𝒞 : Classifier C) {X Y : C} (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.existsProp φ = 𝒞.χ ((Subobject.exists (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
      (𝒞.predEquiv (Limits.prod X Y) φ)).arrow := rfl

/-- The subobject classified by `𝒞.existsProp φ` is `(Subobject.exists Limits.prod.fst).obj`. -/
@[simp, grind =]
theorem predEquiv_existsProp (𝒞 : Classifier C) {X Y : C} (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.predEquiv X (𝒞.existsProp φ) =
      (Subobject.exists (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj
        (𝒞.predEquiv (Limits.prod X Y) φ) := by
  rw [existsProp_def, 𝒞.predEquiv_χ, Subobject.mk_arrow]

/-- **Forcing Semantics of Existential Quantification**: in any regular category with a subobject
classifier, `a : W ⟶ X` forces `𝒞.existsProp φ` iff there exist an epimorphism `p : V ⟶ W` and
a generalized element `b : V ⟶ Y` such that `⟨p ≫ a, b⟩` forces `φ`. -/
theorem forces_existsProp_iff (𝒞 : Classifier C) {W X Y : C} (a : W ⟶ X)
    (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    𝒞.Forces a (𝒞.existsProp φ) ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (b : V ⟶ Y),
        𝒞.Forces (Limits.prod.lift (p ≫ a) b) φ := by
  let Φ := 𝒞.predEquiv (Limits.prod X Y) φ
  let I := imageSubobject (Φ.arrow ≫ Limits.prod.fst)
  have hI : (Subobject.exists (Limits.prod.fst : Limits.prod X Y ⟶ X)).obj Φ = I :=
    Subobject.exists_eq_imageSubobject _ _
  rw [forces_iff_factors, predEquiv_existsProp, hI]
  constructor
  · intro hfac
    let w : W ⟶ (I : C) := I.factorThru a hfac
    let e : (Φ : C) ⟶ (I : C) := factorThruImageSubobject (Φ.arrow ≫ Limits.prod.fst)
    have _ : IsRegularEpi e := isRegularEpi_factorThruImageSubobject (Φ.arrow ≫ Limits.prod.fst)
    let V := Limits.pullback e w
    let p : V ⟶ W := Limits.pullback.snd e w
    let q : V ⟶ (Φ : C) := Limits.pullback.fst e w
    have hp : Epi p := inferInstance
    let b : V ⟶ Y := q ≫ Φ.arrow ≫ Limits.prod.snd
    refine ⟨V, p, hp, b, ?_⟩
    rw [forces_iff_factors]
    have hcomp : Limits.prod.lift (p ≫ a) b = q ≫ Φ.arrow := by
      apply Limits.prod.hom_ext
      · simp only [Limits.prod.lift_fst, assoc]
        calc p ≫ a
          _ = p ≫ (w ≫ I.arrow) := by rw [Subobject.factorThru_arrow]
          _ = (p ≫ w) ≫ I.arrow := (assoc _ _ _).symm
          _ = (q ≫ e) ≫ I.arrow := by rw [Limits.pullback.condition]
          _ = q ≫ (e ≫ I.arrow) := assoc _ _ _
          _ = q ≫ Φ.arrow ≫ Limits.prod.fst := by rw [imageSubobject_arrow_comp]
      · simp [b]
    rw [hcomp]
    exact Subobject.factors_of_factors_right q (Subobject.factors_self Φ)
  · rintro ⟨V, p, hp, b, hb⟩
    rw [forces_iff_factors] at hb
    have hfac_p : I.Factors (p ≫ a) := by
      have hcomm : p ≫ a = (Φ.factorThru _ hb) ≫ (Φ.arrow ≫ Limits.prod.fst) := by
        rw [← assoc, Subobject.factorThru_arrow, Limits.prod.lift_fst]
      rw [hcomm]
      exact Subobject.factors_of_factors_right _
        (by simpa only [id_comp] using imageSubobject_factors_comp_self _ (𝟙 _))
    rw [← forces_χ_iff] at hfac_p ⊢
    exact 𝒞.forces_of_epi hfac_p

/-- **Forcing Semantics of Closed Existential Quantification (`PowerObject.existsMor`)**:
`s : W ⟶ P_X.obj` forces `P_X.existsMor 𝒞` iff there exist an epimorphism `p : V ⟶ W` and a
generalized element `x : V ⟶ X` such that `⟨x, p ≫ s⟩` forces `P_X.memPred 𝒞`. -/
theorem forces_existsMor_iff (𝒞 : Classifier C) {W X : C} (P_X : PowerObject X)
    (s : W ⟶ P_X.obj) :
    𝒞.Forces s (P_X.existsMor 𝒞) ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (x : V ⟶ X),
        𝒞.Forces (Limits.prod.lift x (p ≫ s)) (P_X.memPred 𝒞) := by
  let S := P_X.relEquiv W s
  let I := imageSubobject (S.arrow ≫ Limits.prod.snd)
  have hI : (Subobject.exists (Limits.prod.snd : Limits.prod X W ⟶ W)).obj S = I :=
    Subobject.exists_eq_imageSubobject _ _
  have hfac_iff : 𝒞.Forces s (P_X.existsMor 𝒞) ↔ I.Factors (𝟙 W) := by
    rw [forces_iff_pullback_eq_top, ← 𝒞.predEquiv_comp, PowerObject.predEquiv_comp_existsMor, hI,
      Subobject.factors_iff_pullback_eq_top, Subobject.pullback_id]
  rw [hfac_iff]
  constructor
  · intro hfac
    let w : W ⟶ (I : C) := I.factorThru (𝟙 W) hfac
    let e : (S : C) ⟶ (I : C) := factorThruImageSubobject (S.arrow ≫ Limits.prod.snd)
    have _ : IsRegularEpi e := isRegularEpi_factorThruImageSubobject (S.arrow ≫ Limits.prod.snd)
    let V := Limits.pullback e w
    let p : V ⟶ W := Limits.pullback.snd e w
    let q : V ⟶ (S : C) := Limits.pullback.fst e w
    have hp : Epi p := inferInstance
    let x : V ⟶ X := q ≫ S.arrow ≫ Limits.prod.fst
    refine ⟨V, p, hp, x, ?_⟩
    rw [forces_def, P_X.prod_lift_comp_memPred_eq_trueConst_iff]
    have hcomp : Limits.prod.lift x p = q ≫ S.arrow := by
      apply Limits.prod.hom_ext
      · simp [x]
      · simp only [Limits.prod.lift_snd, assoc]
        calc p = p ≫ 𝟙 W := (comp_id p).symm
          _ = p ≫ (w ≫ I.arrow) := by rw [Subobject.factorThru_arrow]
          _ = (p ≫ w) ≫ I.arrow := (assoc _ _ _).symm
          _ = (q ≫ e) ≫ I.arrow := by rw [Limits.pullback.condition]
          _ = q ≫ (e ≫ I.arrow) := assoc _ _ _
          _ = q ≫ S.arrow ≫ Limits.prod.snd := by rw [imageSubobject_arrow_comp]
    rw [hcomp]
    exact Subobject.factors_of_factors_right q (Subobject.factors_self S)
  · rintro ⟨V, p, hp, x, hx⟩
    rw [forces_def, P_X.prod_lift_comp_memPred_eq_trueConst_iff] at hx
    have hfac_p : I.Factors (p ≫ 𝟙 W) := by
      have hcomm : p ≫ 𝟙 W = (S.factorThru _ hx) ≫ (S.arrow ≫ Limits.prod.snd) := by
        rw [comp_id, ← assoc, Subobject.factorThru_arrow, Limits.prod.lift_snd]
      rw [hcomm]
      exact Subobject.factors_of_factors_right _
        (by simpa only [id_comp] using imageSubobject_factors_comp_self _ (𝟙 _))
    rw [← forces_χ_iff] at hfac_p ⊢
    exact 𝒞.forces_of_epi hfac_p

/-- **Forcing Semantics of Direct Image (`PowerObject.existsImage`)**:
for any morphism `f : X ⟶ Y`, `⟨a, s ≫ P_X.existsImage P_Y f⟩` forces `P_Y.memPred 𝒞` iff there
exist an epimorphism `p : V ⟶ W` and a generalized element `y : V ⟶ X` with `p ≫ a = y ≫ f` and
`⟨y, p ≫ s⟩` forcing `P_X.memPred 𝒞`. -/
theorem forces_existsImage_iff (𝒞 : Classifier C) {W X Y : C} (P_X : PowerObject X)
    (P_Y : PowerObject Y) (f : X ⟶ Y) (a : W ⟶ Y) (s : W ⟶ P_X.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ P_X.existsImage P_Y f)) (P_Y.memPred 𝒞) ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (y : V ⟶ X),
        p ≫ a = y ≫ f ∧ 𝒞.Forces (Limits.prod.lift y (p ≫ s)) (P_X.memPred 𝒞) := by
  let I := imageSubobject (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj))
  have hmem := P_Y.prod_lift_comp_memPred_eq_trueConst_iff 𝒞 a (𝟙 W)
    (s ≫ P_X.existsImage P_Y f)
  rw [id_comp] at hmem
  rw [forces_def, hmem, P_X.relEquiv_existsImage]
  have hEx : ((Subobject.exists (Limits.prod.map f (𝟙 W))).obj (P_X.relEquiv W s)) =
      (Subobject.pullback (Limits.prod.map (𝟙 Y) s)).obj I := by
    rw [← P_X.relEquiv_existsImage P_Y f s, P_Y.relEquiv_comp, P_X.existsImage_def,
      P_Y.relEquiv_transpose, Subobject.mk_arrow]
  rw [hEx, pullback_factors_iff]
  constructor
  · intro hfac
    let g := Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 Y) s
    let w : W ⟶ (I : C) := I.factorThru g hfac
    let e : P_X.memDom ⟶ (I : C) :=
      factorThruImageSubobject (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj))
    have _ : IsRegularEpi e := isRegularEpi_factorThruImageSubobject _
    let V := Limits.pullback e w
    let p : V ⟶ W := Limits.pullback.snd e w
    let q : V ⟶ P_X.memDom := Limits.pullback.fst e w
    have hp : Epi p := inferInstance
    let y : V ⟶ X := q ≫ P_X.mem ≫ Limits.prod.fst
    have hq_comm : q ≫ P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj) = p ≫ g := by
      calc q ≫ P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj)
        _ = q ≫ (e ≫ I.arrow) := by rw [imageSubobject_arrow_comp]
        _ = (q ≫ e) ≫ I.arrow := (assoc _ _ _).symm
        _ = (p ≫ w) ≫ I.arrow := by rw [Limits.pullback.condition]
        _ = p ≫ (w ≫ I.arrow) := assoc _ _ _
        _ = p ≫ g := by rw [Subobject.factorThru_arrow]
    refine ⟨V, p, hp, y, ?_, ?_⟩
    · have h1 := hq_comm =≫ Limits.prod.fst
      simp only [g, assoc, Limits.prod.map_fst, comp_id, Limits.prod.lift_fst] at h1
      simpa only [y, assoc] using h1.symm
    · have h2 := hq_comm =≫ Limits.prod.snd
      simp only [g, assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc, id_comp, comp_id] at h2
      have hpair : Limits.prod.lift y (p ≫ s) = q ≫ P_X.mem := by
        apply Limits.prod.hom_ext
        · simp [y]
        · simpa only [assoc, Limits.prod.lift_snd] using h2.symm
      rw [forces_iff_factors, PowerObject.predEquiv_memPred, hpair, P_X.memSubobject_def]
      exact Subobject.factors_of_factors_right q (Subobject.mk_factors_self P_X.mem)
  · rintro ⟨V, p, hp, y, hpa, hy⟩
    rw [forces_iff_factors, PowerObject.predEquiv_memPred, P_X.memSubobject_def] at hy
    let q : V ⟶ P_X.memDom :=
      (Subobject.mk P_X.mem).factorThru _ hy ≫ (Subobject.underlyingIso P_X.mem).hom
    have hq : q ≫ P_X.mem = Limits.prod.lift y (p ≫ s) := by
      dsimp only [q]
      rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
    have hcomm : p ≫ (Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 Y) s) =
        q ≫ P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj) := by
      rw [← assoc q P_X.mem, hq]
      apply Limits.prod.hom_ext
      · simp [hpa]
      · simp
    have hfac_p : I.Factors (p ≫ (Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 Y) s)) := by
      rw [hcomm]
      exact Subobject.factors_of_factors_right q
        (by simpa only [id_comp] using imageSubobject_factors_comp_self _ (𝟙 _))
    rw [← forces_χ_iff] at hfac_p ⊢
    exact 𝒞.forces_of_epi hfac_p

/-- **Forcing Semantics of Mikkelsen Internal Join** in Kripke–Joyal form. -/
theorem forces_memPred_bigvee_iff (𝒞 : Classifier C) {X W : C} (P_X : PowerObject X)
    (P_PX : PowerObject P_X.obj) (P_Ω : PowerObject 𝒞.Ω) (a : W ⟶ X) (s : W ⟶ P_PX.obj) :
    𝒞.Forces (Limits.prod.lift a (s ≫ PowerObject.bigvee 𝒞 P_X P_PX P_Ω)) (P_X.memPred 𝒞) ↔
      ∃ (V : C) (p : V ⟶ W) (_ : Epi p) (y : V ⟶ P_X.obj),
        𝒞.Forces (Limits.prod.lift (p ≫ a) y) (P_X.memPred 𝒞) ∧
        𝒞.Forces (Limits.prod.lift y (p ≫ s)) (P_PX.memPred 𝒞) :=
  PowerObject.comp_bigvee_memPred_eq_trueConst_iff 𝒞 P_X P_PX P_Ω a s

end ForcingRegular

section ForcingQuantifierBridges

variable {C : Type u} [Category.{v} C] [Regular C]

/-- Equivalence between closed universal quantification `P_Y.forallMor 𝒞` on a relational
transpose and open universal quantification `𝒞.forallProp`. -/
theorem predTranspose_comp_forallMor_eq_forallProp [HasUniversalSubobject C] (𝒞 : Classifier C)
    {X Y : C} (P_Y : PowerObject Y) (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    P_Y.predTranspose 𝒞 ((Limits.prod.braiding Y X).hom ≫ φ) ≫ P_Y.forallMor 𝒞 =
      𝒞.forallProp φ := by
  apply (𝒞.predEquiv X).injective
  rw [P_Y.predEquiv_comp_forallMor, P_Y.predTranspose_def, P_Y.relEquiv_transpose,
    Subobject.mk_arrow, 𝒞.predEquiv_comp, predEquiv_forallProp]
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [Subobject.le_forall_iff, Subobject.le_forall_iff]
  constructor
  · intro h
    have h1 := (Subobject.pullback (Limits.prod.braiding Y X).inv).monotone h
    rw [← Subobject.pullback_comp, ← Subobject.pullback_comp] at h1
    have hid : (Limits.prod.braiding Y X).inv ≫ (Limits.prod.braiding Y X).hom =
        𝟙 (Limits.prod X Y) := (Limits.prod.braiding Y X).inv_hom_id
    have hfst : (Limits.prod.braiding Y X).inv ≫
        (Limits.prod.snd : Limits.prod Y X ⟶ X) = Limits.prod.fst := by simp
    simpa only [hid, Subobject.pullback_id, Functor.id_obj, hfst] using h1
  · intro h
    have h1 := (Subobject.pullback (Limits.prod.braiding Y X).hom).monotone h
    rw [← Subobject.pullback_comp] at h1
    have hsnd : (Limits.prod.braiding Y X).hom ≫
        (Limits.prod.fst : Limits.prod X Y ⟶ X) = Limits.prod.snd := by simp
    simpa only [hsnd] using h1

/-- Equivalence between closed existential quantification `P_Y.existsMor 𝒞` on a relational
transpose and open existential quantification `𝒞.existsProp`. -/
theorem predTranspose_comp_existsMor_eq_existsProp (𝒞 : Classifier C)
    {X Y : C} (P_Y : PowerObject Y) (φ : Limits.prod X Y ⟶ 𝒞.Ω) :
    P_Y.predTranspose 𝒞 ((Limits.prod.braiding Y X).hom ≫ φ) ≫ P_Y.existsMor 𝒞 =
      𝒞.existsProp φ := by
  apply (𝒞.predEquiv X).injective
  rw [P_Y.predEquiv_comp_existsMor, P_Y.predTranspose_def, P_Y.relEquiv_transpose,
    Subobject.mk_arrow, 𝒞.predEquiv_comp, predEquiv_existsProp]
  refine eq_of_forall_ge_iff fun R ↦ ?_
  rw [(Subobject.existsPullbackAdj _).gc.le_iff_le,
    (Subobject.existsPullbackAdj _).gc.le_iff_le]
  constructor
  · intro h
    have h1 := (Subobject.pullback (Limits.prod.braiding Y X).inv).monotone h
    rw [← Subobject.pullback_comp, ← Subobject.pullback_comp] at h1
    have hid : (Limits.prod.braiding Y X).inv ≫ (Limits.prod.braiding Y X).hom =
        𝟙 (Limits.prod X Y) := (Limits.prod.braiding Y X).inv_hom_id
    have hfst : (Limits.prod.braiding Y X).inv ≫
        (Limits.prod.snd : Limits.prod Y X ⟶ X) = Limits.prod.fst := by simp
    simpa only [hid, Subobject.pullback_id, Functor.id_obj, hfst] using h1
  · intro h
    have h1 := (Subobject.pullback (Limits.prod.braiding Y X).hom).monotone h
    rw [← Subobject.pullback_comp] at h1
    have hsnd : (Limits.prod.braiding Y X).hom ≫
        (Limits.prod.fst : Limits.prod X Y ⟶ X) = Limits.prod.snd := by simp
    simpa only [hsnd] using h1

end ForcingQuantifierBridges

end Subobject.Classifier

/-! ### 2. Presheaf Relations -/

namespace Subobject

section PresheafRelations

variable {K : Type u} [Category.{v} K]

/-- Componentwise binary relation on `P.obj k` induced by an internal relation
`r : Subobject (Limits.prod P P)` in `K ⥤ Type w`. -/
def presheafComponentRel {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) (k : K)
    (a b : P.obj k) : Prop :=
  FunctorToTypes.prodMk a b ∈ Set.range (r.arrow.app k)

/-- Definitional unfolding of `Subobject.presheafComponentRel`. -/
theorem presheafComponentRel_def {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) (k : K)
    (a b : P.obj k) :
    r.presheafComponentRel k a b ↔ FunctorToTypes.prodMk a b ∈ Set.range (r.arrow.app k) :=
  Iff.rfl

/-- Coordinate projection characterization of `Subobject.presheafComponentRel`. -/
theorem presheafComponentRel_iff_exists {P : K ⥤ Type w} (r : Subobject (Limits.prod P P))
    (k : K) (a b : P.obj k) :
    r.presheafComponentRel k a b ↔
      ∃ z : (r : K ⥤ Type w).obj k,
        ((Limits.prod.fst (X := P) (Y := P)).app k (r.arrow.app k z) = a) ∧
        ((Limits.prod.snd (X := P) (Y := P)).app k (r.arrow.app k z) = b) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_, ?_⟩ <;> simp [hz]
  · rintro ⟨z, hz₁, hz₂⟩
    refine ⟨z, ?_⟩
    exact FunctorToTypes.prod_ext' P P k _ _ (by simp [hz₁]) (by simp [hz₂])

/-- Naturality of `Subobject.presheafComponentRel` along morphisms `f : k ⟶ k'`. -/
theorem presheafComponentRel_map {P : K ⥤ Type w} (r : Subobject (Limits.prod P P))
    {k k' : K} (f : k ⟶ k') {a b : P.obj k} (h : r.presheafComponentRel k a b) :
    r.presheafComponentRel k' (P.map f a) (P.map f b) := by
  rw [presheafComponentRel_iff_exists] at h ⊢
  obtain ⟨z, hz₁, hz₂⟩ := h
  refine ⟨(r : K ⥤ Type w).map f z, ?_, ?_⟩
  · have hnat := NatTrans.naturality_apply r.arrow f z
    have hfst := NatTrans.naturality_apply (Limits.prod.fst (X := P) (Y := P)) f
      (r.arrow.app k z)
    change (Limits.prod.fst (X := P) (Y := P)).app k'
        (r.arrow.app k' ((r : K ⥤ Type w).map f z)) = P.map f a
    rw [hnat, hfst, hz₁]
  · have hnat := NatTrans.naturality_apply r.arrow f z
    have hsnd := NatTrans.naturality_apply (Limits.prod.snd (X := P) (Y := P)) f
      (r.arrow.app k z)
    change (Limits.prod.snd (X := P) (Y := P)).app k'
        (r.arrow.app k' ((r : K ⥤ Type w).map f z)) = P.map f b
    rw [hnat, hsnd, hz₂]

/-- Constructs a `Subobject (Limits.prod P P)` from a natural family of pointwise binary relations
`R k : P.obj k → P.obj k → Prop`. -/
noncomputable def ofPointwiseRel {P : K ⥤ Type w}
    (R : ∀ k : K, P.obj k → P.obj k → Prop)
    (hmap : ∀ ⦃k k' : K⦄ (f : k ⟶ k') ⦃a b : P.obj k⦄,
      R k a b → R k' (P.map f a) (P.map f b)) :
    Subobject (Limits.prod P P) :=
  Subobject.mk
    ({ obj := fun k ↦ { z : (P ⨯ P).obj k |
        R k ((Limits.prod.fst (X := P) (Y := P)).app k z)
          ((Limits.prod.snd (X := P) (Y := P)).app k z) }
       map := fun {k k'} f z hz ↦ by
         have hfst := NatTrans.naturality_apply (Limits.prod.fst (X := P) (Y := P)) f z
         have hsnd := NatTrans.naturality_apply (Limits.prod.snd (X := P) (Y := P)) f z
         change R k' ((Limits.prod.fst (X := P) (Y := P)).app k' ((P ⨯ P).map f z))
           ((Limits.prod.snd (X := P) (Y := P)).app k' ((P ⨯ P).map f z))
         rw [hfst, hsnd]
         exact hmap f hz } : Subfunctor (Limits.prod P P)).ι

/-- Componentwise evaluation of `Subobject.ofPointwiseRel`. -/
@[simp, grind =]
theorem presheafComponentRel_ofPointwiseRel {P : K ⥤ Type w}
    (R : ∀ k : K, P.obj k → P.obj k → Prop)
    (hmap : ∀ ⦃k k' : K⦄ (f : k ⟶ k') ⦃a b : P.obj k⦄,
      R k a b → R k' (P.map f a) (P.map f b))
    (k : K) (a b : P.obj k) :
    (ofPointwiseRel R hmap).presheafComponentRel k a b ↔ R k a b := by
  let S : Subfunctor (Limits.prod P P) :=
    { obj := fun k ↦ { z : (P ⨯ P).obj k |
        R k ((Limits.prod.fst (X := P) (Y := P)).app k z)
          ((Limits.prod.snd (X := P) (Y := P)).app k z) }
      map := fun {k k'} f z hz ↦ by
        have hfst := NatTrans.naturality_apply (Limits.prod.fst (X := P) (Y := P)) f z
        have hsnd := NatTrans.naturality_apply (Limits.prod.snd (X := P) (Y := P)) f z
        change R k' ((Limits.prod.fst (X := P) (Y := P)).app k' ((P ⨯ P).map f z))
          ((Limits.prod.snd (X := P) (Y := P)).app k' ((P ⨯ P).map f z))
        rw [hfst, hsnd]
        exact hmap f hz }
  have hrange : Subfunctor.range (Subobject.mk S.ι).arrow = S :=
    Subfunctor.range_subobjectMk_ι S
  have hmem : FunctorToTypes.prodMk a b ∈ Set.range ((ofPointwiseRel R hmap).arrow.app k) ↔
      FunctorToTypes.prodMk a b ∈ S.obj k := by
    dsimp only [ofPointwiseRel]
    rw [← hrange]
    rfl
  simpa only [presheafComponentRel_def, S, Set.mem_ofPred_eq, FunctorToTypes.prodMk_fst,
    FunctorToTypes.prodMk_snd] using hmem

/-- Componentwise binary relation morphism `(r.obj k) ⟶ (P.obj k ⨯ P.obj k)` induced by
`r : Subobject (Limits.prod P P)`. -/
noncomputable def presheafComponentLift {P : K ⥤ Type w}
    (r : Subobject (Limits.prod P P)) (k : K) :
    (r : K ⥤ Type w).obj k ⟶ Limits.prod (P.obj k) (P.obj k) :=
  Limits.prod.lift
    (r.arrow.app k ≫ (Limits.prod.fst (X := P) (Y := P)).app k)
    (r.arrow.app k ≫ (Limits.prod.snd (X := P) (Y := P)).app k)

/-- Definitional unfolding of `Subobject.presheafComponentLift`. -/
theorem presheafComponentLift_def {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) (k : K) :
    presheafComponentLift r k =
      Limits.prod.lift
        (r.arrow.app k ≫ (Limits.prod.fst (X := P) (Y := P)).app k)
        (r.arrow.app k ≫ (Limits.prod.snd (X := P) (Y := P)).app k) :=
  rfl

/-- Componentwise relation morphism `presheafComponentLift r k` is a monomorphism. -/
instance instMonoPresheafComponentLift {P : K ⥤ Type w}
    (r : Subobject (Limits.prod P P)) (k : K) :
    Mono (presheafComponentLift r k) := by
  rw [mono_iff_injective]
  intro z₁ z₂ hz
  have hinj : Function.Injective (r.arrow.app k) :=
    (mono_iff_injective (r.arrow.app k)).mp inferInstance
  apply hinj
  have hm : (↾fun _ : PUnit.{w + 1} ↦ z₁) ≫ presheafComponentLift r k =
      (↾fun _ : PUnit.{w + 1} ↦ z₂) ≫ presheafComponentLift r k := by
    apply ConcreteCategory.hom_ext
    intro ⟨⟩
    exact hz
  refine FunctorToTypes.prod_ext' P P k _ _ ?_ ?_
  · have h1 := hm =≫ Limits.prod.fst
    rw [assoc, assoc, presheafComponentLift, Limits.prod.lift_fst] at h1
    have h1' := congr_hom h1 PUnit.unit
    simp only [comp_apply] at h1'
    exact h1'
  · have h2 := hm =≫ Limits.prod.snd
    rw [assoc, assoc, presheafComponentLift, Limits.prod.lift_snd] at h2
    have h2' := congr_hom h2 PUnit.unit
    simp only [comp_apply] at h2'
    exact h2'

/-- Categorical subobject of `Limits.prod (P.obj k) (P.obj k)` in `Type w` obtained by evaluating
`r : Subobject (Limits.prod P P)` at `k : K`. -/
noncomputable def presheafComponentSubobject {P : K ⥤ Type w} (r : Subobject (Limits.prod P P))
    (k : K) : Subobject (Limits.prod (P.obj k) (P.obj k)) :=
  Subobject.mk (presheafComponentLift r k)

private lemma presheaf_factors_iff {W X : K ⥤ Type w} (r : Subobject X) (g : W ⟶ X) :
    r.Factors g ↔ ∀ (k : K) (w : W.obj k), g.app k w ∈ Set.range (r.arrow.app k) := by
  constructor
  · intro h k w
    rw [Subobject.factors_iff] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨u.app k w, congr_hom (congr_app hu k) w⟩
  · intro h
    have hinj : ∀ k, Function.Injective (r.arrow.app k) :=
      fun k ↦ (mono_iff_injective (r.arrow.app k)).mp inferInstance
    choose u hu using fun k w ↦ h k w
    let uNat : W ⟶ (r : K ⥤ Type w) :=
      { app := fun k ↦ ↾u k
        naturality := fun {k k'} f ↦ by
          ext w
          apply hinj k'
          have h1 := (NatTrans.naturality_apply r.arrow f (u k w)).symm
          have h2 := (NatTrans.naturality_apply g f w).symm
          change r.arrow.app k' (u k' (W.map f w)) =
            r.arrow.app k' ((r : K ⥤ Type w).map f (u k w))
          rw [hu k' (W.map f w), ← h2, ← hu k w, ← h1] }
    rw [Subobject.factors_iff]
    refine ⟨uNat, ?_⟩
    ext k w
    exact hu k w

private lemma diag_app_apply (P : K ⥤ Type w) (k : K) (a : P.obj k) :
    (Limits.diag P).app k a = FunctorToTypes.prodMk a a := by
  refine FunctorToTypes.prod_ext' P P k _ _ ?_ ?_
  · have h1 := congr_hom
      (congr_app (by simp : (Limits.diag P ≫ Limits.prod.fst : P ⟶ P) = 𝟙 P) k) a
    simpa only [FunctorToTypes.prodMk_fst, NatTrans.comp_app, comp_apply, NatTrans.id_app,
      id_apply] using h1
  · have h2 := congr_hom
      (congr_app (by simp : (Limits.diag P ≫ Limits.prod.snd : P ⟶ P) = 𝟙 P) k) a
    simpa only [FunctorToTypes.prodMk_snd, NatTrans.comp_app, comp_apply, NatTrans.id_app,
      id_apply] using h2

private lemma prod_lift_app_apply {W X Y : K ⥤ Type w} (f : W ⟶ X) (g : W ⟶ Y) (k : K)
    (w : W.obj k) :
    (Limits.prod.lift f g).app k w = FunctorToTypes.prodMk (f.app k w) (g.app k w) := by
  refine FunctorToTypes.prod_ext' X Y k _ _ ?_ ?_
  · have h1 := congr_hom (congr_app (Limits.prod.lift_fst f g) k) w
    simpa only [FunctorToTypes.prodMk_fst, NatTrans.comp_app, comp_apply] using h1
  · have h2 := congr_hom (congr_app (Limits.prod.lift_snd f g) k) w
    simpa only [FunctorToTypes.prodMk_snd, NatTrans.comp_app, comp_apply] using h2

/-- Componentwise factors characterization of `presheafComponentSubobject`: `⟨a, b⟩` factors
through `r.presheafComponentSubobject k` iff `r.presheafComponentRel k a b`. -/
theorem presheafComponentSubobject_factors_iff {P : K ⥤ Type w} (r : Subobject (Limits.prod P P))
    (k : K) (a b : P.obj k) :
    (r.presheafComponentSubobject k).Factors
      (Limits.prod.lift (↾fun _ : PUnit.{w + 1} ↦ a) (↾fun _ : PUnit.{w + 1} ↦ b)) ↔
      r.presheafComponentRel k a b := by
  rw [presheafComponentSubobject, Subobject.mk_factors_iff]
  change (∃ z : PUnit.{w + 1} ⟶ (r : K ⥤ Type w).obj k,
      z ≫ presheafComponentLift r k =
        Limits.prod.lift (↾fun _ : PUnit.{w + 1} ↦ a) (↾fun _ : PUnit.{w + 1} ↦ b)) ↔
    FunctorToTypes.prodMk a b ∈ Set.range (r.arrow.app k)
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z PUnit.unit, ?_⟩
    refine FunctorToTypes.prod_ext' P P k _ _ ?_ ?_
    · have h1 := hz =≫ Limits.prod.fst
      rw [assoc, presheafComponentLift, Limits.prod.lift_fst, Limits.prod.lift_fst] at h1
      have h1' := congr_hom h1 PUnit.unit
      simp only [comp_apply] at h1'
      rw [FunctorToTypes.prodMk_fst]
      exact h1'
    · have h2 := hz =≫ Limits.prod.snd
      rw [assoc, presheafComponentLift, Limits.prod.lift_snd, Limits.prod.lift_snd] at h2
      have h2' := congr_hom h2 PUnit.unit
      simp only [comp_apply] at h2'
      rw [FunctorToTypes.prodMk_snd]
      exact h2'
  · rintro ⟨z, hz⟩
    refine ⟨↾fun _ ↦ z, ?_⟩
    apply Limits.prod.hom_ext
    · rw [assoc, presheafComponentLift, Limits.prod.lift_fst, Limits.prod.lift_fst]
      ext ⟨⟩
      change (Limits.prod.fst (X := P) (Y := P)).app k (r.arrow.app k z) = a
      rw [hz, FunctorToTypes.prodMk_fst]
    · rw [assoc, presheafComponentLift, Limits.prod.lift_snd, Limits.prod.lift_snd]
      ext ⟨⟩
      change (Limits.prod.snd (X := P) (Y := P)).app k (r.arrow.app k z) = b
      rw [hz, FunctorToTypes.prodMk_snd]

private theorem presheafComponentSubobject_factors_lift_iff {P : K ⥤ Type w}
    (r : Subobject (Limits.prod P P)) (k : K) {V : Type w} (f g : V ⟶ P.obj k) :
    (r.presheafComponentSubobject k).Factors (Limits.prod.lift f g) ↔
      ∀ v : V, r.presheafComponentRel k (f v) (g v) := by
  constructor
  · intro hfac v
    rw [← presheafComponentSubobject_factors_iff r k (f v) (g v)]
    have hcomp : Limits.prod.lift (↾fun _ : PUnit.{w + 1} ↦ f v) (↾fun _ : PUnit.{w + 1} ↦ g v) =
        (↾fun _ : PUnit.{w + 1} ↦ v) ≫ Limits.prod.lift f g := by
      apply Limits.prod.hom_ext <;> ext ⟨⟩ <;> simp
    rw [hcomp]
    exact Subobject.factors_of_factors_right _ hfac
  · intro h
    rw [presheafComponentSubobject, Subobject.mk_factors_iff]
    choose u hu using fun v ↦ h v
    refine ⟨↾u, ?_⟩
    change (↾u : V ⟶ (r : K ⥤ Type w).obj k) ≫ presheafComponentLift r k =
      Limits.prod.lift f g
    apply Limits.prod.hom_ext
    · rw [assoc, presheafComponentLift, Limits.prod.lift_fst, Limits.prod.lift_fst]
      ext v
      change (Limits.prod.fst (X := P) (Y := P)).app k (r.arrow.app k (u v)) = f v
      rw [hu v, FunctorToTypes.prodMk_fst]
    · rw [assoc, presheafComponentLift, Limits.prod.lift_snd, Limits.prod.lift_snd]
      ext v
      change (Limits.prod.snd (X := P) (Y := P)).app k (r.arrow.app k (u v)) = g v
      rw [hu v, FunctorToTypes.prodMk_snd]

/-- Pointwise reflexivity in `K ⥤ Type w`: `r.IsReflexiveRel` iff each `r.presheafComponentRel k`
is reflexive. -/
theorem isReflexiveRel_iff_pointwise {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsReflexiveRel ↔ ∀ (k : K) (a : P.obj k), r.presheafComponentRel k a a := by
  rw [Subobject.isReflexiveRel_iff]
  have hfac : Subobject.mk (Limits.diag P) ≤ r ↔ r.Factors (Limits.diag P) :=
    ⟨fun h ↦ Subobject.factors_of_le _ h (Subobject.mk_factors_self _),
     fun h ↦ Subobject.mk_le_of_comm (r.factorThru _ h) (r.factorThru_arrow _ h)⟩
  rw [hfac, presheaf_factors_iff]
  constructor
  · intro h k a
    have ha := h k a
    rwa [diag_app_apply] at ha
  · intro h k a
    rw [diag_app_apply]
    exact h k a

/-- Pointwise symmetry in `K ⥤ Type w`: `r.IsSymmetricRel` iff each `r.presheafComponentRel k` is
symmetric. -/
theorem isSymmetricRel_iff_pointwise {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsSymmetricRel ↔
      ∀ (k : K) (a b : P.obj k),
        r.presheafComponentRel k a b → r.presheafComponentRel k b a := by
  rw [Subobject.isSymmetricRel_iff_factors]
  constructor
  · intro h k a b hab
    rw [presheafComponentRel_iff_exists] at hab
    obtain ⟨z, hz₁, hz₂⟩ := hab
    have hsym := h (r.arrow ≫ Limits.prod.fst) (r.arrow ≫ Limits.prod.snd) (by
      have heq : Limits.prod.lift (r.arrow ≫ Limits.prod.fst) (r.arrow ≫ Limits.prod.snd) =
          r.arrow := by apply Limits.prod.hom_ext <;> simp
      rw [heq]
      exact Subobject.factors_self r)
    rw [presheaf_factors_iff] at hsym
    have hz := hsym k z
    rw [prod_lift_app_apply] at hz
    simpa only [NatTrans.comp_app, comp_apply, hz₁, hz₂, presheafComponentRel_def] using hz
  · intro h W a b hab
    rw [presheaf_factors_iff] at hab ⊢
    intro k w
    have hk := hab k w
    rw [prod_lift_app_apply] at hk ⊢
    exact h k (a.app k w) (b.app k w) hk

/-- Pointwise transitivity in `K ⥤ Type w`: `r.IsTransitiveRel` iff each
`r.presheafComponentRel k` is transitive. -/
theorem isTransitiveRel_iff_pointwise {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsTransitiveRel ↔
      ∀ (k : K) (a b c : P.obj k),
        r.presheafComponentRel k a b → r.presheafComponentRel k b c →
        r.presheafComponentRel k a c := by
  rw [Subobject.isTransitiveRel_iff_factors]
  constructor
  · intro h k a b c hab hbc
    rw [presheafComponentRel_iff_exists] at hab hbc
    obtain ⟨z₁, hz₁a, hz₁b⟩ := hab
    obtain ⟨z₂, hz₂b, hz₂c⟩ := hbc
    let p₁ : (r : K ⥤ Type w) ⟶ P := r.arrow ≫ Limits.prod.fst
    let p₂ : (r : K ⥤ Type w) ⟶ P := r.arrow ≫ Limits.prod.snd
    let Q := Limits.pullback p₂ p₁
    let a' : Q ⟶ P := Limits.pullback.fst p₂ p₁ ≫ p₁
    let b' : Q ⟶ P := Limits.pullback.fst p₂ p₁ ≫ p₂
    let c' : Q ⟶ P := Limits.pullback.snd p₂ p₁ ≫ p₂
    have h1 : r.Factors (Limits.prod.lift a' b') := by
      have heq : Limits.prod.lift a' b' = Limits.pullback.fst p₂ p₁ ≫ r.arrow := by
        apply Limits.prod.hom_ext <;> simp [a', b', p₁, p₂]
      rw [heq]
      exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
    have h2 : r.Factors (Limits.prod.lift b' c') := by
      have hb : b' = Limits.pullback.snd p₂ p₁ ≫ p₁ := Limits.pullback.condition
      have heq : Limits.prod.lift b' c' = Limits.pullback.snd p₂ p₁ ≫ r.arrow := by
        apply Limits.prod.hom_ext
        · simp [hb, p₁]
        · simp [c', p₂]
      rw [heq]
      exact Subobject.factors_of_factors_right _ (Subobject.factors_self r)
    have htrans := h a' b' c' h1 h2
    rw [presheaf_factors_iff] at htrans
    let evalK := (evaluation K (Type w)).obj k
    let qLift : PUnit.{w + 1} ⟶ Limits.pullback (evalK.map p₂) (evalK.map p₁) :=
      Limits.pullback.lift (↾fun _ : PUnit.{w + 1} ↦ z₁) (↾fun _ : PUnit.{w + 1} ↦ z₂) (by
        ext ⟨⟩
        exact hz₁b.trans hz₂b.symm)
    let q : PUnit.{w + 1} ⟶ Q.obj k := qLift ≫ (PreservesPullback.iso evalK p₂ p₁).inv
    have hq₁ : (Limits.pullback.fst p₂ p₁).app k (q PUnit.unit) = z₁ := by
      have hfst : qLift ≫ (PreservesPullback.iso evalK p₂ p₁).inv ≫
          evalK.map (Limits.pullback.fst p₂ p₁) = ↾fun _ : PUnit.{w + 1} ↦ z₁ := by
        rw [PreservesPullback.iso_inv_fst, Limits.pullback.lift_fst]
      exact congr_hom hfst PUnit.unit
    have hq₂ : (Limits.pullback.snd p₂ p₁).app k (q PUnit.unit) = z₂ := by
      have hsnd : qLift ≫ (PreservesPullback.iso evalK p₂ p₁).inv ≫
          evalK.map (Limits.pullback.snd p₂ p₁) = ↾fun _ : PUnit.{w + 1} ↦ z₂ := by
        rw [PreservesPullback.iso_inv_snd, Limits.pullback.lift_snd]
      exact congr_hom hsnd PUnit.unit
    have hres := htrans k (q PUnit.unit)
    rw [prod_lift_app_apply] at hres
    have ha_eq : a'.app k (q PUnit.unit) = a := by
      calc a'.app k (q PUnit.unit)
        _ = p₁.app k ((Limits.pullback.fst p₂ p₁).app k (q PUnit.unit)) := rfl
        _ = p₁.app k z₁ := by rw [hq₁]
        _ = a := hz₁a
    have hc_eq : c'.app k (q PUnit.unit) = c := by
      calc c'.app k (q PUnit.unit)
        _ = p₂.app k ((Limits.pullback.snd p₂ p₁).app k (q PUnit.unit)) := rfl
        _ = p₂.app k z₂ := by rw [hq₂]
        _ = c := hz₂c
    rwa [ha_eq, hc_eq] at hres
  · intro h W a b c hab hbc
    rw [presheaf_factors_iff] at hab hbc ⊢
    intro k w
    have h1 := hab k w
    have h2 := hbc k w
    rw [prod_lift_app_apply] at h1 h2 ⊢
    exact h k (a.app k w) (b.app k w) (c.app k w) h1 h2

/-- Pointwise preorder characterization in `K ⥤ Type w`. -/
theorem isPreorderRel_iff_pointwise {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsPreorderRel ↔
      ∀ k : K,
        (∀ a : P.obj k, r.presheafComponentRel k a a) ∧
        (∀ a b c : P.obj k,
          r.presheafComponentRel k a b → r.presheafComponentRel k b c →
          r.presheafComponentRel k a c) := by
  rw [isPreorderRel_iff, isReflexiveRel_iff_pointwise, isTransitiveRel_iff_pointwise]
  exact ⟨fun ⟨hr, ht⟩ k ↦ ⟨hr k, ht k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

/-- Pointwise equivalence characterization in `K ⥤ Type w`: `r.IsEquivRel` iff each
`r.presheafComponentRel k` is a `_root_.Equivalence` on `P.obj k`. -/
theorem isEquivRel_iff_pointwise {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsEquivRel ↔ ∀ k : K, _root_.Equivalence (r.presheafComponentRel k) := by
  rw [isEquivRel_iff, isReflexiveRel_iff_pointwise, isSymmetricRel_iff_pointwise,
    isTransitiveRel_iff_pointwise]
  constructor
  · rintro ⟨hr, hs, ht⟩ k
    exact ⟨fun a ↦ hr k a, fun h ↦ hs k _ _ h, fun h₁ h₂ ↦ ht k _ _ _ h₁ h₂⟩
  · intro h
    exact ⟨fun k a ↦ (h k).refl a, fun k _ _ hab ↦ (h k).symm hab,
      fun k _ _ _ hab hbc ↦ (h k).trans hab hbc⟩

/-- **Pointwise Equivalence Relation Characterization in Presheaves**: `r : Subobject (P ⨯ P)` in
`K ⥤ Type w` is an internal equivalence relation iff each component subobject
`r.presheafComponentSubobject k` is an internal equivalence relation in `Type w`. -/
theorem isEquivRel_iff_pointwise_subobject {P : K ⥤ Type w} (r : Subobject (Limits.prod P P)) :
    r.IsEquivRel ↔ ∀ k : K, (r.presheafComponentSubobject k).IsEquivRel := by
  rw [isEquivRel_iff_pointwise]
  refine forall_congr' fun k ↦ ?_
  rw [isEquivRel_iff, isReflexiveRel_iff_factors, isSymmetricRel_iff_factors,
    isTransitiveRel_iff_factors]
  simp only [presheafComponentSubobject_factors_lift_iff]
  constructor
  · intro heq
    refine ⟨fun V f v ↦ heq.refl (f v), fun V f g h v ↦ heq.symm (h v),
      fun V f g h hfg hgh v ↦ heq.trans (hfg v) (hgh v)⟩
  · rintro ⟨hr, hs, ht⟩
    refine ⟨fun x ↦ hr (↾fun _ : PUnit.{w + 1} ↦ x) PUnit.unit,
      fun {a b} hab ↦ hs (↾fun _ : PUnit.{w + 1} ↦ a) (↾fun _ : PUnit.{w + 1} ↦ b)
        (fun _ ↦ hab) PUnit.unit,
      fun {a b c} hab hbc ↦ ht (↾fun _ : PUnit.{w + 1} ↦ a) (↾fun _ : PUnit.{w + 1} ↦ b)
        (↾fun _ : PUnit.{w + 1} ↦ c) (fun _ ↦ hab) (fun _ ↦ hbc) PUnit.unit⟩

/-- Equivalence characterization via `_root_.Equivalence (r.presheafComponentRel k)` and
`IsEquivalenceRelation` on the component projections. -/
theorem isEquivRel_iff_equivalence_pointwise {P : K ⥤ Type w}
    (r : Subobject (Limits.prod P P)) :
    r.IsEquivRel ↔
      ∀ k : K,
        IsEquivalenceRelation
          ((r.presheafComponentSubobject k).arrow ≫ Limits.prod.fst)
          ((r.presheafComponentSubobject k).arrow ≫ Limits.prod.snd) := by
  rw [isEquivRel_iff_pointwise_subobject]
  exact forall_congr' fun k ↦ isEquivRel_iff_isEquivalenceRelation _

/-- If each pointwise relation `R k` is a preorder (reflexive and transitive), then
`ofPointwiseRel R hmap` is an internal preorder in `K ⥤ Type w`. -/
theorem ofPointwiseRel_isPreorderRel {P : K ⥤ Type w}
    (R : ∀ k : K, P.obj k → P.obj k → Prop)
    (hmap : ∀ ⦃k k' : K⦄ (f : k ⟶ k') ⦃a b : P.obj k⦄,
      R k a b → R k' (P.map f a) (P.map f b))
    (hrefl : ∀ (k : K) (a : P.obj k), R k a a)
    (htrans : ∀ (k : K) (a b c : P.obj k), R k a b → R k b c → R k a c) :
    (ofPointwiseRel R hmap).IsPreorderRel := by
  rw [isPreorderRel_iff_pointwise]
  intro k
  simp only [presheafComponentRel_ofPointwiseRel]
  exact ⟨hrefl k, htrans k⟩

/-- If each pointwise relation `R k` is a `_root_.Equivalence`, then `ofPointwiseRel R hmap` is an
internal equivalence relation in `K ⥤ Type w`. -/
theorem ofPointwiseRel_isEquivRel {P : K ⥤ Type w}
    (R : ∀ k : K, P.obj k → P.obj k → Prop)
    (hmap : ∀ ⦃k k' : K⦄ (f : k ⟶ k') ⦃a b : P.obj k⦄,
      R k a b → R k' (P.map f a) (P.map f b))
    (heqv : ∀ k : K, _root_.Equivalence (R k)) :
    (ofPointwiseRel R hmap).IsEquivRel := by
  rw [isEquivRel_iff_pointwise]
  intro k
  refine ⟨fun a ↦ ?_, fun {a b} h ↦ ?_, fun {a b c} h₁ h₂ ↦ ?_⟩
  · simp only [presheafComponentRel_ofPointwiseRel]
    exact (heqv k).refl a
  · simp only [presheafComponentRel_ofPointwiseRel] at h ⊢
    exact (heqv k).symm h
  · simp only [presheafComponentRel_ofPointwiseRel] at h₁ h₂ ⊢
    exact (heqv k).trans h₁ h₂

end PresheafRelations

end Subobject

/-! ### 3. Presheaf Sieve Forcing Semantics -/

namespace Subobject.Classifier

section PresheafForcing

variable {D : Type u} [Category.{v} D]

private lemma presheaf_classifier_sieves_map {c d : D} (f : d ⟶ c) (S : Sieve c) :
    ((Presheaf.classifier D).Ω.map f.op S : Sieve d) = S.pullback f := by
  refine Sieve.ext fun e g ↦ Iff.rfl

/-- Component evaluation of `(Presheaf.classifier D).trueConst W` returns the maximal sieve `⊤`. -/
@[simp, grind =]
theorem presheaf_trueConst_app (W : Dᵒᵖ ⥤ Type (max u v)) (c : Dᵒᵖ) (w : W.obj c) :
    (((Presheaf.classifier D).trueConst W).app c w : Sieve c.unop) = (⊤ : Sieve c.unop) := rfl

private lemma prod_lift_uliftYonedaEquiv_symm {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) (b : Y.obj (Opposite.op c)) :
    Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
      uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b) := by
  apply uliftYonedaEquiv.{u}.injective
  rw [Equiv.apply_symm_apply]
  refine FunctorToTypes.prod_ext' X Y (Opposite.op c) _ _ ?_ ?_
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_fst]
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_snd]

/-- Componentwise forcing in presheaves: `a : W ⟶ X` forces `φ : X ⟶ Ω` iff `φ_c(a_c(w)) = ⊤`
for every `c : D` and `w : W(c)`. -/
theorem presheaf_forces_iff {W X : Dᵒᵖ ⥤ Type (max u v)} (a : W ⟶ X)
    (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces a φ ↔
      ∀ (c : D) (w : W.obj (Opposite.op c)),
        (φ.app (Opposite.op c) (a.app (Opposite.op c) w) : Sieve c) = (⊤ : Sieve c) := by
  rw [forces_def]
  constructor
  · intro h c w
    have happ : (a ≫ φ).app (Opposite.op c) w =
        ((Presheaf.classifier D).trueConst W).app (Opposite.op c) w :=
      congr_hom (NatTrans.congr_app h (Opposite.op c)) w
    simpa only [NatTrans.comp_app, comp_apply, presheaf_trueConst_app] using happ
  · intro h
    ext ⟨c⟩ w
    exact h c w

/-- **Yoneda Forcing in Presheaves**: for `c : D`, `x : X(c)`, and `φ : X ⟶ Ω`,
`uliftYoneda.obj c ⊩ φ(x)` holds iff `φ_c(x) = ⊤`. -/
theorem presheaf_forces_uliftYoneda_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (x : X.obj (Opposite.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm x) φ ↔
      (φ.app (Opposite.op c) x : Sieve c) = (⊤ : Sieve c) := by
  rw [presheaf_forces_iff]
  constructor
  · intro h
    have h0 := h c (ULift.up (𝟙 c))
    change (φ.app (Opposite.op c) (X.map (𝟙 c).op x) : Sieve c) = (⊤ : Sieve c) at h0
    simpa only [op_id, X.map_id, id_apply] using h0
  · intro hx d f
    have hnat : φ.app (Opposite.op d) (X.map f.down.op x) =
        ((Presheaf.classifier D).Ω.map f.down.op (φ.app (Opposite.op c) x) : Sieve d) :=
      NatTrans.naturality_apply φ f.down.op x
    have hmap : (uliftYonedaEquiv.{u}.symm x).app (Opposite.op d) f = X.map f.down.op x :=
      rfl
    rw [hmap, hnat, hx, presheaf_classifier_sieves_map, Sieve.pullback_top]

/-- **Membership Equivalence in Presheaves**: `uliftYoneda.obj c ⊩ φ(x)` iff `x` lies in the
`c`-component of `{x | φ}`. -/
theorem presheaf_forces_uliftYoneda_iff_mem_range {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (x : X.obj (Opposite.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm x) φ ↔
      x ∈ Set.range (((Presheaf.classifier D).predEquiv X φ).arrow.app (Opposite.op c)) := by
  rw [forces_iff_factors]
  let S := (Presheaf.classifier D).predEquiv X φ
  constructor
  · intro hfac
    rw [Subobject.factors_iff] at hfac
    obtain ⟨u, hu⟩ := hfac
    let e : (uliftYoneda.{u}.obj c).obj (Opposite.op c) := ULift.up (𝟙 c)
    refine ⟨u.app (Opposite.op c) e, ?_⟩
    have happ : (u ≫ S.arrow).app (Opposite.op c) e =
        (uliftYonedaEquiv.{u}.symm x).app (Opposite.op c) e :=
      congr_hom (NatTrans.congr_app hu (Opposite.op c)) e
    change S.arrow.app (Opposite.op c) (u.app (Opposite.op c) e) =
      X.map (𝟙 c).op x at happ
    simpa only [op_id, X.map_id, id_apply] using happ
  · rintro ⟨z, hz⟩
    rw [Subobject.factors_iff]
    refine ⟨uliftYonedaEquiv.{u}.symm z, ?_⟩
    ext ⟨d⟩ ⟨f⟩
    have hnat : S.arrow.app (Opposite.op d) ((S : Dᵒᵖ ⥤ Type (max u v)).map f.op z) =
        X.map f.op (S.arrow.app (Opposite.op c) z) :=
      NatTrans.naturality_apply S.arrow f.op z
    change S.arrow.app (Opposite.op d) ((S : Dᵒᵖ ⥤ Type (max u v)).map f.op z) = X.map f.op x
    rw [hnat, hz]

/-- **Projectivity of Representables**: every epimorphism `p : V ⟶ uliftYoneda.obj c` in
`Dᵒᵖ ⥤ Type (max u v)` splits (`∃ s, s ≫ p = 𝟙 (uliftYoneda.obj c)`). -/
theorem presheaf_epi_from_uliftYoneda_split {c : D} {V : Dᵒᵖ ⥤ Type (max u v)}
    (p : V ⟶ uliftYoneda.{u}.obj c) [Epi p] :
    ∃ s : uliftYoneda.{u}.obj c ⟶ V, s ≫ p = 𝟙 (uliftYoneda.{u}.obj c) := by
  have hepi : Epi (p.app (Opposite.op c)) := (NatTrans.epi_iff_epi_app p).mp inferInstance _
  have hsurj : Function.Surjective (p.app (Opposite.op c)) :=
    (epi_iff_surjective _).mp hepi
  obtain ⟨v, hv⟩ := hsurj (ULift.up (𝟙 c))
  refine ⟨uliftYonedaEquiv.{u}.symm v, uliftYonedaEquiv.{u}.injective ?_⟩
  rw [uliftYonedaEquiv_comp, Equiv.apply_symm_apply, hv]
  rfl

/-- **Presheaf Existential Forcing at Representables**:
`uliftYoneda.obj c ⊩ (∃ y, φ(a, y))` holds iff there exists `b : Y(c)` such that
`φ_c(a, b) = ⊤`. -/
theorem presheaf_forces_existsProp_uliftYoneda_iff {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (Opposite.op c)) (φ : Limits.prod X Y ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm a)
        ((Presheaf.classifier D).existsProp φ) ↔
      ∃ b : Y.obj (Opposite.op c),
        (φ.app (Opposite.op c) (FunctorToTypes.prodMk a b) : Sieve c) = (⊤ : Sieve c) := by
  rw [forces_existsProp_iff]
  constructor
  · rintro ⟨V, p, hp, b, hb⟩
    obtain ⟨s, hs⟩ := presheaf_epi_from_uliftYoneda_split p
    let b' : Y.obj (Opposite.op c) := uliftYonedaEquiv.{u} (s ≫ b)
    refine ⟨b', ?_⟩
    have hcomp := Forces.comp (Presheaf.classifier D) hb s
    have hs_pair : s ≫ Limits.prod.lift (p ≫ uliftYonedaEquiv.{u}.symm a) b =
        uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b') := by
      rw [← prod_lift_uliftYonedaEquiv_symm a b']
      apply Limits.prod.hom_ext
      · rw [assoc, Limits.prod.lift_fst, ← assoc, hs, id_comp, Limits.prod.lift_fst]
      · rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd]
        exact (uliftYonedaEquiv.{u}.symm_apply_apply (s ≫ b)).symm
    rw [hs_pair, presheaf_forces_uliftYoneda_iff] at hcomp
    exact hcomp
  · rintro ⟨b, hb⟩
    refine ⟨uliftYoneda.{u}.obj c, 𝟙 (uliftYoneda.{u}.obj c), inferInstance,
      uliftYonedaEquiv.{u}.symm b, ?_⟩
    rw [id_comp, prod_lift_uliftYonedaEquiv_symm, presheaf_forces_uliftYoneda_iff]
    exact hb

end PresheafForcing

end Subobject.Classifier

end CategoryTheory
