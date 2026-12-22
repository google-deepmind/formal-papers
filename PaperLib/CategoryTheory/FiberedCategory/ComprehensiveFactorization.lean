/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.Opfibration
public import PaperLib.CategoryTheory.FiberedCategory.PresheafEquivalence
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Limits.Final

import PaperLib.CategoryTheory.Groupoid.Covering

/-!
# Comma Projections, the Chevalley Criterion, and Comprehensive Factorization

This module establishes three foundational results in 1-categorical fibered category theory. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Comma projections**: for arbitrary `L : A ⥤ T` and `R : B ⥤ T`, `Comma.fst L R` is fibered
   via `Comma.liftFst` and a discrete fibration when every arrow in `B` is `eqToHom` (including
   `Discrete X` and `CostructuredArrow.proj F t`); dually, `Comma.snd L R` is opfibered via
   `Comma.liftSnd` and a discrete opfibration when every arrow in `A` is `eqToHom` (including
   `Discrete X` and `StructuredArrow.proj t G`).
2. **Chevalley comma-adjunction criterion and sharpness**: `p : E ⥤ C` is fibered iff
   `Arrow.toCommaRight p : Arrow E ⥤ Comma (𝟭 C) p` admits a right adjoint with invertible,
   strictly base-target aligned counit (`Comma.IsBaseTargetAligned`), with sharpness witnesses on
   `Fin 2` (comma orientation) and `Codiscrete Bool` (strict base-target alignment).
3. **Opposite duality and Street–Walters comprehensive factorization**: `op`, `leftOp`, and
   `rightOp` swap discrete fibrations and discrete opfibrations. Every `F : C ⥤ D` factors strictly
   into an initial functor followed by a discrete opfibration (`F.comprehensiveOpfibPresheaf` being
   a left Kan extension of the terminal copresheaf along `F`), and dually into a final functor
   followed by a discrete fibration (with dual presheaf `F.comprehensiveFibPresheaf`).

## Main definitions

- `CategoryTheory.Comma.liftFst`, `CategoryTheory.Comma.liftSnd`: canonical cartesian and
  cocartesian lifts along the comma projections `Comma.fst` and `Comma.snd`.
- `CategoryTheory.Arrow.toCommaRight`, `CategoryTheory.Arrow.toCommaLeft`,
  `CategoryTheory.Comma.IsBaseTargetAligned`: Chevalley comparison functors from `Arrow E` and the
  strict base-target alignment predicate on adjunction counits.
- `CategoryTheory.Functor.comprehensiveOpfibPresheaf`,
  `CategoryTheory.Functor.comprehensiveOpfibUnit`, `CategoryTheory.Functor.toComprehensiveOpfib`,
  `CategoryTheory.Functor.comprehensiveOpfibProj`,
  `CategoryTheory.Functor.costructuredArrowToComprehensiveOpfibEquiv`: Street–Walters copresheaf,
  Kan-extension unit, initial + discrete-opfibration factorization, and slice component
  equivalence.
- `CategoryTheory.Functor.comprehensiveFibPresheaf`, `CategoryTheory.Functor.toComprehensiveFib`,
  `CategoryTheory.Functor.comprehensiveFibProj`,
  `CategoryTheory.Functor.structuredArrowToComprehensiveFibEquiv`: dual presheaf, final +
  discrete-fibration factorization, and coslice component equivalence.

## Main results

- `CategoryTheory.Comma.isStronglyCartesian_liftFst`, `CategoryTheory.Comma.instIsFiberedFst`,
  `CategoryTheory.Comma.isDiscreteFibration_fst_of_eqToHom`,
  `CategoryTheory.Comma.instIsDiscreteFibrationFstDiscrete`,
  `CategoryTheory.CostructuredArrow.instIsDiscreteFibrationProj`,
  `CategoryTheory.Comma.isStronglyCocartesian_liftSnd`, `CategoryTheory.Comma.instIsOpfiberedSnd`,
  `CategoryTheory.Comma.isDiscreteOpfibration_snd_of_eqToHom`,
  `CategoryTheory.Comma.instIsDiscreteOpfibrationSndDiscrete`,
  `CategoryTheory.StructuredArrow.instIsDiscreteOpfibrationProj`: Grothendieck and discrete
  (op)fibration structures on comma and (co)structured-arrow projections.
- `CategoryTheory.Comma.IsBaseTargetAligned.isIso`,
  `CategoryTheory.Functor.isFibered_of_isBaseTargetAligned`,
  `CategoryTheory.Functor.isFibered_iff_adjunction_toCommaRight`,
  `CategoryTheory.exists_isDiscreteFibration_not_adjunction_toCommaLeft`,
  `CategoryTheory.exists_equivalence_toCommaRight_not_isPreFibered`: Chevalley's comma-adjunction
  characterization of Grothendieck fibrations and its orientation/alignment sharpness witnesses.
- `CategoryTheory.Functor.isDiscreteFibration_op_iff_isDiscreteOpfibration`,
  `CategoryTheory.Functor.isDiscreteOpfibration_op_iff_isDiscreteFibration`,
  `CategoryTheory.Functor.isDiscreteFibration_leftOp_iff_isDiscreteOpfibration`,
  `CategoryTheory.Functor.isDiscreteOpfibration_leftOp_iff_isDiscreteFibration`,
  `CategoryTheory.Functor.isDiscreteFibration_rightOp_iff_isDiscreteOpfibration`,
  `CategoryTheory.Functor.isDiscreteOpfibration_rightOp_iff_isDiscreteFibration`: opposite-duality
  swaps between discrete fibrations and discrete opfibrations.
- `CategoryTheory.Functor.instIsLeftKanExtensionComprehensiveOpfibPresheaf`,
  `CategoryTheory.Functor.toComprehensiveOpfib_comp_proj`,
  `CategoryTheory.Functor.instInitialToComprehensiveOpfib`,
  `CategoryTheory.Functor.exists_comprehensive_opfibration_factorization`,
  `CategoryTheory.Functor.toComprehensiveFib_comp_proj`,
  `CategoryTheory.Functor.instFinalToComprehensiveFib`,
  `CategoryTheory.Functor.exists_comprehensive_fibration_factorization`: left Kan extension
  universal property and both Street–Walters comprehensive factorization theorems.

## Implementation notes

- All general definitions and theorems are universe-polymorphic over category object and morphism
  universes.
- Blanket `@[expose] public section` is avoided; only public definitions whose bodies callers
  unfold carry `@[expose]`, keeping theorem and `Prop`-instance proofs encapsulated.
- Existing `CategoryTheory.*` declaration names and signatures are preserved for full downstream
  compatibility.

## References

* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics **50**, Cambridge University Press, ISBN 0-521-44178-1.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*][borceux-vol2]
  (1994), Encyclopedia of Mathematics **51**, Cambridge University Press.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002),
  Vol. 1, Oxford University Press, ISBN 978-0-19-853425-9.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, ISBN 048680903X.
* R. Street and R. F. C. Walters, *The comprehensive factorization of a functor* (1973), Bulletin
  of the American Mathematical Society.
* Fabrizio Genovese, Fosco Loregian, Caterina Puca, *Fibrational linguistics: First concepts*,
  arXiv:2201.01136 (2022) (source licensed under CC BY 4.0).

## Tags

category theory, fibered category, discrete fibration, discrete opfibration, comma category,
Chevalley criterion, comprehensive factorization, Kan extension
-/

public section

namespace CategoryTheory

open Category Opposite Limits

/-! ### 1. Fibration and Opfibration Structure of Comma Projections -/

section CommaProjections

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T]

namespace Comma

/-- Canonical lifted morphism `(u, 𝟙 X.right) : ⟨a', X.right, L.map u ≫ X.hom⟩ ⟶ X` in `Comma L R`
lying over `u : a' ⟶ X.left` along `Comma.fst L R`. -/
@[expose]
def liftFst (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A} (u : a' ⟶ X.left) :
    Comma.mk a' X.right (L.map u ≫ X.hom) ⟶ X :=
  { left := u, right := 𝟙 X.right }

lemma liftFst_def (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A} (u : a' ⟶ X.left) :
    liftFst L R X u = { left := u, right := 𝟙 X.right } := rfl

@[simp, grind =] lemma liftFst_left (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A}
    (u : a' ⟶ X.left) : (liftFst L R X u).left = u := rfl

@[simp, grind =] lemma liftFst_right (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A}
    (u : a' ⟶ X.left) : (liftFst L R X u).right = 𝟙 X.right := rfl

/-- `Comma.liftFst L R X u` is strongly `(Comma.fst L R)`-cartesian over `u`. -/
theorem isStronglyCartesian_liftFst (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A}
    (u : a' ⟶ X.left) : (Comma.fst L R).IsStronglyCartesian u (liftFst L R X u) where
  toIsHomLift := IsHomLift.map (p := Comma.fst L R) (liftFst L R X u)
  universal_property' {Y} w φ' hφ' := by
    have hφ'_left : φ'.left = w ≫ u := by
      simpa using @IsHomLift.fac' _ _ _ _ (Comma.fst L R) _ _ _ _ (w ≫ u) φ' hφ'
    let χ : Y ⟶ Comma.mk a' X.right (L.map u ≫ X.hom) :=
      { left := w, right := φ'.right,
        w := by rw [← Category.assoc, ← L.map_comp, ← hφ'_left, φ'.w] }
    refine ⟨χ, ⟨IsHomLift.map (p := Comma.fst L R) χ,
      Comma.hom_ext _ _ hφ'_left.symm (Category.comp_id φ'.right)⟩,
      fun χ' ⟨hχ'_lift, hχ'_fac⟩ ↦ ?_⟩
    have hleft : χ'.left = w := by
      simpa using @IsHomLift.fac' _ _ _ _ (Comma.fst L R) _ _ _ _ w χ' hχ'_lift
    exact Comma.hom_ext _ _ hleft (by simpa using congrArg CommaMorphism.right hχ'_fac)

/-- Strong cartesianness instance for `Comma.liftFst L R X u` along `Comma.fst L R`. -/
instance instIsStronglyCartesianLiftFst (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {a' : A}
    (u : a' ⟶ X.left) : (Comma.fst L R).IsStronglyCartesian u (liftFst L R X u) :=
  isStronglyCartesian_liftFst L R X u

/-- The first projection `Comma.fst L R : Comma L R ⥤ A` is a Grothendieck fibration. -/
scoped instance instIsFiberedFst (L : A ⥤ T) (R : B ⥤ T) : (Comma.fst L R).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X _ u ↦
    ⟨Comma.mk _ X.right (L.map u ≫ X.hom), liftFst L R X u, inferInstance⟩

/-- If every morphism in `B` has equal endpoints and equals `eqToHom`, then `Comma.fst L R` is a
contravariant discrete fibration. -/
theorem isDiscreteFibration_fst_of_eqToHom (L : A ⥤ T) (R : B ⥤ T)
    (hB : ∀ ⦃b₁ b₂ : B⦄ (g : b₁ ⟶ b₂), ∃ h : b₁ = b₂, g = eqToHom h) :
    (Comma.fst L R).IsDiscreteFibration := by
  rw [Functor.isDiscreteFibration_iff_isFibered_and_vertical_eq]
  refine ⟨inferInstance, fun a ⟨xl, xr, xhom⟩ ⟨yl, yr, yhom⟩ φ hφ ↦ ?_⟩
  have : (Comma.fst L R).IsHomLift (𝟙 a) φ := hφ
  have hxl : xl = a := IsHomLift.domain_eq (Comma.fst L R) (𝟙 a) φ
  have hyl : yl = a := IsHomLift.codomain_eq (Comma.fst L R) (𝟙 a) φ
  have hφ_left : φ.left = eqToHom hxl ≫ 𝟙 a ≫ eqToHom hyl.symm :=
    IsHomLift.fac' (Comma.fst L R) (𝟙 a) φ
  obtain ⟨hr, hφ_right⟩ := hB φ.right
  dsimp only at hr hφ_right; subst hxl hyl hr
  simp only [eqToHom_refl, Category.comp_id] at hφ_left hφ_right
  have hhom : yhom = xhom := by
    have hw := φ.w
    rw [hφ_left, hφ_right, L.map_id, R.map_id, Category.id_comp, Category.comp_id] at hw; exact hw
  subst hhom; exact ⟨rfl, Comma.hom_ext _ _ hφ_left hφ_right⟩

/-- When `B = Discrete X`, the first comma projection `Comma.fst L R` is a discrete fibration. -/
instance instIsDiscreteFibrationFstDiscrete {X : Type u₂} (L : A ⥤ T) (R : Discrete X ⥤ T) :
    (Comma.fst L R).IsDiscreteFibration :=
  isDiscreteFibration_fst_of_eqToHom L R fun {_ _} g ↦
    ⟨Discrete.ext (Discrete.eq_of_hom g), Subsingleton.elim _ _⟩

/-- Canonical lifted morphism `(𝟙 X.left, v) : X ⟶ ⟨X.left, b', X.hom ≫ R.map v⟩` in `Comma L R`
lying over `v : X.right ⟶ b'` along `Comma.snd L R`. -/
@[expose]
def liftSnd (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B} (v : X.right ⟶ b') :
    X ⟶ Comma.mk X.left b' (X.hom ≫ R.map v) :=
  { left := 𝟙 X.left, right := v }

lemma liftSnd_def (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B} (v : X.right ⟶ b') :
    liftSnd L R X v = { left := 𝟙 X.left, right := v } := rfl

@[simp, grind =] lemma liftSnd_left (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B}
    (v : X.right ⟶ b') : (liftSnd L R X v).left = 𝟙 X.left := rfl

@[simp, grind =] lemma liftSnd_right (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B}
    (v : X.right ⟶ b') : (liftSnd L R X v).right = v := rfl

/-- `Comma.liftSnd L R X v` is strongly `(Comma.snd L R)`-cocartesian over `v`. -/
theorem isStronglyCocartesian_liftSnd (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B}
    (v : X.right ⟶ b') : (Comma.snd L R).IsStronglyCocartesian v (liftSnd L R X v) where
  toIsHomLift := IsHomLift.map (p := Comma.snd L R) (liftSnd L R X v)
  universal_property' {Y} w φ' hφ' := by
    have hφ'_right : φ'.right = v ≫ w := by
      simpa using @IsHomLift.fac' _ _ _ _ (Comma.snd L R) _ _ _ _ (v ≫ w) φ' hφ'
    let χ : Comma.mk X.left b' (X.hom ≫ R.map v) ⟶ Y :=
      { left := φ'.left, right := w,
        w := by rw [Category.assoc, ← R.map_comp, ← hφ'_right, φ'.w] }
    refine ⟨χ, ⟨IsHomLift.map (p := Comma.snd L R) χ,
      Comma.hom_ext _ _ (Category.id_comp φ'.left) hφ'_right.symm⟩,
      fun χ' ⟨hχ'_lift, hχ'_fac⟩ ↦ ?_⟩
    have hright : χ'.right = w := by
      simpa using @IsHomLift.fac' _ _ _ _ (Comma.snd L R) _ _ _ _ w χ' hχ'_lift
    exact Comma.hom_ext _ _ (by simpa using congrArg CommaMorphism.left hχ'_fac) hright

/-- Strong cocartesianness instance for `Comma.liftSnd L R X v` along `Comma.snd L R`. -/
instance instIsStronglyCocartesianLiftSnd (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) {b' : B}
    (v : X.right ⟶ b') : (Comma.snd L R).IsStronglyCocartesian v (liftSnd L R X v) :=
  isStronglyCocartesian_liftSnd L R X v

/-- The second projection `Comma.snd L R : Comma L R ⥤ B` is a Grothendieck opfibration. -/
instance instIsOpfiberedSnd (L : A ⥤ T) (R : B ⥤ T) : (Comma.snd L R).IsOpfibered :=
  Functor.IsOpfibered.of_exists_isStronglyCocartesian fun X _ v ↦
    ⟨Comma.mk X.left _ (X.hom ≫ R.map v), liftSnd L R X v, inferInstance⟩

/-- If every morphism in `A` has equal endpoints and equals `eqToHom`, then `Comma.snd L R` is a
covariant discrete opfibration. -/
theorem isDiscreteOpfibration_snd_of_eqToHom (L : A ⥤ T) (R : B ⥤ T)
    (hA : ∀ ⦃a₁ a₂ : A⦄ (f : a₁ ⟶ a₂), ∃ h : a₁ = a₂, f = eqToHom h) :
    (Comma.snd L R).IsDiscreteOpfibration := by
  rw [Functor.isDiscreteOpfibration_iff_cocartesian_and_vertical_eq]
  refine ⟨fun X _ v ↦ ⟨_, liftSnd L R X v, inferInstance⟩,
    fun ⟨xl, xr, xhom⟩ ⟨yl, yr, yhom⟩ φ hφ ↦ ?_⟩
  have : (Comma.snd L R).IsHomLift (𝟙 xr) φ := hφ
  have hcod : yr = xr := IsHomLift.codomain_eq (Comma.snd L R) (𝟙 xr) φ
  have hφ_right : φ.right = eqToHom rfl ≫ 𝟙 xr ≫ eqToHom hcod.symm :=
    IsHomLift.fac' (Comma.snd L R) (𝟙 xr) φ
  obtain ⟨hl, hφ_left⟩ := hA φ.left
  dsimp only at hl hφ_left; subst hcod hl
  simp only [eqToHom_refl, Category.comp_id] at hφ_right hφ_left
  have hhom : yhom = xhom := by
    have hw := φ.w
    rw [hφ_left, hφ_right, L.map_id, R.map_id, Category.id_comp, Category.comp_id] at hw; exact hw
  subst hhom; exact ⟨rfl, Comma.hom_ext _ _ hφ_left hφ_right⟩

/-- When `A = Discrete X`, the second comma projection `Comma.snd L R` is a discrete opfibration. -/
instance instIsDiscreteOpfibrationSndDiscrete {X : Type u₁} (L : Discrete X ⥤ T) (R : B ⥤ T) :
    (Comma.snd L R).IsDiscreteOpfibration :=
  isDiscreteOpfibration_snd_of_eqToHom L R fun {_ _} f ↦
    ⟨Discrete.ext (Discrete.eq_of_hom f), Subsingleton.elim _ _⟩

end Comma

/-- `CostructuredArrow.proj F t : CostructuredArrow F t ⥤ A` is a discrete fibration. -/
instance CostructuredArrow.instIsDiscreteFibrationProj (F : A ⥤ T) (t : T) :
    (CostructuredArrow.proj F t).IsDiscreteFibration := by
  refine Functor.IsDiscreteFibration.of_exists_unique
    (fun X _ u ↦ ⟨CostructuredArrow.mk (F.map u ≫ X.hom), CostructuredArrow.homMk' X u,
      IsHomLift.map (p := CostructuredArrow.proj F t) (CostructuredArrow.homMk' X u)⟩) ?_
  intro X Y₁ Y₂ a u φ₁ φ₂ h₁ h₂
  have : (CostructuredArrow.proj F t).IsHomLift u φ₁ := h₁
  have : (CostructuredArrow.proj F t).IsHomLift u φ₂ := h₂
  have hy₁ : Y₁.left = a := IsHomLift.domain_eq (CostructuredArrow.proj F t) u φ₁
  have hy₂ : Y₂.left = a := IsHomLift.domain_eq (CostructuredArrow.proj F t) u φ₂
  have hφ₁ : φ₁.left = eqToHom hy₁ ≫ u := by
    simpa using IsHomLift.fac' (CostructuredArrow.proj F t) u φ₁
  have hφ₂ : φ₂.left = eqToHom hy₂ ≫ u := by
    simpa using IsHomLift.fac' (CostructuredArrow.proj F t) u φ₂
  have hy : Y₁ = Y₂ := CostructuredArrow.obj_ext Y₁ Y₂ (hy₁.trans hy₂.symm) <| by
    rw [← CostructuredArrow.w φ₁, ← CostructuredArrow.w φ₂, hφ₁, hφ₂, F.map_comp_assoc,
      F.map_comp_assoc, ← F.map_comp_assoc, eqToHom_trans]
  subst hy; exact ⟨rfl, CostructuredArrow.hom_ext _ _ (by simpa using hφ₁.trans hφ₂.symm)⟩

/-- `StructuredArrow.proj t G : StructuredArrow t G ⥤ B` is a discrete opfibration. -/
instance StructuredArrow.instIsDiscreteOpfibrationProj (t : T) (G : B ⥤ T) :
    (StructuredArrow.proj t G).IsDiscreteOpfibration := by
  refine Functor.IsDiscreteOpfibration.of_exists_unique
    (fun X _ v ↦ ⟨StructuredArrow.mk (X.hom ≫ G.map v), StructuredArrow.homMk' X v,
      IsHomLift.map (p := StructuredArrow.proj t G) (StructuredArrow.homMk' X v)⟩) ?_
  intro X Y₁ Y₂ b v φ₁ φ₂ h₁ h₂
  have : (StructuredArrow.proj t G).IsHomLift v φ₁ := h₁
  have : (StructuredArrow.proj t G).IsHomLift v φ₂ := h₂
  have hy₁ : Y₁.right = b := IsHomLift.codomain_eq (StructuredArrow.proj t G) v φ₁
  have hy₂ : Y₂.right = b := IsHomLift.codomain_eq (StructuredArrow.proj t G) v φ₂
  have hφ₁ : φ₁.right = v ≫ eqToHom hy₁.symm := by
    simpa using IsHomLift.fac' (StructuredArrow.proj t G) v φ₁
  have hφ₂ : φ₂.right = v ≫ eqToHom hy₂.symm := by
    simpa using IsHomLift.fac' (StructuredArrow.proj t G) v φ₂
  have hy : Y₁ = Y₂ := StructuredArrow.obj_ext Y₁ Y₂ (hy₁.trans hy₂.symm) <| by
    rw [← StructuredArrow.w φ₁, ← StructuredArrow.w φ₂, hφ₁, hφ₂, G.map_comp, G.map_comp,
      Category.assoc, Category.assoc, ← G.map_comp (eqToHom hy₁.symm), eqToHom_trans]
  subst hy; exact ⟨rfl, StructuredArrow.hom_ext _ _ (by simpa using hφ₁.trans hφ₂.symm)⟩

end CommaProjections

/-! ### 2. The Chevalley Comma-Adjunction Criterion and Sharpness -/

section ChevalleyCriterion

universe v₁ v₂ u₁ u₂

variable {E : Type u₁} [Category.{v₁} E] {C : Type u₂} [Category.{v₂} C]

namespace Arrow

/-- Canonical Chevalley comparison functor `Arrow E ⥤ Comma (𝟭 C) p` sending each arrow
`φ : e₁ ⟶ e₂` in `E` to `(p.obj e₁, e₂, p.map φ)`. -/
@[expose, implicit_reducible]
def toCommaRight (p : E ⥤ C) : Arrow E ⥤ Comma (𝟭 C) p where
  obj φ := Comma.mk (p.obj φ.left) φ.right (p.map φ.hom)
  map sq := { left := p.map sq.left, right := sq.right,
              w := by dsimp; rw [← p.map_comp, sq.w, p.map_comp] }

lemma toCommaRight_def (p : E ⥤ C) : toCommaRight p =
    { obj := fun φ ↦ Comma.mk (p.obj φ.left) φ.right (p.map φ.hom)
      map := fun sq ↦
        { left := p.map sq.left, right := sq.right, w := (toCommaRight p |>.map sq).w } } := rfl

@[simp, grind =] lemma toCommaRight_obj_left (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaRight p).obj φ).left = p.obj φ.left := rfl

@[simp, grind =] lemma toCommaRight_obj_right (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaRight p).obj φ).right = φ.right := rfl

@[simp, grind =] lemma toCommaRight_obj_hom (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaRight p).obj φ).hom = p.map φ.hom := rfl

@[simp, grind =] lemma toCommaRight_map_left (p : E ⥤ C) {φ ψ : Arrow E} (sq : φ ⟶ ψ) :
    ((toCommaRight p).map sq).left = p.map sq.left := rfl

@[simp, grind =] lemma toCommaRight_map_right (p : E ⥤ C) {φ ψ : Arrow E} (sq : φ ⟶ ψ) :
    ((toCommaRight p).map sq).right = sq.right := rfl

/-- Dual comparison functor `Arrow E ⥤ Comma p (𝟭 C)` sending each arrow `φ : e₁ ⟶ e₂` in `E`
to `(e₁, p.obj e₂, p.map φ)`. -/
@[expose, implicit_reducible]
def toCommaLeft (p : E ⥤ C) : Arrow E ⥤ Comma p (𝟭 C) where
  obj φ := Comma.mk φ.left (p.obj φ.right) (p.map φ.hom)
  map sq := { left := sq.left, right := p.map sq.right,
              w := by dsimp; rw [← p.map_comp, sq.w, p.map_comp] }

lemma toCommaLeft_def (p : E ⥤ C) : toCommaLeft p =
    { obj := fun φ ↦ Comma.mk φ.left (p.obj φ.right) (p.map φ.hom)
      map := fun sq ↦
        { left := sq.left, right := p.map sq.right, w := (toCommaLeft p |>.map sq).w } } := rfl

@[simp, grind =] lemma toCommaLeft_obj_left (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaLeft p).obj φ).left = φ.left := rfl

@[simp, grind =] lemma toCommaLeft_obj_right (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaLeft p).obj φ).right = p.obj φ.right := rfl

@[simp, grind =] lemma toCommaLeft_obj_hom (p : E ⥤ C) (φ : Arrow E) :
    ((toCommaLeft p).obj φ).hom = p.map φ.hom := rfl

@[simp, grind =] lemma toCommaLeft_map_left (p : E ⥤ C) {φ ψ : Arrow E} (sq : φ ⟶ ψ) :
    ((toCommaLeft p).map sq).left = sq.left := rfl

@[simp, grind =] lemma toCommaLeft_map_right (p : E ⥤ C) {φ ψ : Arrow E} (sq : φ ⟶ ψ) :
    ((toCommaLeft p).map sq).right = p.map sq.right := rfl

end Arrow

/-- A natural transformation `ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 (Comma (𝟭 C) p)` is *strictly
base-target aligned* if at every `X : Comma (𝟭 C) p`, both `(ε.app X).left` and `(ε.app X).right`
are `eqToHom` isomorphisms. -/
@[expose]
def Comma.IsBaseTargetAligned {p : E ⥤ C} {r : Comma (𝟭 C) p ⥤ Arrow E}
    (ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 (Comma (𝟭 C) p)) : Prop :=
  ∀ X : Comma (𝟭 C) p, ∃ (hc : p.obj (r.obj X).left = X.left) (he : (r.obj X).right = X.right),
    (ε.app X).left = eqToHom hc ∧ (ε.app X).right = eqToHom he

lemma Comma.isBaseTargetAligned_def {p : E ⥤ C} {r : Comma (𝟭 C) p ⥤ Arrow E}
    (ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 (Comma (𝟭 C) p)) : Comma.IsBaseTargetAligned ε =
      ∀ X : Comma (𝟭 C) p, ∃ (hc : p.obj (r.obj X).left = X.left) (he : (r.obj X).right = X.right),
        (ε.app X).left = eqToHom hc ∧ (ε.app X).right = eqToHom he := rfl

@[grind =] lemma Comma.isBaseTargetAligned_iff {p : E ⥤ C} {r : Comma (𝟭 C) p ⥤ Arrow E}
    (ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 (Comma (𝟭 C) p)) : Comma.IsBaseTargetAligned ε ↔
      ∀ X : Comma (𝟭 C) p, ∃ (hc : p.obj (r.obj X).left = X.left) (he : (r.obj X).right = X.right),
        (ε.app X).left = eqToHom hc ∧ (ε.app X).right = eqToHom he := Iff.rfl

/-- Every strictly base-target aligned transformation `ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 _` is a
natural isomorphism. -/
theorem Comma.IsBaseTargetAligned.isIso {p : E ⥤ C} {r : Comma (𝟭 C) p ⥤ Arrow E}
    {ε : r ⋙ Arrow.toCommaRight p ⟶ 𝟭 (Comma (𝟭 C) p)} (hε : Comma.IsBaseTargetAligned ε) :
    IsIso ε := by
  have : ∀ X : Comma (𝟭 C) p, IsIso (ε.app X) := fun X ↦ by
    obtain ⟨hc, he, hl, hr⟩ := hε X
    let isoX : (r ⋙ Arrow.toCommaRight p).obj X ≅ X :=
      Comma.isoMk (eqToIso hc) (eqToIso he) (by have hw := (ε.app X).w; rwa [hl, hr] at hw)
    rw [show ε.app X = isoX.hom from Comma.hom_ext _ _ hl hr]; infer_instance
  exact NatIso.isIso_of_isIso_app ε

/-- If `Arrow.toCommaRight p` admits a right adjoint `r` whose counit is strictly base-target
aligned, then `p : E ⥤ C` is a Grothendieck fibration. -/
theorem Functor.isFibered_of_isBaseTargetAligned {p : E ⥤ C} {r : Comma (𝟭 C) p ⥤ Arrow E}
    (adj : Arrow.toCommaRight p ⊣ r) (halign : Comma.IsBaseTargetAligned adj.counit) :
    p.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun e c u ↦ ?_
  -- Step 1: Extract the candidate lift `φ` from `r.obj ⟨c, e, u⟩` via base-target alignment.
  let X : Comma (𝟭 C) p := Comma.mk c e u
  obtain ⟨hc, he, hε_left, hε_right⟩ := halign X
  let φ : (r.obj X).left ⟶ e := (r.obj X).hom ≫ eqToHom he
  have hφ_lift : p.IsHomLift u φ := by
    have hw := (adj.counit.app X).w; rw [hε_left, hε_right] at hw; dsimp [X] at hw
    exact IsHomLift.of_fac' p u φ hc rfl (by dsimp [φ]; rw [p.map_comp, ← hw, Category.comp_id])
  -- Step 2: Express `(adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α` through `counit.app X`.
  have hsymm : ∀ {z : E} (α : Arrow.mk (𝟙 z) ⟶ r.obj X),
      ((adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α).left = p.map α.left ≫ eqToHom hc ∧
        ((adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α).right = α.left ≫ φ := fun {z} α ↦ by
    have h_eq : (adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α =
        (Arrow.toCommaRight p).map α ≫ adj.counit.app X := by
      conv_lhs => rw [← Category.comp_id α]
      rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_id]
    have hαw : α.right = α.left ≫ (r.obj X).hom := by
      have hw := Arrow.w α; dsimp at hw; rw [Category.id_comp] at hw; exact hw.symm
    rw [h_eq]; exact ⟨by dsimp; rw [hε_left], by dsimp [φ]; rw [hε_right, hαw, Category.assoc]⟩
  -- Step 3: Verify strong cartesianness of `φ` via the adjunction bijection on `Arrow.mk (𝟙 z)`.
  refine ⟨(r.obj X).left, φ, { toIsHomLift := hφ_lift, universal_property' := fun {z} w ψ hψ ↦ ?_ }⟩
  have hwψ : w ≫ u = p.map ψ := @IsHomLift.eq_of_isHomLift _ _ _ _ p z e (w ≫ u) ψ hψ
  let m : (Arrow.toCommaRight p).obj (Arrow.mk (𝟙 z)) ⟶ X :=
    { left := w, right := ψ, w := by dsimp [X]; rw [p.map_id, Category.id_comp, hwψ] }
  let α₀ : Arrow.mk (𝟙 z) ⟶ r.obj X := adj.homEquiv (Arrow.mk (𝟙 z)) X m
  have hα₀_symm : (adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α₀ = m :=
    (adj.homEquiv (Arrow.mk (𝟙 z)) X).symm_apply_apply m
  obtain ⟨h₀_left, h₀_right⟩ := hsymm α₀; rw [hα₀_symm] at h₀_left h₀_right
  refine ⟨α₀.left, ⟨IsHomLift.of_commsq p w α₀.left rfl hc (by simpa using h₀_left.symm),
    h₀_right.symm⟩, fun χ' ⟨hχ'_lift, hχ'_fac⟩ ↦ ?_⟩
  let α' : Arrow.mk (𝟙 z) ⟶ r.obj X :=
    Arrow.homMk χ' (χ' ≫ (r.obj X).hom) (by dsimp; rw [Category.id_comp])
  obtain ⟨h'_left, h'_right⟩ := hsymm α'
  have hχ'_map : w = p.map χ' ≫ eqToHom hc := by
    simpa using @IsHomLift.fac _ _ _ _ p _ _ _ _ w χ' hχ'_lift
  have hsymm_eq : (adj.homEquiv (Arrow.mk (𝟙 z)) X).symm α' = m :=
    Comma.hom_ext _ _ (h'_left.trans hχ'_map.symm) (h'_right.trans hχ'_fac)
  exact congrArg Arrow.Hom.left
    ((adj.homEquiv (Arrow.mk (𝟙 z)) X).symm.injective (hsymm_eq.trans hα₀_symm.symm))

private instance instIsHomLiftToCommaRightHomComp {p : E ⥤ C} {ψ : Arrow E} {X : Comma (𝟭 C) p}
    (f : (Arrow.toCommaRight p).obj ψ ⟶ X) : p.IsHomLift (f.left ≫ X.hom) (ψ.hom ≫ f.right) := by
  refine IsHomLift.of_fac p (f.left ≫ X.hom) (ψ.hom ≫ f.right) rfl rfl ?_
  have hw : f.left ≫ X.hom = p.map ψ.hom ≫ p.map f.right := f.w
  dsimp; rw [p.map_comp, Category.id_comp, Category.comp_id, hw]

/-- **Chevalley comma-adjunction criterion for Grothendieck fibrations.** A functor `p : E ⥤ C` is
fibered iff `Arrow.toCommaRight p : Arrow E ⥤ Comma (𝟭 C) p` admits a right adjoint `r` whose
counit is an isomorphism and strictly base-target aligned. -/
theorem Functor.isFibered_iff_adjunction_toCommaRight (p : E ⥤ C) :
    p.IsFibered ↔
      ∃ (r : Comma (𝟭 C) p ⥤ Arrow E) (adj : Arrow.toCommaRight p ⊣ r),
        IsIso adj.counit ∧ Comma.IsBaseTargetAligned adj.counit where
  mp hp := by
    have : p.IsFibered := hp
    -- Step 1: Build chosen cartesian lift arrows `rObj X` and aligned counit components `ε₀ X`.
    let φX : ∀ X : Comma (𝟭 C) p,
        Functor.IsPreFibered.pullbackObj (p := p) (a := X.right) rfl X.hom ⟶ X.right :=
      fun X ↦ Functor.IsPreFibered.pullbackMap (p := p) (a := X.right) rfl X.hom
    let rObj : Comma (𝟭 C) p → Arrow E := fun X ↦ Arrow.mk (φX X)
    let hbX : ∀ X : Comma (𝟭 C) p, p.obj (rObj X).left = X.left := fun X ↦
      Functor.IsPreFibered.pullbackObj_proj (p := p) (a := X.right) rfl X.hom
    let ε₀ : ∀ X : Comma (𝟭 C) p, (Arrow.toCommaRight p).obj (rObj X) ⟶ X := fun X ↦
      { left := eqToHom (hbX X), right := 𝟙 X.right,
        w := by
          dsimp [rObj, φX]; have hfac := IsHomLift.fac' p X.hom (φX X)
          rw [p.map_id, Category.comp_id]; simpa [φX] using hfac.symm }
    -- Step 2: Establish the universal adjunction equivalence `e` via strong cartesianness.
    let e : ∀ (ψ : Arrow E) (X : Comma (𝟭 C) p),
        ((Arrow.toCommaRight p).obj ψ ⟶ X) ≃ (ψ ⟶ rObj X) := fun ψ X ↦
      { toFun := fun f ↦
          Arrow.homMk
            (Functor.IsStronglyCartesian.map p X.hom (φX X) (g := f.left) rfl (ψ.hom ≫ f.right))
            f.right
            (Functor.IsStronglyCartesian.fac p X.hom (φX X) (g := f.left) rfl (ψ.hom ≫ f.right))
        invFun := fun α ↦ (Arrow.toCommaRight p).map α ≫ ε₀ X
        left_inv := fun f ↦ by
          let h := Functor.IsStronglyCartesian.map p X.hom (φX X) (g := f.left) rfl
            (ψ.hom ≫ f.right)
          have hh_fac : f.left = p.map h ≫ eqToHom (hbX X) := by
            simpa [h] using (IsHomLift.fac p f.left h)
          exact Comma.hom_ext _ _ hh_fac.symm (Category.comp_id f.right)
        right_inv := fun α ↦ by
          let f : (Arrow.toCommaRight p).obj ψ ⟶ X := (Arrow.toCommaRight p).map α ≫ ε₀ X
          have hα_lift : p.IsHomLift f.left α.left :=
            IsHomLift.of_fac p f.left α.left rfl (hbX X) (by dsimp [f, ε₀]; rw [Category.id_comp])
          have hα_fac : α.left ≫ φX X = ψ.hom ≫ f.right :=
            (Arrow.w α).trans (congrArg (ψ.hom ≫ ·)
              (Category.comp_id (α.right : ψ.right ⟶ X.right)).symm)
          have huniq : α.left = Functor.IsStronglyCartesian.map p X.hom (φX X) (g := f.left) rfl
              (ψ.hom ≫ f.right) :=
            Functor.IsStronglyCartesian.map_uniq p X.hom (φX X) (g := f.left) rfl
              (ψ.hom ≫ f.right) α.left hα_fac
          exact Arrow.hom_ext _ _ huniq.symm (Category.comp_id (α.right : ψ.right ⟶ X.right)) }
    -- Step 3: Package right adjoint `r`, adjunction `adj`, and verify alignment of `adj.counit`.
    have he : ∀ (ψ' ψ : Arrow E) (X : Comma (𝟭 C) p) (u : ψ' ⟶ ψ)
        (f : (Arrow.toCommaRight p).obj ψ ⟶ X),
        e ψ' X ((Arrow.toCommaRight p).map u ≫ f) = u ≫ e ψ X f := fun ψ' ψ X u f ↦ by
      rw [← (e ψ' X).eq_symm_apply]
      calc (Arrow.toCommaRight p).map u ≫ f
        _ = (Arrow.toCommaRight p).map u ≫ (e ψ X).symm (e ψ X f) := by
            rw [(e ψ X).symm_apply_apply]
        _ = (e ψ' X).symm (u ≫ e ψ X f) := by dsimp [e]; rw [Functor.map_comp, Category.assoc]
    let r : Comma (𝟭 C) p ⥤ Arrow E := Adjunction.rightAdjointOfEquiv e he
    let adj : Arrow.toCommaRight p ⊣ r := Adjunction.adjunctionOfEquivRight e he
    have halign : Comma.IsBaseTargetAligned adj.counit := fun X ↦ by
      have hcounit : adj.counit.app X = ε₀ X := by
        change (e (rObj X) X).symm (𝟙 (rObj X)) = ε₀ X
        dsimp [e]; rw [Functor.map_id, Category.id_comp]
      exact ⟨hbX X, rfl, by rw [hcounit], by rw [hcounit]; rfl⟩
    exact ⟨r, adj, halign.isIso, halign⟩
  mpr := fun ⟨_, adj, _, halign⟩ ↦ Functor.isFibered_of_isBaseTargetAligned adj halign

/-- On `Fin 2` (`0 ≤ 1`), `Functor.fromPUnit.{0} (0 : Fin 2)` is a discrete fibration. -/
theorem isDiscreteFibration_fromPUnit_zero_fin_two :
    (Functor.fromPUnit.{0} (0 : Fin 2)).IsDiscreteFibration := by
  let p₀ : Discrete PUnit.{1} ⥤ Fin 2 := Functor.fromPUnit.{0} (0 : Fin 2)
  refine Functor.IsDiscreteFibration.of_exists_unique
    (fun _ R f ↦ ?_) (fun _ y₁ y₂ _ _ _ _ _ _ ↦ ?_)
  · have hR : R = 0 := le_antisymm f.le (Fin.zero_le R); subst hR
    exact ⟨⟨PUnit.unit⟩, 𝟙 _, IsHomLift.of_fac p₀ f (𝟙 _) rfl rfl (Subsingleton.elim _ _)⟩
  · have hy : y₁ = y₂ := Subsingleton.elim _ _; subst hy; exact ⟨rfl, Subsingleton.elim _ _⟩

/-- On `Fin 2` (`0 ≤ 1`), `Arrow.toCommaLeft (Functor.fromPUnit.{0} (0 : Fin 2))` admits no right
adjoint with invertible counit. -/
theorem not_exists_adjunction_toCommaLeft_fin_two :
    ¬ ∃ (r : Comma (Functor.fromPUnit.{0} (0 : Fin 2)) (𝟭 (Fin 2)) ⥤ Arrow (Discrete PUnit.{1}))
        (adj : Arrow.toCommaLeft (Functor.fromPUnit.{0} (0 : Fin 2)) ⊣ r),
        IsIso adj.counit := by
  let p₀ : Discrete PUnit.{1} ⥤ Fin 2 := Functor.fromPUnit.{0} (0 : Fin 2)
  rintro ⟨r, adj, hcounit⟩
  let X₀ : Comma p₀ (𝟭 (Fin 2)) := Comma.mk ⟨PUnit.unit⟩ (0 : Fin 2) (𝟙 (0 : Fin 2))
  let X₁ : Comma p₀ (𝟭 (Fin 2)) :=
    Comma.mk ⟨PUnit.unit⟩ (1 : Fin 2) (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hr_eq : r.obj X₀ = r.obj X₁ :=
    Arrow.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let counitIso : r ⋙ Arrow.toCommaLeft p₀ ≅ 𝟭 (Comma p₀ (𝟭 (Fin 2))) :=
    @asIso _ _ _ _ adj.counit hcounit
  let eX : X₀ ≅ X₁ := (counitIso.app X₀).symm ≪≫
    eqToIso (congrArg (Arrow.toCommaLeft p₀).obj hr_eq) ≪≫ counitIso.app X₁
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) eX.inv.right.le

/-- **Sharpness of comma orientation in the Chevalley criterion.** There exists a discrete
fibration `p : E ⥤ C` over a nontrivial small category `C` such that `Arrow.toCommaLeft p` admits
no right adjoint with invertible counit. -/
theorem exists_isDiscreteFibration_not_adjunction_toCommaLeft :
    ∃ (E C : Type) (_ : SmallCategory E) (_ : SmallCategory C) (_ : Nontrivial C) (p : E ⥤ C),
      p.IsDiscreteFibration ∧ p.IsFibered ∧
        ¬ ∃ (r : Comma p (𝟭 C) ⥤ Arrow E) (adj : Arrow.toCommaLeft p ⊣ r), IsIso adj.counit :=
  have hp := isDiscreteFibration_fromPUnit_zero_fin_two
  ⟨Discrete PUnit.{1}, Fin 2, inferInstance, inferInstance, inferInstance,
    Functor.fromPUnit.{0} (0 : Fin 2), hp, inferInstance,
    not_exists_adjunction_toCommaLeft_fin_two⟩

/-- On `Codiscrete Bool`, `Functor.fromPUnit.{0} (Codiscrete.mk false)` induces an equivalence
`Arrow.toCommaRight`. -/
theorem isEquivalence_toCommaRight_fromPUnit_codiscrete_bool :
    (Arrow.toCommaRight (Functor.fromPUnit.{0} (Codiscrete.mk false))).IsEquivalence := by
  let p₀ : Discrete PUnit.{1} ⥤ Codiscrete Bool := Functor.fromPUnit.{0} (Codiscrete.mk false)
  let eqv : Arrow (Discrete PUnit.{1}) ≌ Comma (𝟭 (Codiscrete Bool)) p₀ :=
    { functor := Arrow.toCommaRight p₀
      inverse := (Functor.const _).obj (Arrow.mk (𝟙 ⟨PUnit.unit⟩))
      unitIso := NatIso.ofComponents
        (fun _ ↦ eqToIso (Arrow.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)))
        (fun _ ↦ Arrow.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      counitIso := NatIso.ofComponents
        (fun _ ↦ Comma.isoMk (Codiscrete.iso _ _) (eqToIso (Subsingleton.elim _ _))
          (Subsingleton.elim _ _))
        (fun _ ↦ Comma.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      functor_unitIso_comp := fun _ ↦
        Comma.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  exact eqv.isEquivalence_functor

/-- On `Codiscrete Bool`, `Functor.fromPUnit.{0} (Codiscrete.mk false)` is not prefibered. -/
theorem not_isPreFibered_fromPUnit_codiscrete_bool :
    ¬ (Functor.fromPUnit.{0} (Codiscrete.mk false)).IsPreFibered := fun hp ↦ by
  let p₀ : Discrete PUnit.{1} ⥤ Codiscrete Bool := Functor.fromPUnit.{0} (Codiscrete.mk false)
  let u : Codiscrete.mk true ⟶ p₀.obj ⟨PUnit.unit⟩ := default
  obtain ⟨_, φ, hφ⟩ := hp.exists_isCartesian' u
  exact Bool.false_ne_true (congrArg Codiscrete.as
    (@IsHomLift.domain_eq _ _ _ _ p₀ _ _ _ _ u φ hφ.toIsHomLift))

/-- **Sharpness of strict base-target alignment in the Chevalley criterion.** There exists a
functor `p : E ⥤ C` into a nontrivial codiscrete groupoid `C` such that `Arrow.toCommaRight p` is
an equivalence (hence admits a right adjoint with invertible counit), yet `p` is not prefibered. -/
theorem exists_equivalence_toCommaRight_not_isPreFibered :
    ∃ (E C : Type) (_ : SmallCategory E) (_ : SmallCategory C) (_ : IsGroupoid C)
      (_ : Nontrivial C) (p : E ⥤ C),
      (Arrow.toCommaRight p).IsEquivalence ∧
        (∃ (r : Comma (𝟭 C) p ⥤ Arrow E) (adj : Arrow.toCommaRight p ⊣ r), IsIso adj.counit) ∧
        ¬ p.IsPreFibered ∧ ¬ p.IsFibered := by
  let p₀ : Discrete PUnit.{1} ⥤ Codiscrete Bool := Functor.fromPUnit.{0} (Codiscrete.mk false)
  have heq : (Arrow.toCommaRight p₀).IsEquivalence :=
    isEquivalence_toCommaRight_fromPUnit_codiscrete_bool
  have hnot : ¬ p₀.IsPreFibered := not_isPreFibered_fromPUnit_codiscrete_bool
  have hnt : Nontrivial (Codiscrete Bool) :=
    ⟨⟨Codiscrete.mk false, Codiscrete.mk true,
      fun h ↦ Bool.false_ne_true (congrArg Codiscrete.as h)⟩⟩
  refine ⟨Discrete PUnit.{1}, Codiscrete Bool, inferInstance, inferInstance, inferInstance, hnt,
    p₀, heq, ⟨(Arrow.toCommaRight p₀).asEquivalence.inverse,
      (Arrow.toCommaRight p₀).asEquivalence.toAdjunction, ?_⟩, hnot,
    fun hf ↦ hnot hf.toIsPreFibered⟩
  change IsIso (Arrow.toCommaRight p₀).asEquivalence.counit; infer_instance

end ChevalleyCriterion

/-! ### 3. Opposite Duality & Street–Walters Comprehensive Factorization -/

section StreetWalters

universe v₁ v₂ u₁ u₂

namespace Functor

section OppositeDuality

variable {E : Type u₁} [Category.{v₁} E] {C : Type u₂} [Category.{v₂} C]

private def opHomInEquiv (x : Eᵒᵖ) : (Σ y : Eᵒᵖ, (y ⟶ x)) ≃ (Σ y : E, (x.unop ⟶ y)) :=
  { toFun := fun l ↦ ⟨l.1.unop, l.2.unop⟩, invFun := fun l ↦ ⟨op l.1, l.2.op⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private def opHomOutEquiv (x : Eᵒᵖ) : (Σ y : Eᵒᵖ, (x ⟶ y)) ≃ (Σ y : E, (y ⟶ x.unop)) :=
  { toFun := fun l ↦ ⟨l.1.unop, l.2.unop⟩, invFun := fun l ↦ ⟨op l.1, l.2.op⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma isHomLift_leftOp_iff (p : E ⥤ Cᵒᵖ) {R S : C} {a b : E} (f : R ⟶ S) (φ : b ⟶ a) :
    p.leftOp.IsHomLift f φ.op ↔ p.IsHomLift f.op φ where
  mp h := IsHomLift.of_fac p f.op φ
    (unop_injective (IsHomLift.codomain_eq p.leftOp f φ.op))
    (unop_injective (IsHomLift.domain_eq p.leftOp f φ.op))
    (Quiver.Hom.unop_inj (by simpa [unop_comp] using IsHomLift.fac p.leftOp f φ.op))
  mpr h := IsHomLift.of_fac p.leftOp f φ.op
    (op_injective (IsHomLift.codomain_eq p f.op φ)) (op_injective (IsHomLift.domain_eq p f.op φ))
    (Quiver.Hom.op_inj (by simpa [op_comp, eqToHom_op] using IsHomLift.fac p f.op φ))

private lemma isHomLift_rightOp_iff (p : Eᵒᵖ ⥤ C) {R S : C} {a b : E} (f : R ⟶ S) (φ : a ⟶ b) :
    p.rightOp.IsHomLift f.op φ ↔ p.IsHomLift f φ.op where
  mp h := IsHomLift.of_fac p f φ.op
    (op_injective (IsHomLift.codomain_eq p.rightOp f.op φ))
    (op_injective (IsHomLift.domain_eq p.rightOp f.op φ))
    (Quiver.Hom.op_inj (by simpa [op_comp, eqToHom_op] using IsHomLift.fac p.rightOp f.op φ))
  mpr h := IsHomLift.of_fac p.rightOp f.op φ
    (unop_injective (IsHomLift.codomain_eq p f φ.op))
    (unop_injective (IsHomLift.domain_eq p f φ.op))
    (Quiver.Hom.unop_inj (by simpa [unop_comp] using IsHomLift.fac p f φ.op))

/-- `p.op : Eᵒᵖ ⥤ Cᵒᵖ` is a discrete fibration iff `p : E ⥤ C` is a discrete opfibration. -/
theorem isDiscreteFibration_op_iff_isDiscreteOpfibration (p : E ⥤ C) :
    p.op.IsDiscreteFibration ↔ p.IsDiscreteOpfibration := by
  rw [isDiscreteFibration_iff, isDiscreteOpfibration_iff]
  exact ⟨fun hp x S u ↦ ((opHomInEquiv (op x)).existsUnique_congr
      (fun l ↦ isHomLift_op_iff p u l.2.unop)).mp (hp u.op),
    fun hp x R f ↦ ((opHomInEquiv x).existsUnique_congr
      (fun l ↦ isHomLift_op_iff p f.unop l.2.unop)).mpr (hp f.unop)⟩

/-- Discrete fibration instance on `p.op` from `[p.IsDiscreteOpfibration]`. -/
instance instIsDiscreteFibrationOp (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.op.IsDiscreteFibration := (isDiscreteFibration_op_iff_isDiscreteOpfibration p).mpr ‹_›

/-- `p.op : Eᵒᵖ ⥤ Cᵒᵖ` is a discrete opfibration iff `p : E ⥤ C` is a discrete fibration. -/
theorem isDiscreteOpfibration_op_iff_isDiscreteFibration (p : E ⥤ C) :
    p.op.IsDiscreteOpfibration ↔ p.IsDiscreteFibration := by
  rw [isDiscreteOpfibration_iff, isDiscreteFibration_iff]
  exact ⟨fun hp x R f ↦ ((opHomOutEquiv (op x)).existsUnique_congr
      (fun l ↦ isHomLift_op_iff p f l.2.unop)).mp (hp f.op),
    fun hp x S u ↦ ((opHomOutEquiv x).existsUnique_congr
      (fun l ↦ isHomLift_op_iff p u.unop l.2.unop)).mpr (hp u.unop)⟩

/-- Discrete opfibration instance on `p.op` from `[p.IsDiscreteFibration]`. -/
instance instIsDiscreteOpfibrationOp (p : E ⥤ C) [p.IsDiscreteFibration] :
    p.op.IsDiscreteOpfibration := (isDiscreteOpfibration_op_iff_isDiscreteFibration p).mpr ‹_›

/-- `p.leftOp : Eᵒᵖ ⥤ C` is a discrete fibration iff `p : E ⥤ Cᵒᵖ` is a discrete opfibration. -/
theorem isDiscreteFibration_leftOp_iff_isDiscreteOpfibration (p : E ⥤ Cᵒᵖ) :
    p.leftOp.IsDiscreteFibration ↔ p.IsDiscreteOpfibration := by
  rw [isDiscreteFibration_iff, isDiscreteOpfibration_iff]
  exact ⟨fun hp x S u ↦ ((opHomInEquiv (op x)).existsUnique_congr
      (fun l ↦ isHomLift_leftOp_iff p u.unop l.2.unop)).mp (hp u.unop),
    fun hp x R f ↦ ((opHomInEquiv x).existsUnique_congr
      (fun l ↦ isHomLift_leftOp_iff p f l.2.unop)).mpr (hp f.op)⟩

/-- Discrete fibration instance on `p.leftOp` from `[p.IsDiscreteOpfibration]`. -/
instance instIsDiscreteFibrationLeftOp (p : E ⥤ Cᵒᵖ) [p.IsDiscreteOpfibration] :
    p.leftOp.IsDiscreteFibration :=
  (isDiscreteFibration_leftOp_iff_isDiscreteOpfibration p).mpr ‹_›

/-- `p.leftOp : Eᵒᵖ ⥤ C` is a discrete opfibration iff `p : E ⥤ Cᵒᵖ` is a discrete fibration. -/
theorem isDiscreteOpfibration_leftOp_iff_isDiscreteFibration (p : E ⥤ Cᵒᵖ) :
    p.leftOp.IsDiscreteOpfibration ↔ p.IsDiscreteFibration := by
  rw [isDiscreteOpfibration_iff, isDiscreteFibration_iff]
  exact ⟨fun hp x R f ↦ ((opHomOutEquiv (op x)).existsUnique_congr
      (fun l ↦ isHomLift_leftOp_iff p f.unop l.2.unop)).mp (hp f.unop),
    fun hp x S u ↦ ((opHomOutEquiv x).existsUnique_congr
      (fun l ↦ isHomLift_leftOp_iff p u l.2.unop)).mpr (hp u.op)⟩

/-- Discrete opfibration instance on `p.leftOp` from `[p.IsDiscreteFibration]`. -/
instance instIsDiscreteOpfibrationLeftOp (p : E ⥤ Cᵒᵖ) [p.IsDiscreteFibration] :
    p.leftOp.IsDiscreteOpfibration :=
  (isDiscreteOpfibration_leftOp_iff_isDiscreteFibration p).mpr ‹_›

/-- `p.rightOp : E ⥤ Cᵒᵖ` is a discrete fibration iff `p : Eᵒᵖ ⥤ C` is a discrete opfibration. -/
theorem isDiscreteFibration_rightOp_iff_isDiscreteOpfibration (p : Eᵒᵖ ⥤ C) :
    p.rightOp.IsDiscreteFibration ↔ p.IsDiscreteOpfibration := by
  rw [isDiscreteFibration_iff, isDiscreteOpfibration_iff]
  exact ⟨fun hp x S u ↦ ((opHomOutEquiv x).symm.existsUnique_congr
      (fun l ↦ isHomLift_rightOp_iff p u l.2)).mp (hp u.op),
    fun hp x R f ↦ ((opHomOutEquiv (op x)).symm.existsUnique_congr
      (fun l ↦ isHomLift_rightOp_iff p f.unop l.2)).mpr (hp f.unop)⟩

/-- Discrete fibration instance on `p.rightOp` from `[p.IsDiscreteOpfibration]`. -/
instance instIsDiscreteFibrationRightOp (p : Eᵒᵖ ⥤ C) [p.IsDiscreteOpfibration] :
    p.rightOp.IsDiscreteFibration :=
  (isDiscreteFibration_rightOp_iff_isDiscreteOpfibration p).mpr ‹_›

/-- `p.rightOp : E ⥤ Cᵒᵖ` is a discrete opfibration iff `p : Eᵒᵖ ⥤ C` is a discrete fibration. -/
theorem isDiscreteOpfibration_rightOp_iff_isDiscreteFibration (p : Eᵒᵖ ⥤ C) :
    p.rightOp.IsDiscreteOpfibration ↔ p.IsDiscreteFibration := by
  rw [isDiscreteOpfibration_iff, isDiscreteFibration_iff]
  exact ⟨fun hp x R f ↦ ((opHomInEquiv x).symm.existsUnique_congr
      (fun l ↦ isHomLift_rightOp_iff p f l.2)).mp (hp f.op),
    fun hp x S u ↦ ((opHomInEquiv (op x)).symm.existsUnique_congr
      (fun l ↦ isHomLift_rightOp_iff p u.unop l.2)).mpr (hp u.unop)⟩

/-- Discrete opfibration instance on `p.rightOp` from `[p.IsDiscreteFibration]`. -/
instance instIsDiscreteOpfibrationRightOp (p : Eᵒᵖ ⥤ C) [p.IsDiscreteFibration] :
    p.rightOp.IsDiscreteOpfibration :=
  (isDiscreteOpfibration_rightOp_iff_isDiscreteFibration p).mpr ‹_›

end OppositeDuality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The Street–Walters copresheaf `D ⥤ Type (max u₁ v₂)` associated to `F : C ⥤ D`, sending
`d ↦ ConnectedComponents (CostructuredArrow F d)`. -/
@[expose, implicit_reducible]
def comprehensiveOpfibPresheaf (F : C ⥤ D) : D ⥤ Type (max u₁ v₂) where
  obj d := ConnectedComponents (CostructuredArrow F d)
  map v := ↾(CostructuredArrow.map v).mapConnectedComponents
  map_id d := by
    ext z; obtain ⟨X, hX⟩ := _root_.Quotient.exists_rep z
    change ConnectedComponents.mk X = z at hX; subst hX
    change ConnectedComponents.mk ((CostructuredArrow.map (𝟙 d)).obj X) = ConnectedComponents.mk X
    rw [CostructuredArrow.map_id]
  map_comp u v := by
    ext z; obtain ⟨X, hX⟩ := _root_.Quotient.exists_rep z
    change ConnectedComponents.mk X = z at hX; subst hX
    change ConnectedComponents.mk ((CostructuredArrow.map (u ≫ v)).obj X) =
      ConnectedComponents.mk ((CostructuredArrow.map v).obj ((CostructuredArrow.map u).obj X))
    rw [CostructuredArrow.map_comp]

lemma comprehensiveOpfibPresheaf_def (F : C ⥤ D) : F.comprehensiveOpfibPresheaf =
    { obj := fun d ↦ ConnectedComponents (CostructuredArrow F d)
      map := fun v ↦ ↾(CostructuredArrow.map v).mapConnectedComponents
      map_id := F.comprehensiveOpfibPresheaf.map_id
      map_comp := F.comprehensiveOpfibPresheaf.map_comp } := rfl

@[simp, grind =] lemma comprehensiveOpfibPresheaf_obj (F : C ⥤ D) (d : D) :
    F.comprehensiveOpfibPresheaf.obj d = ConnectedComponents (CostructuredArrow F d) := rfl

@[simp, grind =] lemma comprehensiveOpfibPresheaf_map_apply (F : C ⥤ D) {d d' : D} (v : d ⟶ d')
    (z : ConnectedComponents (CostructuredArrow F d)) :
    dsimp% F.comprehensiveOpfibPresheaf.map v z =
      (CostructuredArrow.map v).mapConnectedComponents z := rfl

/-- `F.comprehensiveOpfibPresheaf.map (F.map h)` sends `[CostructuredArrow.mk (𝟙 (F.obj c₁))]`
to `[CostructuredArrow.mk (𝟙 (F.obj c₂))]`. -/
@[grind =] lemma comprehensiveOpfibPresheaf_map_mk_id (F : C ⥤ D) {c₁ c₂ : C}
    (h : c₁ ⟶ c₂) : dsimp% F.comprehensiveOpfibPresheaf.map (F.map h)
        (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c₁)))) =
      ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c₂))) :=
  _root_.Quotient.sound (Zigzag.of_hom
    (CostructuredArrow.homMk h (by simp) :
      CostructuredArrow.mk (𝟙 (F.obj c₁) ≫ F.map h) ⟶ CostructuredArrow.mk (𝟙 (F.obj c₂))))

/-- Unit natural transformation `(Functor.const C).obj PUnit ⟶ F ⋙ F.comprehensiveOpfibPresheaf`
sending `c : C` to `[CostructuredArrow.mk (𝟙 (F.obj c))]`. -/
@[expose]
def comprehensiveOpfibUnit (F : C ⥤ D) :
    (Functor.const C).obj PUnit.{max u₁ v₂ + 1} ⟶ F ⋙ F.comprehensiveOpfibPresheaf where
  app c := ↾fun _ ↦ ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c)))
  naturality {_ _} h := by ext ⟨⟩; exact (F.comprehensiveOpfibPresheaf_map_mk_id h).symm

lemma comprehensiveOpfibUnit_def (F : C ⥤ D) : F.comprehensiveOpfibUnit =
    { app := fun c ↦ ↾fun _ ↦ ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c)))
      naturality := F.comprehensiveOpfibUnit.naturality } := rfl

@[simp, grind =] lemma comprehensiveOpfibUnit_app_apply (F : C ⥤ D) (c : C)
    (x : PUnit.{max u₁ v₂ + 1}) : dsimp% F.comprehensiveOpfibUnit.app c x =
      ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c))) := rfl

private lemma costructuredArrow_zigzag_eval_eq (F : C ⥤ D) {G : D ⥤ Type (max u₁ v₂)}
    (β : (Functor.const C).obj PUnit.{max u₁ v₂ + 1} ⟶ F ⋙ G) {d : D}
    {X₁ X₂ : CostructuredArrow F d} (hz : Zigzag X₁ X₂) :
    G.map X₁.hom (β.app X₁.left PUnit.unit) = G.map X₂.hom (β.app X₂.left PUnit.unit) := by
  have hhom : ∀ {Y₁ Y₂ : CostructuredArrow F d}, (Y₁ ⟶ Y₂) →
      G.map Y₁.hom (β.app Y₁.left PUnit.unit) = G.map Y₂.hom (β.app Y₂.left PUnit.unit) := by
    intro Y₁ Y₂ φ
    have hβ : G.map (F.map φ.left) (β.app Y₁.left PUnit.unit) = β.app Y₂.left PUnit.unit := by
      simpa using (ConcreteCategory.congr_hom (β.naturality φ.left) PUnit.unit).symm
    rw [← CostructuredArrow.w φ, G.map_comp, types_comp_apply, hβ]
  induction hz with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (hstep.elim (fun ⟨φ⟩ ↦ hhom φ) (fun ⟨φ⟩ ↦ (hhom φ).symm))

/-- `(F.comprehensiveOpfibPresheaf, F.comprehensiveOpfibUnit)` is a left Kan extension of the
constant terminal copresheaf `(Functor.const C).obj PUnit` along `F : C ⥤ D`. -/
instance instIsLeftKanExtensionComprehensiveOpfibPresheaf (F : C ⥤ D) :
    F.comprehensiveOpfibPresheaf.IsLeftKanExtension F.comprehensiveOpfibUnit where
  nonempty_isUniversal := by
    refine ⟨IsInitial.ofUniqueHom (fun Y ↦ ?_) (fun Y m ↦ ?_)⟩
    · -- Step 1: Descend `X ↦ G.map X.hom (β.app X.left PUnit.unit)` along `Zigzag` to `γ`.
      let G : D ⥤ Type (max u₁ v₂) := Y.right
      let β : (Functor.const C).obj PUnit.{max u₁ v₂ + 1} ⟶ F ⋙ G := Y.hom
      let γ : F.comprehensiveOpfibPresheaf ⟶ G :=
        { app := fun d ↦ ↾_root_.Quotient.lift (fun X : CostructuredArrow F d ↦
              G.map X.hom (β.app X.left PUnit.unit))
            (fun _ _ hz ↦ F.costructuredArrow_zigzag_eval_eq β hz)
          naturality := fun {_ _} v ↦ by
            ext z; obtain ⟨X, hX⟩ := _root_.Quotient.exists_rep z
            change ConnectedComponents.mk X = z at hX; subst hX
            change G.map (X.hom ≫ v) (β.app X.left PUnit.unit) =
              G.map v (G.map X.hom (β.app X.left PUnit.unit))
            rw [G.map_comp, types_comp_apply] }
      refine StructuredArrow.homMk γ ?_
      ext c ⟨⟩; dsimp [γ]
      change G.map (𝟙 (F.obj c)) (β.app c PUnit.unit) = β.app c PUnit.unit
      rw [G.map_id, types_id_apply]
    · -- Step 2: Deduce uniqueness on `[X]` from naturality along `X.hom` and unit compatibility.
      apply StructuredArrow.hom_ext
      ext d z; obtain ⟨X, hX⟩ := _root_.Quotient.exists_rep z
      change ConnectedComponents.mk X = z at hX; subst hX
      have hm_unit : ∀ c : C,
          m.right.app (F.obj c) (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c)))) =
            Y.hom.app c PUnit.unit := fun c ↦ by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (StructuredArrow.w m) c) PUnit.unit
        simpa [types_comp_apply] using h
      have hX_eq : ConnectedComponents.mk X =
          F.comprehensiveOpfibPresheaf.map X.hom
            (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj X.left)))) := by
        dsimp; congr 1; exact CostructuredArrow.obj_ext _ _ rfl (by simp)
      have hnat := ConcreteCategory.congr_hom (m.right.naturality X.hom)
        (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj X.left))))
      change m.right.app d (ConnectedComponents.mk X) =
        Y.right.map X.hom (Y.hom.app X.left PUnit.unit)
      rw [hX_eq]; exact hnat.trans (congrArg (Y.right.map X.hom) (hm_unit X.left))

/-- First factor `C ⥤ F.comprehensiveOpfibPresheaf.Elements` of the Street–Walters comprehensive
opfibration factorization, sending `c` to `(F.obj c, [CostructuredArrow.mk (𝟙 (F.obj c))])`. -/
@[expose, implicit_reducible]
def toComprehensiveOpfib (F : C ⥤ D) : C ⥤ F.comprehensiveOpfibPresheaf.Elements where
  obj c := F.comprehensiveOpfibPresheaf.elementsMk (F.obj c)
    (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c))))
  map h := Functor.Elements.homMk (F.map h) (F.comprehensiveOpfibPresheaf_map_mk_id h)

lemma toComprehensiveOpfib_def (F : C ⥤ D) : F.toComprehensiveOpfib =
    { obj := fun c ↦ F.comprehensiveOpfibPresheaf.elementsMk (F.obj c)
        (ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c))))
      map := fun h ↦
        Functor.Elements.homMk (F.map h) (F.comprehensiveOpfibPresheaf_map_mk_id h) } := rfl

@[simp, grind =] lemma toComprehensiveOpfib_obj_obj (F : C ⥤ D) (c : C) :
    (F.toComprehensiveOpfib.obj c).obj = F.obj c := rfl

@[simp, grind =] lemma toComprehensiveOpfib_obj_val (F : C ⥤ D) (c : C) :
    (F.toComprehensiveOpfib.obj c).val =
      ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj c))) := rfl

@[simp, grind =] lemma toComprehensiveOpfib_map_hom (F : C ⥤ D) {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    (F.toComprehensiveOpfib.map h).hom = F.map h := rfl

/-- Second factor `F.comprehensiveOpfibPresheaf.Elements ⥤ D` of the Street–Walters comprehensive
opfibration factorization, defined as `Elements.π F.comprehensiveOpfibPresheaf`. -/
@[expose, implicit_reducible]
def comprehensiveOpfibProj (F : C ⥤ D) : F.comprehensiveOpfibPresheaf.Elements ⥤ D :=
  Functor.Elements.π F.comprehensiveOpfibPresheaf

lemma comprehensiveOpfibProj_def (F : C ⥤ D) :
    F.comprehensiveOpfibProj = Functor.Elements.π F.comprehensiveOpfibPresheaf := rfl

@[simp, grind =] lemma comprehensiveOpfibProj_obj (F : C ⥤ D)
    (e : F.comprehensiveOpfibPresheaf.Elements) : F.comprehensiveOpfibProj.obj e = e.obj := rfl

@[simp, grind =] lemma comprehensiveOpfibProj_map (F : C ⥤ D)
    {e₁ e₂ : F.comprehensiveOpfibPresheaf.Elements} (f : e₁ ⟶ e₂) :
    F.comprehensiveOpfibProj.map f = f.hom := rfl

/-- Strict factorization `F.toComprehensiveOpfib ⋙ F.comprehensiveOpfibProj = F`. -/
@[simp, grind =] theorem toComprehensiveOpfib_comp_proj (F : C ⥤ D) :
    F.toComprehensiveOpfib ⋙ F.comprehensiveOpfibProj = F := rfl

/-- The projection `F.comprehensiveOpfibProj` is a covariant discrete opfibration. -/
instance instIsDiscreteOpfibrationComprehensiveOpfibProj (F : C ⥤ D) :
    F.comprehensiveOpfibProj.IsDiscreteOpfibration :=
  Functor.Elements.instIsDiscreteOpfibrationπ F.comprehensiveOpfibPresheaf

/-- Equivalence between `CostructuredArrow F.toComprehensiveOpfib e` and the connected component
`e.val.Component` of `CostructuredArrow F e.obj`. -/
@[expose]
def costructuredArrowToComprehensiveOpfibEquiv (F : C ⥤ D)
    (e : F.comprehensiveOpfibPresheaf.Elements) :
    CostructuredArrow F.toComprehensiveOpfib e ≌
      (e.val : ConnectedComponents (CostructuredArrow F e.obj)).Component where
  functor :=
    { obj := fun A ↦ ⟨CostructuredArrow.mk A.hom.hom, by
        have hval : ConnectedComponents.mk (CostructuredArrow.mk (𝟙 (F.obj A.left) ≫ A.hom.hom)) =
            e.val := A.hom.map_val
        have heq : CostructuredArrow.mk (𝟙 (F.obj A.left) ≫ A.hom.hom) =
            CostructuredArrow.mk A.hom.hom := CostructuredArrow.obj_ext _ _ rfl (by simp)
        rwa [heq] at hval⟩
      map := fun φ ↦ ObjectProperty.homMk
        (CostructuredArrow.homMk φ.left (congrArg Functor.Elements.Hom.hom
          (CostructuredArrow.w φ))) }
  inverse :=
    { obj := fun X ↦ CostructuredArrow.mk (Y := X.obj.left)
        (Functor.Elements.homMk X.obj.hom (by
          change ConnectedComponents.mk
            (CostructuredArrow.mk (𝟙 (F.obj X.obj.left) ≫ X.obj.hom)) = e.val
          have heq : CostructuredArrow.mk (𝟙 (F.obj X.obj.left) ≫ X.obj.hom) = X.obj :=
            CostructuredArrow.obj_ext _ _ rfl (by simp)
          rw [heq]; exact X.property))
      map := fun ψ ↦
        CostructuredArrow.homMk ψ.hom.left (Functor.Elements.hom_ext (CostructuredArrow.w ψ.hom)) }
  unitIso := NatIso.ofComponents
    (fun A ↦ CostructuredArrow.isoMk (Iso.refl A.left)
      (Functor.Elements.hom_ext (by dsimp; rw [F.map_id, Category.id_comp])))
    (fun _ ↦ CostructuredArrow.hom_ext _ _ (by simp))
  counitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl X.obj.left)
      (by dsimp; rw [F.map_id, Category.id_comp])))
    (fun _ ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (by simp)))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (by simp))

/-- `F.toComprehensiveOpfib` is an initial functor. -/
instance instInitialToComprehensiveOpfib (F : C ⥤ D) : F.toComprehensiveOpfib.Initial where
  out e := isConnected_of_equivalent (F.costructuredArrowToComprehensiveOpfibEquiv e).symm

/-- **Street–Walters initial + discrete-opfibration factorization.** Every functor `F : C ⥤ D`
factors strictly as `i ⋙ p = F` where `i` is initial and `p` is a covariant discrete opfibration. -/
theorem exists_comprehensive_opfibration_factorization (F : C ⥤ D) :
    ∃ (E : Type (max u₁ u₂ v₂)) (_ : Category.{v₂} E) (i : C ⥤ E) (p : E ⥤ D),
      i ⋙ p = F ∧ i.Initial ∧ p.IsDiscreteOpfibration :=
  ⟨F.comprehensiveOpfibPresheaf.Elements, inferInstance, F.toComprehensiveOpfib,
    F.comprehensiveOpfibProj, rfl, inferInstance, inferInstance⟩

/-- The dual Street–Walters presheaf `Dᵒᵖ ⥤ Type (max u₁ v₂)` associated to `F : C ⥤ D`, sending
`op d` to `ConnectedComponents (StructuredArrow d F)`. -/
@[expose, implicit_reducible]
def comprehensiveFibPresheaf (F : C ⥤ D) : Dᵒᵖ ⥤ Type (max u₁ v₂) where
  obj X := ConnectedComponents (StructuredArrow (unop X) F)
  map f := ↾(StructuredArrow.map f.unop).mapConnectedComponents
  map_id X := by
    ext z; obtain ⟨A, hA⟩ := _root_.Quotient.exists_rep z
    change ConnectedComponents.mk A = z at hA; subst hA
    change ConnectedComponents.mk ((StructuredArrow.map (𝟙 (unop X))).obj A) =
      ConnectedComponents.mk A
    rw [StructuredArrow.map_id]
  map_comp u v := by
    ext z; obtain ⟨A, hA⟩ := _root_.Quotient.exists_rep z
    change ConnectedComponents.mk A = z at hA; subst hA
    change ConnectedComponents.mk ((StructuredArrow.map (v.unop ≫ u.unop)).obj A) =
      ConnectedComponents.mk ((StructuredArrow.map v.unop).obj ((StructuredArrow.map u.unop).obj A))
    rw [StructuredArrow.map_comp]

lemma comprehensiveFibPresheaf_def (F : C ⥤ D) : F.comprehensiveFibPresheaf =
    { obj := fun X ↦ ConnectedComponents (StructuredArrow (unop X) F)
      map := fun f ↦ ↾(StructuredArrow.map f.unop).mapConnectedComponents
      map_id := F.comprehensiveFibPresheaf.map_id
      map_comp := F.comprehensiveFibPresheaf.map_comp } := rfl

@[simp, grind =] lemma comprehensiveFibPresheaf_obj (F : C ⥤ D) (X : Dᵒᵖ) :
    F.comprehensiveFibPresheaf.obj X = ConnectedComponents (StructuredArrow (unop X) F) := rfl

@[simp, grind =] lemma comprehensiveFibPresheaf_map_apply (F : C ⥤ D) {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (z : ConnectedComponents (StructuredArrow (unop X) F)) :
    dsimp% F.comprehensiveFibPresheaf.map f z =
      (StructuredArrow.map f.unop).mapConnectedComponents z := rfl

/-- `F.comprehensiveFibPresheaf.map (F.map h).op` sends `[StructuredArrow.mk (𝟙 (F.obj c₂))]`
to `[StructuredArrow.mk (𝟙 (F.obj c₁))]`. -/
@[grind =] lemma comprehensiveFibPresheaf_map_mk_id (F : C ⥤ D) {c₁ c₂ : C}
    (h : c₁ ⟶ c₂) : dsimp% F.comprehensiveFibPresheaf.map (F.map h).op
        (ConnectedComponents.mk (StructuredArrow.mk (𝟙 (F.obj c₂)))) =
      ConnectedComponents.mk (StructuredArrow.mk (𝟙 (F.obj c₁))) :=
  (_root_.Quotient.sound (Zigzag.of_hom
    (StructuredArrow.homMk h (by simp) :
      StructuredArrow.mk (𝟙 (F.obj c₁)) ⟶ StructuredArrow.mk (F.map h ≫ 𝟙 (F.obj c₂))))).symm

/-- First factor `C ⥤ F.comprehensiveFibPresheaf.CoElements` of the dual Street–Walters
factorization, sending `c` to `(F.obj c, [StructuredArrow.mk (𝟙 (F.obj c))])`. -/
@[expose, implicit_reducible]
def toComprehensiveFib (F : C ⥤ D) : C ⥤ F.comprehensiveFibPresheaf.CoElements where
  obj c := ⟨F.obj c, ConnectedComponents.mk (StructuredArrow.mk (𝟙 (F.obj c)))⟩
  map h := Functor.CoElements.homMk (F.map h) (F.comprehensiveFibPresheaf_map_mk_id h)

lemma toComprehensiveFib_def (F : C ⥤ D) : F.toComprehensiveFib =
    { obj := fun c ↦ ⟨F.obj c, ConnectedComponents.mk (StructuredArrow.mk (𝟙 (F.obj c)))⟩
      map := fun h ↦ Functor.CoElements.homMk (F.map h)
        (F.comprehensiveFibPresheaf_map_mk_id h) } := rfl

@[simp, grind =] lemma toComprehensiveFib_obj_pt (F : C ⥤ D) (c : C) :
    (F.toComprehensiveFib.obj c).pt = F.obj c := rfl

@[simp, grind =] lemma toComprehensiveFib_obj_val (F : C ⥤ D) (c : C) :
    (F.toComprehensiveFib.obj c).val =
      ConnectedComponents.mk (StructuredArrow.mk (𝟙 (F.obj c))) := rfl

@[simp, grind =] lemma toComprehensiveFib_map_hom (F : C ⥤ D) {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    (F.toComprehensiveFib.map h).hom = F.map h := rfl

/-- Second factor `F.comprehensiveFibPresheaf.CoElements ⥤ D` of the dual Street–Walters
comprehensive fibration factorization, defined as `CoElements.π F.comprehensiveFibPresheaf`. -/
@[expose, implicit_reducible]
def comprehensiveFibProj (F : C ⥤ D) : F.comprehensiveFibPresheaf.CoElements ⥤ D :=
  Functor.CoElements.π F.comprehensiveFibPresheaf

lemma comprehensiveFibProj_def (F : C ⥤ D) :
    F.comprehensiveFibProj = Functor.CoElements.π F.comprehensiveFibPresheaf := rfl

@[simp, grind =] lemma comprehensiveFibProj_obj (F : C ⥤ D)
    (e : F.comprehensiveFibPresheaf.CoElements) : F.comprehensiveFibProj.obj e = e.pt := rfl

@[simp, grind =] lemma comprehensiveFibProj_map (F : C ⥤ D)
    {e₁ e₂ : F.comprehensiveFibPresheaf.CoElements} (f : e₁ ⟶ e₂) :
    F.comprehensiveFibProj.map f = f.hom := rfl

/-- Strict factorization `F.toComprehensiveFib ⋙ F.comprehensiveFibProj = F`. -/
@[simp, grind =] theorem toComprehensiveFib_comp_proj (F : C ⥤ D) :
    F.toComprehensiveFib ⋙ F.comprehensiveFibProj = F := rfl

/-- Equivalence between `StructuredArrow e F.toComprehensiveFib` and the connected component
`e.val.Component` of `StructuredArrow e.pt F`. -/
@[expose]
def structuredArrowToComprehensiveFibEquiv (F : C ⥤ D)
    (e : F.comprehensiveFibPresheaf.CoElements) :
    StructuredArrow e F.toComprehensiveFib ≌
      (e.val : ConnectedComponents (StructuredArrow e.pt F)).Component where
  functor :=
    { obj := fun A ↦ ⟨StructuredArrow.mk A.hom.hom, by
        have hval : ConnectedComponents.mk (StructuredArrow.mk (A.hom.hom ≫ 𝟙 (F.obj A.right))) =
            e.val := A.hom.map_val
        have heq : StructuredArrow.mk (A.hom.hom ≫ 𝟙 (F.obj A.right)) =
            StructuredArrow.mk A.hom.hom := StructuredArrow.obj_ext _ _ rfl (by simp)
        rwa [heq] at hval⟩
      map := fun φ ↦ ObjectProperty.homMk
        (StructuredArrow.homMk φ.right (congrArg Functor.CoElements.Hom.hom
          (StructuredArrow.w φ))) }
  inverse :=
    { obj := fun X ↦ StructuredArrow.mk (Y := X.obj.right)
        (Functor.CoElements.homMk X.obj.hom (by
          change ConnectedComponents.mk
            (StructuredArrow.mk (X.obj.hom ≫ 𝟙 (F.obj X.obj.right))) = e.val
          have heq : StructuredArrow.mk (X.obj.hom ≫ 𝟙 (F.obj X.obj.right)) = X.obj :=
            StructuredArrow.obj_ext _ _ rfl (by simp)
          rw [heq]; exact X.property))
      map := fun ψ ↦
        StructuredArrow.homMk ψ.hom.right (Functor.CoElements.hom_ext (StructuredArrow.w ψ.hom)) }
  unitIso := NatIso.ofComponents
    (fun A ↦ StructuredArrow.isoMk (Iso.refl A.right) (Functor.CoElements.hom_ext (by simp)))
    (fun _ ↦ StructuredArrow.hom_ext _ _ (by simp; rfl))
  counitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _ (StructuredArrow.isoMk (Iso.refl X.obj.right) (by simp)))
    (fun _ ↦ ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ (by simp)))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ (by simp))

/-- The first factor `F.toComprehensiveFib` is a final functor. -/
instance instFinalToComprehensiveFib (F : C ⥤ D) : F.toComprehensiveFib.Final where
  out e := isConnected_of_equivalent (F.structuredArrowToComprehensiveFibEquiv e).symm

/-- The second factor `F.comprehensiveFibProj` is a contravariant discrete fibration. -/
instance instIsDiscreteFibrationComprehensiveFibProj (F : C ⥤ D) :
    F.comprehensiveFibProj.IsDiscreteFibration :=
  Functor.CoElements.instIsDiscreteFibrationπ F.comprehensiveFibPresheaf

/-- **Street–Walters final + discrete-fibration factorization.** Every functor `F : C ⥤ D` factors
strictly as `s ⋙ q = F` where `s` is final and `q` is a contravariant discrete fibration. -/
theorem exists_comprehensive_fibration_factorization (F : C ⥤ D) :
    ∃ (E : Type (max u₁ u₂ v₂)) (_ : Category.{v₂} E) (s : C ⥤ E) (q : E ⥤ D),
      s ⋙ q = F ∧ s.Final ∧ q.IsDiscreteFibration :=
  ⟨F.comprehensiveFibPresheaf.CoElements, inferInstance, F.toComprehensiveFib,
    F.comprehensiveFibProj, rfl, inferInstance, inferInstance⟩

end Functor
end StreetWalters
end CategoryTheory
