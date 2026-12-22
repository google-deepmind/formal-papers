module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import PaperLib.RepresentationTheory.SiltingMutation.MinimalApproximation
public import PaperLib.RepresentationTheory.SiltingMutation.TwoTerm

import TauCeti.CategoryTheory.Functor.LocalEnd

/-!
# Aihara–Iyama Left and Right Silting Mutation and Two-Term Mutation Cones

This module proves the main theorem of Aihara and Iyama on left and right mutation of presilting
and silting objects in pretriangulated and triangulated categories, together with its
specialization to two-term mapping-cone complexes in the homotopy category `HomotopyCategory C
(.up ℤ)`.

Given a distinguished exchange triangle `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` (respectively, `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧`)
with `Q'` in `TauCeti.additiveClosure Q`, left (respectively, right) approximations preserve
presilting shift-orthogonality, triangulated envelopes preserve classical generation and silting,
non-membership in `TauCeti.additiveClosure Q` is preserved by exchange, and minimal approximations
transfer locality of endomorphism rings and indecomposability from `X` to the mutated summand `Y`
(respectively, `Y'`). Applying left mutation to `HomotopyCategory.twoTermDistinguishedTriangle`
yields two-term presilting, indecomposable, and silting complexes directly from approximations in
`C`, witnessed non-vacuously on `ModuleCat.{0} (ZMod 4)`.

## Main declarations

* `CategoryTheory.Triangulated.isPresilting_left_mutation`,
  `CategoryTheory.Triangulated.generates_left_mutation`,
  `CategoryTheory.Triangulated.isSilting_left_mutation`,
  `CategoryTheory.Triangulated.not_additiveClosure_of_left_mutation`,
  `CategoryTheory.Triangulated.not_isZero_of_left_mutation`,
  `CategoryTheory.Triangulated.isLocalRing_end_of_left_mutation`,
  `CategoryTheory.Triangulated.indecomposable_of_left_mutation`: Aihara–Iyama left silting
  mutation along a distinguished triangle `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧`.
* `CategoryTheory.Triangulated.isPresilting_right_mutation`,
  `CategoryTheory.Triangulated.generates_right_mutation`,
  `CategoryTheory.Triangulated.isSilting_right_mutation`,
  `CategoryTheory.Triangulated.not_additiveClosure_of_right_mutation`,
  `CategoryTheory.Triangulated.not_isZero_of_right_mutation`,
  `CategoryTheory.Triangulated.isLocalRing_end_of_right_mutation`,
  `CategoryTheory.Triangulated.indecomposable_of_right_mutation`: Aihara–Iyama right silting
  mutation along a distinguished triangle `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧`.
* `HomotopyCategory.isLeftApproximation_singleFunctor_zero`,
  `HomotopyCategory.isLeftMinimalApproximation_singleFunctor_zero`,
  `HomotopyCategory.isRightApproximation_singleFunctor_zero`,
  `HomotopyCategory.isRightMinimalApproximation_singleFunctor_zero`: preservation and reflection
  of left and right (minimal) `TauCeti.additiveClosure`-approximations along
  `HomotopyCategory.singleFunctor C 0`.
* `HomotopyCategory.isPresilting_twoTerm_biprod_single`,
  `HomotopyCategory.not_additiveClosure_twoTerm`,
  `HomotopyCategory.isLocalRing_end_twoTerm`,
  `HomotopyCategory.indecomposable_twoTerm`,
  `HomotopyCategory.isSilting_twoTerm_fullSubcategory`: two-term left silting mutation cones in
  `HomotopyCategory C (.up ℤ)` and its retract-stable triangulated full subcategories.
* `HomotopyCategory.exists_nontrivial_twoTerm_silting_mutation`,
  `CategoryTheory.Triangulated.exists_nontrivial_right_silting_mutation`: domain-authentic
  non-vacuity witnesses on `ModuleCat.{0} (ZMod 4)`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation)

section ShiftVanishingHelpers

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

private lemma eq_zero_of_shift_one_left {A B : C} {n : ℤ}
    (h0 : ∀ u : A ⟶ B⟦n - 1⟧, u = 0) (β : A⟦(1 : ℤ)⟧ ⟶ B⟦n⟧) : β = 0 := by
  let e : B⟦n⟧ ≅ (B⟦n - 1⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app B
  rw [← cancel_mono e.hom, zero_comp]
  obtain ⟨β₀, hβ₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (β ≫ e.hom)
  rw [← hβ₀, h0 β₀, Functor.map_zero]

private lemma eq_zero_from_neg_shift {W B : C} {n m : ℤ}
    (h0 : ∀ u : W ⟶ B⟦m + n⟧, u = 0) (γ : W⟦-n⟧ ⟶ B⟦m⟧) : γ = 0 := by
  let eW : (W⟦-n⟧)⟦n⟧ ≅ W := (shiftFunctorCompIsoId C (-n) n (by omega)).app W
  let eB : (B⟦m⟧)⟦n⟧ ≅ B⟦m + n⟧ := (shiftFunctorAdd' C m n (m + n) rfl).symm.app B
  apply (shiftFunctor C n).map_injective
  rw [Functor.map_zero, ← cancel_epi eW.inv, ← cancel_mono eB.hom, comp_zero, zero_comp]
  exact h0 _

private lemma eq_zero_from_neg_shift_zero {W B : C} {n : ℤ}
    (h0 : ∀ u : W ⟶ B⟦n⟧, u = 0) (γ : W⟦-n⟧ ⟶ B) : γ = 0 := by
  let eW : (W⟦-n⟧)⟦n⟧ ≅ W := (shiftFunctorCompIsoId C (-n) n (by omega)).app W
  apply (shiftFunctor C n).map_injective
  rw [Functor.map_zero, ← cancel_epi eW.inv, comp_zero]
  exact h0 _

end ShiftVanishingHelpers

section LeftSiltingMutation

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C] [Pretriangulated C]

private lemma hom_to_left_mutation_shift_eq_zero {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hQ' : TauCeti.additiveClosure Q Q')
    {W : C} (hWX : ∀ m : ℤ, 0 < m → ∀ u : W ⟶ X⟦m⟧, u = 0)
    (hWQ : ∀ m : ℤ, 0 < m → ∀ u : W ⟶ Q⟦m⟧, u = 0)
    {n : ℤ} (hn : 0 < n) (α : W ⟶ Y⟦n⟧) : α = 0 := by
  let eW : W ≅ (W⟦-n⟧)⟦n⟧ := ((shiftFunctorCompIsoId C (-n) n (by omega)).app W).symm
  rw [← cancel_epi eW.inv, comp_zero]
  obtain ⟨α₀, hα₀⟩ := (shiftFunctor C n).map_surjective (eW.inv ≫ α)
  rw [← hα₀]
  have hαh : α₀ ≫ (Triangle.mk f g h).mor₃ = 0 :=
    eq_zero_from_neg_shift (hWX (1 + n) (by omega)) (α₀ ≫ h)
  obtain ⟨β₀, hβ₀⟩ := Triangle.coyoneda_exact₃ _ hT α₀ hαh
  have hWQ' : ∀ u : W ⟶ Q'⟦n⟧, u = 0 :=
    TauCeti.hom_eq_zero_of_additiveClosure_right (TauCeti.additiveClosure_shift hQ' n) (hWQ n hn)
  let β₀' : W⟦-n⟧ ⟶ Q' := β₀
  have hβ0 : β₀' = 0 := (shiftFunctor C n).map_injective (by
    have h0 := hWQ' (eW.hom ≫ β₀'⟦n⟧')
    simpa only [Functor.map_zero, Category.assoc, Iso.inv_hom_id_assoc, comp_zero,
      zero_comp] using eW.inv ≫= h0)
  have hβ₀' : α₀ = β₀' ≫ g := hβ₀
  rw [hβ₀', hβ0, zero_comp, Functor.map_zero]

/-- **Aihara–Iyama Left Silting Mutation (Presilting)**: in a pretriangulated category with finite
biproducts, if `X ⊞ Q` is presilting and `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` is a distinguished triangle whose
first morphism `f : X ⟶ Q'` is a left `TauCeti.additiveClosure Q`-approximation, then `Y ⊞ Q` is
presilting. -/
theorem isPresilting_left_mutation {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hf : IsLeftApproximation (TauCeti.additiveClosure Q) f) :
    IsPresilting (Y ⊞ Q) := by
  obtain ⟨hX, hQ, hXQ, hQX⟩ := (isPresilting_biprod_iff X Q).mp hPre
  have hQ'X : ∀ m : ℤ, 0 < m → ∀ u : Q' ⟶ X⟦m⟧, u = 0 :=
    fun m hm ↦ TauCeti.hom_eq_zero_of_additiveClosure_left hf.prop (hQX m hm)
  have hQ'Q : ∀ m : ℤ, 0 < m → ∀ u : Q' ⟶ Q⟦m⟧, u = 0 :=
    fun m hm ↦ TauCeti.hom_eq_zero_of_additiveClosure_left hf.prop (hQ m hm)
  have hQY : ∀ n : ℤ, 0 < n → ∀ u : Q ⟶ Y⟦n⟧, u = 0 :=
    fun n hn ↦ hom_to_left_mutation_shift_eq_zero hT hf.prop hQX hQ hn
  have hQ'Y : ∀ n : ℤ, 0 < n → ∀ u : Q' ⟶ Y⟦n⟧, u = 0 :=
    fun n hn ↦ hom_to_left_mutation_shift_eq_zero hT hf.prop hQ'X hQ'Q hn
  have hXY : ∀ n : ℤ, 0 < n → ∀ u : X ⟶ Y⟦n⟧, u = 0 :=
    fun n hn ↦ hom_to_left_mutation_shift_eq_zero hT hf.prop hX hXQ hn
  have h31 : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hYQ : ∀ n : ℤ, 0 < n → ∀ α : Y ⟶ Q⟦n⟧, α = 0 := fun n hn α ↦ by
    obtain ⟨β, rfl⟩ := Triangle.yoneda_exact₃ _ hT α (hQ'Q n hn (g ≫ α))
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨β₀, hβ₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective β
      obtain ⟨γ, rfl⟩ := hf.exists_comp_eq (TauCeti.additiveClosure_self Q) β₀
      change h ≫ β = 0
      rw [← hβ₀, Functor.map_comp, ← Category.assoc, h31, zero_comp]
    · rw [eq_zero_of_shift_one_left (hXQ (n - 1) (by omega)) β, comp_zero]
  have hYY : ∀ n : ℤ, 0 < n → ∀ α : Y ⟶ Y⟦n⟧, α = 0 := fun n hn α ↦ by
    obtain ⟨β, rfl⟩ := Triangle.yoneda_exact₃ _ hT α (hQ'Y n hn (g ≫ α))
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨β₀, hβ₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective β
      obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₃ _ hT β₀ (hX 1 (by omega) (β₀ ≫ h))
      change β₀ = γ ≫ g at hγ
      obtain ⟨θ, rfl⟩ := hf.exists_comp_eq hf.prop γ
      change h ≫ β = 0
      rw [← hβ₀, hγ, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc h, h31, zero_comp]
    · rw [eq_zero_of_shift_one_left (hXY (n - 1) (by omega)) β, comp_zero]
  exact (isPresilting_biprod_iff Y Q).mpr ⟨hYY, hQ, hYQ, hQY⟩

private lemma triangEnvelope_singleton_biprod_le_left [IsTriangulated C] {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hQ' : TauCeti.additiveClosure Q Q') :
    (ObjectProperty.singleton (X ⊞ Q)).triangEnvelope ≤
      (ObjectProperty.singleton (Y ⊞ Q)).triangEnvelope := by
  let E := (ObjectProperty.singleton (Y ⊞ Q)).triangEnvelope
  have : (ObjectProperty.singleton (Y ⊞ Q)).Nonempty :=
    ⟨Y ⊞ Q, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hYQ_mem : E (Y ⊞ Q) :=
    (ObjectProperty.singleton (Y ⊞ Q)).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hY_mem : E Y := E.prop_of_retract (BinaryBiproduct.bicone Y Q).retract_left hYQ_mem
  have hQ_mem : E Q := E.prop_of_retract (BinaryBiproduct.bicone Y Q).retract_right hYQ_mem
  have hQ'_mem : E Q' := TauCeti.additiveClosure_le_triangEnvelope hQ_mem Q' hQ'
  have hX_mem : E X := E.ext_of_isTriangulatedClosed₁ _ hT hQ'_mem hY_mem
  have hXQ_mem : E (X ⊞ Q) :=
    E.prop_of_iso (biprod.isoProd X Q).symm (E.prop_prod X Q hX_mem hQ_mem)
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro Z hZ
  rw [ObjectProperty.singleton_iff] at hZ
  exact hZ ▸ hXQ_mem

/-- Left mutation along a distinguished triangle `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` with `Q'` in
`TauCeti.additiveClosure Q` preserves classical triangulated generation in a triangulated category
with finite biproducts. -/
theorem generates_left_mutation [IsTriangulated C] {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hGen : (ObjectProperty.singleton (X ⊞ Q)).IsClassicalTriangulatedGenerator)
    (hT : Triangle.mk f g h ∈ distTriang C) (hQ' : TauCeti.additiveClosure Q Q') :
    (ObjectProperty.singleton (Y ⊞ Q)).IsClassicalTriangulatedGenerator := by
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, ← top_le_iff, ← hGen]
  exact triangEnvelope_singleton_biprod_le_left hT hQ'

/-- **Aihara–Iyama Left Silting Mutation**: in a triangulated category with finite biproducts, if
`X ⊞ Q` is silting and `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` is a distinguished triangle whose first morphism
`f : X ⟶ Q'` is a left `TauCeti.additiveClosure Q`-approximation, then `Y ⊞ Q` is silting. -/
theorem isSilting_left_mutation [IsTriangulated C] {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hSilt : IsSilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hf : IsLeftApproximation (TauCeti.additiveClosure Q) f) :
    IsSilting (Y ⊞ Q) :=
  ⟨isPresilting_left_mutation hSilt.isPresilting hT hf,
    generates_left_mutation hSilt.generates hT hf.prop⟩

/-- If `X ⊞ Q` is presilting, `Q'` belongs to `TauCeti.additiveClosure Q`, and `X` does not belong
to `TauCeti.additiveClosure Q`, then the third term `Y` of a distinguished triangle
`X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` does not belong to `TauCeti.additiveClosure Q`. -/
theorem not_additiveClosure_of_left_mutation {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hQ' : TauCeti.additiveClosure Q Q') (hnotX : ¬ TauCeti.additiveClosure Q X) :
    ¬ TauCeti.additiveClosure Q Y := fun hYQ ↦ by
  have hQX := ((isPresilting_biprod_iff X Q).mp hPre).2.2.2 1 (by omega)
  have hh0 : h = 0 := TauCeti.hom_eq_zero_of_additiveClosure_left hYQ hQX h
  have hRot2 := rot_of_distTriang _ (rot_of_distTriang _ hT)
  obtain ⟨r₁, hr₁⟩ := Triangle.yoneda_exact₂ _ hRot2 (𝟙 (X⟦(1 : ℤ)⟧))
    (by dsimp [Triangle.rotate]; rw [Category.comp_id]; exact hh0)
  let r₁' : Q'⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧ := r₁
  obtain ⟨r, hr⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (-r₁')
  have hfr : f ≫ r = 𝟙 X := (shiftFunctor C (1 : ℤ)).map_injective (by
    rw [Functor.map_comp, Functor.map_id, hr]
    have hr₁' : 𝟙 (X⟦(1 : ℤ)⟧) = (-f⟦(1 : ℤ)⟧') ≫ r₁' := hr₁
    simpa [Preadditive.comp_neg, Preadditive.neg_comp] using hr₁'.symm)
  exact hnotX ((TauCeti.additiveClosure Q).prop_of_retract { i := f, r := r, retract := hfr } hQ')

/-- Under the hypotheses of `not_additiveClosure_of_left_mutation`, the mutated object `Y` is
nonzero. -/
theorem not_isZero_of_left_mutation {X Q Q' Y : C} {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hQ' : TauCeti.additiveClosure Q Q') (hnotX : ¬ TauCeti.additiveClosure Q X) : ¬ IsZero Y :=
  fun hz ↦ not_additiveClosure_of_left_mutation hPre hT hQ' hnotX (TauCeti.additiveClosure_zero hz)

/-- **Aihara–Iyama Left Silting Mutation (Local Endomorphism Ring)**: in a pretriangulated category
with finite biproducts, if `X ⊞ Q` is presilting, `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` is a distinguished triangle
whose first morphism `f : X ⟶ Q'` is a left minimal `TauCeti.additiveClosure Q`-approximation,
`End X` is a local ring, and `X` does not belong to `TauCeti.additiveClosure Q`, then `End Y` is a
local ring. -/
theorem isLocalRing_end_of_left_mutation {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hf : (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f)
    [IsLocalRing (End X)] (hnotX : ¬ TauCeti.additiveClosure Q X) :
    IsLocalRing (End Y) := by
  have hY0 : ¬ IsZero Y := not_isZero_of_left_mutation hPre hT hf.prop hnotX
  have : Nontrivial (End Y) :=
    nontrivial_of_ne 1 0 fun h01 ↦ hY0 ((IsZero.iff_id_eq_zero Y).mpr (congrArg End.asHom h01))
  have isUnit_of_comm : ∀ {ψX : X ⟶ X} {ψQ : Q' ⟶ Q'} {ψY : Y ⟶ Y}, [IsIso ψX] →
      ψX ≫ f = f ≫ ψQ → g ≫ ψY = ψQ ≫ g → ψY ≫ h = h ≫ ψX⟦(1 : ℤ)⟧' →
      IsUnit (End.of ψY) := fun {ψX ψQ ψY} _ hcf hcg hch ↦ by
    have : IsIso ψQ := hf.isIso_of_comm hcf
    let Φ : Triangle.mk f g h ⟶ Triangle.mk f g h :=
      { hom₁ := ψX, hom₂ := ψQ, hom₃ := ψY, comm₁ := hcf.symm, comm₂ := hcg, comm₃ := hch.symm }
    have : IsIso ψY := isIso₃_of_isIso₁₂ Φ hT hT inferInstance inferInstance
    exact (isUnit_iff_isIso (End.of ψY)).mpr inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u ↦ ?_
  have hQX := ((isPresilting_biprod_iff X Q).mp hPre).2.2.2 1 (by omega)
  have hguh : (g ≫ u.asHom) ≫ (Triangle.mk f g h).mor₃ = 0 :=
    TauCeti.hom_eq_zero_of_additiveClosure_left hf.prop hQX _
  obtain ⟨φQ_raw, hφQ_raw⟩ := Triangle.coyoneda_exact₃ _ hT (g ≫ u.asHom) hguh
  let φQ : Q' ⟶ Q' := φQ_raw
  have hφQ : g ≫ u.asHom = φQ ≫ g := hφQ_raw
  have hRot := rot_of_distTriang _ hT
  obtain ⟨ψ₁, hψ₁a, hψ₁b⟩ :=
    complete_distinguished_triangle_morphism _ _ hRot hRot φQ u.asHom hφQ
  let ψ₁' : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧ := ψ₁
  obtain ⟨φX, hφX⟩ := (shiftFunctor C (1 : ℤ)).map_surjective ψ₁'
  have hcomm_f : φX ≫ f = f ≫ φQ := (shiftFunctor C (1 : ℤ)).map_injective (by
    have hb : (-f⟦(1 : ℤ)⟧') ≫ φQ⟦(1 : ℤ)⟧' = ψ₁' ≫ (-f⟦(1 : ℤ)⟧') := hψ₁b
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] at hb
    rw [Functor.map_comp, Functor.map_comp, hφX, hb])
  have hcomm_h : u.asHom ≫ h = h ≫ φX⟦(1 : ℤ)⟧' := by
    dsimp [Triangle.rotate] at hψ₁a; rw [hφX]; exact hψ₁a.symm
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of φX) with huX | huX1
  · have : IsIso φX := (isUnit_iff_isIso (End.of φX)).mp huX
    exact Or.inl (isUnit_of_comm hcomm_f hφQ hcomm_h)
  · have : IsIso (𝟙 X - φX) := (isUnit_iff_isIso (1 - End.of φX)).mp huX1
    have hEnd : End.of (𝟙 Y - u.asHom) = 1 - u := rfl
    exact Or.inr (hEnd ▸ isUnit_of_comm (ψX := 𝟙 X - φX) (ψQ := 𝟙 Q' - φQ) (ψY := 𝟙 Y - u.asHom)
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
            hcomm_f])
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hφQ])
      (by rw [Functor.map_sub, Functor.map_id, Preadditive.comp_sub, Preadditive.sub_comp,
            Category.comp_id, Category.id_comp, hcomm_h]))

/-- **Aihara–Iyama Left Silting Mutation (Indecomposability)**: in a pretriangulated category with
finite biproducts, if `X ⊞ Q` is presilting, `X ⟶ Q' ⟶ Y ⟶ X⟦1⟧` is a distinguished triangle whose
first morphism `f : X ⟶ Q'` is a left minimal `TauCeti.additiveClosure Q`-approximation, `End X` is
a local ring, and `X` does not belong to `TauCeti.additiveClosure Q`, then `Y` is
indecomposable. -/
theorem indecomposable_of_left_mutation {X Q Q' Y : C}
    {f : X ⟶ Q'} {g : Q' ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk f g h ∈ distTriang C)
    (hf : (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f)
    [IsLocalRing (End X)] (hnotX : ¬ TauCeti.additiveClosure Q X) :
    Indecomposable Y := by
  have : IsLocalRing (End Y) := isLocalRing_end_of_left_mutation hPre hT hf hnotX
  exact TauCeti.indecomposable_of_isLocalRing_end

end LeftSiltingMutation

section RightSiltingMutation

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma hom_to_right_mutation_shift_eq_zero {Y' Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g f h ∈ distTriang C)
    {W : C} {n : ℤ} (hWQ' : ∀ u : W ⟶ Q'⟦n⟧, u = 0)
    (hWX_kill : ∀ β : W⟦-(n - 1)⟧ ⟶ X, β ≫ h = 0) (α : W ⟶ Y'⟦n⟧) : α = 0 := by
  let eW : W ≅ (W⟦-(n - 1)⟧)⟦n - 1⟧ :=
    ((shiftFunctorCompIsoId C (-(n - 1)) (n - 1) (by omega)).app W).symm
  let eY : Y'⟦n⟧ ≅ (Y'⟦(1 : ℤ)⟧)⟦n - 1⟧ := (shiftFunctorAdd' C 1 (n - 1) n (by omega)).app Y'
  rw [← cancel_epi eW.inv, ← cancel_mono eY.hom, comp_zero, zero_comp]
  obtain ⟨α₀, hα₀⟩ := (shiftFunctor C (n - 1)).map_surjective (eW.inv ≫ α ≫ eY.hom)
  rw [Category.assoc, ← hα₀]
  have hαg : α₀ ≫ g⟦(1 : ℤ)⟧' = 0 := (shiftFunctor C (n - 1)).map_injective (by
    let eQ' : (Q'⟦(1 : ℤ)⟧)⟦n - 1⟧ ≅ Q'⟦n⟧ :=
      (shiftFunctorAdd' C 1 (n - 1) n (by omega)).symm.app Q'
    have h0 := hWQ' (eW.hom ≫ (α₀ ≫ g⟦(1 : ℤ)⟧')⟦n - 1⟧' ≫ eQ'.hom)
    have h1 := eW.inv ≫= h0 =≫ eQ'.inv
    simpa only [Functor.map_zero, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id, comp_zero, zero_comp] using h1)
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₁ _ hT α₀ hαg
  change α₀ = β ≫ h at hβ
  rw [hβ, hWX_kill β, Functor.map_zero]

variable [HasFiniteBiproducts C]

private lemma hom_from_right_mutation_shift_eq_zero {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g f h ∈ distTriang C) (hQ' : TauCeti.additiveClosure Q Q')
    {W : C} (hXW : ∀ m : ℤ, 0 < m → ∀ u : X ⟶ W⟦m⟧, u = 0)
    (hQW : ∀ m : ℤ, 0 < m → ∀ u : Q ⟶ W⟦m⟧, u = 0)
    {n : ℤ} (hn : 0 < n) (α : Y' ⟶ W⟦n⟧) : α = 0 := by
  have hInv := inv_rot_of_distTriang _ hT
  have hm1 : (Triangle.mk g f h).invRotate.mor₁ ≫ α = 0 :=
    eq_zero_from_neg_shift (hXW (n + 1) (by omega)) _
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ hInv α hm1
  let β' : Q' ⟶ W⟦n⟧ := β
  have hβ' : α = g ≫ β' := hβ
  have hβ0 : β' = 0 := TauCeti.hom_eq_zero_of_additiveClosure_left hQ' (hQW n hn) β'
  rw [hβ', hβ0, comp_zero]

/-- **Aihara–Iyama Right Silting Mutation (Presilting)**: in a pretriangulated category with finite
biproducts, if `X ⊞ Q` is presilting and `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` is a distinguished triangle whose
second morphism `f : Q' ⟶ X` is a right `TauCeti.additiveClosure Q`-approximation, then `Y' ⊞ Q` is
presilting. -/
theorem isPresilting_right_mutation {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hf : IsRightApproximation (TauCeti.additiveClosure Q) f) :
    IsPresilting (Y' ⊞ Q) := by
  obtain ⟨hX, hQ, hXQ, hQX⟩ := (isPresilting_biprod_iff X Q).mp hPre
  have hXQ' : ∀ m : ℤ, 0 < m → ∀ u : X ⟶ Q'⟦m⟧, u = 0 := fun m hm ↦
    TauCeti.hom_eq_zero_of_additiveClosure_right (TauCeti.additiveClosure_shift hf.prop m)
      (hXQ m hm)
  have hQQ' : ∀ m : ℤ, 0 < m → ∀ u : Q ⟶ Q'⟦m⟧, u = 0 := fun m hm ↦
    TauCeti.hom_eq_zero_of_additiveClosure_right (TauCeti.additiveClosure_shift hf.prop m) (hQ m hm)
  have hY'Q : ∀ n : ℤ, 0 < n → ∀ u : Y' ⟶ Q⟦n⟧, u = 0 :=
    fun n hn ↦ hom_from_right_mutation_shift_eq_zero hT hf.prop hXQ hQ hn
  have hY'Q' : ∀ n : ℤ, 0 < n → ∀ u : Y' ⟶ Q'⟦n⟧, u = 0 :=
    fun n hn ↦ hom_from_right_mutation_shift_eq_zero hT hf.prop hXQ' hQQ' hn
  have hY'X : ∀ n : ℤ, 0 < n → ∀ u : Y' ⟶ X⟦n⟧, u = 0 :=
    fun n hn ↦ hom_from_right_mutation_shift_eq_zero hT hf.prop hX hQX hn
  have h23 : f ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hQY' : ∀ n : ℤ, 0 < n → ∀ α : Q ⟶ Y'⟦n⟧, α = 0 := fun n hn ↦
    hom_to_right_mutation_shift_eq_zero hT (hQQ' n hn) fun β ↦ by
      by_cases hn1 : n = 1
      · subst hn1
        let e0 : Q⟦-(1 - 1 : ℤ)⟧ ≅ Q := (shiftFunctorZero C ℤ).app Q
        obtain ⟨γ, hγ⟩ := hf.exists_comp_eq (TauCeti.additiveClosure_self Q) (e0.inv ≫ β)
        have hβf : β = e0.hom ≫ γ ≫ f := by
          have h1 := e0.hom ≫= hγ.symm
          rwa [Iso.hom_inv_id_assoc] at h1
        rw [hβf, Category.assoc, Category.assoc, h23, comp_zero, comp_zero]
      · rw [eq_zero_from_neg_shift_zero (hQX (n - 1) (by omega)) β, zero_comp]
  have hY'Y' : ∀ n : ℤ, 0 < n → ∀ α : Y' ⟶ Y'⟦n⟧, α = 0 := fun n hn ↦
    hom_to_right_mutation_shift_eq_zero hT (hY'Q' n hn) fun β ↦ by
      by_cases hn1 : n = 1
      · subst hn1
        let e0 : Y'⟦-(1 - 1 : ℤ)⟧ ≅ Y' := (shiftFunctorZero C ℤ).app Y'
        have hInv := inv_rot_of_distTriang _ hT
        have hm1 : (Triangle.mk g f h).invRotate.mor₁ ≫ (e0.inv ≫ β) = 0 :=
          eq_zero_from_neg_shift_zero (hX 1 (by omega)) _
        obtain ⟨γ_raw, hγ⟩ := Triangle.yoneda_exact₂ _ hInv (e0.inv ≫ β) hm1
        let γ : Q' ⟶ X := γ_raw
        obtain ⟨θ, hθ⟩ := hf.exists_comp_eq hf.prop γ
        have hβf : β = e0.hom ≫ g ≫ θ ≫ f := by
          have hγ' : e0.inv ≫ β = g ≫ γ := hγ
          simpa only [Iso.hom_inv_id_assoc, ← hθ] using e0.hom ≫= hγ'
        rw [hβf, Category.assoc, Category.assoc, Category.assoc, h23,
          comp_zero, comp_zero, comp_zero]
      · rw [eq_zero_from_neg_shift_zero (hY'X (n - 1) (by omega)) β, zero_comp]
  exact (isPresilting_biprod_iff Y' Q).mpr ⟨hY'Y', hQ, hY'Q, hQY'⟩

/-- Right mutation along a distinguished triangle `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` with `Q'` in
`TauCeti.additiveClosure Q` preserves classical triangulated generation in a triangulated category
with finite biproducts. -/
theorem generates_right_mutation [IsTriangulated C] {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hGen : (ObjectProperty.singleton (X ⊞ Q)).IsClassicalTriangulatedGenerator)
    (hT : Triangle.mk g f h ∈ distTriang C) (hQ' : TauCeti.additiveClosure Q Q') :
    (ObjectProperty.singleton (Y' ⊞ Q)).IsClassicalTriangulatedGenerator := by
  let E := (ObjectProperty.singleton (Y' ⊞ Q)).triangEnvelope
  have : (ObjectProperty.singleton (Y' ⊞ Q)).Nonempty :=
    ⟨Y' ⊞ Q, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hY'Q_mem : E (Y' ⊞ Q) :=
    (ObjectProperty.singleton (Y' ⊞ Q)).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hY'_mem : E Y' := E.prop_of_retract (BinaryBiproduct.bicone Y' Q).retract_left hY'Q_mem
  have hQ_mem : E Q := E.prop_of_retract (BinaryBiproduct.bicone Y' Q).retract_right hY'Q_mem
  have hQ'_mem : E Q' := TauCeti.additiveClosure_le_triangEnvelope hQ_mem Q' hQ'
  have hX_mem : E X := E.ext_of_isTriangulatedClosed₃ _ hT hY'_mem hQ'_mem
  have hXQ_mem : E (X ⊞ Q) :=
    E.prop_of_iso (biprod.isoProd X Q).symm (E.prop_prod X Q hX_mem hQ_mem)
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, ← top_le_iff, ← hGen,
    ObjectProperty.triangEnvelope_le_iff]
  rintro Z hZ
  rw [ObjectProperty.singleton_iff] at hZ
  exact hZ ▸ hXQ_mem

/-- **Aihara–Iyama Right Silting Mutation**: in a triangulated category with finite biproducts, if
`X ⊞ Q` is silting and `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` is a distinguished triangle whose second morphism
`f : Q' ⟶ X` is a right `TauCeti.additiveClosure Q`-approximation, then `Y' ⊞ Q` is silting. -/
theorem isSilting_right_mutation [IsTriangulated C] {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hSilt : IsSilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hf : IsRightApproximation (TauCeti.additiveClosure Q) f) :
    IsSilting (Y' ⊞ Q) :=
  ⟨isPresilting_right_mutation hSilt.isPresilting hT hf,
    generates_right_mutation hSilt.generates hT hf.prop⟩

/-- If `X ⊞ Q` is presilting, `Q'` belongs to `TauCeti.additiveClosure Q`, and `X` does not belong
to `TauCeti.additiveClosure Q`, then the first term `Y'` of a distinguished triangle
`Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` does not belong to `TauCeti.additiveClosure Q`. -/
theorem not_additiveClosure_of_right_mutation {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hQ' : TauCeti.additiveClosure Q Q') (hnotX : ¬ TauCeti.additiveClosure Q X) :
    ¬ TauCeti.additiveClosure Q Y' := fun hY'Q ↦ by
  have hXQ := ((isPresilting_biprod_iff X Q).mp hPre).2.2.1 1 (by omega)
  have hh0 : h = 0 :=
    TauCeti.hom_eq_zero_of_additiveClosure_right (TauCeti.additiveClosure_shift hY'Q 1) hXQ h
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 X) (by dsimp; rw [hh0, comp_zero])
  exact hnotX
    ((TauCeti.additiveClosure Q).prop_of_retract { i := s, r := f, retract := hs.symm } hQ')

/-- Under the hypotheses of `not_additiveClosure_of_right_mutation`, the mutated object `Y'` is
nonzero. -/
theorem not_isZero_of_right_mutation {Y' Q Q' X : C} {g : Y' ⟶ Q'} {f : Q' ⟶ X}
    {h : X ⟶ Y'⟦(1 : ℤ)⟧} (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hQ' : TauCeti.additiveClosure Q Q') (hnotX : ¬ TauCeti.additiveClosure Q X) : ¬ IsZero Y' :=
  fun hz ↦ not_additiveClosure_of_right_mutation hPre hT hQ' hnotX (TauCeti.additiveClosure_zero hz)

/-- **Aihara–Iyama Right Silting Mutation (Local Endomorphism Ring)**: in a pretriangulated
category with finite biproducts, if `X ⊞ Q` is presilting, `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` is a distinguished
triangle whose second morphism `f : Q' ⟶ X` is a right minimal
`TauCeti.additiveClosure Q`-approximation, `End X` is a local ring, and `X` does not belong to
`TauCeti.additiveClosure Q`, then `End Y'` is a local ring. -/
theorem isLocalRing_end_of_right_mutation {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hf : (TauCeti.additiveClosure Q).IsRightMinimalApproximation f)
    [IsLocalRing (End X)] (hnotX : ¬ TauCeti.additiveClosure Q X) :
    IsLocalRing (End Y') := by
  have hY'0 : ¬ IsZero Y' := not_isZero_of_right_mutation hPre hT hf.prop hnotX
  have : Nontrivial (End Y') :=
    nontrivial_of_ne 1 0 fun h01 ↦ hY'0 ((IsZero.iff_id_eq_zero Y').mpr (congrArg End.asHom h01))
  have isUnit_of_comm : ∀ {ψY' : Y' ⟶ Y'} {ψQ : Q' ⟶ Q'} {ψX : X ⟶ X}, [IsIso ψX] →
      ψY' ≫ g = g ≫ ψQ → ψQ ≫ f = f ≫ ψX → ψX ≫ h = h ≫ ψY'⟦(1 : ℤ)⟧' →
      IsUnit (End.of ψY') := fun {ψY' ψQ ψX} _ hcg hcf hch ↦ by
    have : IsIso ψQ := hf.isIso_of_comm hcf
    let Φ : Triangle.mk g f h ⟶ Triangle.mk g f h :=
      { hom₁ := ψY', hom₂ := ψQ, hom₃ := ψX, comm₁ := hcg.symm,
        comm₂ := hcf.symm, comm₃ := hch.symm }
    have : IsIso ψY' := isIso₁_of_isIso₂₃ Φ hT hT inferInstance inferInstance
    exact (isUnit_iff_isIso (End.of ψY')).mpr inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u ↦ ?_
  have hXQ := ((isPresilting_biprod_iff X Q).mp hPre).2.2.1 1 (by omega)
  have hXQ' : ∀ v : X ⟶ Q'⟦(1 : ℤ)⟧, v = 0 :=
    TauCeti.hom_eq_zero_of_additiveClosure_right (TauCeti.additiveClosure_shift hf.prop 1) hXQ
  have hInv := inv_rot_of_distTriang _ hT
  have hm1 : (Triangle.mk g f h).invRotate.mor₁ ≫ (u.asHom ≫ g) = 0 :=
    eq_zero_from_neg_shift_zero hXQ' _
  obtain ⟨φQ_raw, hφQ_raw⟩ := Triangle.yoneda_exact₂ _ hInv (u.asHom ≫ g) hm1
  let φQ : Q' ⟶ Q' := φQ_raw
  have hφQ : u.asHom ≫ g = g ≫ φQ := hφQ_raw
  obtain ⟨φX_raw, hφXa, hφXb⟩ := complete_distinguished_triangle_morphism _ _ hT hT
    u.asHom φQ hφQ.symm
  let φX : X ⟶ X := φX_raw
  have hcomm_f : φQ ≫ f = f ≫ φX := hφXa.symm
  have hcomm_h : φX ≫ h = h ≫ u.asHom⟦(1 : ℤ)⟧' := hφXb.symm
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of φX) with huX | huX1
  · have : IsIso φX := (isUnit_iff_isIso (End.of φX)).mp huX
    exact Or.inl (isUnit_of_comm hφQ hcomm_f hcomm_h)
  · have : IsIso (𝟙 X - φX) := (isUnit_iff_isIso (1 - End.of φX)).mp huX1
    have hEnd : End.of (𝟙 Y' - u.asHom) = 1 - u := rfl
    exact Or.inr (hEnd ▸ isUnit_of_comm (ψY' := 𝟙 Y' - u.asHom) (ψQ := 𝟙 Q' - φQ) (ψX := 𝟙 X - φX)
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hφQ])
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
            hcomm_f])
      (by rw [Functor.map_sub, Functor.map_id, Preadditive.comp_sub, Preadditive.sub_comp,
            Category.comp_id, Category.id_comp, hcomm_h]))

/-- **Aihara–Iyama Right Silting Mutation (Indecomposability)**: in a pretriangulated category with
finite biproducts, if `X ⊞ Q` is presilting, `Y' ⟶ Q' ⟶ X ⟶ Y'⟦1⟧` is a distinguished triangle
whose second morphism `f : Q' ⟶ X` is a right minimal `TauCeti.additiveClosure Q`-approximation,
`End X` is a local ring, and `X` does not belong to `TauCeti.additiveClosure Q`, then `Y'` is
indecomposable. -/
theorem indecomposable_of_right_mutation {Y' Q Q' X : C}
    {g : Y' ⟶ Q'} {f : Q' ⟶ X} {h : X ⟶ Y'⟦(1 : ℤ)⟧}
    (hPre : IsPresilting (X ⊞ Q)) (hT : Triangle.mk g f h ∈ distTriang C)
    (hf : (TauCeti.additiveClosure Q).IsRightMinimalApproximation f)
    [IsLocalRing (End X)] (hnotX : ¬ TauCeti.additiveClosure Q X) :
    Indecomposable Y' := by
  have : IsLocalRing (End Y') := isLocalRing_end_of_right_mutation hPre hT hf hnotX
  exact TauCeti.indecomposable_of_isLocalRing_end

end RightSiltingMutation

end CategoryTheory.Triangulated

namespace HomotopyCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation)

section TwoTermMutation

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C]

/-- `HomotopyCategory.singleFunctor C 0` preserves and reflects left
`TauCeti.additiveClosure`-approximations. -/
theorem isLeftApproximation_singleFunctor_zero (Q : C) {P₀ Q' : C} (f : P₀ ⟶ Q') :
    IsLeftApproximation (TauCeti.additiveClosure ((singleFunctor C 0).obj Q))
        ((singleFunctor C 0).map f) ↔
      IsLeftApproximation (TauCeti.additiveClosure Q) f :=
  ObjectProperty.isLeftApproximation_additiveClosure_map_iff (singleFunctor C 0) Q f

/-- `HomotopyCategory.singleFunctor C 0` preserves and reflects left minimal
`TauCeti.additiveClosure`-approximations. -/
theorem isLeftMinimalApproximation_singleFunctor_zero (Q : C) {P₀ Q' : C} (f : P₀ ⟶ Q') :
    (TauCeti.additiveClosure ((singleFunctor C 0).obj Q)).IsLeftMinimalApproximation
        ((singleFunctor C 0).map f) ↔
      (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f :=
  ObjectProperty.isLeftMinimalApproximation_additiveClosure_map_iff (singleFunctor C 0) Q f

/-- `HomotopyCategory.singleFunctor C 0` preserves and reflects right
`TauCeti.additiveClosure`-approximations. -/
theorem isRightApproximation_singleFunctor_zero (Q : C) {Q' P₀ : C} (f : Q' ⟶ P₀) :
    IsRightApproximation (TauCeti.additiveClosure ((singleFunctor C 0).obj Q))
        ((singleFunctor C 0).map f) ↔
      IsRightApproximation (TauCeti.additiveClosure Q) f :=
  ObjectProperty.isRightApproximation_additiveClosure_map_iff (singleFunctor C 0) Q f

/-- `HomotopyCategory.singleFunctor C 0` preserves and reflects right minimal
`TauCeti.additiveClosure`-approximations. -/
theorem isRightMinimalApproximation_singleFunctor_zero (Q : C) {Q' P₀ : C} (f : Q' ⟶ P₀) :
    (TauCeti.additiveClosure ((singleFunctor C 0).obj Q)).IsRightMinimalApproximation
        ((singleFunctor C 0).map f) ↔
      (TauCeti.additiveClosure Q).IsRightMinimalApproximation f :=
  ObjectProperty.isRightMinimalApproximation_additiveClosure_map_iff (singleFunctor C 0) Q f

private lemma isPresilting_singleFunctor_biprod (P₀ Q : C) :
    IsPresilting (((singleFunctor C 0).obj P₀) ⊞ ((singleFunctor C 0).obj Q)) := by
  let F := singleFunctor C 0
  let e : F.obj P₀ ⊞ F.obj Q ≅ F.obj (P₀ ⊞ Q) :=
    { hom := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
      inv := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
      hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
      inv_hom_id := by
        rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id] }
  exact (isPresilting_iff_of_iso e.symm).mp (isPresilting_singleFunctor_obj (P₀ ⊞ Q) 0)

/-- If `f : P₀ ⟶ Q'` is a left `TauCeti.additiveClosure Q`-approximation in `C`, then
`twoTerm f ⊞ (singleFunctor C 0).obj Q` is presilting in `HomotopyCategory C (.up ℤ)`. -/
theorem isPresilting_twoTerm_biprod_single {Q P₀ Q' : C} {f : P₀ ⟶ Q'}
    (hf : IsLeftApproximation (TauCeti.additiveClosure Q) f) :
    IsPresilting (twoTerm f ⊞ (singleFunctor C 0).obj Q) := by
  obtain ⟨g, h, hT⟩ := twoTermDistinguishedTriangle f
  exact isPresilting_left_mutation (isPresilting_singleFunctor_biprod P₀ Q) hT
    ((isLeftApproximation_singleFunctor_zero Q f).mpr hf)

/-- If `Q'` belongs to `TauCeti.additiveClosure Q` and `P₀` does not belong to
`TauCeti.additiveClosure Q` in `C`, then `twoTerm f` does not belong to
`TauCeti.additiveClosure ((singleFunctor C 0).obj Q)` in `HomotopyCategory C (.up ℤ)`. -/
theorem not_additiveClosure_twoTerm {Q P₀ Q' : C} (f : P₀ ⟶ Q')
    (hQ' : TauCeti.additiveClosure Q Q') (hnotP : ¬ TauCeti.additiveClosure Q P₀) :
    ¬ TauCeti.additiveClosure ((singleFunctor C 0).obj Q) (twoTerm f) := by
  obtain ⟨g, h, hT⟩ := twoTermDistinguishedTriangle f
  exact not_additiveClosure_of_left_mutation (isPresilting_singleFunctor_biprod P₀ Q) hT
    ((TauCeti.additiveClosure_map_iff (singleFunctor C 0) Q Q').mpr hQ')
    (fun hP ↦ hnotP ((TauCeti.additiveClosure_map_iff (singleFunctor C 0) Q P₀).mp hP))

/-- If `f : P₀ ⟶ Q'` is a left minimal `TauCeti.additiveClosure Q`-approximation in `C`, `End P₀`
is a local ring, and `P₀` does not belong to `TauCeti.additiveClosure Q`, then `End (twoTerm f)` is
a local ring in `HomotopyCategory C (.up ℤ)`. -/
theorem isLocalRing_end_twoTerm {Q P₀ Q' : C} {f : P₀ ⟶ Q'}
    (hf : (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f)
    [IsLocalRing (End P₀)] (hnotP : ¬ TauCeti.additiveClosure Q P₀) :
    IsLocalRing (End (twoTerm f)) := by
  have : IsLocalRing (End ((singleFunctor C 0).obj P₀)) :=
    ((singleFunctor C 0).isLocalRing_end_obj_iff P₀).mpr inferInstance
  obtain ⟨g, h, hT⟩ := twoTermDistinguishedTriangle f
  exact isLocalRing_end_of_left_mutation (isPresilting_singleFunctor_biprod P₀ Q) hT
    ((isLeftMinimalApproximation_singleFunctor_zero Q f).mpr hf)
    (fun hP ↦ hnotP ((TauCeti.additiveClosure_map_iff (singleFunctor C 0) Q P₀).mp hP))

/-- If `f : P₀ ⟶ Q'` is a left minimal `TauCeti.additiveClosure Q`-approximation in `C`, `End P₀`
is a local ring, and `P₀` does not belong to `TauCeti.additiveClosure Q`, then `twoTerm f` is
indecomposable in `HomotopyCategory C (.up ℤ)`. -/
theorem indecomposable_twoTerm {Q P₀ Q' : C} {f : P₀ ⟶ Q'}
    (hf : (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f)
    [IsLocalRing (End P₀)] (hnotP : ¬ TauCeti.additiveClosure Q P₀) :
    Indecomposable (twoTerm f) := by
  have : IsLocalRing (End (twoTerm f)) := isLocalRing_end_twoTerm hf hnotP
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- **Two-Term Left Silting Mutation in a Triangulated Full Subcategory**: in any retract-stable
triangulated full subcategory `S` of `HomotopyCategory C (.up ℤ)` containing both
`(singleFunctor C 0).obj P₀ ⊞ (singleFunctor C 0).obj Q` and
`twoTerm f ⊞ (singleFunctor C 0).obj Q`, if `f : P₀ ⟶ Q'` is a left
`TauCeti.additiveClosure Q`-approximation in `C` and
`(singleFunctor C 0).obj P₀ ⊞ (singleFunctor C 0).obj Q` is silting in `S.FullSubcategory`, then
`twoTerm f ⊞ (singleFunctor C 0).obj Q` is silting in `S.FullSubcategory`. -/
theorem isSilting_twoTerm_fullSubcategory
    (S : ObjectProperty (HomotopyCategory C (.up ℤ))) [S.IsTriangulated] [S.IsStableUnderRetracts]
    {Q P₀ Q' : C} {f : P₀ ⟶ Q'}
    (hf : IsLeftApproximation (TauCeti.additiveClosure Q) f)
    (hS_init : S (((singleFunctor C 0).obj P₀) ⊞ ((singleFunctor C 0).obj Q)))
    (hS_mut : S (twoTerm f ⊞ (singleFunctor C 0).obj Q))
    (hSilt : IsSilting (⟨_, hS_init⟩ : S.FullSubcategory)) :
    IsSilting (⟨twoTerm f ⊞ (singleFunctor C 0).obj Q, hS_mut⟩ : S.FullSubcategory) := by
  rw [isSilting_fullSubcategory_iff] at hSilt ⊢
  obtain ⟨g, h, hT⟩ := twoTermDistinguishedTriangle f
  exact ⟨isPresilting_twoTerm_biprod_single hf, hSilt.2.trans
    (CategoryTheory.Triangulated.triangEnvelope_singleton_biprod_le_left hT
      ((TauCeti.additiveClosure_map_iff (singleFunctor C 0) Q Q').mpr hf.prop))⟩

end TwoTermMutation

end HomotopyCategory

section SiltingMutationNonVacuityWitnesses

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

private lemma not_isZero_spanTwo_mod :
    ¬ IsZero (ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour) := fun h0 ↦ by
  have h2 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (h0.eq_of_src (𝟙 (ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour)) 0))
    ⟨2, ModuleCat.mem_spanTwoZModFour_iff 2 |>.mpr (Ideal.mem_span_singleton_self 2)⟩
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h2)

private lemma two_smul_spanTwo_eq_zero (x : ModuleCat.spanTwoZModFour) : (2 : ZMod 4) • x = 0 := by
  rcases Ideal.mem_span_singleton.mp
      ((ModuleCat.mem_spanTwoZModFour_iff x.val).mp x.property) with ⟨r, hr⟩
  exact Subtype.ext ((by decide : ∀ y r : ZMod 4, y = 2 * r → 2 * y = 0) x.val r hr)

private lemma hom_comp_zmod_four_spanTwo_eq_zero
    (g : ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour ⟶ ModuleCat.of (ZMod 4) (ZMod 4))
    (h : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour) :
    g ≫ h = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hy : 2 * g.hom x = 0 := by
    have hm := g.hom.map_smul (2 : ZMod 4) x
    rw [two_smul_spanTwo_eq_zero x, map_zero] at hm
    simpa only [smul_eq_mul] using hm.symm
  obtain ⟨c, hc⟩ := (by decide : ∀ y : ZMod 4, 2 * y = 0 → ∃ c : ZMod 4, 2 * c = y) (g.hom x) hy
  change h.hom (g.hom x) = 0
  have hgx : g.hom x = (2 : ZMod 4) • c := by simpa only [smul_eq_mul] using hc.symm
  rw [hgx, h.hom.map_smul, two_smul_spanTwo_eq_zero]

private lemma not_additiveClosure_spanTwo :
    ¬ TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4))
      (ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour) := by
  intro h
  obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp h
  let F : Fin m → ModuleCat.{0} (ZMod 4) := fun _ ↦ ModuleCat.of (ZMod 4) (ZMod 4)
  have hrr : r.i ≫ r.r = 0 := by
    rw [← Category.id_comp r.r, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Category.assoc]
    exact hom_comp_zmod_four_spanTwo_eq_zero (r.i ≫ biproduct.π F j) (biproduct.ι F j ≫ r.r)
  exact not_isZero_spanTwo_mod ((IsZero.iff_id_eq_zero _).mpr (r.retract.symm.trans hrr))

private local instance instIsLocalRingEndSpanTwo :
    IsLocalRing (End (ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour)) := by
  have : Nontrivial (End (ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour)) :=
    nontrivial_of_ne 1 0 fun h ↦
      not_isZero_spanTwo_mod ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u ↦ ?_
  let gen : ModuleCat.spanTwoZModFour :=
    ⟨2, (ModuleCat.mem_spanTwoZModFour_iff 2).mpr (Ideal.mem_span_singleton_self 2)⟩
  have hval : (u.asHom.hom gen).val = 0 ∨ (u.asHom.hom gen).val = 2 := by
    rcases Ideal.mem_span_singleton.mp
      ((ModuleCat.mem_spanTwoZModFour_iff _).mp (u.asHom.hom gen).property) with ⟨r, hr⟩
    exact (by decide : ∀ y r : ZMod 4, y = 2 * r → y = 0 ∨ y = 2) _ r hr
  rcases hval with h0 | h2
  · right
    have hg0 : u.asHom.hom gen = 0 := Subtype.ext h0
    have hu0 : u = 0 := End.ext <| ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases Ideal.mem_span_singleton.mp ((ModuleCat.mem_spanTwoZModFour_iff x).mp hx) with ⟨r, rfl⟩
      have hrx : (⟨2 * r, hx⟩ : ModuleCat.spanTwoZModFour) = r • gen := Subtype.ext (mul_comm 2 r)
      rw [hrx, map_smul, hg0, smul_zero]; rfl
    rw [hu0, sub_zero]; exact isUnit_one
  · left
    have hg2 : u.asHom.hom gen = gen := Subtype.ext h2
    have hu1 : u = 1 := End.ext <| ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases Ideal.mem_span_singleton.mp ((ModuleCat.mem_spanTwoZModFour_iff x).mp hx) with ⟨r, rfl⟩
      have hrx : (⟨2 * r, hx⟩ : ModuleCat.spanTwoZModFour) = r • gen := Subtype.ext (mul_comm 2 r)
      rw [hrx, map_smul, hg2]; rfl
    rw [hu1]; exact isUnit_one

namespace HomotopyCategory

/-- Domain-authentic non-vacuity witness on `ModuleCat.{0} (ZMod 4)`: the ideal inclusion
`(2) ↪ ℤ/4ℤ` is a nonzero non-isomorphism left minimal
`TauCeti.additiveClosure (ℤ/4ℤ)`-approximation whose source has local endomorphism ring and lies
outside `TauCeti.additiveClosure (ℤ/4ℤ)`, producing an indecomposable two-term complex with local
endomorphism ring whose biproduct with `(ℤ/4ℤ)[0]` is silting in the generated triangulated full
subcategory. -/
theorem exists_nontrivial_twoTerm_silting_mutation :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Preadditive C)
      (_ : HasZeroObject C) (_ : HasBinaryBiproducts C) (_ : HasFiniteBiproducts C)
      (Q P₀ Q' : C) (f : P₀ ⟶ Q')
      (S : ObjectProperty (HomotopyCategory C (.up ℤ)))
      (_ : S.IsTriangulated) (_ : S.IsStableUnderRetracts)
      (hS_init : S (((singleFunctor C 0).obj P₀) ⊞ ((singleFunctor C 0).obj Q)))
      (hS_mut : S (twoTerm f ⊞ (singleFunctor C 0).obj Q)),
      Nontrivial C ∧ Nontrivial (HomotopyCategory C (.up ℤ)) ∧ Nontrivial S.FullSubcategory ∧
        f ≠ 0 ∧ ¬ IsIso f ∧ (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f ∧
        ¬ TauCeti.additiveClosure Q P₀ ∧ IsLocalRing (End P₀) ∧
        IsPresilting (twoTerm f ⊞ (singleFunctor C 0).obj Q) ∧
        ¬ TauCeti.additiveClosure ((singleFunctor C 0).obj Q) (twoTerm f) ∧
        IsLocalRing (End (twoTerm f)) ∧ Indecomposable (twoTerm f) ∧
        IsSilting (⟨_, hS_init⟩ : S.FullSubcategory) ∧
        IsSilting (⟨twoTerm f ⊞ (singleFunctor C 0).obj Q, hS_mut⟩ : S.FullSubcategory) := by
  let C := ModuleCat.{0} (ZMod 4)
  let Q : C := ModuleCat.of (ZMod 4) (ZMod 4)
  let P₀ : C := ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour
  let F := singleFunctor C 0
  let initObj := F.obj P₀ ⊞ F.obj Q
  let S : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
    (ObjectProperty.singleton initObj).triangEnvelope
  have : (ObjectProperty.singleton initObj).Nonempty :=
    ⟨initObj, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hS_init : S initObj :=
    (ObjectProperty.singleton initObj).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hP0_mem : S (F.obj P₀) :=
    S.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hS_init
  have hQ_mem : S (F.obj Q) :=
    S.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hS_init
  obtain ⟨g, h, hT⟩ := twoTermDistinguishedTriangle ModuleCat.inclSpanTwoHom
  have hMut_mem : S (twoTerm ModuleCat.inclSpanTwoHom) :=
    S.ext_of_isTriangulatedClosed₃ _ hT hP0_mem hQ_mem
  have hS_mut : S (twoTerm ModuleCat.inclSpanTwoHom ⊞ F.obj Q) :=
    S.prop_of_iso (biprod.isoProd _ _).symm (S.prop_prod _ _ hMut_mem hQ_mem)
  have hLA := ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom.isLeftApproximation
  have hSiltInit : IsSilting (⟨initObj, hS_init⟩ : S.FullSubcategory) :=
    (isSilting_fullSubcategory_iff S _).mpr ⟨isPresilting_singleFunctor_biprod P₀ Q, le_rfl⟩
  have hFQ0 : ¬ IsZero (F.obj Q) := fun hz ↦
    (by decide : (0 : ZMod 4) ≠ 1)
      ((ModuleCat.isZero_of_iff_subsingleton.mp ((IsZero.iff_id_eq_zero _).mpr
        (singleFunctor_map_injective 0
          (by rw [F.map_id, F.map_zero]; exact hz.eq_of_src (𝟙 (F.obj Q)) 0)))).elim 0 1)
  have hInitSub0 : ¬ IsZero (⟨initObj, hS_init⟩ : S.FullSubcategory) := fun hz ↦ hFQ0
    ((IsZero.iff_id_eq_zero _).mpr (by
      simpa using biprod.inr ≫= (S.ι.map_isZero hz).eq_of_src (𝟙 initObj) 0 =≫ biprod.snd))
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Q, P₀, Q, ModuleCat.inclSpanTwoHom, S, inferInstance, inferInstance, hS_init, hS_mut,
    ⟨⟨0, Q, fun h0 ↦ (by decide : (0 : ZMod 4) ≠ 1)
      ((ModuleCat.isZero_of_iff_subsingleton.mp
        ((isZero_zero C).of_iso (eqToIso h0.symm))).elim 0 1)⟩⟩,
    ⟨⟨0, F.obj Q, fun h0 ↦ hFQ0 (by rw [← h0]; exact isZero_zero _)⟩⟩,
    ⟨⟨0, ⟨initObj, hS_init⟩, fun h0 ↦ hInitSub0 (by rw [← h0]; exact isZero_zero _)⟩⟩,
    ModuleCat.inclSpanTwoHom_ne_zero, ModuleCat.not_isIso_inclSpanTwoHom,
    ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom,
    not_additiveClosure_spanTwo, inferInstance, isPresilting_twoTerm_biprod_single hLA,
    not_additiveClosure_twoTerm ModuleCat.inclSpanTwoHom (TauCeti.additiveClosure_self Q)
      not_additiveClosure_spanTwo,
    isLocalRing_end_twoTerm ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom
      not_additiveClosure_spanTwo,
    indecomposable_twoTerm ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom
      not_additiveClosure_spanTwo,
    hSiltInit, isSilting_twoTerm_fullSubcategory S hLA hS_init hS_mut hSiltInit⟩

end HomotopyCategory

namespace CategoryTheory.Triangulated

/-- Domain-authentic non-vacuity witness for Aihara–Iyama right silting mutation on
`HomotopyCategory (ModuleCat.{0} (ZMod 4)) (.up ℤ)` induced by the right minimal approximation
`ℤ/4ℤ ⟶ (2)` (`x ↦ 2x`). -/
theorem exists_nontrivial_right_silting_mutation :
    ∃ (D : Type 1) (_ : LargeCategory D) (_ : HasZeroObject D) (_ : HasShift D ℤ)
      (_ : Preadditive D) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : HasFiniteBiproducts D)
      (_ : Pretriangulated D) (_ : IsTriangulated D) (Y' Q Q' X : D)
      (g : Y' ⟶ Q') (f : Q' ⟶ X) (h : X ⟶ Y'⟦(1 : ℤ)⟧),
      Nontrivial D ∧ f ≠ 0 ∧ ¬ IsIso f ∧ Triangle.mk g f h ∈ distTriang D ∧
        IsPresilting (X ⊞ Q) ∧ (TauCeti.additiveClosure Q).IsRightMinimalApproximation f ∧
        ¬ TauCeti.additiveClosure Q X ∧ IsLocalRing (End X) ∧
        IsPresilting (Y' ⊞ Q) ∧ ¬ TauCeti.additiveClosure Q Y' ∧
        IsLocalRing (End Y') ∧ Indecomposable Y' := by
  let C := ModuleCat.{0} (ZMod 4)
  let D := HomotopyCategory C (.up ℤ)
  let F := HomotopyCategory.singleFunctor C 0
  let Q₀ : C := ModuleCat.of (ZMod 4) (ZMod 4)
  let P₀ : C := ModuleCat.of (ZMod 4) ModuleCat.spanTwoZModFour
  let f : F.obj Q₀ ⟶ F.obj P₀ := F.map ModuleCat.projSpanTwoHom
  obtain ⟨Y', g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle₁ f
  have hf_ne : f ≠ 0 := fun h0 ↦ ModuleCat.projSpanTwoHom_ne_zero
    (HomotopyCategory.singleFunctor_map_injective 0 (h0.trans (F.map_zero _ _).symm))
  have hf_niso : ¬ IsIso f := fun hiso ↦
    ModuleCat.not_isIso_projSpanTwoHom (isIso_of_fully_faithful F ModuleCat.projSpanTwoHom)
  have hf_min : (TauCeti.additiveClosure (F.obj Q₀)).IsRightMinimalApproximation f :=
    (HomotopyCategory.isRightMinimalApproximation_singleFunctor_zero Q₀
      ModuleCat.projSpanTwoHom).mpr ModuleCat.isRightMinimalApproximation_projSpanTwoHom
  have hnotX : ¬ TauCeti.additiveClosure (F.obj Q₀) (F.obj P₀) := fun hcl ↦
    not_additiveClosure_spanTwo ((TauCeti.additiveClosure_map_iff F Q₀ P₀).mp hcl)
  have : IsLocalRing (End (F.obj P₀)) := (F.isLocalRing_end_obj_iff P₀).mpr inferInstance
  have hPre : IsPresilting (F.obj P₀ ⊞ F.obj Q₀) :=
    HomotopyCategory.isPresilting_singleFunctor_biprod P₀ Q₀
  have hFQ0 : ¬ IsZero (F.obj Q₀) := fun hz ↦
    (by decide : (0 : ZMod 4) ≠ 1)
      ((ModuleCat.isZero_of_iff_subsingleton.mp ((IsZero.iff_id_eq_zero _).mpr
        (HomotopyCategory.singleFunctor_map_injective 0
          (by rw [F.map_id, F.map_zero]; exact hz.eq_of_src (𝟙 (F.obj Q₀)) 0)))).elim 0 1)
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Y', F.obj Q₀, F.obj Q₀, F.obj P₀, g, f, h,
    ⟨⟨0, F.obj Q₀, fun h0 ↦ hFQ0 (by rw [← h0]; exact isZero_zero _)⟩⟩, hf_ne, hf_niso, hT,
    hPre, hf_min, hnotX, inferInstance,
    isPresilting_right_mutation hPre hT hf_min.isRightApproximation,
    not_additiveClosure_of_right_mutation hPre hT hf_min.prop hnotX,
    isLocalRing_end_of_right_mutation hPre hT hf_min hnotX,
    indecomposable_of_right_mutation hPre hT hf_min hnotX⟩

end CategoryTheory.Triangulated

end SiltingMutationNonVacuityWitnesses
